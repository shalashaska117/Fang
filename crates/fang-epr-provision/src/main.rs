//! Publish the small runtime files with an explicitly pinned, already protected module tree
//! (`--basis-inventory`), or with a fresh root-owned copy of the module tree an author's
//! inventory records (`--source-inventory`). The toolchain is always a shared, protected one.
use fang_epr_provision::{Entry, Plan};
use fang_epr_runtime::{installation, pins, protected};
use fang_json::{Object, Value};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};
fn bounded(path: &Path, limit: u64) -> Result<Vec<u8>, String> {
    use std::io::Read;
    use std::os::unix::fs::OpenOptionsExt;
    let file = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(0o400000 | 0o4000)
        .open(path)
        .map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("source is not a regular file".into());
    }
    let mut bytes = Vec::new();
    file.take(limit + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > limit {
        return Err("source size limit".into());
    }
    Ok(bytes)
}
fn run() -> Result<String, String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (mode, rest) = args.split_first().ok_or("expected plan or publish")?;
    if !["plan", "publish"].contains(&mode.as_str()) || !rest.len().is_multiple_of(2) {
        return Err("expected plan|publish and flag/value pairs".into());
    }
    let mut flags = BTreeMap::new();
    let known = [
        "--basis-inventory",
        "--basis-inventory-sha256",
        "--source-inventory",
        "--source-inventory-sha256",
        "--wrapper",
        "--wrapper-sha256",
        "--producer",
        "--producer-sha256",
        "--generator",
        "--generator-sha256",
        "--review",
        "--review-sha256",
        "--destination",
    ];
    for pair in rest.chunks_exact(2) {
        if !known.contains(&pair[0].as_str())
            || flags.insert(pair[0].as_str(), pair[1].as_str()).is_some()
        {
            return Err("unknown or repeated option".into());
        }
    }
    let get = |key| {
        flags
            .get(key)
            .copied()
            .ok_or_else(|| format!("missing {key}"))
    };
    let destination = PathBuf::from(get("--destination")?);
    if !destination.is_absolute()
        || destination.components().any(|c| {
            !matches!(
                c,
                std::path::Component::RootDir | std::path::Component::Normal(_)
            )
        })
    {
        return Err("destination must be absolute and canonical".into());
    }
    // A basis inventory names a protected module tree that the runtime shares; a source inventory
    // names an author's tree, which is copied into the destination file by file against its pins.
    let copy_modules = match (
        flags.contains_key("--basis-inventory") || flags.contains_key("--basis-inventory-sha256"),
        flags.contains_key("--source-inventory") || flags.contains_key("--source-inventory-sha256"),
    ) {
        (true, false) => false,
        (false, true) => true,
        _ => return Err("expected either a basis or a source inventory".into()),
    };
    let (source, basis_sha) = if copy_modules {
        (
            Path::new(get("--source-inventory")?),
            get("--source-inventory-sha256")?,
        )
    } else {
        (
            Path::new(get("--basis-inventory")?),
            get("--basis-inventory-sha256")?,
        )
    };
    if !copy_modules {
        protected::file(source)?;
    }
    let mut inventory = pins::Inventory::load_pinned(source, basis_sha)?;
    protected::tree(&inventory.toolchain, &inventory.toolchain_tree, true)?;
    let source_modules = inventory.modules_dir.clone();
    if copy_modules {
        pins::check_layout(
            &inventory.toolchain,
            &[&inventory.modules_dir, &inventory.verifier],
        )?;
        pins::compare(
            "module tree",
            &inventory.modules_tree,
            &pins::tree(&source_modules, false)?,
        )?;
        if pins::digest(&inventory.verifier)? != inventory.verifier_sha256 {
            return Err("pinned file changed: the verifier".into());
        }
    } else {
        protected::tree(&inventory.modules_dir, &inventory.modules_tree, false)?;
        protected::file(&inventory.verifier)?;
    }
    let old_verifier = inventory.verifier.clone();
    inventory.wrapper = get("--wrapper-sha256")?.into();
    inventory.verifier = destination.join("EprKernelVerify.lean");
    if copy_modules {
        inventory.modules_dir = destination.join("modules");
    }
    let inventory_text = inventory.write();
    let inventory_sha = fang_hash::sha256_hex(inventory_text.as_bytes());
    let mut records = installation::Records::new();
    let mut entries = BTreeMap::new();
    entries.insert("bin".into(), Entry::Directory);
    for (name, pathflag, shaflag) in [
        ("wrapper", "--wrapper", "--wrapper-sha256"),
        ("producer", "--producer", "--producer-sha256"),
        ("generator", "--generator", "--generator-sha256"),
    ] {
        let input = PathBuf::from(get(pathflag)?);
        let sha = get(shaflag)?;
        if fang_hash::parse_hex32(sha).is_none() || pins::digest(&input)? != sha {
            return Err(format!("{name} source pin differs"));
        }
        records.insert(
            name.into(),
            (destination.join("bin").join(name), sha.into()),
        );
        entries.insert(
            PathBuf::from("bin").join(name),
            Entry::File {
                source: input,
                sha256: sha.into(),
                executable: true,
            },
        );
    }
    records.insert(
        "inventory".into(),
        (destination.join("inventory.tsv"), inventory_sha.clone()),
    );
    records.insert(
        "verifier".into(),
        (
            inventory.verifier.clone(),
            inventory.verifier_sha256.clone(),
        ),
    );
    records.insert(
        "lean".into(),
        (inventory.lean(), pins::digest(&inventory.lean())?),
    );
    records.insert(
        "leanchecker".into(),
        (
            inventory.leanchecker(),
            pins::digest(&inventory.leanchecker())?,
        ),
    );
    let mut review_template = format!(
        "schema\tfang-epr-kernel-review-v1\nstatus\tdraft\nruntime\t{}\nbasis_inventory_sha256\t{basis_sha}\n{}",
        installation::VERSION,
        installation::FIELDS
            .map(|key| format!("{key}\t{}\n", records[key].1))
            .join("")
    );
    if fang_epr_provision::fixture_destination(&destination) {
        review_template.push_str(&format!(
            "{}\tsynthetic review of an author or test fixture, not an independent review\n",
            installation::TEST_ONLY_FIELD
        ));
    }
    if mode == "plan" {
        return Ok(review_template);
    }
    fang_epr_provision::root_parent(destination.parent().ok_or("destination has no parent")?)?;
    // Root runs only a protected copy of this program, never one a user could have replaced.
    protected::executable()?;
    let review = bounded(Path::new(get("--review")?), 64 * 1024)?;
    let review_sha = get("--review-sha256")?;
    if fang_hash::sha256_hex(&review) != review_sha {
        return Err("review source pin differs".into());
    }
    let review_text = std::str::from_utf8(&review).map_err(|e| e.to_string())?;
    installation::reviewed(review_text, &records)?;
    fang_epr_provision::fixture_review(
        &destination,
        installation::fields(review_text)?.contains_key(installation::TEST_ONLY_FIELD),
    )?;
    if installation::fields(review_text)?
        .get("basis_inventory_sha256")
        .map(String::as_str)
        != Some(basis_sha)
    {
        return Err("review names another basis or source inventory".into());
    }
    // An invalid review cannot authorize publication or trigger a full toolchain scan.
    // The prepared inventory only changes wrapper, verifier and copied module paths, so check
    // the original inventory.
    pins::check(&pins::Inventory::load_pinned(source, basis_sha)?)?;
    let policy = format!(
        "schema\tfang-epr-kernel-policy-v1\nruntime\t{}\nreview_path\t{}\nreview_sha256\t{review_sha}\n",
        installation::VERSION,
        destination.join("review.tsv").display()
    );
    records.insert(
        "policy".into(),
        (
            destination.join("policy.tsv"),
            fang_hash::sha256_hex(policy.as_bytes()),
        ),
    );
    entries.insert("review.tsv".into(), Entry::Bytes(review));
    entries.insert("policy.tsv".into(), Entry::Bytes(policy.into_bytes()));
    entries.insert(
        "inventory.tsv".into(),
        Entry::Bytes(inventory_text.into_bytes()),
    );
    entries.insert(
        "EprKernelVerify.lean".into(),
        Entry::File {
            source: old_verifier,
            sha256: inventory.verifier_sha256.clone(),
            executable: false,
        },
    );
    let mut section = Object::new();
    let mut chunked = BTreeMap::new();
    for (name, (path, sha)) in &records {
        let mut record = Object::new();
        record.set("path", path.display().to_string());
        record.set("sha256", sha.as_str());
        if ["wrapper", "producer", "generator", "lean", "leanchecker"].contains(&name.as_str()) {
            let source = match name.as_str() {
                "wrapper" => PathBuf::from(get("--wrapper")?),
                "producer" => PathBuf::from(get("--producer")?),
                "generator" => PathBuf::from(get("--generator")?),
                _ => path.clone(),
            };
            let (hash, _) = fang_hash::hash_file_chunked(
                &source,
                fang_hash::DEFAULT_FILE_LIMIT,
                0,
                &mut || Ok::<(), ()>(()),
            )
            .map_err(|_| "cannot hash executable chunks")?;
            record.set(
                "chunked_sha256",
                format!("{}{hash}", fang_hash::CHUNKED_TAG),
            );
            chunked.insert(name.clone(), hash);
        }
        section.set(name, Value::Object(record));
    }
    let description =
        fang_json::dumps_manifest(&Value::Object(section)).map_err(|e| e.to_string())?;
    let description_sha = fang_hash::sha256_hex(description.as_bytes());
    entries.insert(
        "capability-section.json".into(),
        Entry::Bytes(description.into_bytes()),
    );
    let mut max_bytes: u64 = 128 * 1024 * 1024;
    let modules_line = if copy_modules {
        let tree_bytes = fang_epr_provision::tree_entries(
            &mut entries,
            "modules",
            &source_modules,
            &inventory.modules_tree,
            false,
        )?;
        max_bytes = max_bytes
            .checked_add(tree_bytes)
            .ok_or("copy budget overflow")?;
        format!("copied_modules\t{}", source_modules.display())
    } else {
        format!("shared_modules\t{}", inventory.modules_dir.display())
    };
    entries.insert("provision.tsv".into(),Entry::Bytes(format!("schema\tfang-epr-provision-v2\nbasis_inventory_sha256\t{basis_sha}\nactivation\tfresh-root-owned-inodes-atomic-rename\nshared_toolchain\t{}\n{modules_line}\nreview_sha256\t{review_sha}\n",inventory.toolchain.display()).into_bytes()));
    let copied = fang_epr_provision::publish(
        &Plan {
            destination: destination.clone(),
            entries,
            max_bytes,
        },
        |pending| {
            for name in [
                "bin/wrapper",
                "bin/producer",
                "bin/generator",
                "inventory.tsv",
                "policy.tsv",
                "review.tsv",
                "EprKernelVerify.lean",
                "capability-section.json",
            ] {
                protected::file(&pending.join(name))?;
            }
            // The section's chunked hashes were taken from the sources; the copies must match them.
            for name in ["wrapper", "producer", "generator"] {
                let (hash, _) = fang_hash::hash_file_chunked(
                    &pending.join("bin").join(name),
                    fang_hash::DEFAULT_FILE_LIMIT,
                    0,
                    &mut || Ok::<(), ()>(()),
                )
                .map_err(|_| "cannot hash executable chunks")?;
                if chunked.get(name) != Some(&hash) {
                    return Err(format!(
                        "the copied {name} differs from its chunked hash in the capability section"
                    ));
                }
            }
            protected::tree(&inventory.toolchain, &inventory.toolchain_tree, true)?;
            if copy_modules {
                // Every copy was checked against its pin; the tree must hold nothing else.
                protected::tree(&pending.join("modules"), &inventory.modules_tree, false)?;
            } else {
                protected::tree(&inventory.modules_dir, &inventory.modules_tree, false)?;
            }
            Ok(())
        },
    )?;
    installation::check(&records)?;
    Ok(format!(
        "installed\t{}\t{description_sha}\t{copied}",
        destination.join("capability-section.json").display()
    ))
}
fn main() {
    match run() {
        Ok(text) => {
            print!("{text}");
            if !text.ends_with('\n') {
                println!();
            }
        }
        Err(e) => {
            eprintln!("refused: {e}");
            std::process::exit(1);
        }
    }
}

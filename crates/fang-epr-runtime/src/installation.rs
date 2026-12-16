//! Runtime activation requires protected files and a review that names the exact executable pins.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const VERSION: &str = "command-slice-v11-protected-v1";
pub const FIELDS: [&str; 7] = [
    "producer",
    "generator",
    "wrapper",
    "inventory",
    "verifier",
    "lean",
    "leanchecker",
];
pub type Records = BTreeMap<String, (PathBuf, String)>;
/// The optional review field that marks a synthetic review written for a test fixture. The
/// provisioner accepts it, so fixtures can be published; the installer and the launcher refuse it,
/// so a fixture's runtime neither enters a product capability nor runs from one.
pub const TEST_ONLY_FIELD: &str = "test_only";
/// SHA-256 of the synthetic reviews of the test and author fixtures published before that field
/// existed, the v10 and v11 author fixtures among them.
pub const TEST_ONLY_REVIEWS: [&str; 5] = [
    "b3abdd2fb8a1e9200aee9f76beb3fd7e38df27a5020b2c3785b878ae86d63a42",
    "b800fdc874d7aac10bf46c9a02b6a804b2f8ff93b0f601b6a4fafd5f5386fb1d",
    "a4c036a3906aebb713f5e2dc7b7ae74970538a7062657b293b62bdbc7b38b028",
    "816168db38a1cdec73fb281142cbdb248a9f220fab34bfe39d450de53dc219c4",
    "1468a4d16618b25d0c4f976b1f3b9aba4f24088ad67682766cb6185619aac3b7",
];

pub fn fields(text: &str) -> Result<BTreeMap<String, String>, String> {
    let mut result = BTreeMap::new();
    for line in text.lines() {
        let (key, value) = line.split_once('\t').ok_or("invalid policy field")?;
        if key.is_empty()
            || value.is_empty()
            || value.contains('\t')
            || result.insert(key.into(), value.into()).is_some()
        {
            return Err("invalid or repeated policy field".into());
        }
    }
    Ok(result)
}

pub fn reviewed(text: &str, records: &Records) -> Result<(), String> {
    let found = fields(text)?;
    let expected = ["schema", "status", "runtime", "basis_inventory_sha256"];
    let marked = usize::from(found.contains_key(TEST_ONLY_FIELD));
    if found.len() != expected.len() + FIELDS.len() + marked
        || found.get("schema").map(String::as_str) != Some("fang-epr-kernel-review-v1")
        || found.get("status").map(String::as_str) != Some("pass")
        || found.get("runtime").map(String::as_str) != Some(VERSION)
        || found
            .get("basis_inventory_sha256")
            .is_none_or(|s| fang_hash::parse_hex32(s).is_none())
    {
        return Err(
            "EPR kernel review is absent, incomplete or not passed for this runtime".into(),
        );
    }
    for key in FIELDS {
        if found.get(key) != records.get(key).map(|r| &r.1) {
            return Err(format!("EPR review does not pin {key}"));
        }
    }
    Ok(())
}

fn protected_text(path: &Path, expected: &str) -> Result<String, String> {
    crate::protected::file(path)?;
    if std::fs::metadata(path).map_err(|e| e.to_string())?.len() > 64 * 1024 {
        return Err("policy or review exceeds 64 KiB".into());
    }
    let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
    if fang_hash::sha256_hex(&bytes) != expected {
        return Err("policy or review pin changed".into());
    }
    String::from_utf8(bytes).map_err(|_| "policy or review is not UTF-8".into())
}

pub fn check(records: &Records) -> Result<(), String> {
    if records.len() != FIELDS.len() + 1 {
        return Err("incomplete protected EPR records".into());
    }
    for key in FIELDS.into_iter().chain(["policy"]) {
        let (path, pin) = records
            .get(key)
            .ok_or_else(|| format!("missing EPR {key}"))?;
        crate::protected::file(path)?;
        if crate::pins::digest(path)? != *pin {
            return Err(format!("EPR {key} pin changed"));
        }
    }
    let policy = records.get("policy").ok_or("missing policy")?;
    let policy = fields(&protected_text(&policy.0, &policy.1)?)?;
    if policy.len() != 4
        || policy.get("schema").map(String::as_str) != Some("fang-epr-kernel-policy-v1")
        || policy.get("runtime").map(String::as_str) != Some(VERSION)
    {
        return Err("EPR policy does not cover this runtime".into());
    }
    let review_path = Path::new(
        policy
            .get("review_path")
            .ok_or("missing policy review path")?,
    );
    let review_sha = policy
        .get("review_sha256")
        .ok_or("missing policy review pin")?;
    reviewed(&protected_text(review_path, review_sha)?, records)?;
    let pinned = records.get("inventory").ok_or("missing inventory")?;
    let inventory = crate::pins::Inventory::load_pinned(&pinned.0, &pinned.1)?;
    if records.get("wrapper").map(|p| &p.1) != Some(&inventory.wrapper)
        || records.get("verifier")
            != Some(&(
                inventory.verifier.clone(),
                inventory.verifier_sha256.clone(),
            ))
        || records.get("lean").map(|p| &p.0) != Some(&inventory.lean())
        || records.get("leanchecker").map(|p| &p.0) != Some(&inventory.leanchecker())
    {
        return Err("capability and protected inventory disagree".into());
    }
    crate::protected::tree(&inventory.toolchain, &inventory.toolchain_tree, true)?;
    crate::protected::tree(&inventory.modules_dir, &inventory.modules_tree, false)?;
    Ok(())
}

/// Why a review is a test fixture's synthetic review: it carries the test-only field, or it is one
/// of the synthetic reviews written before that field existed.
pub fn test_only(text: &str, sha256: &str) -> Option<&'static str> {
    if TEST_ONLY_REVIEWS.contains(&sha256) {
        return Some("a known synthetic review of a test fixture");
    }
    if text
        .lines()
        .any(|line| line.split('\t').next() == Some(TEST_ONLY_FIELD))
    {
        return Some("marked test-only");
    }
    None
}

/// Refuses checked records whose protected review is a test fixture's synthetic review. The
/// installer calls it after `check`, and so does the launcher before any EPR kernel stage runs.
pub fn refuse_test_only(records: &Records) -> Result<(), String> {
    let policy = records.get("policy").ok_or("missing policy")?;
    let policy = fields(&protected_text(&policy.0, &policy.1)?)?;
    let review_path = Path::new(
        policy
            .get("review_path")
            .ok_or("missing policy review path")?,
    );
    let review_sha = policy
        .get("review_sha256")
        .ok_or("missing policy review pin")?;
    refuse_review(&protected_text(review_path, review_sha)?, review_sha)
}

/// `refuse_test_only` on a review's text and SHA-256.
pub fn refuse_review(text: &str, sha256: &str) -> Result<(), String> {
    match test_only(text, sha256) {
        Some(reason) => Err(format!(
            "EPR kernel review is {reason}; a product installation needs an independent review"
        )),
        None => Ok(()),
    }
}

/// The runtime a product capability may use: `check`, then `refuse_test_only`. The installer and
/// the launcher both admit an EPR kernel section through this one function.
pub fn admit(records: &Records) -> Result<(), String> {
    check(records)?;
    refuse_test_only(records)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn review(extra: &str) -> (Records, String) {
        let records: Records = FIELDS
            .into_iter()
            .map(|key| {
                (
                    key.into(),
                    (PathBuf::from(format!("/opt/{key}")), "ab".repeat(32)),
                )
            })
            .collect();
        let text = format!(
            "schema\tfang-epr-kernel-review-v1\nstatus\tpass\nruntime\t{VERSION}\nbasis_inventory_sha256\t{}\n{}{extra}",
            "cd".repeat(32),
            FIELDS
                .map(|key| format!("{key}\t{}\n", "ab".repeat(32)))
                .join("")
        );
        (records, text)
    }

    #[test]
    fn a_marked_review_is_valid_for_fixtures_and_refused_for_products() {
        let (records, text) = review("test_only\tsynthetic review of an author fixture\n");
        assert!(reviewed(&text, &records).is_ok());
        let digest = fang_hash::sha256_hex(text.as_bytes());
        assert_eq!(test_only(&text, &digest), Some("marked test-only"));
        let (_, unmarked) = review("");
        let digest = fang_hash::sha256_hex(unmarked.as_bytes());
        assert_eq!(test_only(&unmarked, &digest), None);
        // The marker counts once; a repeated or empty one is not a valid review.
        let (records, twice) = review("test_only\ta\ntest_only\tb\n");
        assert!(reviewed(&twice, &records).is_err());
        let (records, other) = review("note\tsomething else\n");
        assert!(reviewed(&other, &records).is_err());
    }

    #[test]
    fn each_known_synthetic_review_is_refused_by_digest() {
        let (_, unmarked) = review("");
        for digest in TEST_ONLY_REVIEWS {
            assert_eq!(
                test_only(&unmarked, digest),
                Some("a known synthetic review of a test fixture")
            );
        }
    }

    /// The v10 and v11 author fixtures' reviews carry no marker; their digests refuse them.
    #[test]
    fn the_v10_and_v11_author_fixture_reviews_are_refused_by_digest() {
        let common = "verifier\te3857021563ac4962cbdde07039e7af47c57b2b07d38e659382b5e795d1d1a18\nlean\tbf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38\nleanchecker\t12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6\n";
        let head = |runtime: &str| {
            format!(
                "schema\tfang-epr-kernel-review-v1\nstatus\tpass\nruntime\t{runtime}\nbasis_inventory_sha256\t05c55b070e6a011279a658dcb0cb4b0a6c77276fd5752967c36af46e211188bd\n"
            )
        };
        let v10 = format!(
            "{}producer\t45719bdf8936f709ada4cf3df90d47826431de6042716591c3f7349936b06e06\ngenerator\ta918986e2d9c79378aa5fd4f9d6e9084602e3911c62090e7bdba097d5afeaf69\nwrapper\t25f8e8c183ce41bfe24fbaeca2b4719fd4fe595ac2163a2a3374727606f7975e\ninventory\t5d4faf50caea738bcffdd1f25bfbd1e96d1c386e66a4d5d5a70a5b4d20f64088\n{common}",
            head("command-slice-v10-protected-v1")
        );
        let v11 = format!(
            "{}producer\t9605753f127adf45328485c063b603d291f0b061407084fb63e694d3ab1187c5\ngenerator\ta918986e2d9c79378aa5fd4f9d6e9084602e3911c62090e7bdba097d5afeaf69\nwrapper\t3676cd7242a9c0584898e6ebcc56b8b50b8388a22f72142dabffe512cf812ec4\ninventory\tfdc36d708210ec1974ade911b7bee4ce26c1273eabfc581ddf4d33ca78373232\n{common}",
            head(VERSION)
        );
        for (text, index) in [(v10, 3), (v11, 4)] {
            let digest = fang_hash::sha256_hex(text.as_bytes());
            assert_eq!(digest, TEST_ONLY_REVIEWS[index]);
            assert_eq!(
                test_only(&text, &digest),
                Some("a known synthetic review of a test fixture")
            );
        }
    }
    #[test]
    fn review_binds_every_runtime_pin_and_cannot_be_an_author_draft() {
        let records: Records = FIELDS
            .into_iter()
            .map(|key| {
                (
                    key.into(),
                    (PathBuf::from(format!("/opt/{key}")), "ab".repeat(32)),
                )
            })
            .collect();
        let text = format!(
            "schema\tfang-epr-kernel-review-v1\nstatus\tpass\nruntime\t{VERSION}\nbasis_inventory_sha256\t{}\n{}",
            "cd".repeat(32),
            FIELDS
                .map(|key| format!("{key}\t{}\n", "ab".repeat(32)))
                .join("")
        );
        assert!(reviewed(&text, &records).is_ok());
        for bad in [
            text.replace("status\tpass", "status\tdraft"),
            text.replace(VERSION, "v9"),
            text.replace("wrapper\tab", "wrapper\tff"),
            format!("{text}status\tpass\n"),
        ] {
            assert!(reviewed(&bad, &records).is_err());
        }
    }

    /// The decision `admit` applies for the installer and the launcher alike.
    #[test]
    fn the_product_review_is_admitted_and_test_only_reviews_are_not() {
        let product = "schema\tfang-epr-kernel-review-v1\nstatus\tpass\nruntime\tcommand-slice-v11-protected-v1\nbasis_inventory_sha256\t1a8cff2d67625446195db3840754e439408b731cfc0a39ce517a0882c2e75714\nproducer\tce72065f8924c47bb8d20f9bb0ecd1e9e64ef0165d6742b83c5fffd85ed0544c\ngenerator\ta2b439d564de5125decabdc9c4ba299bcfed181b3e37a298466efb9ebb46b7b4\nwrapper\t20b69385d05629172a80dc6a83d1711eb900e315dd42e8a3578068895465aa8e\ninventory\tc0ba5fb96d7885a9781ef34fbe6ae3ecdef6110019402a6ee43412d0b29c36fb\nverifier\te3857021563ac4962cbdde07039e7af47c57b2b07d38e659382b5e795d1d1a18\nlean\tbf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38\nleanchecker\t12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6\n";
        let digest = fang_hash::sha256_hex(product.as_bytes());
        assert_eq!(
            digest,
            "3efdf8afc9a68d9bee04950e4db380ec1ad6fab7e6b1018cd13ac18994de920d"
        );
        assert_eq!(refuse_review(product, &digest), Ok(()));
        let marked = format!("{product}{TEST_ONLY_FIELD}\tsynthetic\n");
        let marked_digest = fang_hash::sha256_hex(marked.as_bytes());
        assert!(refuse_review(&marked, &marked_digest).is_err());
        for known in TEST_ONLY_REVIEWS {
            assert!(refuse_review(product, known).is_err());
        }
    }
}

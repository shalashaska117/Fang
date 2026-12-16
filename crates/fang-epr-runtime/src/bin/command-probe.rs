use fang_epr_runtime::lifetime;
#[allow(dead_code)]
#[path = "../unit.rs"]
mod unit;
use std::{path::PathBuf, time::Instant};
fn allocate(mib: usize) -> Vec<u8> {
    let mut v = vec![0; mib * 1024 * 1024];
    for x in v.iter_mut().step_by(4096) {
        *x = 1;
    }
    v
}
fn run(args: &[String], outer: Option<u32>) -> Result<(), String> {
    let nested = args[0] == "--nested";
    let offset = if nested { 3 } else { 0 };
    let a = &args[offset..];
    let root = PathBuf::from(&a[0]);
    let limits = lifetime::Limits {
        wall_seconds: a[2].parse().unwrap(),
        memory_mib: a[3].parse().unwrap(),
        tasks: 128,
    };
    if !nested {
        std::fs::create_dir(&root).map_err(|e| e.to_string())?;
        let life = lifetime::Lifetime::start_command(limits, Instant::now(), outer.unwrap())?;
        life.write_record(&root.join("command.properties"))?;
        let held = allocate(a[4].parse().unwrap());
        let owner = life.owner();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--nested", &owner.scope, &owner.slice])
            .args(a)
            .status()
            .map_err(|e| e.to_string())?;
        std::hint::black_box(held);
        life.check()?;
        if !status.success() {
            return Err(format!("nested exit {status}"));
        }
    } else {
        let life = lifetime::Lifetime::start_owned(
            limits,
            Instant::now(),
            Some(lifetime::Owner {
                scope: args[1].clone(),
                slice: args[2].clone(),
            }),
        )?;
        life.write_record(&root.join("nested.properties"))?;
        let held = allocate(a[5].parse().unwrap());
        let stage = root.join("stage");
        std::fs::create_dir(&stage).map_err(|e| e.to_string())?;
        let gate = PathBuf::from(&a[1]);
        let pin = fang_hash::sha256_hex(&std::fs::read(&gate).unwrap());
        let code = a.get(8).cloned().unwrap_or_else(||format!(
            "import time; x=bytearray({}*1024*1024); x[::4096]=b'x'*len(x[::4096]); print('ready',flush=True); time.sleep({})",
            a[6], a[7]
        ));
        let result = unit::run(
            &unit::Stage {
                name: "command-probe",
                directory: &stage,
                gate: &gate,
                gate_sha256: &pin,
                program: std::path::Path::new("/usr/bin/python3"),
                args: vec!["-c".into(), code],
                env: Vec::new(),
                readable: Vec::new(),
                writable: Vec::new(),
                stdin: None,
                minutes: 1,
            },
            &life,
        )?;
        std::hint::black_box(held);
        life.check()?;
        if result.code != 0 {
            return Err(format!("stage exit {}", result.code));
        }
    }
    Ok(())
}
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let result = if args.first().is_some_and(|s| s == "--nested") {
        run(&args, None)
    } else {
        match fang_supervisor::guard::start().unwrap() {
            fang_supervisor::guard::Role::Outer => fang_supervisor::guard::run_outer(),
            fang_supervisor::guard::Role::Worker(worker) => run(&args, Some(worker.outer())),
        }
    };
    if let Err(error) = result {
        eprintln!("refused: {error}");
        std::process::exit(1);
    }
}

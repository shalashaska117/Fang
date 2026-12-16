//! Test driver for the same importer used by the installer. It does not alter a capability file.
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.as_slice() == ["--capability-metadata"] {
        let mut value = fang_json::Object::new();
        value.set(
            "per_run_verification",
            fang_launcher::capability::per_run_value(),
        );
        value.set("max_input_bytes", fang_launcher::capability::MAX_BYTES);
        value.set(
            "max_certificate_bytes",
            fang_launcher::capability::MAX_CERTIFICATE_BYTES,
        );
        println!(
            "{}",
            fang_json::dumps_manifest(&fang_json::Value::Object(value)).unwrap()
        );
        return;
    }
    match fang_install::v8_install::epr_kernel_section(std::path::Path::new(&args[0]), &args[1]) {
        Ok(value) => println!("{}", fang_json::dumps_manifest(&value).unwrap()),
        Err(error) => {
            eprintln!("{error:?}");
            std::process::exit(1);
        }
    }
}

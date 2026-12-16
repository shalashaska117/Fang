// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The version-8 profile end to end on synthetic binaries: the status block, the exit code, the run record and
//! the stages that ran. The binaries are shell scripts that follow each contract. These are contract controls,
//! not proof acceptance evidence.

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use fang_json::{Object, ParseLimits, Value};
use fang_launcher::capability;
use fang_launcher::v8::classify::{self, Class};
use fang_launcher::v8::run::{
    OBJECT_TSTP_SCOPE, SIGNED_TSTP_SCOPE, STATEMENT_LIMIT_NOTE, exit_code,
};
use fang_launcher::v8::{SEARCH_SCHEDULE, bundle, protocol, signed};

const SOURCE: &[u8] = b"cnf(a,axiom,($false)).";
const SINGLE_SIGNED: &[u8] = b"fof(a,axiom,p). fof(g,conjecture,p).";
const KERNEL_FLAGS: [&str; 8] = [
    "--check",
    "kernel",
    "--wall-seconds",
    "600",
    "--memory-mib",
    "4096",
    "--max-artifact-bytes",
    "1073741824",
];
const NONE_LINE: &str = "% fang: not checked, the producer's result as found (--check none; producer trusted, no checker ran)";

fn certificate() -> Vec<u8> {
    let mut bytes = protocol::HEADER.to_vec();
    bytes.extend_from_slice(b"  (input 0 0)\n  (final 0)\n)\n");
    bytes
}

fn launcher() -> PathBuf {
    fs::canonicalize(env!("CARGO_BIN_EXE_fang-launcher")).unwrap()
}

fn record(path: &Path) -> Value {
    let mut object = Object::new();
    object.set("path", path.display().to_string());
    object.set("sha256", fang_hash::sha256_hex(&fs::read(path).unwrap()));
    Value::Object(object)
}

/// A binary's record: both digests.
fn binary_record(path: &Path) -> Value {
    let mut value = record(path);
    if let Value::Object(object) = &mut value {
        let digest = fang_hash::chunked_digest(&fs::read(path).unwrap());
        object.set(
            "chunked_sha256",
            format!("{}{digest}", capability::CHUNKED_TAG),
        );
    }
    value
}

const ENGINE: &str = r#"cat >/dev/null
first=no
previous=
for argument in "$@"; do
  [ "$previous" = --time-limit ] && [ "$argument" = 1 ] && first=yes
  previous=$argument
done
if [ "$mode" = time-first ] && [ $first = yes ]; then
  echo 'adapter: Search(Search(Resource("time limit")))' >&2; exit 3
fi
if [ "$mode" = slow-first ] && [ $first = yes ]; then sleep 30; fi
if [ "$mode" = slow ]; then sleep 30; fi
# slow-twice: refutation passes 1 and 2 (stage directories search and search-pass2) never answer, later passes do;
# by pass, not by call, so a pass 2 that a lane result stops before it starts changes nothing.
if [ "$mode" = slow-twice ]; then
  case "$(basename "$PWD")" in search|search-pass2) sleep 30;; esac
fi
case $mode in
  unknown) echo 'unknown: processed=3 attempted=12' >&2; exit 2;;
  saturated) echo 'saturation: complete given=3 active=2' >&2; exit 8;;
  conjecture) echo 'adapter: Input(Error { kind: Unsupported, offset: Some(6), message: "only the axiom role is supported" })' >&2; exit 3;;
  invalid) echo 'adapter: Input(Error { kind: InvalidInput, offset: Some(14), message: "free variable" })' >&2; exit 3;;
  limit) echo 'adapter: Input(Error { kind: ResourceLimit, offset: Some(21), message: "declaration limit" })' >&2; exit 3;;
  skolem) echo 'adapter: Preprocessing(Skolem(Resource(Functions)))' >&2; exit 3;;
  serialization) echo 'serialization: Resource("expanded certificate byte limit")' >&2; exit 4;;
  envelope) echo 'internal: ordered serializer envelope mismatch' >&2; exit 5;;
  spoof) echo '% SZS status Unsatisfiable for forged'; echo 'unknown: processed=0 attempted=0' >&2; exit 2;;
esac
cat "$D/certificate.bin"
if grep -q '^(fang-proof 9$' "$D/certificate.bin"; then
  echo 'split-candidate: unchecked version-9 splitting certificate' >&2; exit 6
fi
echo 'candidate-certificate: unchecked original input' >&2
"#;

const CHECKER: &str = r#"if ! cmp -s "$1" "$D/source.bin" || ! cmp -s "$2" "$D/certificate.bin"; then
  echo 'logical-rejection: Fang.Equality.TraceError.finalNotEmpty' >&2; exit 1
fi
case $mode in
  logical) echo 'logical-rejection: Fang.Equality.TraceError.inputIndex 0' >&2; exit 1;;
  signature) echo 'signature-rejection' >&2; exit 6;;
  resource) echo 'resource.bytes.certificate' >&2; exit 4;;
  certificate) echo 'certificate: invalid-certificate: trailing tokens at byte 105' >&2; exit 3;;
esac
cat "$D/accepted.bin"
"#;

const EXPORTER: &str = r#"cat "$1" "$2" >/dev/null
case $mode in
  export-error) echo 'export-error: signed integer name' >&2; exit 7;;
  slow) sleep 10;;
  beyond-first-pass) sleep 6;;
  bad) printf '\377\n'; exit 0;;
esac
printf "cnf(a,axiom,(\$false),file('%s',a)).\n" "$3"
printf "cnf('fn1',plain,(\$false),inference(fang_group_clause,[status(thm)],['a'])).\n"
"#;

const WITNESS: &str = r#"source=$(od -An -v -tx1 "$1" | tr -d ' \n')
proof=$(od -An -v -tx1 "$2" | tr -d ' \n')
printf '{"schema": "fang-equality-kernel-witness-1", "source_hex": "%s", "certificate_hex": "%s"}\n' "$source" "$proof"
"#;

const KERNEL_ENTRY: &str = r#"while [ $# -gt 1 ]; do
  [ "$1" = --out ] && out=$2
  shift 2
done
mkdir "$out" || exit 6
case $mode in
  checked) code=0 status=KernelChecked;;
  review-pending) code=4 status=ReviewPending;;
  rejected) code=3 status=Rejected;;
  timeout) code=7 status=Timeout;;
  resource) code=5 status=ResourceOut;;
  forced) code=9 status=Forced;;
  lying) code=3 status=KernelChecked;;
esac
printf '{"status": "%s"}' "$status" > "$out/manifest.json"
printf '{"status": "%s", "error": null, "manifest": "%s"}\n' "$status" "$out/manifest.json"
exit $code
"#;

const BUNDLE_PRODUCER: &str = r#"first=no
if [ "$1" = --search ]; then
  [ "$4" = 1 ] && first=yes
  shift 8
  while [ "$1" = --set ] || [ "$1" = --stats ]; do shift 2; done
fi
if [ "$mode" = time-first ] && [ $first = yes ]; then
  echo 'adapter: Search(Search(Resource("time limit")))' >&2; exit 3
fi
top=$1
root=
[ "$2" = --tptp-root ] && root=$3
case $mode in
  missing) echo 'capture: InvalidInput Missing file=Some(0) offset=Some(8)' >&2; exit 3;;
  limit) echo 'capture: ResourceLimit Limit file=Some(0) offset=None' >&2; exit 3;;
esac
cat "${top%/*}/ax.ax" >/dev/null || exit 9
files="[\"base\", \"${top##*/}\"], [\"base\", \"ax.ax\"]"
if [ -n "$root" ]; then
  cat "$root/Axioms/eq.ax" >/dev/null || exit 9
  files="$files, [\"tptp\", \"Axioms/eq.ax\"]"
fi
echo "{\"bundle_sha256\": \"0000000000000000000000000000000000000000000000000000000000000000\", \"files\": [$files], \"declarations\": 2, \"objects\": 1}" >&2
cat "$D/certificate.bin"
if grep -q '^(fang-proof 9$' "$D/certificate.bin"; then
  echo 'split-candidate: unchecked version-9 splitting certificate' >&2; exit 6
fi
echo 'candidate-certificate: unchecked bundle input' >&2
"#;

/// The checks the bundle checker and exporter share: the certificate and the first two files' names.
const BUNDLE_SHAPE: &str = r#"shape() { echo 'bundle.shape' >&2; exit 2; }
cmp -s "$1" "$D/certificate.bin" || shape
shift
[ "$1 $2" = "base problem.p" ] && [ "$4 $5" = "base ax.ax" ] || shape
"#;

const BUNDLE_CHECKER: &str = r#"if [ "$mode" = reject ]; then
  echo 'logical-rejection: Fang.Equality.TraceError.finalNotEmpty' >&2; exit 1
fi
index=0
while [ $# -gt 0 ]; do
  cmp -s "$3" "$D/bundle-expected-$index.bin" || shape
  index=$((index + 1))
  shift 3
done
[ -e "$D/bundle-expected-$index.bin" ] && shape
cat "$D/bundle-accepted.bin"
"#;

const BUNDLE_EXPORTER: &str = r#"if [ "$mode" = export-error ]; then
  echo 'export-error: bundle document' >&2; exit 7
fi
echo "fof(b,axiom,\$false,file('ax.ax',b))."
"#;

const SIGNED_PRODUCER: &str = r#"first=no
nesting() {
  echo 'error: resource Expansion(Error { kind: ResourceLimit, reason: Limit, file: Some(0), offset: None, message: "formula nesting limit exceeded" })' >&2; exit 1
}
if [ "$1 $2 $3" = "--search v3 --goals" ]; then
  [ "$mode" = too-deep ] && nesting
  cat "$D/unchecked-goals.txt"
  exit 0
fi
if [ "$1" = --search ]; then
  [ "$4" = 1 ] && first=yes
  shift 8
  while [ "$1" = --set ] || [ "$1" = --stats ]; do shift 2; done
fi
if [ "$1" = --discovery-whole-limit ]; then echo "$2 $3" >> "$D/whole-limit.log"; shift; fi
if [ "$1" = --first ]; then
  shift
  classify=no
  if [ "$1" = --epr-classify ]; then classify=yes; shift; fi
  echo "first $classify $*" >> "$D/first-calls.log"
  case $mode in deep|too-deep) nesting;; bad-envelope) printf 'first 1\ngoals 1\nend\n'; exit 0;; esac
  printf 'first 1\n'
  cat "$D/unchecked-goals.txt"
  count=$(sed -n '1s/goals //p' "$D/unchecked-goals.txt")
  if [ "$count" = 0 ]; then tasks=inputs; else tasks=$(seq -f 'goal-%g' 0 $((count - 1))); fi
  every=$classify
  if [ $classify = yes ]; then
    for task in $tasks; do
      if [ $task = inputs ]; then selection=--inputs; else selection="--goal ${task#goal-}"; fi
      class=$("$D/epr-producer" --classify $selection "$@" 2>"$D/first-class.err")
      if [ -s "$D/first-class.err" ]; then class=$(cat "$D/first-class.err"); fi
      echo "class $task $class"
      if [ "$class" != epr ]; then every=no; break; fi
    done
  fi
  echo end
  if [ $every = yes ]; then echo 'first: every task is EPR' >&2; exit 0; fi
  if [ "$count" = 0 ]; then set -- --inputs "$@"; else set -- --goal 0 "$@"; fi
fi
if [ "$1" = --goals ]; then
  case $mode in deep|too-deep) nesting;; esac
  cat "$D/unchecked-goals.txt"
  exit 0
fi
if [ "$1" = --inputs ]; then task=inputs; else task="goal-$2"; fi
if [ "$mode" = unknown ] || { [ "$mode" = unknown-goal-1 ] && [ $task = goal-1 ]; }; then
  echo 'unknown: processed=3 attempted=4' >&2; exit 2
fi
if [ "$mode" = saturated ]; then echo 'saturation: complete given=3 active=2' >&2; exit 8; fi
if [ "$mode" = time-first ] && [ $first = yes ]; then
  echo 'error: internal Search(Search(Resource("time limit")))' >&2; exit 1
fi
cat "$D/certificate.bin"
printf '%% %s\n' "$task"
if grep -q '^(fang-proof 9$' "$D/certificate.bin"; then
  echo 'split-candidate: unchecked version-9 splitting certificate' >&2; exit 6
fi
echo 'candidate-certificate: unchecked signed bundle task' >&2
"#;

const SIGNED_CHECKER: &str = r#"shape() { echo 'bundle.shape' >&2; exit 2; }
case $mode in
  no-goals) count=0;;
  one-goal) count=1;;
  *) count=2;;
esac
item() { case $1 in 0) echo '0 1';; 1) echo '1 0';; esac; }
kind=$1
case $kind in
  --goals) shift;;
  --inputs) proof=$2; task=inputs; shift 2;;
  *) index=$2; proof=$3; task="goal-$2"; shift 3;;
esac
line=0
while [ $# -gt 0 ]; do
  line=$((line + 1))
  [ "$1 $2" = "$(sed -n "${line}p" "$D/signed-order.txt")" ] || shape
  cmp -s "$3" "$D/signed-expected-$((line - 1)).bin" || shape
  shift 3
done
[ "$line" -eq "$(wc -l < "$D/signed-order.txt")" ] || shape
if [ "$mode" = unsupported ]; then echo 'bundle.frame.unsupported:12' >&2; exit 2; fi
if [ "$mode" = too-deep ]; then echo 'resource.bundle.frame:49622' >&2; exit 4; fi
if [ "$kind" = --goals ]; then
  echo "goals $count"
  goal=0
  while [ $goal -lt $count ]; do echo "goal $goal item $(item $goal)"; goal=$((goal + 1)); done
  exit 0
fi
if ! { cat "$D/certificate.bin"; printf '%% %s\n' "$task"; } | cmp -s - "$proof"; then
  echo 'logical-rejection: Fang.Equality.TraceError.finalNotEmpty' >&2; exit 1
fi
if [ $task = inputs ]; then
  if [ $count -gt 0 ]; then echo 'task.goals-present' >&2; exit 2; fi
  echo 'accepted-inputs-unsatisfiable (native checker; compiler/runtime trusted)'; exit 0
fi
set -- $(item $index)
file=$1
if [ "$mode" = wrong-item ] && [ $index = 1 ]; then file=7; fi
echo "accepted-goal $index item $file $2 (native checker; compiler/runtime trusted)"
"#;

#[test]
fn named_signed_single_uses_stdin_and_its_own_pinned_producer() {
    for (mode, expected) in [("one-goal", "Theorem"), ("no-goals", "Unsatisfiable")] {
        let mut fixture = Fixture::new();
        fixture.write_signed("candidate", mode, true);
        let body = format!(
            "cmp -s - \"$D/signed-expected-0.bin\" || exit 64\n[ $# -eq 10 ] || [ $# -eq 9 ] || exit 64\n{}",
            SIGNED_PRODUCER.replace("unchecked signed bundle task", "unchecked signed task")
        );
        let named = fixture.script("signed-single-producer", &body, "candidate");
        fixture.section("signed").set("single_producer", named);
        fixture.save();
        let run = fixture.invoke(expected, &COMPILED, "run-named");
        assert!(verified(run.manifest()).contains(&fixture.named("signed-single-producer")));
        assert!(!verified(run.manifest()).contains(&fixture.named("signed-producer")));
        fs::write(fixture.path("signed-single-producer"), b"changed").unwrap();
        let refused = fixture.invoke("Error", &COMPILED, "run-changed");
        assert!(!stages(refused.manifest()).contains(&"produce-goal-0".to_string()));
        assert!(!stages(refused.manifest()).contains(&"produce-inputs".to_string()));
    }
}

#[test]
fn cited_bundle_keeps_the_premise_line_inside_the_checked_certificate_and_byte_cap() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "two-goals", false);
    let named = fixture.script("signed-single-producer", "exit 64\n", "");
    fixture.section("signed").set("single_producer", named);
    fixture.save();
    let proof = fs::read(fixture.path("certificate.bin")).unwrap();
    let cited = [b"(premises (item 1 1))\n".as_slice(), &proof].concat();
    fs::write(fixture.path("certificate.bin"), &cited).unwrap();
    let run = fixture.invoke("Theorem", &COMPILED, "run-cited");
    assert!(!verified(run.manifest()).contains(&fixture.named("signed-single-producer")));
    assert!(
        fs::read(fixture.path("run-cited/proof-goal-0.fang"))
            .unwrap()
            .starts_with(&cited)
    );
    let cap = proof.len().to_string();
    fixture.invoke(
        "ResourceOut",
        &["--check", "compiled", "--max-certificate-bytes", &cap],
        "run-capped",
    );
    fs::write(fixture.path("certificate.bin"), &proof).unwrap();
    let refused = fixture.invoke("Error", &COMPILED, "run-missing-prefix");
    assert!(!stages(refused.manifest()).contains(&"check-goal-0".to_string()));
}

const GOAL_EXPORTER: &str = r#"if ! cmp -s "$1" "$D/goal-source.bin" || ! { cat "$D/certificate.bin"; printf '%% goal-%s\n' "$3"; } | cmp -s - "$2" || [ "$4" != problem.p ]; then
  echo 'goal.shape' >&2; exit 2
fi
if [ "$mode" = export-error ]; then echo 'export-error: the goal task is not accepted' >&2; exit 7; fi
echo "fof(g$3,negated_conjecture,~p,inference(negate,[status(cth)],[g]))."
"#;

const INPUTS_EXPORTER: &str = r#"if [ "$1" != --inputs ] || ! cmp -s "$2" "$D/goal-source.bin" || [ "$4" != problem.p ]; then
  echo 'inputs.shape' >&2; exit 2
fi
if ! { cat "$D/certificate.bin"; printf '%% inputs\n'; } | cmp -s - "$3"; then echo 'inputs.shape' >&2; exit 2; fi
echo "fof(a,axiom,p,file('problem.p',a))."
"#;

const CITED_EXPORTER: &str = r#"shape() { echo 'cited-export.shape' >&2; exit 2; }
case $1 in
  --bundle-goal) task="goal-$2"; proof=$3; shift 3;;
  --bundle-inputs) task=inputs; proof=$2; shift 2;;
  *) shape;;
esac
{ cat "$D/certificate.bin"; printf '%% %s\n' "$task"; } | cmp -s - "$proof" || shape
line=0
while [ $# -gt 0 ]; do
  [ $# -ge 3 ] || shape
  line=$((line + 1))
  [ "$1 $2" = "$(sed -n "${line}p" "$D/signed-order.txt")" ] || shape
  cmp -s "$3" "$D/signed-expected-$((line - 1)).bin" || shape
  shift 3
done
[ "$line" -eq "$(wc -l < "$D/signed-order.txt")" ] || shape
if [ "$mode" = partial-error ]; then
  echo 'fof(partial,plain,p).'
  echo 'export-error: rejected cited task' >&2
  exit 7
fi
echo "cnf('$task',plain,\$false,inference(fang_test,[status(thm)],[]))."
"#;

const MODEL_FIND: &str = r#"line=
stop=no
resumed=no
for argument in "$@"; do
  [ "$argument" = --memory-mib ] && stop=yes
  [ $stop = no ] && line="$line${line:+ }$argument"
  [ "$argument" = --from-domain ] && resumed=yes
done
[ $resumed = yes ] && line="$line resume"
echo "$line" >> "$D/model-calls.log"
if [ "$mode" = slow ]; then sleep 30; fi
if [ "$mode" = late ]; then sleep 1; fi
if [ "$mode" = memory ] && [ $resumed = no ]; then
  printf 'no-model: stopped at domain 4 (instance size)\n' >&2; exit 2
fi
if [ "$mode" = candidate ] || [ "$mode" = late ] ||
  { { [ "$mode" = second ] || [ "$mode" = memory ]; } && [ $resumed = yes ]; }; then
  printf 'fang-model 1\n(model)\n'; printf 'candidate-model: unchecked domain 2\n' >&2; exit 0
fi
if [ "$mode" = refused ]; then printf 'refused: unsupported input\n' >&2; exit 3; fi
if [ "$mode" = function-free-exhausted ]; then printf 'no-model: function-free bound exhausted at domain 3\n' >&2; exit 2; fi
printf 'no-model: no model up to domain 3\n' >&2
exit 2
"#;

const MODEL_CHECK: &str = r#"trusted=' (native checker; compiler/runtime trusted)'
if [ "$mode" = slow ]; then sleep 30; fi
if [ "$mode" = reject ]; then printf 'model-rejection: the formula a is false\n' >&2; exit 1; fi
if [ "$mode" = block-record ]; then : > "$(dirname "$2")/model-accepted-single-a.txt"; fi
if [ "$1" = --goal ]; then
  item='0 1'
  [ "$mode" = wrong-item ] && item='7 0'
  echo "accepted-countermodel-goal $2 item $item$trusted"
else
  echo "accepted-model-${1#--}$trusted"
fi
"#;

/// A model exporter that prints a document only for the certificate and input the acceptance record names.
const MODEL_EXPORTER: &str = r#"echo "$*" >> "$D/model-export.log"
[ "$1" = --accepted ] || { echo 'export-error: no acceptance record' >&2; exit 7; }
record=$2
certificate=$(sha256sum "$4" | cut -c1-64)
input=$(sha256sum "$5" | cut -c1-64)
if [ "$mode" = swap ]; then certificate=$(printf x | sha256sum | cut -c1-64); fi
if [ "$(head -n 1 "$record")" = 'fang-model-accepted 1' ] && [ "$(tail -n 1 "$record")" = end ] &&
  grep -qx 'task single' "$record" &&
  grep -qx 'verdict accepted-model-single (native checker; compiler/runtime trusted)' "$record" &&
  grep -qx "certificate $certificate" "$record" && grep -qx "input $input" "$record"; then
  cp "$record" "$D/model-record.txt"
  printf 'fof(fang_domain,fi_domain,\n    ! [X] : X = "e0" ).\n'
else
  echo 'export-error: acceptance record' >&2; exit 7
fi
"#;

/// One synthetic installation in a fresh directory.
struct Fixture {
    root: PathBuf,
    input: PathBuf,
    capability: PathBuf,
    config: Object,
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// One finished command.
struct Run {
    output: Output,
    lines: Vec<String>,
    manifest: Option<Object>,
}

impl Run {
    fn manifest(&self) -> &Object {
        self.manifest.as_ref().expect("the run wrote its record")
    }

    fn stdout(&self) -> String {
        String::from_utf8_lossy(&self.output.stdout).into_owned()
    }

    fn stderr(&self) -> String {
        String::from_utf8_lossy(&self.output.stderr).into_owned()
    }
}

fn at<'a>(value: &'a Object, path: &[&str]) -> &'a Value {
    let mut current = value
        .get(path[0])
        .unwrap_or_else(|| panic!("no {}", path[0]));
    for key in &path[1..] {
        current = current.get(key).unwrap_or_else(|| panic!("no {key}"));
    }
    current
}

fn text<'a>(value: &'a Object, path: &[&str]) -> &'a str {
    at(value, path).as_str().unwrap()
}

fn rows<'a>(value: &'a Object, path: &[&str]) -> &'a [Value] {
    at(value, path).as_array().unwrap()
}

fn stages(manifest: &Object) -> Vec<String> {
    rows(manifest, &["processes"])
        .iter()
        .map(|row| row.get("stage").unwrap().as_str().unwrap().to_string())
        .collect()
}

fn column(manifest: &Object, path: &[&str], key: &str) -> Vec<String> {
    rows(manifest, path)
        .iter()
        .map(|row| row.get(key).unwrap().as_str().unwrap().to_string())
        .collect()
}

fn verified(manifest: &Object) -> Vec<String> {
    rows(manifest, &["verified_before_run"])
        .iter()
        .map(|row| row.as_str().unwrap().to_string())
        .collect()
}

fn passes(manifest: &Object) -> Vec<(i64, String)> {
    rows(manifest, &["refutation_passes"])
        .iter()
        .map(|row| {
            (
                row.get("pass").unwrap().as_i64().unwrap(),
                row.get("status").unwrap().as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn time_limit(row: &Value) -> i64 {
    let command: Vec<&str> = row
        .get("command")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|part| part.as_str().unwrap())
        .collect();
    let at = command
        .iter()
        .position(|part| *part == "--time-limit")
        .unwrap();
    command[at + 1].parse().unwrap()
}

impl Fixture {
    fn new() -> Fixture {
        static COUNT: AtomicUsize = AtomicUsize::new(0);
        let name = format!(
            "fang-v8-control-{}-{}",
            std::process::id(),
            COUNT.fetch_add(1, Ordering::SeqCst)
        );
        let root = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("certificate.bin"), certificate()).unwrap();
        fs::write(root.join("accepted.bin"), protocol::ACCEPTED).unwrap();
        fs::write(root.join("bundle-accepted.bin"), bundle::ACCEPTED).unwrap();
        fs::write(
            root.join("receipt.json"),
            "{\"scope\": \"synthetic control\"}\n",
        )
        .unwrap();
        let input = root.join("problem.p");
        let capability = root.join("capability.json");
        let mut fixture = Fixture {
            root,
            input,
            capability,
            config: Object::new(),
        };
        fixture.set_source(SOURCE);
        fixture.write_binaries("candidate", "accept");
        fixture
    }

    fn path(&self, name: &str) -> PathBuf {
        self.root.join(name)
    }

    fn named(&self, name: &str) -> String {
        self.path(name).display().to_string()
    }

    /// The input file and the bytes the single-file checker expects.
    fn set_source(&self, data: &[u8]) {
        fs::write(&self.input, data).unwrap();
        fs::write(self.path("source.bin"), data).unwrap();
    }

    fn script(&self, name: &str, body: &str, mode: &str) -> Value {
        let path = self.path(name);
        let text = format!(
            "#!/bin/sh\nmode='{mode}'\nD='{}'\n{body}",
            self.root.display()
        );
        fs::write(&path, text).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        binary_record(&path)
    }

    fn save(&self) {
        let text = fang_json::dumps_manifest(&Value::Object(self.config.clone())).unwrap();
        fs::write(&self.capability, text).unwrap();
    }

    fn section(&mut self, name: &str) -> &mut Object {
        if !matches!(self.config.get(name), Some(Value::Object(_))) {
            self.config.set(name, Value::Object(Object::new()));
        }
        match self.config.get_mut(name) {
            Some(Value::Object(section)) => section,
            _ => unreachable!(),
        }
    }

    fn write_binaries(&mut self, engine_mode: &str, checker_mode: &str) {
        let engine = self.script("engine", ENGINE, engine_mode);
        let checker = self.script("checker", CHECKER, checker_mode);
        if self.config.is_empty() {
            let mut config = Object::new();
            config.set("schema", capability::SCHEMA);
            config.set("language", capability::LANGUAGE);
            config.set("certificate_version", Value::from(8u64));
            config.set("max_input_bytes", Value::from(capability::MAX_BYTES));
            config.set(
                "max_certificate_bytes",
                Value::from(capability::MAX_CERTIFICATE_BYTES),
            );
            config.set("launcher", binary_record(&launcher()));
            config.set(
                "provenance",
                Value::Array(vec![record(&self.path("receipt.json"))]),
            );
            for name in [
                "bundle",
                "signed",
                "kernel",
                "tstp",
                "model",
                "cnf",
                "ground_fof",
            ] {
                config.set(name, Value::Null);
            }
            config.set("per_run_verification", capability::per_run_value());
            config.set("default_check", capability::DEFAULT_CHECK);
            self.config = config;
        }
        self.config.set("engine", engine);
        self.config.set("checker", checker);
        self.save();
    }

    fn write_exporter(&mut self, mode: &str) {
        let exporter = self.script("exporter", EXPORTER, mode);
        let mut tstp = Object::new();
        tstp.set("exporter", exporter);
        self.config.set("tstp", Value::Object(tstp));
        self.save();
    }

    fn write_split(&mut self, goal_body: &str) {
        let mut split = Object::new();
        for (field, body) in [
            ("checker", CHECKER.to_string()),
            ("bundle_checker", format!("{BUNDLE_SHAPE}{BUNDLE_CHECKER}")),
            ("signed_checker", SIGNED_CHECKER.to_string()),
            ("exporter", EXPORTER.to_string()),
            (
                "bundle_exporter",
                format!("{BUNDLE_SHAPE}{BUNDLE_EXPORTER}"),
            ),
            ("goal_exporter", goal_body.to_string()),
        ] {
            split.set(
                field,
                self.script(&format!("split-{field}"), &body, "accept"),
            );
        }
        self.config.set("split", Value::Object(split));
        self.save();
    }

    fn split_certificate(&self) {
        let original = fs::read(self.path("certificate.bin")).unwrap();
        let text = String::from_utf8(original).unwrap();
        assert!(text.contains("(fang-proof 8\n"));
        fs::write(
            self.path("certificate.bin"),
            text.replacen("(fang-proof 8\n", "(fang-proof 9\n", 1),
        )
        .unwrap();
    }

    fn write_models(&mut self, find: &str, check: &str) {
        let producer = self.script("model-find", MODEL_FIND, find);
        let checker = self.script("model-check", MODEL_CHECK, check);
        let mut model = Object::new();
        model.set("producer", producer);
        model.set("checker", checker);
        self.config.set("model", Value::Object(model));
        self.save();
    }

    fn model_calls(&self) -> Vec<String> {
        fs::read_to_string(self.path("model-calls.log"))
            .map(|text| text.lines().map(str::to_string).collect())
            .unwrap_or_default()
    }

    fn write_kernel(&mut self, mode: &str) {
        let witness = self.script("witness", WITNESS, "");
        let entry = self.script("kernel-entry", KERNEL_ENTRY, mode);
        fs::write(
            self.path("installation.json"),
            "{\"scope\": \"synthetic kernel installation\"}\n",
        )
        .unwrap();
        let installation = record(&self.path("installation.json"));
        let _ = fs::create_dir(self.path("kernel-runs"));
        let output_root = self.named("kernel-runs");
        let kernel = self.section("kernel");
        kernel.set("witness", witness);
        kernel.set("entry", entry);
        kernel.set("installation", installation);
        kernel.set("output_root", output_root);
        self.save();
    }

    fn write_bundle(&mut self, producer: &str, checker: &str, tptp: bool) -> Vec<Vec<u8>> {
        let top = b"include('ax.ax'). fof(a,axiom,\"x\" = \"y\").".to_vec();
        self.set_source(&top);
        fs::write(self.path("ax.ax"), b"fof(b,axiom,$false).").unwrap();
        let mut contents = vec![top, b"fof(b,axiom,$false).".to_vec()];
        if tptp {
            fs::create_dir_all(self.path("tptp/Axioms")).unwrap();
            fs::write(
                self.path("tptp/Axioms/eq.ax"),
                b"fof(e,axiom,![X]:(X = X)).",
            )
            .unwrap();
            contents.push(b"fof(e,axiom,![X]:(X = X)).".to_vec());
        }
        for index in 0..4 {
            let _ = fs::remove_file(self.path(&format!("bundle-expected-{index}.bin")));
        }
        for (index, data) in contents.iter().enumerate() {
            fs::write(self.path(&format!("bundle-expected-{index}.bin")), data).unwrap();
        }
        let producer = self.script("bundle-producer", BUNDLE_PRODUCER, producer);
        let checker = self.script(
            "bundle-checker",
            &format!("{BUNDLE_SHAPE}{BUNDLE_CHECKER}"),
            checker,
        );
        let section = self.section("bundle");
        section.set("producer", producer);
        section.set("checker", checker);
        self.save();
        contents
    }

    fn write_bundle_exporter(&mut self, mode: &str) {
        self.write_exporter("document");
        let exporter = self.script(
            "bundle-exporter",
            &format!("{BUNDLE_SHAPE}{BUNDLE_EXPORTER}"),
            mode,
        );
        self.section("tstp").set("bundle_exporter", exporter);
        self.save();
    }

    /// The signed binaries over `files` (path relative to the fixture, bytes), the first being the input.
    fn write_signed_files(&mut self, producer: &str, checker: &str, files: &[(&str, &[u8])]) {
        let mut order = String::new();
        for index in 0..4 {
            let _ = fs::remove_file(self.path(&format!("signed-expected-{index}.bin")));
        }
        for (index, (name, data)) in files.iter().enumerate() {
            if index == 0 {
                self.set_source(data);
            } else {
                if let Some(parent) = self.path(name).parent() {
                    fs::create_dir_all(parent).unwrap();
                }
                fs::write(self.path(name), data).unwrap();
            }
            fs::write(self.path(&format!("signed-expected-{index}.bin")), data).unwrap();
            order.push_str(&format!("base {name}\n"));
        }
        fs::write(self.path("signed-order.txt"), order).unwrap();
        fs::write(self.path("goal-source.bin"), files[0].1).unwrap();
        let listing = match checker {
            "no-goals" => "goals 0\n",
            "one-goal" => "goals 1\ngoal 0 item 0 1\n",
            _ => "goals 2\ngoal 0 item 0 1\ngoal 1 item 1 0\n",
        };
        fs::write(self.path("unchecked-goals.txt"), listing).unwrap();
        let producer = self.script("signed-producer", SIGNED_PRODUCER, producer);
        let checker = self.script("signed-checker", SIGNED_CHECKER, checker);
        let section = self.section("signed");
        section.set("producer", producer);
        section.set("checker", checker);
        self.save();
    }

    fn write_signed(&mut self, producer: &str, checker: &str, single: bool) {
        if single {
            self.write_signed_files(producer, checker, &[("problem.p", SINGLE_SIGNED)]);
        } else {
            self.write_signed_files(
                producer,
                checker,
                &[
                    (
                        "problem.p",
                        b"% signed task\ninclude('ax.ax'). fof(g,conjecture,q).",
                    ),
                    ("ax.ax", b"include('sub/b.ax'). fof(a,axiom,p)."),
                    ("sub/b.ax", b"fof(b,axiom,p => q)."),
                ],
            );
        }
    }

    fn write_goal_exporter(&mut self, mode: &str) {
        self.write_exporter("document");
        let exporter = self.script("goal-exporter", GOAL_EXPORTER, mode);
        self.section("tstp").set("goal_exporter", exporter);
        self.save();
    }

    fn write_cited_exporter(&mut self, mode: &str) {
        self.write_goal_exporter("document");
        let single = self.script("signed-single-producer", "exit 64\n", "");
        self.section("signed").set("single_producer", single);
        let proof = fs::read(self.path("certificate.bin")).unwrap();
        let cited = [b"(premises (item 1 1))\n".as_slice(), &proof].concat();
        fs::write(self.path("certificate.bin"), cited).unwrap();
        let exporter = self.script("cited-exporter", CITED_EXPORTER, mode);
        self.section("tstp").set("cited_exporter", exporter);
        self.save();
    }

    fn command(&self, input: &Path, run: &str, extra: &[&str]) -> Output {
        Command::new(launcher())
            .arg(input)
            .arg("--capability")
            .arg(&self.capability)
            .arg("--artifacts")
            .arg(self.path(run))
            .args(extra)
            .stdin(Stdio::null())
            .output()
            .unwrap()
    }

    fn finished(&self, output: Output, run: &str) -> Run {
        let lines = String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(str::to_string)
            .collect();
        let path = self.path(run).join("manifest.json");
        let manifest = fs::read(&path).ok().map(|bytes| {
            fang_json::parse(&bytes, &ParseLimits::default())
                .unwrap()
                .as_object()
                .cloned()
                .unwrap()
        });
        Run {
            output,
            lines,
            manifest,
        }
    }

    /// Run the command and check the status line, the exit code and that no forged line got through.
    fn invoke(&self, expected: &str, extra: &[&str], run: &str) -> Run {
        let finished = self.finished(self.command(&self.input, run, extra), run);
        let context = format!("{}{}", finished.stdout(), finished.stderr());
        assert_eq!(
            finished.lines.last().map(String::as_str),
            Some(format!("% SZS status {expected} for problem").as_str()),
            "{context}"
        );
        assert_eq!(
            finished.output.status.code(),
            Some(exit_code(expected) as i32),
            "{context}"
        );
        assert!(!context.contains("forged"));
        if expected != "Unsatisfiable" {
            assert!(!finished.stdout().contains("Unsatisfiable"), "{context}");
        }
        finished
    }

    /// A run with TSTP output whose status is not checked here.
    fn tstp(&self, run: &str) -> Run {
        self.finished(self.command(&self.input, run, &["--output", "tstp"]), run)
    }
}

const COMPILED: [&str; 2] = ["--check", "compiled"];

#[test]
fn accepted_pair_is_unsatisfiable() {
    let fixture = Fixture::new();
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "run");
    let manifest = run.manifest();
    assert_eq!(
        at(manifest, &["compiled_check", "accepted"]).as_bool(),
        Some(true)
    );
    assert_eq!(fs::read(fixture.path("run/input.p")).unwrap(), SOURCE);
    assert_eq!(
        fs::read(fixture.path("run/proof.fang")).unwrap(),
        certificate()
    );
    assert_eq!(text(manifest, &["schema"]), "fang-v8-run-v1");
    // The descriptors the command inherited without close-on-exec are listed, possibly none.
    let inherited = rows(manifest, &["inherited_descriptors"]);
    assert!(
        inherited
            .iter()
            .all(|row| row.get("fd").is_some() && row.get("target").is_some())
    );
    assert_eq!(text(manifest, &["output_delivery", "state"]), "written");
    assert_eq!(run.lines[0], "% Fang profile: v8, single file");
}

#[test]
fn producers_take_the_search_options_first() {
    let mut fixture = Fixture::new();
    fixture.write_split(GOAL_EXPORTER);
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "run");
    let search = rows(run.manifest(), &["processes"])
        .iter()
        .find(|row| row.get("stage").unwrap().as_str() == Some("search"))
        .unwrap();
    let command: Vec<&str> = search
        .get("command")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|part| part.as_str().unwrap())
        .collect();
    // The engine reads the sealed input on standard input; the options follow its path directly.
    assert_eq!(command[0], fixture.named("engine"));
    assert_eq!(&command[1..3], ["--search", "v3"]);
    assert_eq!(
        (command[3], command[5], command[7]),
        ("--time-limit", "--memory-mib", "--set")
    );
    assert!(command[4].parse::<i64>().unwrap() <= 60 - 5);
    let cnf = fang_launcher::v8::strategy_schedule(classify::schedule(Some(Class::Cnf), 1));
    assert_eq!(command[8], format!("portfolio={cnf}"));
    // Without model steps the one search gets the work of the wall budget less its nominal start and the unchecked
    // reserve, whatever time the run has left and in every mode.
    use fang_launcher::v8::stages::{SearchPass, pass_units, search_units};
    let work = pass_units(SearchPass::Only, 60.0, "compiled");
    assert_eq!(work, pass_units(SearchPass::Only, 60.0, "none"));
    assert_eq!(work, search_units(58.0));
    assert_eq!(&command[9..11], ["--set", &format!("work_limit={work}")]);
    // The checked search paces its slices to the unchecked producer's deadline, 4 s past its own (`stages::pace_extra_ms`).
    assert_eq!(&command[11..13], ["--set", "pace_extra_ms=4000"]);
    // One lane writes a stats record too, last.
    assert_eq!(command[13], "--stats");
    assert!(command[14].ends_with("-stats.json"), "{command:?}");
}

#[test]
fn search_schedules_are_the_candidate_and_the_frozen_v4_schedule() {
    // Each schedule file in benchmarks/v4-schedule is the schedule followed by one newline.
    let version8 = fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE;
    for (schedule, file_sha256) in [
        (
            SEARCH_SCHEDULE,
            "6bb1ea0259a3cca5b5c110ec2d00b9758511476f37fe286295ff268cc29f2974",
        ),
        (
            version8,
            "c056a849c87480ca50296e2d44e911059bea42eee1b3d75fb19a13e3090f3c6d",
        ),
    ] {
        assert_eq!(
            fang_hash::sha256_hex(format!("{schedule}\n").as_bytes()),
            file_sha256
        );
        let shares: Vec<u32> = schedule
            .split(';')
            .map(|slice| slice.split_once('/').unwrap().0.parse().unwrap())
            .collect();
        assert_eq!((shares.len(), shares.iter().sum::<u32>()), (16, 200));
    }
    assert!(SEARCH_SCHEDULE.contains("avatar:on"));
    assert!(!version8.contains("avatar:on"));
}

#[test]
fn the_casc_schedule_makes_one_default_slice_complete() {
    use fang_launcher::v8::{CASC_SEARCH_SCHEDULE, COMPLETE_SLICE};
    assert_eq!(
        fang_hash::sha256_hex(format!("{CASC_SEARCH_SCHEDULE}\n").as_bytes()),
        "bf35ddf9b67b5f4709df640eaa3ccb9dd7ebf79cf2f8930392ecaaf8f48121cf"
    );
    let casc: Vec<&str> = CASC_SEARCH_SCHEDULE.split(';').collect();
    let default: Vec<&str> = SEARCH_SCHEDULE.split(';').collect();
    assert_eq!(casc.len(), default.len());
    let changed: Vec<usize> = (0..casc.len())
        .filter(|&index| casc[index] != default[index])
        .collect();
    // Only slice 1 changes, and only its options: every share, and so every lane's timing, stays.
    assert_eq!(changed, [1]);
    assert_eq!(default[1], "2/step5,index:on,prune_passive:on");
    assert_eq!(casc[1], format!("2/{COMPLETE_SLICE}"));
    let shares: u32 = casc
        .iter()
        .map(|slice| slice.split_once('/').unwrap().0.parse::<u32>().unwrap())
        .sum();
    assert_eq!(shares, 200);
    // A schedule that reserves the base slice gets the check appended there and nowhere else.
    assert_eq!(
        fang_launcher::v8::casc_schedule(CASC_SEARCH_SCHEDULE),
        CASC_SEARCH_SCHEDULE
    );
    assert_eq!(
        fang_launcher::v8::casc_schedule(SEARCH_SCHEDULE),
        SEARCH_SCHEDULE
    );
    let reserved = format!(
        "5/{};2/step5,index:on",
        fang_launcher::v8::COMPLETE_BASE_SLICE
    );
    assert_eq!(
        fang_launcher::v8::casc_schedule(&reserved),
        format!("5/{COMPLETE_SLICE};2/step5,index:on")
    );
}

#[test]
fn lrs_preserves_shares_and_the_complete_slice() {
    use fang_launcher::v8::{CASC_SEARCH_SCHEDULE, COMPLETE_SLICE, lrs_schedule};
    for source in [SEARCH_SCHEDULE, CASC_SEARCH_SCHEDULE] {
        let changed = lrs_schedule(source);
        assert_eq!(lrs_schedule(&changed), changed);
        let modified: Vec<usize> = source
            .split(';')
            .zip(changed.split(';'))
            .enumerate()
            .filter_map(|(index, (before, after))| {
                assert_eq!(
                    before.split_once('/').unwrap().0,
                    after.split_once('/').unwrap().0
                );
                (before != after).then_some(index)
            })
            .collect();
        assert_eq!(modified, [2, 5, 6, 8, 10, 14, 15]);
    }
    for class in [Class::Ueq, Class::FofLarge, Class::Fof, Class::Cnf] {
        for lanes in [1, 4] {
            let source = fang_launcher::v8::casc_schedule(
                classify::selected(class, lanes).unwrap_or(CASC_SEARCH_SCHEDULE),
            );
            let changed = lrs_schedule(&source);
            let complete: Vec<&str> = changed
                .split(';')
                .filter(|slice| slice.contains("demod_check:on"))
                .collect();
            assert_eq!(complete.len(), 1);
            assert_eq!(complete[0].split_once('/').unwrap().1, COMPLETE_SLICE);
            for slice in changed.split(';').filter(|slice| slice.contains("lrs:on")) {
                assert!(slice.split(',').any(|option| option == "simplify_new:on"));
            }
        }
    }
    assert_eq!(
        lrs_schedule("1/step5,simplify_new:on,lrs:off"),
        "1/step5,simplify_new:on,lrs:off"
    );
}

/// The `portfolio=` argument of the run's search stage.
fn search_portfolio(manifest: &Object) -> String {
    rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").unwrap().as_str() == Some("search"))
        .unwrap()
        .get("command")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|part| part.as_str()?.strip_prefix("portfolio="))
        .next()
        .unwrap()
        .to_string()
}

#[test]
fn without_split_checkers_the_search_keeps_the_version8_schedule() {
    let mut fixture = Fixture::new();
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "no-split");
    let manifest = run.manifest();
    assert_eq!(
        search_portfolio(manifest),
        fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE
    );
    assert_eq!(
        text(manifest, &["search_schedule", "reason"]),
        "version-9 split checking is not installed"
    );
    assert_eq!(
        text(manifest, &["search_schedule", "portfolio"]),
        fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE
    );
    // One lane uses the default schedule with its selected strategy in both modes.
    let cnf = fang_launcher::v8::strategy_schedule(classify::schedule(Some(Class::Cnf), 1));
    let casc = fang_launcher::v8::strategy_schedule(fang_launcher::v8::CASC_SEARCH_SCHEDULE);
    let unchecked = fixture.invoke("Unsatisfiable", &["--casc"], "no-split-unchecked");
    assert_eq!(search_portfolio(unchecked.manifest()), casc);
    assert_eq!(
        text(unchecked.manifest(), &["search_schedule", "portfolio"]),
        casc
    );
    assert_eq!(
        text(unchecked.manifest(), &["search_schedule", "class"]),
        "cnf"
    );
    fixture.write_split(GOAL_EXPORTER);
    let split = fixture.invoke("Unsatisfiable", &COMPILED, "with-split");
    assert_eq!(search_portfolio(split.manifest()), cnf);
    assert_eq!(
        text(split.manifest(), &["search_schedule", "portfolio"]),
        cnf
    );
    assert_eq!(text(split.manifest(), &["search_schedule", "class"]), "cnf");
}

#[test]
fn four_lanes_pick_the_coverage_schedule_for_every_class() {
    let mut fixture = Fixture::new();
    fixture.write_split(GOAL_EXPORTER);
    let cases: [(Class, &[u8]); 2] = [
        (
            Class::Ueq,
            b"cnf(a,axiom,f(X,e) = X).\ncnf(b,axiom,a != f(a,e)).\n",
        ),
        (
            Class::Cnf,
            b"cnf(a,axiom,p | q).\ncnf(b,axiom,~p).\ncnf(c,axiom,~q).\n",
        ),
    ];
    for (class, source) in cases {
        fixture.set_source(source);
        for lanes in [1, 2, 4] {
            for unchecked in [false, true] {
                let lane_text = lanes.to_string();
                let mut flags = if unchecked {
                    vec!["--casc"]
                } else {
                    COMPILED.to_vec()
                };
                flags.extend(["--search-workers", &lane_text]);
                if lanes > 1 {
                    flags.extend(["--search-cpu-ms", "240000"]);
                }
                let run = fixture.invoke(
                    "Unsatisfiable",
                    &flags,
                    &format!("{}-{lanes}-{unchecked}", class.name()),
                );
                let manifest = run.manifest();
                let uses_class = lanes == 4;
                let base = if uses_class {
                    classify::selected(class, lanes).unwrap()
                } else if unchecked {
                    fang_launcher::v8::CASC_SEARCH_SCHEDULE
                } else {
                    SEARCH_SCHEDULE
                };
                let expected = if unchecked {
                    fang_launcher::v8::strategy_schedule(&fang_launcher::v8::casc_schedule(base))
                } else {
                    fang_launcher::v8::strategy_schedule(base)
                };
                let probe = classify::for_pass(Some(class), lanes, true, unchecked);
                assert_eq!(
                    text(manifest, &["search_schedule", "probe_portfolio"]),
                    probe
                );
                assert_eq!(search_portfolio(manifest), probe);
                assert_eq!(text(manifest, &["search_schedule", "portfolio"]), expected);
                assert_eq!(
                    text(manifest, &["search_schedule", "name"]),
                    if !uses_class {
                        "v4-default-strategy-lrs"
                    } else if matches!(class, Class::Cnf | Class::Ueq) {
                        "v13-ordered-coverage-strategy-lrs"
                    } else {
                        "v14-two-pass-coverage-strategy-lrs"
                    }
                );
                assert_eq!(
                    at(manifest, &["search_schedule", "lanes"]).as_u64(),
                    Some(lanes)
                );
                assert_eq!(
                    at(manifest, &["search_schedule", "features", "unit_equality"]).as_bool(),
                    Some(class == Class::Ueq)
                );
                if unchecked {
                    assert!(expected.contains(fang_launcher::v8::COMPLETE_SLICE));
                }
            }
        }
    }
}

#[test]
fn four_workers_reserve_ranked_premises_for_the_full_pass() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("time-first", "accept");
    fixture.write_models("none", "accept");
    fixture.write_split(GOAL_EXPORTER);
    let source: String = (0..32)
        .map(|i| format!("cnf(a{i},axiom,p{i} | q).\n"))
        .collect();
    fixture.set_source(source.as_bytes());
    for unchecked in [false, true] {
        let mut flags = if unchecked {
            vec!["--casc"]
        } else {
            COMPILED.to_vec()
        };
        flags.extend(["--search-workers", "4", "--search-cpu-ms", "240000"]);
        let run = fixture.invoke("Unsatisfiable", &flags, &format!("ranked-{unchecked}"));
        let manifest = run.manifest();
        let probe = classify::for_pass(Some(Class::Cnf), 4, true, unchecked);
        assert_eq!(search_portfolio(manifest), probe);
        assert_eq!(
            text(manifest, &["search_schedule", "probe_portfolio"]),
            probe
        );
        assert_eq!(
            text(manifest, &["search_schedule", "name"]),
            "v15-ranked-coverage-strategy-lrs"
        );
        let full = classify::for_input(Some(Class::Cnf), 32, 4, false, unchecked);
        assert!(full.contains("premise_rank:32,"));
        assert_eq!(text(manifest, &["search_schedule", "portfolio"]), full);
        let second = rows(manifest, &["processes"])
            .iter()
            .find(|row| row.get("stage").unwrap().as_str() == Some("search-pass2"))
            .unwrap();
        let actual = second
            .get("command")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .find_map(|part| part.as_str()?.strip_prefix("portfolio="))
            .unwrap();
        assert_eq!(actual, full);
    }
}

#[test]
fn parallel_search_options_are_explicit_and_retained_in_the_stage_record() {
    let fixture = Fixture::new();
    let mut flags = COMPILED.to_vec();
    flags.extend(["--search-workers", "2", "--search-cpu-ms", "1200"]);
    let run = fixture.invoke("Unsatisfiable", &flags, "parallel");
    let search = rows(run.manifest(), &["processes"])
        .iter()
        .find(|row| row.get("stage").unwrap().as_str() == Some("search"))
        .unwrap();
    let command: Vec<&str> = search
        .get("command")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|part| part.as_str().unwrap())
        .collect();
    assert!(
        command
            .windows(2)
            .any(|pair| pair == ["--set", "parallel_workers=2"])
    );
    assert!(
        command
            .windows(2)
            .any(|pair| pair == ["--set", "parallel_cpu_ms=1200"])
    );
    let stats = command
        .windows(2)
        .find(|pair| pair[0] == "--stats")
        .unwrap()[1];
    assert_eq!(Path::new(stats), fixture.path("parallel/search-stats.json"));
    assert_eq!(
        at(run.manifest(), &["compiled_check", "accepted"]).as_bool(),
        Some(true)
    );
}

#[test]
fn producer_outcomes() {
    for (mode, expected) in [
        ("unknown", "GaveUp"),
        ("conjecture", "Inappropriate"),
        ("invalid", "InputError"),
        ("limit", "ResourceOut"),
        ("skolem", "ResourceOut"),
        ("serialization", "ResourceOut"),
        ("envelope", "Error"),
        ("spoof", "Error"),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_binaries(mode, "accept");
        let run = fixture.invoke(expected, &COMPILED, &format!("run-{mode}"));
        assert!(
            !fixture.path(&format!("run-{mode}/checker")).exists(),
            "{mode}"
        );
        assert!(run.manifest().get("compiled_check").is_none(), "{mode}");
    }
}

#[test]
fn checker_rejection_is_an_error_not_a_result() {
    for (mode, expected) in [
        ("logical", "Error"),
        ("signature", "Error"),
        ("certificate", "Error"),
        ("resource", "ResourceOut"),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_binaries("candidate", mode);
        let run = fixture.invoke(expected, &COMPILED, &format!("run-{mode}"));
        assert_eq!(
            at(run.manifest(), &["compiled_check", "accepted"]).as_bool(),
            Some(false),
            "{mode}"
        );
    }
}

#[test]
fn modes_are_named_on_every_status() {
    let mut fixture = Fixture::new();
    let run = fixture.invoke("Unsatisfiable", &[], "run-default");
    assert_eq!(
        run.lines[1],
        "% fang: checked by the compiled Lean checker (default mode; compiler and runtime trusted)"
    );
    assert_eq!(
        (
            text(run.manifest(), &["check"]),
            text(run.manifest(), &["check_source"])
        ),
        ("compiled", "default")
    );
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "run-explicit");
    assert_eq!(
        run.lines[1],
        "% fang: checked by the compiled Lean checker (--check compiled; compiler and runtime trusted)"
    );
    assert_eq!(text(run.manifest(), &["check_source"]), "explicit");
    fixture.write_binaries("unknown", "accept");
    let run = fixture.invoke("GaveUp", &[], "run-unknown");
    assert!(run.lines[1].starts_with("% fang: checked by the compiled Lean checker (default mode"));
}

#[test]
fn check_none_reports_the_producer_result_unchecked() {
    let mut fixture = Fixture::new();
    // The checker would reject this pair; with --check none it never runs.
    fixture.write_binaries("candidate", "logical");
    let run = fixture.invoke("Unsatisfiable", &["--check", "none"], "run-none");
    let manifest = run.manifest();
    assert_eq!(run.lines[1], NONE_LINE);
    assert_eq!(
        (
            text(manifest, &["check"]),
            text(manifest, &["check_source"])
        ),
        ("none", "explicit")
    );
    assert!(manifest.get("compiled_check").is_none());
    assert!(!fixture.path("run-none/checker").exists());
    assert!(text(manifest, &["reason"]).contains("No checker ran"));
    assert_eq!(text(manifest, &["unchecked", "trust"]), "the producer");
    assert_eq!(
        at(manifest, &["certificate", "accepted"]).as_bool(),
        Some(false)
    );
    assert!(!verified(manifest).contains(&fixture.named("checker")));
    assert!(verified(manifest).contains(&fixture.named("engine")));
    fixture.write_binaries("unknown", "accept");
    let run = fixture.invoke("GaveUp", &["--check", "none"], "run-none-unknown");
    assert_eq!(run.lines[1], NONE_LINE);
}

#[test]
fn casc_runs_without_a_checker_and_keeps_unchecked_provenance() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("candidate", "logical");
    for (arguments, directory) in [
        (vec!["--casc"], "run-casc"),
        (vec!["--casc", "--check", "none"], "run-casc-none"),
    ] {
        let run = fixture.invoke("Unsatisfiable", &arguments, directory);
        let manifest = run.manifest();
        assert_eq!(text(manifest, &["check"]), "none");
        assert_eq!(text(manifest, &["check_source"]), "casc");
        assert_eq!(
            at(manifest, &["certificate", "accepted"]).as_bool(),
            Some(false)
        );
        assert!(manifest.get("compiled_check").is_none());
        assert!(!verified(manifest).contains(&fixture.named("checker")));
        assert!(run.lines[1].contains("not checked"));
        assert!(run.lines[1].contains("--casc; --check none"));
        assert!(!fixture.path(&format!("{directory}/checker")).exists());
    }
    fixture.write_bundle("candidate", "reject", false);
    let run = fixture.invoke("Unsatisfiable", &["--casc"], "run-casc-bundle");
    assert!(!verified(run.manifest()).contains(&fixture.named("bundle-checker")));
    fixture.write_signed("candidate", "two-goals", false);
    fs::remove_file(fixture.path("signed-checker")).unwrap();
    let run = fixture.invoke("Theorem", &["--casc"], "run-casc-signed");
    assert!(!verified(run.manifest()).contains(&fixture.named("signed-checker")));
    assert_eq!(
        column(run.manifest(), &["signed", "tasks"], "checker"),
        ["not run (--check none)"; 2]
    );
    assert!(
        !stages(run.manifest())
            .iter()
            .any(|stage| stage.starts_with("check-"))
    );
}

/// The command of the first process of `stage`.
fn stage_command(manifest: &Object, stage: &str) -> Vec<String> {
    rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").unwrap().as_str() == Some(stage))
        .unwrap_or_else(|| panic!("no {stage} stage"))
        .get("command")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|part| part.as_str().unwrap().to_string())
        .collect()
}

#[test]
fn casc_lists_goals_under_the_limits_of_the_checked_mode() {
    // The fake producer behaves like the installed one: a plain --goals keeps the second release's formula height and refuses a deeply nested input, while --search v3 --goals reads it under the final record.
    let mut fixture = Fixture::new();
    fixture.write_signed("deep", "two-goals", false);
    let checked = fixture.invoke("Theorem", &COMPILED, "run-deep-compiled");
    let casc = fixture.invoke("Theorem", &["--casc"], "run-deep-casc");
    for run in [&checked, &casc] {
        let stages = stages(run.manifest());
        assert!(stages.contains(&"produce-goal-0".to_string()));
        assert!(stages.contains(&"produce-goal-1".to_string()));
    }
    let goals = stage_command(checked.manifest(), "goals");
    assert_eq!(goals[0], fixture.named("signed-checker"));
    assert_eq!(goals[1], "--goals");
    let goals = stage_command(casc.manifest(), "goals");
    assert_eq!(goals[0], fixture.named("signed-producer"));
    assert_eq!(&goals[1..4], ["--search", "v3", "--goals"]);
    assert_eq!(
        &stage_command(casc.manifest(), "produce-goal-0")[1..3],
        ["--search", "v3"]
    );
    // Deeper than the final record: both modes refuse while listing goals, with the same status, and search nothing.
    fixture.write_signed("too-deep", "too-deep", false);
    for (arguments, directory, lister) in [
        (&COMPILED[..], "run-too-deep-compiled", "checker"),
        (&["--casc"][..], "run-too-deep-casc", "producer"),
    ] {
        let run = fixture.invoke("ResourceOut", arguments, directory);
        let manifest = run.manifest();
        assert_eq!(stages(manifest), ["goals"]);
        assert!(text(manifest, &["reason"]).starts_with(&format!(
            "The signed {lister} rejected the bundle while listing goals: "
        )));
    }
}

#[test]
fn casc_keeps_the_unchecked_output_limit() {
    let fixture = Fixture::new();
    let run = fixture.invoke(
        "Inappropriate",
        &["--casc", "--output", "tstp"],
        "run-casc-tstp",
    );
    assert!(run.stdout().contains("not available with --check none"));
    assert!(!fixture.path("run-casc-tstp/search").exists());
}

#[test]
fn split_single_routes_checker_and_exporter_and_preserves_legacy() {
    let mut fixture = Fixture::new();
    fixture.write_exporter("document");
    fixture.write_split(GOAL_EXPORTER);
    let legacy = fixture.invoke("Unsatisfiable", &COMPILED, "legacy");
    assert!(!verified(legacy.manifest()).contains(&fixture.named("split-checker")));
    fixture.split_certificate();
    let run = fixture.tstp("split");
    assert_eq!(
        run.output.status.code(),
        Some(0),
        "{}{}",
        run.stdout(),
        run.stderr()
    );
    assert_eq!(
        at(run.manifest(), &["certificate", "version"]).as_u64(),
        Some(9)
    );
    assert!(verified(run.manifest()).contains(&fixture.named("split-checker")));
    assert!(verified(run.manifest()).contains(&fixture.named("split-exporter")));
    assert_eq!(text(run.manifest(), &["export", "state"]), "document");
}

#[test]
fn split_bundle_and_cited_goals_route_to_pinned_executables() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "accept", false);
    fixture.write_bundle_exporter("document");
    fixture.write_split(CITED_EXPORTER);
    fixture.split_certificate();
    let bundle = fixture.tstp("split-bundle");
    assert_eq!(
        bundle.output.status.code(),
        Some(0),
        "{}{}",
        bundle.stdout(),
        bundle.stderr()
    );
    assert!(verified(bundle.manifest()).contains(&fixture.named("split-bundle_checker")));
    assert!(verified(bundle.manifest()).contains(&fixture.named("split-bundle_exporter")));

    fs::write(fixture.path("certificate.bin"), certificate()).unwrap();
    fixture.write_signed("candidate", "two-goals", false);
    fixture.write_goal_exporter("document");
    fixture.write_cited_exporter("document");
    fixture.split_certificate();
    let goals = fixture.tstp("split-goals");
    assert_eq!(
        goals.output.status.code(),
        Some(0),
        "{}{}",
        goals.stdout(),
        goals.stderr()
    );
    assert!(verified(goals.manifest()).contains(&fixture.named("split-signed_checker")));
    assert!(verified(goals.manifest()).contains(&fixture.named("split-goal_exporter")));
}

#[test]
fn split_missing_or_changed_checker_never_accepts_but_casc_stays_unchecked() {
    let mut fixture = Fixture::new();
    fixture.split_certificate();
    let absent = fixture.invoke("Inappropriate", &COMPILED, "absent");
    assert_eq!(
        at(absent.manifest(), &["certificate", "accepted"]).as_bool(),
        Some(false)
    );
    let unchecked = fixture.invoke("Unsatisfiable", &["--casc"], "unchecked");
    assert_eq!(
        at(unchecked.manifest(), &["certificate", "accepted"]).as_bool(),
        Some(false)
    );
    fixture.write_split(GOAL_EXPORTER);
    fs::write(fixture.path("split-checker"), b"changed").unwrap();
    fixture.invoke("Error", &COMPILED, "changed");
    assert!(!fixture.path("changed/checker").exists());
}

#[test]
fn split_capability_requires_every_binary_even_without_legacy_exporters() {
    let mut fixture = Fixture::new();
    fixture.write_split(GOAL_EXPORTER);
    assert!(capability::check_fields(&fixture.config).is_ok());
    for name in capability::SPLIT_FIELDS {
        let complete = fixture.config.clone();
        fixture.section("split").remove(name);
        assert!(
            capability::check_fields(&fixture.config).is_err(),
            "missing {name}"
        );
        fixture.config = complete;
    }
}

#[test]
fn split_checker_rejection_cannot_become_a_positive_result() {
    let mut fixture = Fixture::new();
    fixture.split_certificate();
    fixture.write_split(GOAL_EXPORTER);
    let checker = fixture.script(
        "split-checker",
        "echo 'logical-rejection: split' >&2; exit 1\n",
        "",
    );
    fixture.section("split").set("checker", checker);
    fixture.save();
    let run = fixture.invoke("Error", &COMPILED, "rejected");
    assert_eq!(
        at(run.manifest(), &["certificate", "accepted"]).as_bool(),
        Some(false)
    );
    assert_eq!(
        text(run.manifest(), &["compiled_check", "outcome"]),
        "logical-rejection"
    );
}

#[test]
fn check_none_refuses_tstp() {
    let mut fixture = Fixture::new();
    fixture.write_exporter("document");
    let run = fixture.invoke(
        "Inappropriate",
        &["--check", "none", "--output", "tstp"],
        "run-none-tstp",
    );
    assert!(run.stdout().contains("not available with --check none"));
    assert!(!fixture.path("run-none-tstp/search").exists());
}

#[test]
fn check_none_on_bundle_and_signed_paths() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "reject", false);
    let run = fixture.invoke("Unsatisfiable", &["--check", "none"], "run-none-bundle");
    assert_eq!(run.lines[1], NONE_LINE);
    assert!(!stages(run.manifest()).contains(&"checker".to_string()));
    assert!(!verified(run.manifest()).contains(&fixture.named("bundle-checker")));
    fixture.write_signed("candidate", "two-goals", false);
    let run = fixture.invoke("Theorem", &["--check", "none"], "run-none-signed");
    assert_eq!(run.lines[1], NONE_LINE);
    let names = stages(run.manifest());
    assert!(names.contains(&"goals".to_string()));
    assert!(!names.iter().any(|stage| stage.starts_with("check-")));
    assert_eq!(
        column(run.manifest(), &["signed", "tasks"], "checker"),
        ["not run (--check none)"; 2]
    );
}

#[test]
fn model_checker_acceptance_is_satisfiable() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("candidate", "accept");
    let run = fixture.invoke("Satisfiable", &[], "run-model");
    let manifest = run.manifest();
    assert_eq!(
        run.lines[1],
        "% fang: checked by the compiled Lean model checker (default mode; compiler and runtime trusted)"
    );
    assert_eq!(
        at(manifest, &["model_check", "accepted"]).as_bool(),
        Some(true)
    );
    assert_eq!(
        stages(manifest),
        ["search", "model-find-single-a", "model-check-single-a"]
    );
    assert!(verified(manifest).contains(&fixture.named("model-find")));
    assert!(fixture.model_calls()[0].starts_with("--single --seconds 1"));
}

/// With TSTP output the model exporter gets the record of the acceptance instead of checking again: the checker's
/// pinned hash, the task, its verdict, and the hashes of the certificate and of the input it is given. A record that
/// does not match leaves the status and prints no document.
#[test]
fn model_export_reads_the_acceptance_record() {
    for (mode, document) in [("match", true), ("swap", false)] {
        let mut fixture = Fixture::new();
        fixture.write_binaries("unknown", "accept");
        fixture.write_exporter("document");
        fixture.write_models("candidate", "accept");
        let exporter = fixture.script("model-tstp", MODEL_EXPORTER, mode);
        fixture.section("model").set("exporter", exporter);
        fixture.save();
        let run = fixture.tstp(&format!("run-model-export-{mode}"));
        let manifest = run.manifest();
        assert_eq!(
            run.lines
                .iter()
                .filter(|line| line.starts_with("% SZS status"))
                .collect::<Vec<_>>(),
            ["% SZS status Satisfiable for problem"],
            "{}",
            run.stderr()
        );
        assert_eq!(
            stages(manifest),
            [
                "search",
                "model-find-single-a",
                "model-check-single-a",
                "export-model"
            ]
        );
        let calls = fs::read_to_string(fixture.path("model-export.log")).unwrap();
        assert!(calls.starts_with("--accepted "), "{calls}");
        assert!(calls.contains(" --single "), "{calls}");
        assert_eq!(text(manifest, &["model_check", "status"]), "Satisfiable");
        if document {
            assert_eq!(text(manifest, &["export", "state"]), "document");
            assert!(run.stdout().contains("fof(fang_domain,fi_domain,"));
            let record = fs::read_to_string(fixture.path("model-record.txt")).unwrap();
            let checker = fang_hash::sha256_hex(&fs::read(fixture.path("model-check")).unwrap());
            assert_eq!(
                record.lines().nth(1),
                Some(format!("checker {checker}").as_str())
            );
            assert_eq!(
                record
                    .lines()
                    .filter(|line| line.starts_with("input "))
                    .count(),
                1
            );
        } else {
            assert_eq!(text(manifest, &["export", "state"]), "failed");
            assert!(!run.stdout().contains("fof(fang_domain"));
            assert!(fs::metadata(fixture.path("model-record.txt")).is_err());
        }
    }
}

/// An acceptance record that cannot be written keeps the checker's status and only removes the document.
#[test]
fn model_status_stands_when_the_acceptance_record_cannot_be_written() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_exporter("document");
    fixture.write_models("candidate", "block-record");
    let exporter = fixture.script("model-tstp", MODEL_EXPORTER, "match");
    fixture.section("model").set("exporter", exporter);
    fixture.save();
    let run = fixture.tstp("run-model-record-blocked");
    let manifest = run.manifest();
    assert_eq!(
        run.lines
            .iter()
            .filter(|line| line.starts_with("% SZS status"))
            .collect::<Vec<_>>(),
        ["% SZS status Satisfiable for problem"],
        "{}",
        run.stderr()
    );
    assert_eq!(
        stages(manifest),
        ["search", "model-find-single-a", "model-check-single-a"]
    );
    assert!(
        text(manifest, &["export_note"])
            .starts_with("TSTP export skipped: the acceptance record could not be written ("),
        "{}",
        text(manifest, &["export_note"])
    );
    assert!(!run.stdout().contains("fof(fang_domain"));
    assert!(fs::metadata(fixture.path("model-export.log")).is_err());
}

#[test]
fn proof_in_pass_one_ends_the_run_before_any_model_step() {
    let mut fixture = Fixture::new();
    fixture.write_models("candidate", "accept");
    let run = fixture.invoke("Unsatisfiable", &[], "run-pass-one");
    let manifest = run.manifest();
    assert!(fixture.model_calls().is_empty());
    assert_eq!(stages(manifest), ["search", "checker"]);
    assert_eq!(time_limit(&rows(manifest, &["processes"])[0]), 1);
    assert_eq!(passes(manifest), [(1, "Unsatisfiable".to_string())]);
    assert_eq!(text(manifest, &["certificate", "file"]), "proof.fang");
    assert!(!verified(manifest).contains(&fixture.named("model-find")));
}

#[test]
fn accepted_export_uses_command_budget_after_the_short_search_pass() {
    let mut fixture = Fixture::new();
    fixture.write_models("candidate", "accept");
    fixture.write_exporter("beyond-first-pass");
    let name = "run-export-after-pass";
    let output = fixture.command(
        &fixture.input,
        name,
        &["--output", "tstp", "--wall-seconds", "16"],
    );
    let run = fixture.finished(output, name);
    assert_eq!(run.output.status.code(), Some(0));
    assert!(
        run.stdout()
            .contains("% SZS status Unsatisfiable for problem")
    );
    let manifest = run.manifest();
    assert!(fixture.model_calls().is_empty());
    assert_eq!(text(manifest, &["export", "state"]), "document");
    assert!(run.stdout().contains("% SZS output end CNFRefutation"));
    assert_eq!(run.stderr(), "");
    let elapsed = at(manifest, &["elapsed_before_status_seconds"])
        .as_f64()
        .unwrap();
    assert!((6.0..16.0).contains(&elapsed), "{elapsed}");
}

#[test]
fn accepted_export_still_respects_the_original_command_deadline() {
    let mut fixture = Fixture::new();
    fixture.write_models("candidate", "accept");
    fixture.write_exporter("beyond-first-pass");
    let run = fixture.invoke(
        "Unsatisfiable",
        &["--output", "tstp", "--wall-seconds", "4"],
        "run-export-global-limit",
    );
    let manifest = run.manifest();
    assert!(fixture.model_calls().is_empty());
    assert_eq!(text(manifest, &["export", "state"]), "resource");
    assert_eq!(text(manifest, &["export", "detail"]), "Timeout");
    assert!(!run.stdout().contains("% SZS output start"));
    assert!(
        run.stderr()
            .contains("TSTP export stopped at a resource limit (Timeout)")
    );
    assert!(
        at(manifest, &["elapsed_before_status_seconds"])
            .as_f64()
            .unwrap()
            < 4.0
    );
}

#[test]
fn no_model_is_never_a_result_and_the_steps_keep_their_order() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("none", "accept");
    let run = fixture.invoke("GaveUp", &[], "run-model-none");
    let manifest = run.manifest();
    let processes = rows(manifest, &["processes"]);
    assert_eq!(
        stages(manifest),
        [
            "search",
            "model-find-single-a",
            "search-pass2",
            "model-find-single-b"
        ]
    );
    assert_eq!(column(manifest, &["model"], "producer"), ["none", "none"]);
    let calls = fixture.model_calls();
    assert!(
        calls[0].starts_with("--single --seconds 1") && !calls[0].ends_with("resume"),
        "{calls:?}"
    );
    assert!(calls[1].ends_with("resume"), "{calls:?}");
    assert_eq!(time_limit(&processes[0]), 1);
    // Round three: pass 2 runs until 46/60 of the 60 s budget, less the checker reserve.
    let second = time_limit(&processes[2]);
    assert!((30..=46 - 5).contains(&second), "{second}");
    assert_eq!(
        passes(manifest),
        [(1, "GaveUp".to_string()), (2, "GaveUp".to_string())]
    );
    assert!(manifest.get("model_check").is_none());
}

#[test]
fn exhausted_function_free_search_is_not_repeated_or_reported_as_a_result() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("function-free-exhausted", "accept");
    let run = fixture.invoke("GaveUp", &[], "run-function-free-exhausted");
    let manifest = run.manifest();
    assert_eq!(fixture.model_calls().len(), 1);
    assert_eq!(
        stages(manifest),
        ["search", "model-find-single-a", "search-pass2"]
    );
    assert_eq!(
        column(manifest, &["model"], "producer"),
        ["function-free-exhausted"]
    );
    assert!(manifest.get("model_check").is_none());
    assert_eq!(
        passes(manifest),
        [(1, "GaveUp".to_string()), (2, "GaveUp".to_string())]
    );
}

#[test]
fn pass_two_starts_from_scratch_after_a_pass_one_stop() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("time-first", "accept");
    fixture.write_models("none", "accept");
    let run = fixture.invoke("Unsatisfiable", &[], "run-pass-two");
    let manifest = run.manifest();
    assert_eq!(
        stages(manifest),
        [
            "search",
            "model-find-single-a",
            "search-pass2",
            "checker-pass2"
        ]
    );
    assert_eq!(
        passes(manifest),
        [
            (1, "ResourceOut".to_string()),
            (2, "Unsatisfiable".to_string())
        ]
    );
    assert_eq!(text(manifest, &["certificate", "file"]), "proof-pass2.fang");
    assert_eq!(
        fs::read(fixture.path("run-pass-two/proof-pass2.fang")).unwrap(),
        certificate()
    );
    assert!(!fixture.path("run-pass-two/proof.fang").exists());
    assert_eq!(
        at(manifest, &["compiled_check", "accepted"]).as_bool(),
        Some(true)
    );
}

#[test]
fn pass_one_deadline_is_its_time_limit_and_the_checker_reserve() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow-first", "accept");
    fixture.write_models("none", "accept");
    let started = Instant::now();
    let run = fixture.invoke("Unsatisfiable", &[], "run-pass-one-slow");
    let manifest = run.manifest();
    let first = &rows(manifest, &["processes"])[0];
    assert_eq!(first.get("stage").unwrap().as_str(), Some("search"));
    assert_eq!(
        first.get("classification").unwrap().as_str(),
        Some("Timeout")
    );
    let elapsed = first.get("elapsed_seconds").unwrap().as_f64().unwrap();
    assert!((5.5..=7.5).contains(&elapsed), "{elapsed}");
    assert_eq!(
        passes(manifest),
        [
            (1, "ResourceOut".to_string()),
            (2, "Unsatisfiable".to_string())
        ]
    );
    assert!(started.elapsed() < Duration::from_secs(25));
}

#[test]
fn rejected_model_is_an_error_and_ends_the_run() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("candidate", "reject");
    let run = fixture.invoke("Error", &[], "run-model-rejected");
    assert!(text(run.manifest(), &["reason"]).contains("rejected a candidate model"));
    assert_eq!(
        stages(run.manifest()),
        ["search", "model-find-single-a", "model-check-single-a"]
    );
}

#[test]
fn model_slice_b_after_the_search_gives_up() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("second", "accept");
    let run = fixture.invoke("Satisfiable", &[], "run-model-second");
    let calls = fixture.model_calls();
    assert_eq!(calls.len(), 2);
    assert!(calls[1].ends_with("resume"));
    assert_eq!(
        stages(run.manifest()),
        [
            "search",
            "model-find-single-a",
            "search-pass2",
            "model-find-single-b",
            "model-check-single-b"
        ]
    );
}

#[test]
fn bundle_and_signed_pass_two_name_their_artifacts_apart() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("time-first", "accept", false);
    fixture.write_models("none", "accept");
    let run = fixture.invoke("Unsatisfiable", &[], "run-bundle-pass-two");
    assert_eq!(
        stages(run.manifest()),
        [
            "search",
            "model-find-bundle-a",
            "search-pass2",
            "checker-pass2"
        ]
    );
    assert!(
        fixture
            .path("run-bundle-pass-two/bundle-pass2-1.p")
            .is_file()
    );
    assert_eq!(
        text(run.manifest(), &["certificate", "file"]),
        "proof-pass2.fang"
    );
    fixture.write_signed("time-first", "one-goal", true);
    fixture.write_goal_exporter("document");
    let run = fixture.tstp("run-signed-pass-two");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[2].starts_with("% SZS status Theorem for problem"));
    assert_eq!(run.lines[3], "% SZS output start CNFRefutation for problem");
    let manifest = run.manifest();
    assert_eq!(
        column(manifest, &["signed", "tasks"], "task"),
        ["goal-0", "goal-0-pass2"]
    );
    assert_eq!(
        column(manifest, &["signed", "tasks"], "producer"),
        ["ResourceOut", "candidate"]
    );
    assert_eq!(
        stages(manifest),
        [
            "goals",
            "produce-goal-0",
            "model-find-goal-0-a",
            "produce-goal-0-pass2",
            "check-goal-0-pass2",
            "export-goal-0-pass2"
        ]
    );
    assert_eq!(text(manifest, &["export", "state"]), "documents");
}

#[test]
fn model_stages_run_unchecked_with_check_none() {
    let mut fixture = Fixture::new();
    // A refutation in pass 1 ends the run before any model step, as in compiled mode.
    fixture.write_models("candidate", "accept");
    let run = fixture.invoke("Unsatisfiable", &["--check", "none"], "run-model-unchecked");
    assert!(fixture.model_calls().is_empty());
    assert!(!verified(run.manifest()).contains(&fixture.named("model-find")));
    // After pass 1 gives up, slice A's candidate stands unchecked; the checker, which would reject it, never runs.
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("candidate", "reject");
    let run = fixture.invoke("Satisfiable", &["--check", "none"], "run-model-candidate");
    let manifest = run.manifest();
    assert_eq!(run.lines[1], NONE_LINE);
    assert_eq!(stages(manifest), ["search", "model-find-single-a"]);
    assert_eq!(
        column(manifest, &["model"], "checker"),
        ["not run (--check none)"]
    );
    assert!(manifest.get("model_check").is_none());
    assert_eq!(text(manifest, &["unchecked", "route"]), "model");
    assert!(!verified(manifest).contains(&fixture.named("model-check")));
}

#[test]
fn countermodel_needs_the_listed_item() {
    let mut fixture = Fixture::new();
    fixture.write_signed("unknown", "two-goals", false);
    fixture.write_models("candidate", "accept");
    let run = fixture.invoke("CounterSatisfiable", &[], "run-countermodel");
    assert_eq!(text(run.manifest(), &["model_check", "task"]), "goal-0");
    assert!(stages(run.manifest()).contains(&"goals".to_string()));
    fixture.write_models("candidate", "wrong-item");
    let run = fixture.invoke("Error", &[], "run-countermodel-wrong");
    assert!(text(run.manifest(), &["reason"]).contains("another listed item"));
}

#[test]
fn model_result_with_tstp_prints_no_document_without_a_model_exporter() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_exporter("document");
    fixture.write_models("candidate", "accept");
    let run = fixture.tstp("run-model-tstp");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(
        run.stdout()
            .contains("% SZS status Satisfiable for problem")
    );
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(
        run.stderr(),
        "fang: TSTP output prints a refutation; a model result prints no document\n"
    );
}

#[test]
fn model_result_with_tstp_prints_the_finite_model() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_exporter("document");
    fixture.write_models("candidate", "accept");
    for (mode, body) in [
        (
            "document",
            "echo 'fof(fang_domain,fi_domain,! [X] : X = \"e0\").'\n",
        ),
        ("refuse", "echo 'resource.export.cells' >&2; exit 4\n"),
    ] {
        let exporter = fixture.script(&format!("model-export-{mode}"), body, mode);
        fixture.section("model").set("exporter", exporter);
        fixture.save();
        let run = fixture.tstp(&format!("run-model-export-{mode}"));
        assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
        assert!(
            run.stdout()
                .contains("% SZS status Satisfiable for problem")
        );
        assert!(!run.stdout().contains("CNFRefutation"));
        if mode == "document" {
            assert!(
                run.stdout()
                    .contains("% SZS output start FiniteModel for problem")
            );
            assert!(run.stdout().contains("fi_domain"));
            assert_eq!(run.stderr(), "");
        } else {
            assert!(!run.stdout().contains("SZS output start"));
            assert!(
                run.stderr().starts_with("fang: TSTP export failed (exit 4"),
                "{}",
                run.stderr()
            );
        }
    }
}

#[test]
fn problem_name_is_the_file_stem() {
    let fixture = Fixture::new();
    for (name, expected) in [
        ("PUZ001+1.p", "PUZ001+1"),
        ("problem", "problem"),
        ("set.ax", "set.ax"),
    ] {
        let source = fixture.path(name);
        fs::write(&source, SOURCE).unwrap();
        let output = fixture.command(&source, &format!("run-name-{expected}"), &COMPILED);
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(
            stdout.lines().last(),
            Some(format!("% SZS status Unsatisfiable for {expected}").as_str()),
            "{stdout}"
        );
    }
}

#[test]
fn kernel_below_minimums_is_refused_naming_them() {
    let fixture = Fixture::new();
    let flags = KERNEL_FLAGS[2..].to_vec();
    let mut cases: Vec<Vec<&str>> = vec![vec![], flags[..2].to_vec(), flags[..4].to_vec()];
    let mut short = flags[..4].to_vec();
    short.extend(["--max-artifact-bytes", "1073741823"]);
    cases.push(short);
    for (index, extra) in cases.iter().enumerate() {
        let mut arguments = vec!["--check", "kernel"];
        arguments.extend(extra);
        let run = fixture.invoke("Inappropriate", &arguments, &format!("run-k{index}"));
        assert!(run.stdout().contains(
            "needs at least --wall-seconds 600 --memory-mib 4096 --max-artifact-bytes 1073741824"
        ));
        assert!(run.lines[1].contains("kernel replay requested (--check kernel"));
        assert!(run.manifest.is_none());
        assert!(!fixture.path(&format!("run-k{index}")).exists());
    }
}

#[test]
fn kernel_at_minimums_is_not_installed() {
    let fixture = Fixture::new();
    let run = fixture.invoke("Inappropriate", &KERNEL_FLAGS, "run");
    assert!(run.stdout().contains("Kernel replay is not installed"));
    assert!(run.manifest.is_none());
    assert!(!fixture.path("run").exists());
}

#[test]
fn kernel_checked_is_the_only_kernel_result() {
    let mut fixture = Fixture::new();
    fixture.write_kernel("checked");
    let run = fixture.invoke("Unsatisfiable", &KERNEL_FLAGS, "run-kernel");
    let manifest = run.manifest();
    assert!(run.lines[1].contains("kernel replay requested (--check kernel"));
    assert_eq!(
        at(manifest, &["kernel_check", "accepted"]).as_bool(),
        Some(true)
    );
    assert!(manifest.get("compiled_check").is_none());
    assert!(!fixture.path("run-kernel/checker").exists());
    let hashed = verified(manifest);
    for name in ["witness", "kernel-entry", "installation.json", "engine"] {
        assert!(hashed.contains(&fixture.named(name)), "{name}");
    }
    assert!(!hashed.contains(&fixture.named("checker")));
}

#[test]
fn kernel_replay_searches_with_the_version8_schedule() {
    let mut fixture = Fixture::new();
    fixture.write_kernel("checked");
    let run = fixture.invoke("Unsatisfiable", &KERNEL_FLAGS, "run-kernel");
    let manifest = run.manifest();
    let search = rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").unwrap().as_str() == Some("search"))
        .unwrap();
    let portfolio = format!(
        "portfolio={}",
        fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE
    );
    assert!(
        search
            .get("command")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .any(|part| part.as_str() == Some(portfolio.as_str()))
    );
    assert_eq!(
        text(manifest, &["search_schedule", "portfolio"]),
        fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE
    );
    assert_eq!(
        text(manifest, &["search_schedule", "reason"]),
        "kernel replay requires certificate version 8"
    );
    fixture.write_split(GOAL_EXPORTER);
    let compiled = fixture.invoke("Unsatisfiable", &COMPILED, "run-compiled");
    assert_eq!(
        text(compiled.manifest(), &["search_schedule", "name"]),
        "v4-default-strategy-lrs"
    );
}

/// Every producer command of the run that searches with `portfolio`.
fn commands_searching_with(manifest: &Object, portfolio: &str) -> Vec<Vec<String>> {
    let wanted = format!("portfolio={portfolio}");
    rows(manifest, &["processes"])
        .iter()
        .filter_map(|row| {
            let command: Vec<String> = row
                .get("command")?
                .as_array()?
                .iter()
                .map(|part| part.as_str().unwrap().to_string())
                .collect();
            command.contains(&wanted).then_some(command)
        })
        .collect()
}

#[test]
fn the_version8_route_searches_with_the_command_line_of_875b49c() {
    use fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE as FROZEN;
    // 875b49c's search options on this route: the time limit, the memory, the frozen schedule and, with more than one
    // lane, the parallel options; no work budget, so the search is the time-sliced one it was qualified with.
    let version8 = |command: &[String], lanes: u64| {
        assert_eq!(&command[1..4], ["--search", "v3", "--time-limit"]);
        assert!(command[4].parse::<u64>().unwrap() >= 1);
        assert_eq!(command[5], "--memory-mib");
        assert!(command[6].parse::<u64>().unwrap() >= 16);
        assert_eq!(
            &command[7..9],
            ["--set".to_string(), format!("portfolio={FROZEN}")]
        );
        let rest = &command[9..];
        if lanes > 1 {
            assert_eq!(
                rest[..2],
                ["--set".to_string(), format!("parallel_workers={lanes}")]
            );
        }
        for key in ["work_limit", "late_work_limit"] {
            assert_eq!(setting(command, key), None, "{key} in {command:?}");
        }
    };
    let mut kernel = Fixture::new();
    kernel.write_kernel("checked");
    let run = kernel.invoke("Unsatisfiable", &KERNEL_FLAGS, "run-kernel");
    let commands = commands_searching_with(run.manifest(), FROZEN);
    assert!(!commands.is_empty());
    commands.iter().for_each(|command| version8(command, 1));
    // Without the split checkers.
    let unsplit = Fixture::new();
    let run = unsplit.invoke("Unsatisfiable", &COMPILED, "run-no-split");
    let commands = commands_searching_with(run.manifest(), FROZEN);
    assert!(!commands.is_empty());
    commands.iter().for_each(|command| version8(command, 1));
    // Input with assumption roles, checked and --casc, on one and four lanes.
    let mut assumption = Fixture::new();
    assumption.write_signed_files(
        "candidate",
        "one-goal",
        &[("problem.p", b"fof(a,assumption,p). fof(g,conjecture,p).")],
    );
    for (label, mode) in [
        ("checked", COMPILED.as_slice()),
        ("casc", ["--casc"].as_slice()),
    ] {
        for lanes in [1u64, 4] {
            let mut flags = mode.to_vec();
            if lanes > 1 {
                flags.extend(FOUR_WORKERS);
            }
            let run = assumption.invoke(
                "Theorem",
                &flags,
                &format!("run-assumption-{label}-{lanes}"),
            );
            let commands = commands_searching_with(run.manifest(), FROZEN);
            assert!(!commands.is_empty(), "{label} {lanes}");
            commands.iter().for_each(|command| version8(command, lanes));
        }
    }
    // The default route keeps its work budget.
    let mut split = Fixture::new();
    split.write_split(GOAL_EXPORTER);
    let run = split.invoke("Unsatisfiable", &COMPILED, "run-split");
    let search = stage_command(run.manifest(), "search");
    assert!(setting(&search, "work_limit").is_some());
}

#[test]
fn kernel_replay_refuses_a_version9_certificate_before_the_witness() {
    let mut fixture = Fixture::new();
    fixture.write_kernel("checked");
    fixture.split_certificate();
    let run = fixture.invoke("Inappropriate", &KERNEL_FLAGS, "run-kernel-split");
    let manifest = run.manifest();
    assert!(text(manifest, &["reason"]).contains("certificate version 8"));
    assert!(manifest.get("kernel_check").is_none());
    assert!(
        !stages(manifest)
            .iter()
            .any(|stage| stage.contains("witness"))
    );
}

#[test]
fn named_engine_uses_a_separate_pinned_unnamed_producer_for_kernel_replay() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_kernel("checked");
    fixture.config.set("engine_preparation", "named");
    let producer = fixture.script("kernel-producer", ENGINE, "candidate");
    fixture.section("kernel").set("producer", producer);
    fixture.save();
    let run = fixture.invoke("Unsatisfiable", &KERNEL_FLAGS, "run-kernel-original");
    assert!(verified(run.manifest()).contains(&fixture.named("kernel-producer")));
    assert!(!verified(run.manifest()).contains(&fixture.named("engine")));
    let compiled = fixture.invoke("GaveUp", &COMPILED, "run-named-compiled");
    assert!(verified(compiled.manifest()).contains(&fixture.named("engine")));
    assert!(!verified(compiled.manifest()).contains(&fixture.named("kernel-producer")));
    fs::write(fixture.path("kernel-producer"), b"changed").unwrap();
    let changed = fixture.invoke("Error", &KERNEL_FLAGS, "run-kernel-changed");
    assert!(!stages(changed.manifest()).contains(&"search".to_string()));
    fixture.section("kernel").remove("producer");
    fixture.save();
    let missing = fixture.invoke("Inappropriate", &KERNEL_FLAGS, "run-kernel-missing");
    assert!(stages(missing.manifest()).is_empty());
    assert!(text(missing.manifest(), &["reason"]).contains("pinned unnamed producer"));
}

#[test]
fn kernel_runs_with_the_same_run_name() {
    let mut fixture = Fixture::new();
    fixture.write_kernel("checked");
    let mut outs = Vec::new();
    for parent in ["first", "second"] {
        fs::create_dir(fixture.path(parent)).unwrap();
        let run = fixture.invoke("Unsatisfiable", &KERNEL_FLAGS, &format!("{parent}/run"));
        outs.push(PathBuf::from(text(
            run.manifest(),
            &["kernel_check", "out"],
        )));
    }
    assert_ne!(outs[0], outs[1]);
    assert!(
        outs.iter()
            .all(|out| out.parent() == Some(fixture.path("kernel-runs").as_path()))
    );
}

#[test]
fn kernel_non_results() {
    for (mode, expected) in [
        ("review-pending", "Error"),
        ("rejected", "Error"),
        ("timeout", "Timeout"),
        ("resource", "ResourceOut"),
        ("forced", "Error"),
        ("lying", "Error"),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_kernel(mode);
        let run = fixture.invoke(expected, &KERNEL_FLAGS, &format!("run-kernel-{mode}"));
        assert!(
            at(run.manifest(), &["kernel_check"])
                .get("accepted")
                .is_none(),
            "{mode}"
        );
    }
}

#[test]
fn kernel_refuses_bundles_and_tstp() {
    let mut fixture = Fixture::new();
    fixture.write_kernel("checked");
    let mut arguments = KERNEL_FLAGS.to_vec();
    arguments.extend(["--output", "tstp"]);
    let run = fixture.invoke("Inappropriate", &arguments, "run-kernel-tstp");
    assert!(run.stdout().contains("not available with --check kernel"));
    fixture.write_bundle("candidate", "accept", false);
    let run = fixture.invoke("Inappropriate", &KERNEL_FLAGS, "run-kernel-bundle");
    assert!(run.stdout().contains("Kernel replay covers single-file"));
}

#[test]
fn help_states_default_and_trust() {
    let output = Command::new(launcher()).arg("--help").output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    let text = String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(text.contains("default: compiled, which trusts the Lean compiler and runtime"));
    assert!(text.contains("the default check is compiled"));
    assert!(!text.contains("fang-internal"));
}

#[test]
fn tstp_rejected_before_search() {
    let fixture = Fixture::new();
    let run = fixture.invoke(
        "Inappropriate",
        &["--check", "compiled", "--output", "tstp"],
        "run",
    );
    assert!(run.stdout().contains("--output status"));
    assert!(run.lines[0].contains("single file"));
    assert_eq!(text(run.manifest(), &["path"]), "single");
    assert!(!fixture.path("run/search").exists());
}

#[test]
fn signed_theorem_needs_every_listed_goal() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "two-goals", false);
    let run = fixture.invoke("Theorem", &COMPILED, "run-theorem");
    let manifest = run.manifest();
    assert!(run.lines[0].contains("signed bundle"));
    assert_eq!(text(manifest, &["path"]), "signed");
    let listing = fang_json::dumps_manifest(at(manifest, &["signed", "listing"])).unwrap();
    assert_eq!(
        listing.split_whitespace().collect::<String>(),
        "[[0,1],[1,0]]"
    );
    assert_eq!(
        column(manifest, &["signed", "tasks"], "task"),
        ["goal-0", "goal-1"]
    );
    let files: Vec<(String, String)> = rows(manifest, &["signed", "files"])
        .iter()
        .map(|row| {
            (
                row.get("root").unwrap().as_str().unwrap().to_string(),
                row.get("path").unwrap().as_str().unwrap().to_string(),
            )
        })
        .collect();
    assert_eq!(
        files,
        [
            ("base".to_string(), "problem.p".to_string()),
            ("base".to_string(), "ax.ax".to_string()),
            ("base".to_string(), "sub/b.ax".to_string())
        ]
    );
    for (producer, checker, expected) in [
        ("unknown-goal-1", "two-goals", "GaveUp"),
        ("candidate", "wrong-item", "Error"),
        ("candidate", "unsupported", "Inappropriate"),
    ] {
        fixture.write_signed(producer, checker, false);
        fixture.invoke(expected, &COMPILED, &format!("run-{producer}-{checker}"));
    }
}

#[test]
fn signed_inputs_without_goals_is_unsatisfiable() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "no-goals", false);
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "run-inputs");
    assert_eq!(
        column(run.manifest(), &["signed", "tasks"], "task"),
        ["inputs"]
    );
}

#[test]
fn signed_tstp_and_missing_capability() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "two-goals", false);
    let run = fixture.invoke(
        "Inappropriate",
        &["--check", "compiled", "--output", "tstp"],
        "run-tstp",
    );
    assert!(
        run.stdout()
            .contains("conjectures or other non-axiom roles")
    );
    assert!(
        run.stdout()
            .contains(signed::TSTP_UNAVAILABLE.split(';').next().unwrap())
    );
    fixture.config.set("signed", Value::Null);
    fixture.save();
    let run = fixture.invoke("Inappropriate", &COMPILED, "run-none");
    assert!(run.stdout().contains("not installed"));
}

#[test]
fn goal_tstp_document_after_every_goal_is_accepted() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    let run = fixture.tstp("run-goal-tstp");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[0].contains("signed"));
    assert!(run.lines[2].starts_with("% SZS status Theorem for problem"));
    assert_eq!(run.lines[3], "% SZS output start CNFRefutation for problem");
    assert_eq!(
        run.lines[4],
        "fof(g0,negated_conjecture,~p,inference(negate,[status(cth)],[g]))."
    );
    assert_eq!(
        run.lines.last().unwrap(),
        "% SZS output end CNFRefutation for problem"
    );
    assert_eq!(run.stderr(), "");
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["export", "state"]), "documents");
    let names = stages(manifest);
    let position = |name: &str| names.iter().position(|stage| stage == name).unwrap();
    assert!(position("check-goal-0") < position("export-goal-0"));
    assert!(verified(manifest).contains(&fixture.named("goal-exporter")));
}

#[test]
fn goal_tstp_one_document_per_conjecture() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "two-goals", true);
    fixture.write_goal_exporter("document");
    let run = fixture.tstp("run-goal-tstp-two");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[2].starts_with("% SZS status Theorem for problem"));
    assert_eq!(
        run.lines[3..],
        [
            "% SZS output start CNFRefutation for problem",
            "fof(g0,negated_conjecture,~p,inference(negate,[status(cth)],[g])).",
            "% SZS output end CNFRefutation for problem",
            "% SZS output start CNFRefutation for problem",
            "fof(g1,negated_conjecture,~p,inference(negate,[status(cth)],[g])).",
            "% SZS output end CNFRefutation for problem",
        ]
    );
    let goals: Vec<i64> = rows(run.manifest(), &["export", "documents"])
        .iter()
        .map(|row| row.get("goal").unwrap().as_i64().unwrap())
        .collect();
    assert_eq!(goals, [0, 1]);
    let names = stages(run.manifest());
    let position = |name: &str| names.iter().position(|stage| stage == name).unwrap();
    assert!(position("check-goal-1") < position("export-goal-0"));
}

#[test]
fn goal_tstp_failure_or_scope_keeps_theorem() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("export-error");
    let run = fixture.tstp("run-goal-tstp-error");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.stdout().contains("% SZS status Theorem for problem"));
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(run.stderr().lines().count(), 1);
    assert!(run.stderr().starts_with("fang: TSTP export failed"));
    assert_eq!(text(run.manifest(), &["export", "state"]), "failed");
    // Two goals over an include bundle: the status stands, no exporter runs, one line says why.
    fixture.write_signed("candidate", "two-goals", false);
    fixture.write_goal_exporter("document");
    let run = fixture.tstp("run-goal-tstp-scope");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.stdout().contains("% SZS status Theorem for problem"));
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(run.stderr(), format!("fang: {SIGNED_TSTP_SCOPE}\n"));
    assert_eq!(text(run.manifest(), &["export", "state"]), "not-covered");
    assert!(
        !stages(run.manifest())
            .iter()
            .any(|stage| stage.starts_with("export"))
    );
}

#[test]
fn signed_single_file_with_distinct_objects_names_the_scope() {
    let mut fixture = Fixture::new();
    let input: &[u8] = b"fof(a,axiom,p(\"x\")). fof(g,conjecture,p(\"x\")).";
    fixture.write_signed_files("candidate", "one-goal", &[("problem.p", input)]);
    fixture.write_goal_exporter("document");
    let run = fixture.tstp("run-object-scope");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.stdout().contains("% SZS status Theorem for problem"));
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(run.stderr(), format!("fang: {OBJECT_TSTP_SCOPE}\n"));
    assert_eq!(text(run.manifest(), &["export", "state"]), "not-covered");
}

#[test]
fn signed_inputs_task_document_needs_the_inputs_exporter() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "no-goals", true);
    fixture.write_goal_exporter("document");
    let run = fixture.tstp("run-inputs-scope");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(
        run.stdout()
            .contains("% SZS status Unsatisfiable for problem")
    );
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(run.stderr(), format!("fang: {SIGNED_TSTP_SCOPE}\n"));
    let exporter = fixture.script("inputs-exporter", INPUTS_EXPORTER, "document");
    fixture.section("tstp").set("inputs_exporter", exporter);
    fixture.save();
    let run = fixture.tstp("run-inputs-document");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert_eq!(
        run.lines[2..],
        [
            "% SZS status Unsatisfiable for problem",
            "% SZS output start CNFRefutation for problem",
            "fof(a,axiom,p,file('problem.p',a)).",
            "% SZS output end CNFRefutation for problem",
        ]
    );
    assert_eq!(run.stderr(), "");
    assert_eq!(text(run.manifest(), &["export", "state"]), "document");
    assert!(verified(run.manifest()).contains(&fixture.named("inputs-exporter")));
}

#[test]
fn cited_tstp_uses_the_checked_envelope_and_every_sealed_bundle_file() {
    for (checker, expected, documents) in [
        ("two-goals", "Theorem", 2),
        ("no-goals", "Unsatisfiable", 1),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_signed("candidate", checker, false);
        fixture.write_cited_exporter("document");
        let run = fixture.tstp("run-cited-document");
        assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
        assert!(
            run.stdout()
                .contains(&format!("% SZS status {expected} for problem"))
        );
        assert_eq!(run.stdout().matches("SZS output start").count(), documents);
        assert!(verified(run.manifest()).contains(&fixture.named("cited-exporter")));
        assert!(!verified(run.manifest()).contains(&fixture.named("signed-single-producer")));
        assert_eq!(run.stderr(), "");
        let names = stages(run.manifest());
        let checked = names
            .iter()
            .rposition(|stage| stage.starts_with("check-"))
            .unwrap();
        let exported = names
            .iter()
            .position(|stage| stage.starts_with("export-"))
            .unwrap();
        assert!(checked < exported);
    }
}

#[test]
fn cited_tstp_single_file_objects_use_bundle_mode() {
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "candidate",
        "one-goal",
        &[(
            "problem.p",
            b"fof(a,axiom,p(\"x\")). fof(g,conjecture,p(\"x\")).",
        )],
    );
    fixture.write_cited_exporter("document");
    let run = fixture.tstp("run-cited-objects");
    assert!(run.stdout().contains("% SZS status Theorem"));
    assert_eq!(run.stdout().matches("SZS output start").count(), 1);
    assert_eq!(run.stderr(), "");
}

#[test]
fn cited_tstp_failed_export_never_publishes_partial_document() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", false);
    fixture.write_cited_exporter("partial-error");
    let run = fixture.tstp("run-cited-error");
    assert!(run.stdout().contains("% SZS status Theorem"));
    assert!(!run.stdout().contains("SZS output start"));
    assert!(!run.stdout().contains("fof(partial"));
    assert_eq!(text(run.manifest(), &["export", "state"]), "failed");
    assert!(run.stderr().starts_with("fang: TSTP export failed"));
}

#[test]
fn cited_tstp_changed_binary_is_rejected_before_export() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", false);
    fixture.write_cited_exporter("document");
    let path = fixture.path("cited-exporter");
    let mut body = fs::read(&path).unwrap();
    body.extend_from_slice(b"# changed after pin\n");
    fs::write(path, body).unwrap();
    let run = fixture.invoke(
        "Error",
        &["--check", "compiled", "--output", "tstp"],
        "run-cited-changed",
    );
    assert!(!run.stdout().contains("SZS output start"));
}

#[test]
fn tstp_capability_fields() {
    let mut fixture = Fixture::new();
    fixture.write_exporter("document");
    let exporter = at(&fixture.config, &["tstp", "exporter"]).clone();
    let with = |names: &[&str]| {
        let mut tstp = Object::new();
        for name in names {
            tstp.set(*name, exporter.clone());
        }
        let mut config = fixture.config.clone();
        config.set("tstp", Value::Object(tstp));
        capability::check_fields(&config)
    };
    for names in [
        &["exporter"][..],
        &["exporter", "bundle_exporter"],
        &["exporter", "goal_exporter"],
        &["exporter", "bundle_exporter", "goal_exporter"],
        &["exporter", "goal_exporter", "inputs_exporter"],
        &["exporter", "cited_exporter"],
        &[
            "exporter",
            "goal_exporter",
            "inputs_exporter",
            "cited_exporter",
        ],
        &[
            "exporter",
            "bundle_exporter",
            "goal_exporter",
            "inputs_exporter",
        ],
    ] {
        assert!(with(names).is_ok(), "{names:?}");
    }
    for names in [
        &["goal_exporter"][..],
        &["exporter", "other"],
        &["inputs_exporter"],
        &["cited_exporter"],
    ] {
        assert!(with(names).is_err(), "{names:?}");
    }
}

#[test]
fn run_hashes_what_it_executes_and_self_check_hashes_everything() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "accept", false);
    fixture.set_source(SOURCE);
    let mut text_now = fs::read_to_string(fixture.path("bundle-checker")).unwrap();
    text_now.push_str("# changed after installation\n");
    fs::write(fixture.path("bundle-checker"), text_now).unwrap();
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "run-single");
    let hashed = verified(run.manifest());
    for name in ["engine", "checker"] {
        assert!(hashed.contains(&fixture.named(name)), "{name}");
    }
    assert!(hashed.contains(&launcher().display().to_string()));
    for name in ["bundle-checker", "receipt.json"] {
        assert!(!hashed.contains(&fixture.named(name)), "{name}");
    }
    let check = Command::new(launcher())
        .arg("--capability")
        .arg(&fixture.capability)
        .arg("--self-check")
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(6));
    assert!(String::from_utf8_lossy(&check.stdout).contains("self-check failed"));
    fixture.set_source(b"include('ax.ax'). fof(a,axiom,\"x\" = \"y\").");
    let run = fixture.invoke("Error", &COMPILED, "run-bundle");
    assert!(text(run.manifest(), &["reason"]).contains("Pinned version-8 dependency changed"));
}

#[test]
fn self_check_passes_on_an_unchanged_installation() {
    let fixture = Fixture::new();
    let check = Command::new(launcher())
        .arg("--capability")
        .arg(&fixture.capability)
        .arg("--self-check")
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert_eq!(check.status.code(), Some(0), "{stdout}");
    assert!(stdout.contains("match the installation"));
}

#[test]
fn tstp_document_after_acceptance() {
    let mut fixture = Fixture::new();
    fixture.write_exporter("document");
    let run = fixture.finished(
        fixture.command(
            &fixture.input,
            "run",
            &["--check", "compiled", "--output", "tstp"],
        ),
        "run",
    );
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(
        run.lines[1].starts_with("% fang: checked by the compiled Lean checker (--check compiled")
    );
    assert!(run.lines[2].starts_with("% SZS status Unsatisfiable for problem"));
    assert_eq!(run.lines[3], "% SZS output start CNFRefutation for problem");
    assert_eq!(run.lines[4], "cnf(a,axiom,($false),file('problem.p',a)).");
    assert_eq!(
        run.lines.last().unwrap(),
        "% SZS output end CNFRefutation for problem"
    );
    assert_eq!(run.stderr(), "");
    assert_eq!(text(run.manifest(), &["export", "state"]), "document");
    assert_eq!(
        at(run.manifest(), &["output_delivery", "document"]).as_bool(),
        Some(true)
    );
    let names = stages(run.manifest());
    assert_eq!(names, ["search", "checker", "export"]);
}

#[test]
fn tstp_failure_keeps_unsatisfiable_without_document() {
    for (mode, extra) in [
        ("export-error", &[][..]),
        ("bad", &[]),
        ("slow", &["--wall-seconds", "3"]),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_exporter(mode);
        let mut arguments = vec!["--check", "compiled", "--output", "tstp"];
        arguments.extend(extra);
        let run = fixture.finished(fixture.command(&fixture.input, "run", &arguments), "run");
        assert_eq!(
            run.output.status.code(),
            Some(0),
            "{mode}: {}",
            run.stderr()
        );
        assert!(
            run.stdout()
                .contains("% SZS status Unsatisfiable for problem")
        );
        assert!(!run.stdout().contains("SZS output start"));
        assert_eq!(run.stderr().lines().count(), 1, "{mode}: {}", run.stderr());
        assert!(
            run.stderr().starts_with("fang: TSTP export"),
            "{mode}: {}",
            run.stderr()
        );
    }
}

#[test]
fn statement_limit_is_named_when_the_export_fails() {
    let mut fixture = Fixture::new();
    let mut input = Vec::new();
    for index in 0..1001 {
        input.extend_from_slice(format!("cnf(a{index},axiom,($false)).\n").as_bytes());
    }
    fixture.set_source(&input);
    fixture.write_exporter("export-error");
    let run = fixture.tstp("run");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(
        run.stdout()
            .contains("% SZS status Unsatisfiable for problem")
    );
    assert_eq!(run.stderr(), format!("fang: {STATEMENT_LIMIT_NOTE}\n"));
}

#[test]
fn tstp_not_run_without_acceptance() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("candidate", "logical");
    fixture.write_exporter("document");
    let run = fixture.invoke(
        "Error",
        &["--check", "compiled", "--output", "tstp"],
        "run-rejected",
    );
    assert!(run.manifest().get("export").is_none());
    assert!(!fixture.path("run-rejected/export").exists());
}

#[test]
fn bundle_path_passes_every_file_it_hashed() {
    let mut fixture = Fixture::new();
    let contents = fixture.write_bundle("candidate", "accept", true);
    let tptp = fixture.named("tptp");
    let run = fixture.invoke(
        "Unsatisfiable",
        &["--check", "compiled", "--tptp-root", &tptp],
        "run",
    );
    let manifest = run.manifest();
    assert!(run.lines[0].contains("bundle"));
    assert_eq!(text(manifest, &["path"]), "bundle");
    let files = rows(manifest, &["bundle", "files"]);
    let names: Vec<String> = files
        .iter()
        .map(|row| {
            format!(
                "{} {}",
                row.get("root").unwrap().as_str().unwrap(),
                row.get("path").unwrap().as_str().unwrap()
            )
        })
        .collect();
    assert_eq!(names, ["base problem.p", "base ax.ax", "tptp Axioms/eq.ax"]);
    let hashes: Vec<&str> = files
        .iter()
        .map(|row| row.get("sha256").unwrap().as_str().unwrap())
        .collect();
    let expected: Vec<String> = contents
        .iter()
        .map(|data| fang_hash::sha256_hex(data))
        .collect();
    assert_eq!(hashes, expected);
    assert_eq!(text(manifest, &["compiled_check", "checker"]), "bundle");
}

#[test]
fn bundle_outcomes() {
    for (producer, checker, expected) in [
        ("missing", "accept", "InputError"),
        ("limit", "accept", "ResourceOut"),
        ("candidate", "reject", "Error"),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_bundle(producer, checker, false);
        fixture.invoke(expected, &COMPILED, &format!("run-{producer}-{checker}"));
    }
}

#[test]
fn bundle_tstp_and_missing_bundle_capability() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "accept", false);
    let run = fixture.invoke(
        "Inappropriate",
        &["--check", "compiled", "--output", "tstp"],
        "run-tstp",
    );
    assert!(
        run.stdout()
            .contains("bundle exporter, which is not installed")
    );
    fixture.config.set("bundle", Value::Null);
    fixture.save();
    let run = fixture.invoke("Inappropriate", &COMPILED, "run-none");
    assert!(run.stdout().contains("not installed"));
    assert!(!fixture.path("run-none/search").exists());
}

#[test]
fn bundle_tstp_document_after_acceptance() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "accept", false);
    fixture.write_bundle_exporter("document");
    let run = fixture.tstp("run-bundle-tstp");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[0].contains("bundle"));
    assert!(run.lines[2].starts_with("% SZS status Unsatisfiable for problem"));
    assert_eq!(run.lines[3], "% SZS output start CNFRefutation for problem");
    assert_eq!(run.lines[4], "fof(b,axiom,$false,file('ax.ax',b)).");
    assert_eq!(
        run.lines.last().unwrap(),
        "% SZS output end CNFRefutation for problem"
    );
    assert_eq!(run.stderr(), "");
    assert_eq!(text(run.manifest(), &["export", "state"]), "document");
    assert_eq!(stages(run.manifest()), ["search", "checker", "export"]);
    assert!(verified(run.manifest()).contains(&fixture.named("bundle-exporter")));
}

#[test]
fn bundle_tstp_failure_keeps_unsatisfiable() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "accept", false);
    fixture.write_bundle_exporter("export-error");
    let run = fixture.tstp("run-bundle-tstp-error");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(
        run.stdout()
            .contains("% SZS status Unsatisfiable for problem")
    );
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(run.stderr().lines().count(), 1);
    assert!(run.stderr().starts_with("fang: TSTP export"));
    assert_eq!(text(run.manifest(), &["export", "state"]), "failed");
}

#[test]
fn bundle_tstp_not_run_without_acceptance() {
    let mut fixture = Fixture::new();
    fixture.write_bundle("candidate", "reject", false);
    fixture.write_bundle_exporter("document");
    let run = fixture.tstp("run-bundle-tstp-rejected");
    assert_eq!(run.output.status.code(), Some(6));
    assert!(run.manifest().get("export").is_none());
    assert!(!fixture.path("run-bundle-tstp-rejected/export").exists());
}

#[test]
fn changed_engine_pin_is_an_error() {
    let fixture = Fixture::new();
    let mut engine = fs::read_to_string(fixture.path("engine")).unwrap();
    engine.push_str("# changed\n");
    fs::write(fixture.path("engine"), engine).unwrap();
    let run = fixture.invoke("Error", &COMPILED, "run");
    assert!(run.manifest().get("producer_outcome").is_none());
    assert!(!fixture.path("run/search").exists());
}

#[test]
fn unknown_capability_section_is_refused() {
    let mut fixture = Fixture::new();
    let mut future = Object::new();
    future.set("profile", "future");
    fixture.config.set("kernel", Value::Object(future));
    fixture.save();
    fixture.invoke("Error", &COMPILED, "run");
}

#[test]
fn input_limit() {
    let fixture = Fixture::new();
    fixture.invoke(
        "ResourceOut",
        &["--check", "compiled", "--max-input-bytes", "4"],
        "run",
    );
}

#[test]
fn existing_artifacts_directory_untouched() {
    let fixture = Fixture::new();
    fs::create_dir(fixture.path("run")).unwrap();
    fs::write(fixture.path("run/sentinel"), b"keep").unwrap();
    fixture.invoke("Error", &COMPILED, "run");
    let names: Vec<String> = fs::read_dir(fixture.path("run"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, ["sentinel"]);
}

#[test]
fn invalid_arguments_are_an_error_with_the_status_line() {
    let fixture = Fixture::new();
    let run = fixture.finished(
        fixture.command(&fixture.input, "run", &["--check", "sometimes"]),
        "run",
    );
    assert_eq!(
        run.lines.last().map(String::as_str),
        Some("% SZS status Error for fang_unavailable")
    );
    assert_eq!(run.output.status.code(), Some(6));
    assert!(run.manifest.is_none());
    assert!(!fixture.path("run").exists());
}

#[test]
fn termination_of_the_caller_is_forced_and_recorded() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow", "accept");
    let child = Command::new(launcher())
        .arg(&fixture.input)
        .arg("--capability")
        .arg(&fixture.capability)
        .arg("--artifacts")
        .arg(fixture.path("run"))
        .args(COMPILED)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !fixture.path("run/search").exists() {
        assert!(
            started.elapsed() < Duration::from_secs(20),
            "the search never started"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    let killed = Command::new("kill")
        .arg("-TERM")
        .arg(child.id().to_string())
        .status()
        .unwrap();
    assert!(killed.success());
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), None);
    let path = fixture.path("run/manifest.json");
    let deadline = Instant::now() + Duration::from_secs(10);
    let manifest = loop {
        let value = fs::read(&path)
            .ok()
            .and_then(|bytes| fang_json::parse(&bytes, &ParseLimits::default()).ok());
        if let Some(Value::Object(manifest)) = value
            && manifest.get("status").and_then(Value::as_str) == Some("Forced")
        {
            break manifest;
        }
        assert!(Instant::now() < deadline, "no Forced record");
        std::thread::sleep(Duration::from_millis(50));
    };
    assert_eq!(text(&manifest, &["reason"]), "External cancellation");
    assert_eq!(text(&manifest, &["state"]), "finished");
    // The record is the one published before the search started: routing, input and hashed files included.
    assert_eq!(text(&manifest, &["path"]), "single");
    assert!(manifest.get("input").is_some());
    assert!(verified(&manifest).contains(&fixture.named("engine")));
    assert!(stages(&manifest).is_empty());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.ends_with("% SZS status Forced for problem\n"),
        "{stdout}"
    );
}

/// The EPR producer: `--classify` prints the class; otherwise a refutation, a model or a refusal by mode.
const EPR_PRODUCER: &str = r#"classify=no
seconds=
while :; do
  case $1 in
    --time-limit) seconds=$2; shift 2;;
    --classify) classify=yes; shift;;
    *) break;;
  esac
done
if [ "$1" = --inputs ]; then task=inputs; shift; else task="goal-$2"; shift 2; fi
[ "$1 $2" = "base problem.p" ] && cmp -s "$3" "$D/epr-source.bin" || { echo 'refused: bundle shape' >&2; exit 2; }
echo "$classify $task $seconds" >> "$D/epr-calls.log"
if [ $classify = yes ]; then
  case $mode in
    not-epr) echo 'not-epr: positive-arity function';;
    classify-refused) echo 'refused: prepare bundle: Limit' >&2; exit 2;;
    *) echo epr;;
  esac
  exit 0
fi
case $mode in
  refused) echo 'refused: resource: deadline' >&2; exit 2;;
  slow) sleep 30;;
  model) printf 'fang-model 1\n(model %s)\n' "$task"; echo 'candidate-certificate: unchecked original bundle' >&2; exit 0;;
esac
printf '(fang-epr-proof 1\n  (task %s)\n)\n' "$task"
echo 'candidate-certificate: unchecked original bundle' >&2
"#;

/// The EPR checker: the signed checker's command line and acceptance lines.
const EPR_CHECKER: &str = r#"trusted=' (native checker; compiler/runtime trusted)'
case $1 in
  --inputs) task=inputs; proof=$2; shift 2;;
  --goal) task="goal-$2"; index=$2; proof=$3; shift 3;;
  *) echo 'usage: fang-epr-check' >&2; exit 64;;
esac
if ! printf '(fang-epr-proof 1\n  (task %s)\n)\n' "$task" | cmp -s - "$proof"; then
  echo 'logical-rejection: Fang.Epr.CheckError.final' >&2; exit 1
fi
[ "$1 $2" = "base problem.p" ] && cmp -s "$3" "$D/epr-source.bin" || { echo 'bundle.shape' >&2; exit 2; }
if [ "$mode" = reject ]; then echo 'logical-rejection: Fang.Epr.CheckError.final' >&2; exit 1; fi
if [ $task = inputs ]; then echo "accepted-inputs-unsatisfiable$trusted"; exit 0; fi
case $index in 1) item='1 0';; *) item='0 1';; esac
[ "$mode" = wrong-item ] && item='7 0'
echo "accepted-goal $index item $item$trusted"
"#;

/// The EPR exporter: the EPR checker's command line; a document only for the certificate of its task.
const EPR_EXPORTER: &str = r#"case $1 in
  --inputs) task=inputs; proof=$2; shift 2;;
  --goal) task="goal-$2"; proof=$3; shift 3;;
  *) echo 'usage: fang-epr-bundle-tstp' >&2; exit 64;;
esac
if ! printf '(fang-epr-proof 1\n  (task %s)\n)\n' "$task" | cmp -s - "$proof"; then
  echo 'logical-rejection: Fang.Epr.CheckError.final' >&2; exit 1
fi
[ "$1 $2" = "base problem.p" ] && cmp -s "$3" "$D/epr-source.bin" || { echo 'bundle.shape' >&2; exit 2; }
echo "$task" >> "$D/epr-export.log"
if [ "$mode" = path-collision ]; then echo 'output-restriction: two reachable files share a printed path' >&2; exit 7; fi
if [ "$mode" = mutate ]; then chmod 600 "$proof"; printf changed > "$proof"; fi
echo "cnf(fs0,axiom,p,file('problem.p',a))."
echo "cnf('fn1',plain,\$false,inference(fang_epr,[status(thm)],['fs0','$task']))."
"#;

impl Fixture {
    /// The EPR producer and checker over the fixture's current input.
    fn write_epr(&mut self, producer: &str, checker: &str) {
        fs::copy(&self.input, self.path("epr-source.bin")).unwrap();
        let _ = fs::remove_file(self.path("epr-calls.log"));
        let producer = self.script("epr-producer", EPR_PRODUCER, producer);
        let checker = self.script("epr-checker", EPR_CHECKER, checker);
        let section = self.section("epr");
        section.set("producer", producer);
        section.set("checker", checker);
        self.save();
    }

    fn epr_calls(&self) -> Vec<String> {
        fs::read_to_string(self.path("epr-calls.log"))
            .map(|text| text.lines().map(str::to_string).collect())
            .unwrap_or_default()
    }

    /// The EPR step's TSTP exporter.
    fn write_epr_exporter(&mut self, mode: &str) {
        let _ = fs::remove_file(self.path("epr-export.log"));
        let exporter = self.script("epr-exporter", EPR_EXPORTER, mode);
        self.section("epr").set("exporter", exporter);
        self.save();
    }

    fn epr_exports(&self) -> Vec<String> {
        fs::read_to_string(self.path("epr-export.log"))
            .map(|text| text.lines().map(str::to_string).collect())
            .unwrap_or_default()
    }
}

/// The two document lines the EPR exporter prints for `task`.
fn epr_document(task: &str) -> [String; 2] {
    [
        "cnf(fs0,axiom,p,file('problem.p',a)).".to_string(),
        format!("cnf('fn1',plain,$false,inference(fang_epr,[status(thm)],['fs0','{task}'])).",),
    ]
}

fn epr_stages(manifest: &Object) -> Vec<String> {
    stages(manifest)
        .into_iter()
        .filter(|stage| stage.starts_with("epr-"))
        .collect()
}

#[test]
fn epr_proof_ends_the_run_before_the_step_order() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_epr("proof", "accept");
    let run = fixture.invoke("Theorem", &COMPILED, "run-epr");
    let manifest = run.manifest();
    assert_eq!(
        stages(manifest),
        [
            "goals",
            "epr-classify-goal-0",
            "epr-produce-goal-0",
            "epr-check-goal-0"
        ]
    );
    assert_eq!(text(manifest, &["epr", "outcome"]), "result");
    assert!(text(manifest, &["reason"]).contains("EPR checker"));
    assert_eq!(
        run.lines[1],
        "% fang: checked by the compiled Lean checker (--check compiled; compiler and runtime trusted)"
    );
    assert!(verified(manifest).contains(&fixture.named("epr-producer")));
    assert!(verified(manifest).contains(&fixture.named("epr-checker")));
    // The producer's time limit is the step's share of the 60 s default less the check reserve.
    let produce = rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").and_then(Value::as_str) == Some("epr-produce-goal-0"))
        .unwrap();
    assert!((1..=4).contains(&time_limit(produce)));
    assert_eq!(fixture.epr_calls()[0], "yes goal-0 ");
    // The axiom-only single path has one task, the inputs.
    let mut fixture = Fixture::new();
    fixture.write_epr("proof", "accept");
    let run = fixture.invoke("Unsatisfiable", &COMPILED, "run-epr-single");
    assert_eq!(
        stages(run.manifest()),
        [
            "epr-classify-inputs",
            "epr-produce-inputs",
            "epr-check-inputs"
        ]
    );
}

#[test]
fn epr_step_hands_the_budget_to_the_step_order() {
    for (producer, last) in [
        ("not-epr", "epr-classify-goal-0"),
        ("classify-refused", "epr-classify-goal-0"),
        ("refused", "epr-produce-goal-0"),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_signed("candidate", "one-goal", true);
        fixture.write_epr(producer, "accept");
        let run = fixture.invoke("Theorem", &COMPILED, "run-epr");
        let manifest = run.manifest();
        assert_eq!(epr_stages(manifest).last().map(String::as_str), Some(last));
        assert_eq!(text(manifest, &["epr", "outcome"]), "existing-order");
        assert!(stages(manifest).contains(&"check-goal-0".to_string()));
        assert!(text(manifest, &["reason"]).contains("signed checker accepted"));
    }
}

#[test]
fn epr_step_stops_at_its_share_of_the_wall_budget() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_epr("slow", "accept");
    let started = Instant::now();
    let run = fixture.invoke("Theorem", &COMPILED, "run-epr-slow");
    assert!(started.elapsed() < Duration::from_secs(20));
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["epr", "outcome"]), "existing-order");
    assert!(text(manifest, &["epr", "reason"]).contains("share of the wall budget"));
    let seconds = at(manifest, &["epr", "seconds"]).as_f64().unwrap();
    assert!(seconds <= 6.5, "{seconds}");
}

#[test]
fn epr_step_runs_its_producer_below_31_seconds_of_wall_budget() {
    // At 25 s the share is 2.5 s; what is left of it less the checker's 2 s reserve rounds down to 0 s, so the
    // producer still gets its one-second minimum. The whole step (launcher hash, goal listing, classification,
    // producer and checker) must fit in the share; at 10 s it had 1 s, which a parallel test run could exceed.
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_epr("proof", "accept");
    let run = fixture.invoke(
        "Theorem",
        &["--check", "compiled", "--wall-seconds", "25"],
        "run-epr-short",
    );
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["epr", "outcome"]), "result");
    let produce = rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").and_then(Value::as_str) == Some("epr-produce-goal-0"))
        .unwrap();
    assert_eq!(time_limit(produce), 1);
    // A producer that does not finish is stopped at the end of the share and the step order runs.
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_epr("slow", "accept");
    let run = fixture.invoke(
        "Theorem",
        &["--check", "compiled", "--wall-seconds", "10"],
        "run-epr-short-slow",
    );
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["epr", "outcome"]), "existing-order");
    assert!(text(manifest, &["epr", "reason"]).contains("share of the wall budget"));
    let seconds = at(manifest, &["epr", "seconds"]).as_f64().unwrap();
    assert!(seconds <= 1.5, "{seconds}");
}

#[test]
fn rejected_epr_candidate_is_an_error() {
    for checker in ["reject", "wrong-item"] {
        let mut fixture = Fixture::new();
        fixture.write_signed("candidate", "one-goal", true);
        fixture.write_epr("proof", checker);
        let run = fixture.invoke("Error", &COMPILED, "run-epr-rejected");
        let manifest = run.manifest();
        assert_eq!(text(manifest, &["epr", "outcome"]), "Error");
        assert!(!stages(manifest).contains(&"produce-goal-0".to_string()));
    }
}

#[test]
fn epr_model_goes_to_the_model_checker() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_models("none", "accept");
    fixture.write_epr("model", "accept");
    let run = fixture.invoke("CounterSatisfiable", &COMPILED, "run-epr-model");
    let manifest = run.manifest();
    assert_eq!(
        epr_stages(manifest),
        [
            "epr-classify-goal-0",
            "epr-produce-goal-0",
            "epr-model-check-goal-0"
        ]
    );
    assert_eq!(
        run.lines[1],
        "% fang: checked by the compiled Lean model checker (--check compiled; compiler and runtime trusted)"
    );
    // Without the model checker the candidate is set aside and the step order runs.
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_epr("model", "accept");
    let run = fixture.invoke("Theorem", &COMPILED, "run-epr-no-model");
    assert_eq!(text(run.manifest(), &["epr", "outcome"]), "existing-order");
}

#[test]
fn epr_step_runs_without_its_checker_with_check_none() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    // The EPR checker would reject the refutation; with --check none it never runs.
    fixture.write_epr("proof", "reject");
    for (arguments, run) in [
        (vec!["--check", "none"], "run-epr-none"),
        (vec!["--casc"], "run-epr-casc"),
    ] {
        let run = fixture.invoke("Theorem", &arguments, run);
        let manifest = run.manifest();
        assert!(run.lines[1].contains("not checked, the producer's result as found"));
        assert_eq!(text(manifest, &["epr", "outcome"]), "result");
        assert_eq!(
            epr_stages(manifest),
            ["epr-classify-goal-0", "epr-produce-goal-0"]
        );
        assert_eq!(
            column(manifest, &["epr", "tasks"], "checker"),
            ["not run (--check none)"]
        );
        assert_eq!(text(manifest, &["unchecked", "route"]), "epr");
        assert_eq!(text(manifest, &["routes", "answered"]), "epr");
        assert_eq!(at(manifest, &["routes", "checked"]).as_bool(), Some(false));
        assert!(!verified(manifest).contains(&fixture.named("epr-checker")));
        assert!(
            !stages(manifest)
                .iter()
                .any(|stage| stage == "produce-goal-0")
        );
    }
    // A model for the goal is an unchecked countermodel; the model checker is not run either.
    fixture.write_epr("model", "reject");
    fixture.write_models("none", "reject");
    let run = fixture.invoke("CounterSatisfiable", &["--casc"], "run-epr-casc-model");
    let manifest = run.manifest();
    assert_eq!(
        epr_stages(manifest),
        ["epr-classify-goal-0", "epr-produce-goal-0"]
    );
    assert!(manifest.get("model_check").is_none());
    assert!(!verified(manifest).contains(&fixture.named("model-check")));
    // TSTP output stays refused with --check none, before the EPR step.
    let refused = fixture.invoke(
        "Inappropriate",
        &["--casc", "--output", "tstp"],
        "run-epr-casc-tstp",
    );
    assert!(refused.stdout().contains("not available with --check none"));
    assert!(!fixture.path("run-epr-casc-tstp").exists());
}

#[test]
fn epr_section_needs_both_binaries() {
    let mut fixture = Fixture::new();
    fixture.write_epr("proof", "accept");
    fixture.section("epr").remove("checker");
    fixture.save();
    let run = fixture.invoke("Error", &COMPILED, "run-epr-section");
    assert!(run.stdout().contains("SZS status Error"));
    assert!(fixture.epr_calls().is_empty());
}

#[test]
fn epr_tstp_document_after_the_goal_is_accepted() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    fixture.write_epr("proof", "accept");
    fixture.write_epr_exporter("document");
    let run = fixture.tstp("run-epr-tstp");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[2].starts_with("% SZS status Theorem for problem"));
    let [first, second] = epr_document("goal-0");
    assert_eq!(
        run.lines[3..],
        [
            "% SZS output start CNFRefutation for problem".to_string(),
            first,
            second,
            "% SZS output end CNFRefutation for problem".to_string(),
        ]
    );
    assert_eq!(run.stderr(), "");
    let manifest = run.manifest();
    assert_eq!(
        stages(manifest),
        [
            "goals",
            "epr-classify-goal-0",
            "epr-produce-goal-0",
            "epr-check-goal-0",
            "epr-export-goal-0"
        ]
    );
    assert_eq!(text(manifest, &["epr", "outcome"]), "result");
    assert_eq!(text(manifest, &["export", "state"]), "documents");
    assert!(verified(manifest).contains(&fixture.named("epr-exporter")));
    // The signed path's exporter never runs.
    assert!(!stages(manifest).contains(&"export-goal-0".to_string()));
    assert_eq!(fixture.epr_exports(), ["goal-0"]);
}

#[test]
fn epr_tstp_one_document_per_conjecture_and_one_for_the_inputs() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "two-goals", true);
    fixture.write_goal_exporter("document");
    fixture.write_epr("proof", "accept");
    fixture.write_epr_exporter("document");
    let run = fixture.tstp("run-epr-tstp-two");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[2].starts_with("% SZS status Theorem for problem"));
    let mut expected = Vec::new();
    for task in ["goal-0", "goal-1"] {
        expected.push("% SZS output start CNFRefutation for problem".to_string());
        expected.extend(epr_document(task));
        expected.push("% SZS output end CNFRefutation for problem".to_string());
    }
    assert_eq!(run.lines[3..], expected);
    let goals: Vec<i64> = rows(run.manifest(), &["export", "documents"])
        .iter()
        .map(|row| row.get("goal").unwrap().as_i64().unwrap())
        .collect();
    assert_eq!(goals, [0, 1]);
    let names = stages(run.manifest());
    let position = |name: &str| names.iter().position(|stage| stage == name).unwrap();
    assert!(position("epr-check-goal-1") < position("epr-export-goal-0"));
    // An axiom-only single file: the inputs task and one document.
    let mut fixture = Fixture::new();
    fixture.write_exporter("document");
    fixture.write_epr("proof", "accept");
    fixture.write_epr_exporter("document");
    let run = fixture.tstp("run-epr-tstp-inputs");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[2].starts_with("% SZS status Unsatisfiable for problem"));
    let [first, second] = epr_document("inputs");
    assert_eq!(run.lines[4..6], [first, second]);
    let manifest = run.manifest();
    assert_eq!(
        stages(manifest),
        [
            "epr-classify-inputs",
            "epr-produce-inputs",
            "epr-check-inputs",
            "epr-export-inputs"
        ]
    );
    assert_eq!(text(manifest, &["export", "state"]), "document");
}

#[test]
fn epr_tstp_needs_the_epr_exporter() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    fixture.write_epr("proof", "accept");
    let run = fixture.tstp("run-epr-tstp-absent");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    let manifest = run.manifest();
    assert!(manifest.get("epr").is_none());
    assert!(epr_stages(manifest).is_empty());
    assert!(fixture.epr_calls().is_empty());
    assert!(stages(manifest).contains(&"export-goal-0".to_string()));
    // Status output with the exporter installed runs the EPR step and never the exporter.
    fixture.write_epr_exporter("document");
    let run = fixture.invoke("Theorem", &COMPILED, "run-epr-status");
    assert_eq!(text(run.manifest(), &["epr", "outcome"]), "result");
    assert!(fixture.epr_exports().is_empty());
    assert!(run.manifest().get("export").is_none());
}

#[test]
fn epr_tstp_export_failure_keeps_the_status() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    fixture.write_epr("proof", "accept");
    fixture.write_epr_exporter("path-collision");
    let run = fixture.tstp("run-epr-tstp-refused");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.stdout().contains("% SZS status Theorem for problem"));
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(run.stderr().lines().count(), 1);
    assert!(
        run.stderr()
            .starts_with("fang: TSTP export failed (exit 7: output-restriction"),
        "{}",
        run.stderr()
    );
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["export", "state"]), "failed");
    assert_eq!(rows(manifest, &["export", "goals"]).len(), 1);
    assert_eq!(text(manifest, &["epr", "outcome"]), "result");
}

#[test]
fn epr_tstp_model_goes_to_the_model_exporter() {
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    fixture.write_models("none", "accept");
    let exporter = fixture.script(
        "model-export",
        "echo 'fof(fang_domain,fi_domain,! [X] : X = \"e0\").'\n",
        "document",
    );
    fixture.section("model").set("exporter", exporter);
    fixture.save();
    fixture.write_epr("model", "accept");
    fixture.write_epr_exporter("document");
    let run = fixture.tstp("run-epr-tstp-model");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(run.lines[2].starts_with("% SZS status CounterSatisfiable for problem"));
    assert!(
        run.stdout()
            .contains("% SZS output start FiniteModel for problem")
    );
    assert!(run.stdout().contains("fi_domain"));
    assert_eq!(
        epr_stages(run.manifest()),
        [
            "epr-classify-goal-0",
            "epr-produce-goal-0",
            "epr-model-check-goal-0",
            "epr-export-model-goal-0"
        ]
    );
    assert!(fixture.epr_exports().is_empty());
    // Without a model exporter the status stands and no document is printed.
    fixture.section("model").remove("exporter");
    fixture.save();
    let run = fixture.tstp("run-epr-tstp-model-only");
    assert_eq!(run.output.status.code(), Some(0), "{}", run.stderr());
    assert!(
        run.stdout()
            .contains("% SZS status CounterSatisfiable for problem")
    );
    assert!(!run.stdout().contains("SZS output start"));
}

#[test]
fn epr_tstp_export_that_changes_a_sealed_file_is_an_error() {
    // A refutation: the exporter rewrites the certificate it was given.
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    fixture.write_epr("proof", "accept");
    fixture.write_epr_exporter("mutate");
    let run = fixture.tstp("run-epr-tstp-mutated");
    assert!(
        run.stdout().contains("% SZS status Error for problem"),
        "{}",
        run.stdout()
    );
    assert!(!run.stdout().contains("SZS output start"));
    assert!(text(run.manifest(), &["reason"]).contains("Captured disk artifact changed"));
    assert_eq!(fixture.epr_exports(), ["goal-0"]);
    // A model: the model exporter rewrites the model certificate.
    let mut fixture = Fixture::new();
    fixture.write_signed("candidate", "one-goal", true);
    fixture.write_goal_exporter("document");
    fixture.write_models("none", "accept");
    let exporter = fixture.script(
        "model-export",
        "chmod 600 \"$3\"\nprintf changed > \"$3\"\necho 'fof(fang_domain,fi_domain,! [X] : X = \"e0\").'\n",
        "mutate",
    );
    fixture.section("model").set("exporter", exporter);
    fixture.save();
    fixture.write_epr("model", "accept");
    fixture.write_epr_exporter("document");
    let run = fixture.tstp("run-epr-tstp-model-mutated");
    assert!(
        run.stdout().contains("% SZS status Error for problem"),
        "{}",
        run.stdout()
    );
    assert!(!run.stdout().contains("SZS output start"));
    assert!(text(run.manifest(), &["reason"]).contains("Captured disk artifact changed"));
    assert!(stages(run.manifest()).contains(&"epr-export-model-goal-0".to_string()));
}

#[test]
fn epr_section_with_an_exporter_needs_both_binaries() {
    let mut fixture = Fixture::new();
    fixture.write_epr("proof", "accept");
    fixture.write_epr_exporter("document");
    fixture.section("epr").remove("producer");
    fixture.save();
    let run = fixture.invoke("Error", &COMPILED, "run-epr-exporter-section");
    assert!(run.stdout().contains("SZS status Error"));
    assert!(fixture.epr_calls().is_empty());
    assert!(fixture.epr_exports().is_empty());
}

#[test]
fn assumption_input_is_status_only_without_epr_or_models() {
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "candidate",
        "one-goal",
        &[("problem.p", b"fof(a,assumption,p). fof(g,conjecture,p).")],
    );
    fixture.write_epr("proof", "accept");
    fixture.write_models("candidate", "accept");
    let run = fixture.invoke("Theorem", &COMPILED, "run-assumption");
    let manifest = run.manifest();
    assert_eq!(
        text(manifest, &["search_schedule", "portfolio"]),
        fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE
    );
    assert!(!fang_launcher::v8::ASSUMPTION_SEARCH_SCHEDULE.contains("avatar:on"));
    assert!(fixture.epr_calls().is_empty());
    assert!(fixture.model_calls().is_empty());
    assert!(epr_stages(manifest).is_empty());
    assert!(
        !stages(manifest)
            .iter()
            .any(|stage| stage.starts_with("model-"))
    );
    assert_eq!(
        run.lines[run.lines.len() - 2],
        "% Fang: Input files contain 1 formula with the role assumption; selected assumptions are treated as premises"
    );
    fixture.write_goal_exporter("document");
    let refused = fixture.invoke(
        "Inappropriate",
        &["--check", "compiled", "--output", "tstp"],
        "run-assumption-tstp",
    );
    assert!(stages(refused.manifest()).is_empty());
    assert!(text(refused.manifest(), &["reason"]).contains("discharge every assumption"));
    fixture.write_kernel("checked");
    let kernel = fixture.invoke("Inappropriate", &KERNEL_FLAGS, "run-assumption-kernel");
    assert!(
        kernel
            .stdout()
            .contains("Kernel replay covers single-file axiom input")
    );
    assert!(stages(kernel.manifest()).is_empty());
}

#[test]
fn the_word_assumption_outside_a_role_changes_nothing() {
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "candidate",
        "one-goal",
        &[(
            "problem.p",
            b"fof(a,axiom,assumption). fof(g,conjecture,assumption).",
        )],
    );
    let run = fixture.invoke("Theorem", &COMPILED, "run-word");
    assert!(!run.stdout().contains("role assumption"));
    assert!(run.manifest().get("assumption_roles").is_none());
}

#[test]
fn assumption_input_refuses_split_candidates_in_checked_and_casc_modes() {
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "candidate",
        "one-goal",
        &[("problem.p", b"fof(a,assumption,p). fof(g,conjecture,p).")],
    );
    fixture.write_split(CITED_EXPORTER);
    fixture.split_certificate();
    for (label, flags) in [
        ("assumption-split-checked", COMPILED.as_slice()),
        ("assumption-split-casc", ["--casc"].as_slice()),
    ] {
        let run = fixture.invoke("Inappropriate", flags, label);
        assert!(text(run.manifest(), &["reason"]).contains("Version-9 splitting is not supported"));
        assert!(!verified(run.manifest()).contains(&fixture.named("split-signed_checker")));
        assert!(
            !stages(run.manifest())
                .iter()
                .any(|stage| stage.starts_with("check-"))
        );
    }
}

#[test]
fn kernel_byte_boundaries_gate_witness_start() {
    for (input_bytes, proof_bytes, oversized) in [
        (4096, 65536, false),
        (4097, 65536, true),
        (4096, 65537, true),
        (4097, 65537, true),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_kernel("checked");
        let mut source = SOURCE.to_vec();
        source.resize(input_bytes, b' ');
        fixture.set_source(&source);
        let mut proof = certificate();
        proof.resize(proof_bytes, b' ');
        fs::write(fixture.path("certificate.bin"), proof).unwrap();
        let witness = fixture.script(
            "witness",
            "printf started > \"$D/witness-started\"\nexit 101\n",
            "",
        );
        fixture.section("kernel").set("witness", witness);
        fixture.save();
        let expected = if oversized { "ResourceOut" } else { "Error" };
        let run = fixture.invoke(expected, &KERNEL_FLAGS, "run-boundary");
        let recorded = stages(run.manifest());
        assert_eq!(fixture.path("witness-started").exists(), !oversized);
        assert_eq!(recorded.contains(&"witness".to_string()), !oversized);
        assert!(!recorded.contains(&"kernel".to_string()));
        assert_eq!(
            at(run.manifest(), &["certificate", "accepted"]).as_bool(),
            Some(false)
        );
        if oversized {
            assert_eq!(text(run.manifest(), &["stage"]), "kernel-limits");
        } else {
            assert!(text(run.manifest(), &["reason"]).contains("witness tool failed"));
        }
    }
}

#[test]
fn changed_snapshot_is_error_before_kernel_byte_limit() {
    let mut fixture = Fixture::new();
    fixture.write_kernel("checked");
    let mut source = SOURCE.to_vec();
    source.resize(4097, b' ');
    fixture.set_source(&source);
    let body = format!(
        "chmod 600 \"$D/run-mutated/input.p\"\nprintf changed > \"$D/run-mutated/input.p\"\n{ENGINE}"
    );
    let engine = fixture.script("engine", &body, "candidate");
    fixture.config.set("engine", engine);
    fixture.save();
    let run = fixture.invoke("Error", &KERNEL_FLAGS, "run-mutated");
    assert!(text(run.manifest(), &["reason"]).contains("Captured disk artifact changed"));
    assert!(!stages(run.manifest()).contains(&"witness".to_string()));
    assert!(!stages(run.manifest()).contains(&"kernel".to_string()));
}

#[test]
fn generic_kernel_witness_failures_remain_errors() {
    for body in [
        "exit 101\n".to_string(),
        "printf '\\377\\n'\n".to_string(),
        "printf '{'\n".to_string(),
        format!("{WITNESS}echo diagnostic >&2\n"),
        WITNESS.replace("source=$(od", "source=x$(od"),
        WITNESS.replace("proof=$(od", "proof=x$(od"),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_kernel("checked");
        let witness = fixture.script("witness", &body, "");
        fixture.section("kernel").set("witness", witness);
        fixture.save();
        let run = fixture.invoke("Error", &KERNEL_FLAGS, "run-witness-error");
        assert!(text(run.manifest(), &["reason"]).contains("witness tool failed"));
        assert!(stages(run.manifest()).contains(&"witness".to_string()));
        assert!(!stages(run.manifest()).contains(&"kernel".to_string()));
        assert_eq!(
            at(run.manifest(), &["certificate", "accepted"]).as_bool(),
            Some(false)
        );
    }
}

/// The infinite-model producer: a candidate, an exhausted search, a listed refusal or a crash by mode.
const INFINITE_PRODUCER: &str = r#"[ "$1" = --seconds ] || exit 64
seconds=$2
shift 2
kind=${1#--}
echo "$kind $seconds" >> "$D/infinite-calls.log"
case $mode in
  none) echo 'no-model: exhausted 8 templates; result unknown' >&2; exit 2;;
  refused) echo 'refused: role: assumption' >&2; exit 3;;
  crash) echo 'thread main panicked' >&2; exit 101;;
esac
printf 'fang-infinite-model 1\ndomain nat\ntask %s\n' "$kind"
echo 'candidate-infinite-model: unchecked domain nat; candidates 1' >&2
"#;

/// The infinite-model checker: the acceptance line of its task, or a rejection.
const INFINITE_CHECKER: &str = r#"trusted=' (native checker; compiler/runtime trusted)'
kind=${1#--}
echo "$*" >> "$D/infinite-check.log"
if [ "$mode" = reject ]; then echo 'model-rejection: infinite' >&2; exit 1; fi
if [ $kind = goal ]; then
  case $2 in 1) item='1 0';; *) item='0 1';; esac
  echo "accepted-infinite-countermodel-goal $2 item $item$trusted"
else
  echo "accepted-infinite-model-$kind$trusted"
fi
"#;

const INFINITE_LINE: &str = "% fang: checked by the compiled Lean infinite-model checker (default mode; compiler and runtime trusted)";
const CASC_LINE: &str = "% fang: not checked, the producer's result as found (--casc; --check none; producer trusted, no checker ran)";
const FOUR_WORKERS: [&str; 4] = ["--search-workers", "4", "--search-cpu-ms", "240000"];
const ORDER: [&str; 5] = ["search-1", "model-a", "infinite", "search-2", "model-b"];

impl Fixture {
    fn write_infinite(&mut self, producer: &str, checker: &str) {
        let _ = fs::remove_file(self.path("infinite-calls.log"));
        let _ = fs::remove_file(self.path("infinite-check.log"));
        let producer = self.script("infinite-producer", INFINITE_PRODUCER, producer);
        let checker = self.script("infinite-checker", INFINITE_CHECKER, checker);
        let section = self.section("infinite_model");
        section.set("producer", producer);
        section.set("checker", checker);
        self.save();
    }

    fn log(&self, name: &str) -> Vec<String> {
        fs::read_to_string(self.path(name))
            .map(|text| text.lines().map(str::to_string).collect())
            .unwrap_or_default()
    }

    /// A single file the search cannot refute and the model finder has no model for, with the infinite step's
    /// producer and checker in the given modes.
    fn unsolved(&mut self, producer: &str, checker: &str) {
        self.write_binaries("unknown", "accept");
        self.write_models("none", "reject");
        self.write_infinite(producer, checker);
    }
}

fn ran(manifest: &Object) -> Vec<String> {
    rows(manifest, &["routes", "ran"])
        .iter()
        .map(|row| row.as_str().unwrap().to_string())
        .collect()
}

const UNSOLVED_STAGES: [&str; 5] = [
    "search",
    "model-find-single-a",
    "infinite-produce-single",
    "search-pass2",
    "model-find-single-b",
];

#[test]
fn infinite_step_runs_after_slice_a_and_before_pass_two() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    let run = fixture.invoke("GaveUp", &[], "run-infinite-order");
    let manifest = run.manifest();
    assert_eq!(stages(manifest), UNSOLVED_STAGES);
    assert_eq!(ran(manifest), ORDER);
    assert!(matches!(at(manifest, &["routes", "answered"]), Value::Null));
    assert_eq!(text(manifest, &["infinite_model", "source"]), "default");
    assert_eq!(
        text(manifest, &["infinite_model", "outcome"]),
        "existing-order"
    );
    // The default slice is 2/60 of the wall budget.
    assert_eq!(
        at(manifest, &["infinite_model", "requested_seconds"]).as_f64(),
        Some(2.0)
    );
    let calls = fixture.log("infinite-calls.log");
    assert_eq!(calls.len(), 1);
    let seconds: f64 = calls[0].strip_prefix("single ").unwrap().parse().unwrap();
    assert!(seconds > 0.0 && seconds <= 2.0, "{seconds}");
    assert!(fixture.log("infinite-check.log").is_empty());
    // The checker is hashed only when a candidate needs it.
    assert!(verified(manifest).contains(&fixture.named("infinite-producer")));
    assert!(!verified(manifest).contains(&fixture.named("infinite-checker")));
    // Pass 2 still runs until 46/60 of the budget, less the checker reserve.
    let processes = rows(manifest, &["processes"]);
    let second = time_limit(&processes[3]);
    assert!((30..=46 - 5).contains(&second), "{second}");
}

#[test]
fn default_mode_reports_a_checked_infinite_model() {
    let mut fixture = Fixture::new();
    fixture.unsolved("candidate", "accept");
    let run = fixture.invoke("Satisfiable", &[], "run-infinite-accepted");
    let manifest = run.manifest();
    assert_eq!(run.lines[1], INFINITE_LINE);
    assert_eq!(
        stages(manifest),
        [
            "search",
            "model-find-single-a",
            "infinite-produce-single",
            "infinite-check-single"
        ]
    );
    assert_eq!(text(manifest, &["infinite_model", "outcome"]), "accepted");
    assert_eq!(text(manifest, &["routes", "answered"]), "infinite");
    assert_eq!(at(manifest, &["routes", "checked"]).as_bool(), Some(true));
    assert_eq!(ran(manifest), ORDER[..3]);
    assert!(manifest.get("unchecked").is_none());
    assert!(verified(manifest).contains(&fixture.named("infinite-checker")));
    // A countermodel for a listed conjecture, on the signed path, carries the listed item.
    fixture.write_signed("unknown", "two-goals", false);
    let run = fixture.invoke("CounterSatisfiable", &[], "run-infinite-goal");
    assert_eq!(
        text(run.manifest(), &["infinite_model", "accepted_task"]),
        "goal-0"
    );
    assert!(fixture.log("infinite-check.log")[1].starts_with("--goal 0 "));
}

#[test]
fn infinite_model_with_tstp_output_prints_the_status_and_no_document() {
    let mut fixture = Fixture::new();
    fixture.unsolved("candidate", "accept");
    fixture.write_exporter("document");
    let run = fixture.tstp("run-infinite-tstp");
    let manifest = run.manifest();
    assert_eq!(
        run.lines.last().map(String::as_str),
        Some("% SZS status Satisfiable for problem")
    );
    assert_eq!(run.lines[1], INFINITE_LINE);
    assert!(!run.stdout().contains("SZS output start"));
    assert_eq!(
        text(manifest, &["export_note"]),
        fang_launcher::v8::infinite::TSTP_NOTE
    );
    assert!(
        run.stderr()
            .contains(fang_launcher::v8::infinite::TSTP_NOTE)
    );
    assert!(manifest.get("export").is_none());
    assert_eq!(text(manifest, &["routes", "answered"]), "infinite");
}

#[test]
fn rejected_or_malformed_infinite_candidates_are_errors() {
    let mut fixture = Fixture::new();
    fixture.unsolved("candidate", "reject");
    let run = fixture.invoke("Error", &[], "run-infinite-rejected");
    assert_eq!(
        text(run.manifest(), &["infinite_model", "outcome"]),
        "error"
    );
    assert!(!stages(run.manifest()).contains(&"search-pass2".to_string()));
    fixture.write_infinite("crash", "accept");
    let run = fixture.invoke("Error", &[], "run-infinite-crash");
    assert!(fixture.log("infinite-check.log").is_empty());
    assert!(matches!(
        at(run.manifest(), &["routes", "answered"]),
        Value::Null
    ));
    // A listed refusal hands the budget on.
    fixture.write_infinite("refused", "reject");
    fixture.invoke("GaveUp", &[], "run-infinite-refused");
}

#[test]
fn explicit_infinite_slice_overrides_the_default_one() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    fixture.write_exporter("document");
    for (output, directory, order) in [
        ("status", "run-infinite-explicit", ORDER),
        ("tstp", "run-infinite-explicit-tstp", ORDER),
    ] {
        let run = fixture.invoke(
            "GaveUp",
            &["--infinite-model-seconds", "5", "--output", output],
            directory,
        );
        let manifest = run.manifest();
        assert_eq!(text(manifest, &["infinite_model", "source"]), "explicit");
        assert_eq!(
            at(manifest, &["infinite_model", "requested_seconds"]).as_f64(),
            Some(5.0)
        );
        assert_eq!(ran(manifest), order);
    }
    // Without the route installed the explicit option is refused, and the default order leaves it out.
    fixture.config.remove("infinite_model");
    fixture.save();
    let run = fixture.invoke(
        "Inappropriate",
        &["--infinite-model-seconds", "5"],
        "run-infinite-missing",
    );
    assert!(
        run.stdout()
            .contains("Infinite-model search is not installed")
    );
    let run = fixture.invoke("GaveUp", &[], "run-infinite-absent");
    assert!(run.manifest().get("infinite_model").is_none());
    assert_eq!(
        ran(run.manifest()),
        ["search-1", "model-a", "search-2", "model-b"]
    );
}

#[test]
fn kernel_mode_has_no_infinite_step() {
    let mut fixture = Fixture::new();
    fixture.unsolved("candidate", "accept");
    fixture.write_kernel("checked");
    let run = fixture.invoke("GaveUp", &KERNEL_FLAGS, "run-kernel-infinite");
    assert!(run.manifest().get("infinite_model").is_none());
    assert_eq!(ran(run.manifest()), ["search"]);
    let mut flags = KERNEL_FLAGS.to_vec();
    flags.extend(["--infinite-model-seconds", "2"]);
    // A command-line refusal: Error before any input is read, with no run directory; the status names the problem
    // and stderr the reason.
    let run = fixture.finished(
        fixture.command(&fixture.input, "run-kernel-infinite-explicit", &flags),
        "run-kernel-infinite-explicit",
    );
    assert!(run.stdout().ends_with("% SZS status Error for problem\n"));
    assert!(run.stderr().contains("fang: invalid command arguments: "));
    assert_eq!(run.output.status.code(), Some(exit_code("Error") as i32));
    assert!(!fixture.path("run-kernel-infinite-explicit").exists());
    assert!(fixture.log("infinite-calls.log").is_empty());
}

#[test]
fn assumption_input_skips_the_infinite_step() {
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "unknown",
        "one-goal",
        &[("problem.p", b"fof(a,assumption,p). fof(g,conjecture,p).")],
    );
    fixture.write_infinite("candidate", "accept");
    let run = fixture.invoke("GaveUp", &COMPILED, "run-assumption-infinite");
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["infinite_model", "outcome"]), "skipped");
    assert_eq!(ran(manifest), ["search"]);
    assert!(fixture.log("infinite-calls.log").is_empty());
}

#[test]
fn casc_reports_an_unchecked_infinite_model_without_its_checker() {
    let mut fixture = Fixture::new();
    fixture.unsolved("candidate", "reject");
    for (arguments, directory) in [
        (vec!["--casc"], "run-casc-infinite"),
        (vec!["--check", "none"], "run-none-infinite"),
    ] {
        let run = fixture.invoke("Satisfiable", &arguments, directory);
        let manifest = run.manifest();
        assert!(run.lines[1].contains("not checked, the producer's result as found"));
        assert_eq!(stages(manifest), UNSOLVED_STAGES[..3]);
        assert_eq!(text(manifest, &["infinite_model", "outcome"]), "unchecked");
        assert_eq!(text(manifest, &["unchecked", "route"]), "infinite");
        assert_eq!(text(manifest, &["routes", "answered"]), "infinite");
        assert_eq!(at(manifest, &["routes", "checked"]).as_bool(), Some(false));
        assert!(manifest.get("model_check").is_none());
        assert!(!verified(manifest).contains(&fixture.named("infinite-checker")));
    }
    assert!(fixture.log("infinite-check.log").is_empty());
}

#[test]
fn casc_runs_every_route_of_the_default_mode() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    let run = fixture.invoke("GaveUp", &["--casc"], "run-casc-routes");
    assert_eq!(ran(run.manifest()), ORDER);
    assert_eq!(stages(run.manifest()), UNSOLVED_STAGES);
    // Two listed conjectures: slice A's second at 60 s leaves each goal less than the one-second minimum, so
    // slice A runs no task and is not listed. Slice B's countermodel stands unchecked; the model checker would
    // reject it.
    fixture.write_signed("unknown", "two-goals", false);
    fixture.write_models("candidate", "wrong-item");
    let run = fixture.invoke("CounterSatisfiable", &["--casc"], "run-casc-goal-model");
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["unchecked", "route"]), "model");
    assert_eq!(text(manifest, &["routes", "answered"]), "model");
    assert_eq!(
        ran(manifest),
        ["search-1", "infinite", "search-2", "model-b"]
    );
    assert!(
        !stages(manifest)
            .iter()
            .any(|stage| stage.starts_with("model-check"))
    );
    assert_eq!(column(manifest, &["model"], "task"), ["goal-0"]);
    assert_eq!(column(manifest, &["model"], "slice"), ["b"]);
    assert_eq!(
        column(manifest, &["model"], "checker"),
        ["not run (--check none)"]
    );
}

/// The steps of a run with the model lane: pass 1 on every worker, then the lane's steps and pass 2.
const LANE_ORDER: [&str; 4] = ["search-1", "infinite", "model-lane", "search-2"];

fn stage_class(manifest: &Object, stage: &str) -> String {
    rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").and_then(Value::as_str) == Some(stage))
        .unwrap_or_else(|| panic!("no stage {stage}"))
        .get("classification")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string()
}

fn after<'a>(command: &'a [String], flag: &str) -> &'a str {
    let at = command.iter().position(|part| part == flag).unwrap();
    &command[at + 1]
}

/// The value of a `--set KEY=VALUE` option of a command, if it has one.
fn setting<'a>(command: &'a [String], key: &str) -> Option<&'a str> {
    let prefix = format!("{key}=");
    command
        .windows(2)
        .filter(|pair| pair[0] == "--set")
        .find_map(|pair| pair[1].strip_prefix(prefix.as_str()))
}

fn passes_named(names: &[(i64, &str)]) -> Vec<(i64, String)> {
    names
        .iter()
        .map(|(pass, status)| (*pass, status.to_string()))
        .collect()
}

#[test]
fn four_search_workers_run_the_model_window_beside_pass_two_in_both_modes() {
    let mut limits = Vec::new();
    for (mode, extra, line) in [
        ("default", vec![], INFINITE_LINE),
        ("casc", vec!["--casc"], CASC_LINE),
    ] {
        let mut fixture = Fixture::new();
        fixture.unsolved("none", "reject");
        // With the split checkers both modes search with the default schedule and its work plan.
        fixture.write_split(GOAL_EXPORTER);
        let mut flags = FOUR_WORKERS.to_vec();
        flags.extend(["--memory-mib", "2048"]);
        flags.extend(extra.iter().copied());
        let run = fixture.invoke("GaveUp", &flags, &format!("run-four-{mode}"));
        let manifest = run.manifest();
        assert_eq!(ran(manifest), LANE_ORDER, "{mode}");
        let mut ran_stages = stages(manifest);
        ran_stages.sort();
        assert_eq!(
            ran_stages,
            [
                "infinite-produce-single",
                "model-find-single-lane",
                "search",
                "search-pass2"
            ],
            "{mode}"
        );
        assert_eq!(
            passes(manifest),
            passes_named(&[(1, "GaveUp"), (2, "GaveUp")])
        );
        // Pass 1 has every worker, the memory and the CPU budget; pass 2 every worker with the last one asleep for
        // the 14 s window, 3/4 of the memory less the margin and the CPU budget less the window.
        let first = stage_command(manifest, "search");
        assert_eq!(after(&first, "--time-limit"), "1");
        assert_eq!(after(&first, "--memory-mib"), "1792");
        assert_eq!(setting(&first, "parallel_workers"), Some("4"));
        assert_eq!(setting(&first, "parallel_cpu_ms"), Some("240000"));
        assert_eq!(setting(&first, "parallel_late_ms"), None);
        let second = stage_command(manifest, "search-pass2");
        assert_eq!(after(&second, "--memory-mib"), "1344", "{mode}");
        assert_eq!(setting(&second, "parallel_workers"), Some("4"));
        assert_eq!(setting(&second, "parallel_cpu_ms"), Some("226000"));
        let late: u64 = setting(&second, "parallel_late_ms")
            .unwrap()
            .parse()
            .unwrap();
        assert!((12_000..=14_000).contains(&late), "{mode} {late}");
        // Work comes from the plan at 60 s, not from the time left or the mode: pass 1 one second per lane at the probe
        // rate, pass 2 the time to the deadline after the nominal start less the unchecked reserve, the late lane the
        // 14 s window less. The checked mode's longer checker reserve comes out of the time limit only.
        use fang_launcher::v8::stages::{SearchPass, pass_units, search_units};
        let reserve = 1.0;
        limits.push(after(&second, "--time-limit").parse::<i64>().unwrap());
        assert_eq!(
            setting(&first, "work_limit"),
            Some(
                pass_units(SearchPass::First, 60.0, "none")
                    .to_string()
                    .as_str()
            )
        );
        assert_eq!(setting(&first, "late_work_limit"), None);
        // Pass 1 has the same time limit in both modes; pass 2 of the checked run paces its slices to the unchecked producer's deadline, 4 s past its own.
        assert_eq!(setting(&first, "pace_extra_ms"), None, "{mode}");
        assert_eq!(
            setting(&second, "pace_extra_ms"),
            (mode == "default").then_some("4000"),
            "{mode}"
        );
        assert_eq!(
            setting(&second, "work_limit"),
            Some(search_units(57.0 - reserve).to_string().as_str()),
            "{mode}"
        );
        assert_eq!(
            setting(&second, "late_work_limit"),
            Some(search_units(43.0 - reserve).to_string().as_str()),
            "{mode}"
        );
        assert_eq!(
            at(manifest, &["model_lane", "search_lanes"]).as_u64(),
            Some(4)
        );
        assert_eq!(
            at(manifest, &["model_lane", "lane_memory_mib"]).as_u64(),
            Some(448)
        );
        let model = stage_command(manifest, "model-find-single-lane");
        assert_eq!(after(&model, "--memory-mib"), "448");
        let seconds: i64 = after(&model, "--seconds").parse().unwrap();
        assert!((12..=14).contains(&seconds), "{mode} {seconds}");
        assert!(!model.iter().any(|part| part.starts_with("parallel")));
        assert_eq!(
            text(manifest, &["infinite_model", "placement"]),
            "lane",
            "{mode}"
        );
        assert_eq!(
            text(manifest, &["infinite_model", "outcome"]),
            "existing-order"
        );
        fixture.write_binaries("slow", "accept");
        fixture.write_infinite("candidate", "accept");
        let started = Instant::now();
        let run = fixture.invoke("Satisfiable", &flags, &format!("run-four-{mode}-infinite"));
        assert!(started.elapsed() < Duration::from_secs(20), "{mode}");
        assert_eq!(run.lines[1], line, "{mode}");
        assert_eq!(text(run.manifest(), &["routes", "answered"]), "infinite");
        assert_eq!(
            text(run.manifest(), &["infinite_model", "outcome"]),
            if mode == "casc" {
                "unchecked"
            } else {
                "accepted"
            }
        );
        assert_eq!(
            passes(run.manifest()),
            passes_named(&[(1, "ResourceOut"), (2, "Stopped")])
        );
    }
    // The same work in both modes; the checked run's producer stops the checker reserve's 4 s earlier.
    let (default, casc) = (limits[0], limits[1]);
    assert!((3..=5).contains(&(casc - default)), "{default} {casc}");
}

#[test]
fn a_lane_model_stops_a_slow_search_and_only_its_checker_decides() {
    for (mode, extra) in [("default", vec![]), ("casc", vec!["--casc"])] {
        let mut fixture = Fixture::new();
        fixture.write_binaries("slow", "accept");
        fixture.write_models("candidate", "accept");
        let mut flags = FOUR_WORKERS.to_vec();
        flags.extend(extra.iter().copied());
        let started = Instant::now();
        let run = fixture.invoke("Satisfiable", &flags, &format!("run-lane-{mode}"));
        assert!(started.elapsed() < Duration::from_secs(20), "{mode}");
        let manifest = run.manifest();
        assert_eq!(text(manifest, &["routes", "answered"]), "model");
        assert_eq!(
            passes(manifest),
            passes_named(&[(1, "ResourceOut"), (2, "Stopped")]),
            "{mode}"
        );
        let ran_stages = stages(manifest);
        assert!(ran_stages.contains(&"model-find-single-lane".to_string()));
        assert_eq!(
            ran_stages.contains(&"model-check-single-lane".to_string()),
            mode == "default"
        );
        if ran_stages.contains(&"search-pass2".to_string()) {
            assert_eq!(stage_class(manifest, "search-pass2"), "Timeout");
        }
        assert_eq!(column(manifest, &["model"], "slice"), ["lane"], "{mode}");
    }
}

#[test]
fn a_search_answer_stops_the_lane_before_the_status() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow-first", "accept");
    fixture.write_models("slow", "accept");
    let started = Instant::now();
    let run = fixture.invoke("Unsatisfiable", &FOUR_WORKERS, "run-search-first");
    assert!(started.elapsed() < Duration::from_secs(20));
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["routes", "answered"]), "search");
    assert_eq!(
        passes(manifest),
        passes_named(&[(1, "ResourceOut"), (2, "Unsatisfiable")])
    );
    assert_eq!(stage_class(manifest, "model-find-single-lane"), "stopped");
    assert_eq!(
        at(manifest, &["compiled_check", "accepted"]).as_bool(),
        Some(true)
    );
}

#[test]
fn a_lane_candidate_the_checker_rejects_is_recorded_and_the_search_resumes() {
    // The model checker rejects; pass 2 is stopped for the candidate, which is recorded and not claimed, and
    // pass 3 answers.
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow-twice", "accept");
    fixture.write_models("candidate", "reject");
    let run = fixture.invoke("Unsatisfiable", &FOUR_WORKERS, "run-rejected-model");
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["routes", "answered"]), "search");
    assert_eq!(
        passes(manifest),
        passes_named(&[(1, "ResourceOut"), (2, "Stopped"), (3, "Unsatisfiable")])
    );
    let rejected = rows(manifest, &["model_lane", "rejected"]);
    assert_eq!(rejected.len(), 1);
    assert_eq!(rejected[0].get("route").unwrap().as_str(), Some("model"));
    assert_eq!(rejected[0].get("status").unwrap().as_str(), Some("Error"));
    assert!(manifest.get("model_check").is_none());
    // The same for an infinite candidate: the lane then goes on with the finite finder.
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow-twice", "accept");
    fixture.write_models("none", "accept");
    fixture.write_infinite("candidate", "reject");
    let run = fixture.invoke("Unsatisfiable", &FOUR_WORKERS, "run-rejected-infinite");
    let manifest = run.manifest();
    let rejected = rows(manifest, &["model_lane", "rejected"]);
    assert_eq!(rejected.len(), 1);
    assert_eq!(rejected[0].get("route").unwrap().as_str(), Some("infinite"));
    assert!(stages(manifest).contains(&"model-find-single-lane".to_string()));
    assert_eq!(text(manifest, &["routes", "answered"]), "search");
}

#[test]
fn the_lane_goes_on_after_the_search_gives_up() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("late", "accept");
    let run = fixture.invoke("Satisfiable", &FOUR_WORKERS, "run-late-model");
    let manifest = run.manifest();
    assert_eq!(
        passes(manifest),
        passes_named(&[(1, "GaveUp"), (2, "GaveUp")])
    );
    assert_eq!(text(manifest, &["routes", "answered"]), "model");
}

#[test]
fn cited_discovery_gets_the_whole_limit_only_under_casc() {
    for (mode, flags, expected) in [
        ("default", COMPILED.to_vec(), false),
        ("casc", vec!["--casc"], true),
    ] {
        let mut fixture = Fixture::new();
        fixture.write_signed("candidate", "one-goal", false);
        let named = fixture.script("signed-single-producer", "exit 64\n", "");
        fixture.section("signed").set("single_producer", named);
        fixture.save();
        let proof = fs::read(fixture.path("certificate.bin")).unwrap();
        let cited = [b"(premises (item 1 1))\n".as_slice(), &proof].concat();
        fs::write(fixture.path("certificate.bin"), &cited).unwrap();
        let run = fixture.invoke("Theorem", &flags, &format!("run-cited-{mode}"));
        let command = stage_command(run.manifest(), "produce-goal-0");
        let flag = command
            .iter()
            .position(|part| part == signed::DISCOVERY_WHOLE_LIMIT);
        assert_eq!(flag.is_some(), expected, "{mode}");
        if let Some(at) = flag {
            assert_eq!(command[at + 1], "--goal");
        }
        assert_eq!(fixture.path("whole-limit.log").exists(), expected);
    }
}

#[test]
fn a_model_task_stopped_by_its_memory_share_gets_slice_b_with_the_whole_memory() {
    // At 12 s the full-memory retry starts after 7.8 s. The lane's model task stopped on its instance size, so the
    // search stops there and model slice B resumes the task at its domain with the whole memory.
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow", "accept");
    fixture.write_models("memory", "accept");
    let mut flags = FOUR_WORKERS.to_vec();
    flags.extend(["--casc", "--wall-seconds", "12"]);
    let run = fixture.invoke("Satisfiable", &flags, "run-memory-bound");
    let manifest = run.manifest();
    assert_eq!(
        passes(manifest),
        passes_named(&[(1, "ResourceOut"), (2, "Stopped")])
    );
    assert_eq!(column(manifest, &["model"], "slice"), ["lane", "b"]);
    assert_eq!(text(manifest, &["routes", "answered"]), "model");
    let lane = stage_command(manifest, "model-find-single-lane");
    assert_eq!(after(&lane, "--memory-mib"), "448");
    let slice_b = stage_command(manifest, "model-find-single-b");
    assert_eq!(after(&slice_b, "--from-domain"), "4");
    assert_eq!(after(&slice_b, "--memory-mib"), "1792");
    let stopped = rows(manifest, &["refutation_passes"])[1]
        .get("seconds")
        .unwrap()
        .as_f64()
        .unwrap();
    assert!(stopped > 5.0, "{stopped}");
}

#[test]
fn two_workers_split_the_cpu_budget_between_the_search_and_the_model_window() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.write_models("none", "accept");
    let flags = ["--search-workers", "2", "--search-cpu-ms", "20000"];
    let run = fixture.invoke("GaveUp", &flags, "run-two-workers");
    let manifest = run.manifest();
    // The window is the smaller of 14/60 of the wall budget and one worker's half of the CPU budget, 10 s; the
    // search's parallel budget is what is left.
    let second = stage_command(manifest, "search-pass2");
    assert_eq!(setting(&second, "parallel_workers"), Some("2"));
    assert_eq!(setting(&second, "parallel_cpu_ms"), Some("10000"));
    let late: u64 = setting(&second, "parallel_late_ms")
        .unwrap()
        .parse()
        .unwrap();
    assert!((8_000..=10_000).contains(&late), "{late}");
    let model = stage_command(manifest, "model-find-single-lane");
    let seconds: i64 = after(&model, "--seconds").parse().unwrap();
    assert!((8..=10).contains(&seconds), "{seconds}");
}

#[test]
fn tstp_output_keeps_the_early_infinite_step() {
    let mut fixture = Fixture::new();
    fixture.unsolved("candidate", "accept");
    fixture.write_exporter("document");
    fixture.write_models("second", "accept");
    let exporter = fixture.script("model-tstp", MODEL_EXPORTER, "match");
    fixture.section("model").set("exporter", exporter);
    fixture.save();
    // The infinite step answers before pass 2: its status, no document, though slice B would find a finite
    // model with one.
    let run = fixture.tstp("run-tstp-infinite-early");
    let manifest = run.manifest();
    assert_eq!(
        run.lines.last().map(String::as_str),
        Some("% SZS status Satisfiable for problem"),
        "{}",
        run.stderr()
    );
    assert_eq!(ran(manifest), ORDER[..3]);
    assert_eq!(text(manifest, &["routes", "answered"]), "infinite");
    assert!(!run.stdout().contains("SZS output start"));
    // Without an infinite model, slice B's finite model keeps its document.
    fixture.write_infinite("none", "reject");
    let run = fixture.tstp("run-tstp-slice-b-model");
    let manifest = run.manifest();
    assert_eq!(
        run.lines.last().map(String::as_str),
        Some("% SZS output end FiniteModel for problem"),
        "{}",
        run.stderr()
    );
    assert_eq!(ran(manifest), ORDER);
    assert_eq!(text(manifest, &["routes", "answered"]), "model");
}

#[test]
fn casc_gives_the_checker_reserves_to_the_producers() {
    for (extra, pass_two, slice_b) in [
        // Compiled: pass 2 keeps the 5 s checker reserve before 46/60 of the budget, and slice B, which starts
        // as soon as pass 2 gives up, the 10 s model reserve before the deadline.
        (vec![], 39..=41, 48..=49),
        // --casc: one second each, for the confirmation and the status output.
        (vec!["--casc"], 43..=45, 57..=58),
    ] {
        let mut fixture = Fixture::new();
        fixture.unsolved("none", "reject");
        let started = Instant::now();
        let run = fixture.invoke("GaveUp", &extra, "run-casc-reserves");
        assert!(started.elapsed() < Duration::from_secs(60));
        let manifest = run.manifest();
        assert_eq!(ran(manifest), ORDER);
        let processes = rows(manifest, &["processes"]);
        let second = time_limit(&processes[3]);
        assert!(pass_two.contains(&second), "{extra:?} pass 2 {second}");
        let calls = fixture.model_calls();
        let seconds: i64 = calls[1].split_whitespace().nth(2).unwrap().parse().unwrap();
        assert!(slice_b.contains(&seconds), "{extra:?} slice B {calls:?}");
        // Pass 1's producer keeps its one-second limit in both modes.
        assert_eq!(time_limit(&processes[0]), 1);
    }
}

#[test]
fn the_default_infinite_slice_is_at_least_one_second() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    for (wall, slice) in [("15", 1.0), ("20", 1.0)] {
        let run = fixture.invoke(
            "GaveUp",
            &["--wall-seconds", wall],
            &format!("run-infinite-slice-{wall}"),
        );
        assert_eq!(
            at(run.manifest(), &["infinite_model", "requested_seconds"]).as_f64(),
            Some(slice),
            "{wall}"
        );
    }
}

/// The completion producer: a certificate or a listed refusal by mode; it records its slice and checker cap.
const UEQ_PRODUCER: &str = r#"[ "$1" = --seconds ] || exit 64
seconds=$2
[ "$3" = --checker-work ] || exit 64
cap=$4
shift 4
kind=${1#--}
echo "$kind $seconds $cap" >> "$D/ueq-calls.log"
if [ "$mode" = none ]; then echo 'no-certificate: Unorientable; result unknown' >&2; exit 2; fi
printf 'fang-ueq-completion 1\ntask %s\nend\n' "$kind"
echo 'candidate-ueq-completion: unchecked rules=1 symbols=1' >&2
"#;

/// The completion checker: the acceptance line of its task, a rejection, or its resource refusal.
const UEQ_CHECKER: &str = r#"trusted=' (native checker; compiler/runtime trusted)'
kind=${1#--}
echo "$*" >> "$D/ueq-check.log"
case $mode in
  reject) echo 'completion-rejection: goal' >&2; exit 1;;
  resource) echo 'resource.ueq.work' >&2; exit 4;;
esac
if [ $kind = goal ]; then
  case $2 in 1) item='1 0';; *) item='0 1';; esac
  echo "accepted-ueq-countermodel-goal $2 item $item work 5$trusted"
else
  echo "accepted-ueq-completion-$kind work 5$trusted"
fi
"#;

const COMPLETION_LINE: &str = "% fang: checked by the compiled Lean completion checker (default mode; compiler and runtime trusted)";

impl Fixture {
    fn write_ueq(&mut self, producer: &str, checker: &str) {
        let _ = fs::remove_file(self.path("ueq-calls.log"));
        let _ = fs::remove_file(self.path("ueq-check.log"));
        let producer = self.script("ueq-producer", UEQ_PRODUCER, producer);
        let checker = self.script("ueq-checker", UEQ_CHECKER, checker);
        let section = self.section("ueq_completion");
        section.set("producer", producer);
        section.set("checker", checker);
        self.save();
    }
}

#[test]
fn completion_section_passes_the_capability_schema_and_loads() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    fixture.write_ueq("none", "reject");
    assert!(capability::check_fields(&fixture.config).is_ok());
    assert!(capability::Capability::load(&fixture.capability).is_ok());
    for broken in [&["producer"][..], &["producer", "checker", "exporter"][..]] {
        let mut config = fixture.config.clone();
        let mut section = Object::new();
        for name in broken {
            section.set(
                *name,
                at(&fixture.config, &["ueq_completion", "producer"]).clone(),
            );
        }
        config.set("ueq_completion", Value::Object(section));
        assert!(capability::check_fields(&config).is_err(), "{broken:?}");
    }
}

#[test]
fn completion_step_runs_after_the_infinite_step_with_the_checker_cap() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    fixture.write_ueq("none", "reject");
    let run = fixture.invoke("GaveUp", &[], "run-ueq-order");
    let manifest = run.manifest();
    assert_eq!(
        stages(manifest),
        [
            "search",
            "model-find-single-a",
            "infinite-produce-single",
            "ueq-produce-single",
            "search-pass2",
            "model-find-single-b",
        ]
    );
    assert_eq!(
        ran(manifest),
        [
            "search-1", "model-a", "infinite", "ueq", "search-2", "model-b"
        ]
    );
    assert_eq!(
        text(manifest, &["ueq_completion", "outcome"]),
        "existing-order"
    );
    let calls = fixture.log("ueq-calls.log");
    assert_eq!(calls.len(), 1);
    assert!(
        calls[0].starts_with("single ") && calls[0].ends_with(" 10354878"),
        "{}",
        calls[0]
    );
    assert!(fixture.log("ueq-check.log").is_empty());
    assert!(verified(manifest).contains(&fixture.named("ueq-producer")));
    assert!(!verified(manifest).contains(&fixture.named("ueq-checker")));
}

#[test]
fn default_mode_reports_a_checked_completion() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    fixture.write_ueq("candidate", "accept");
    let run = fixture.invoke("Satisfiable", &[], "run-ueq-accepted");
    let manifest = run.manifest();
    assert_eq!(run.lines[1], COMPLETION_LINE);
    assert_eq!(text(manifest, &["ueq_completion", "outcome"]), "accepted");
    assert_eq!(text(manifest, &["routes", "answered"]), "ueq");
    assert_eq!(at(manifest, &["routes", "checked"]).as_bool(), Some(true));
    assert!(verified(manifest).contains(&fixture.named("ueq-checker")));
    assert!(!stages(manifest).contains(&"search-pass2".to_string()));
}

#[test]
fn completion_checker_out_of_work_hands_the_budget_on() {
    let mut fixture = Fixture::new();
    fixture.unsolved("none", "reject");
    fixture.write_ueq("candidate", "resource");
    let run = fixture.invoke("GaveUp", &[], "run-ueq-resource");
    let manifest = run.manifest();
    assert_eq!(
        text(manifest, &["ueq_completion", "outcome"]),
        "existing-order"
    );
    assert!(stages(manifest).contains(&"ueq-check-single".to_string()));
    assert!(stages(manifest).contains(&"search-pass2".to_string()));
    assert!(stages(manifest).contains(&"model-find-single-b".to_string()));
    // A rejection, unlike running out of work, is an error.
    fixture.write_ueq("candidate", "reject");
    let run = fixture.invoke("Error", &[], "run-ueq-rejected");
    assert_eq!(
        text(run.manifest(), &["ueq_completion", "outcome"]),
        "error"
    );
}

#[test]
fn a_refused_command_line_states_its_reason_and_its_problem() {
    let fixture = Fixture::new();
    let flags = ["--search-workers", "1", "--search-cpu-ms", "1000"];
    let run = fixture.invoke("Error", &flags, "run-refused");
    assert!(
        run.stderr().contains(
            "fang: invalid command arguments: search-cpu-ms requires search-workers above 1"
        ),
        "{}",
        run.stderr()
    );
    // A command line that does not parse keeps the placeholder name.
    let output = fixture.command(&fixture.input, "run-unparsed", &["--bogus"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("% SZS status Error for fang_unavailable"),
        "{stdout}"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("fang: invalid command arguments: unrecognized arguments: --bogus")
    );
}

#[test]
fn a_closed_stderr_still_leaves_the_refusal_status_line() {
    let fixture = Fixture::new();
    let mut child = Command::new(launcher())
        .arg(&fixture.input)
        .arg("--capability")
        .arg(&fixture.capability)
        .arg("--artifacts")
        .arg(fixture.path("run-closed-stderr"))
        .args(["--search-workers", "1", "--search-cpu-ms", "1000"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // Writing the reason now fails with a broken pipe.
    drop(child.stderr.take());
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(exit_code("Error") as i32));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.ends_with("% SZS status Error for problem\n"),
        "{stdout}"
    );
}

#[test]
fn a_control_character_in_the_input_name_cannot_add_an_output_line() {
    let fixture = Fixture::new();
    let odd = fixture.path("pro\nblem.p");
    fs::copy(&fixture.input, &odd).unwrap();
    let accepted = fixture.command(&odd, "run-odd-name", &[]);
    let stdout = String::from_utf8_lossy(&accepted.stdout);
    assert!(
        stdout.ends_with("% SZS status Unsatisfiable for pro_blem\n"),
        "{stdout}"
    );
    assert!(stdout.lines().all(|line| line.starts_with('%')), "{stdout}");
    let flags = ["--search-workers", "1", "--search-cpu-ms", "1000"];
    let refused = fixture.command(&odd, "run-odd-refused", &flags);
    let stdout = String::from_utf8_lossy(&refused.stdout);
    assert!(
        stdout.ends_with("% SZS status Error for pro_blem\n"),
        "{stdout}"
    );
    assert!(stdout.lines().all(|line| line.starts_with('%')), "{stdout}");
}

#[test]
fn every_refusal_before_the_run_directory_states_its_reason_on_stderr() {
    let mut fixture = Fixture::new();
    // The artifacts directory exists already.
    fs::create_dir(fixture.path("run-exists")).unwrap();
    let run = fixture.invoke("Error", &[], "run-exists");
    assert!(
        run.stderr()
            .contains("fang: adapter input, installation or I/O failure: [Errno 17] File exists"),
        "{}",
        run.stderr()
    );
    // A requested feature the mode refuses.
    fixture.write_exporter("document");
    let run = fixture.invoke(
        "Inappropriate",
        &["--casc", "--output", "tstp"],
        "run-casc-tstp",
    );
    assert!(
        run.stderr()
            .contains(&format!("fang: {}", fang_launcher::v8::run::NONE_TSTP)),
        "{}",
        run.stderr()
    );
    assert!(!fixture.path("run-casc-tstp").exists());
    // Kernel replay below its minimum limits.
    let run = fixture.invoke("Inappropriate", &["--check", "kernel"], "run-kernel-low");
    assert!(
        run.stderr().contains("fang: --check kernel needs at least"),
        "{}",
        run.stderr()
    );
    // A run that gets its directory leaves stderr to its record.
    let run = fixture.invoke("Unsatisfiable", &[], "run-plain");
    assert!(!run.stderr().contains("fang: "), "{}", run.stderr());
}

/// The `fang:` lines a run wrote on stderr.
fn stated(stderr: &str) -> Vec<&str> {
    stderr
        .lines()
        .filter(|line| line.starts_with("fang: "))
        .collect()
}

#[test]
fn each_refusal_states_its_reason_exactly_once() {
    let mut fixture = Fixture::new();
    let flags = ["--search-workers", "1", "--search-cpu-ms", "1000"];
    let run = fixture.invoke("Error", &flags, "run-once-cli");
    assert_eq!(
        stated(&run.stderr()),
        ["fang: invalid command arguments: search-cpu-ms requires search-workers above 1"]
    );
    let output = fixture.command(&fixture.input, "run-once-bogus", &["--bogus"]);
    assert_eq!(
        stated(&String::from_utf8_lossy(&output.stderr)),
        ["fang: invalid command arguments: unrecognized arguments: --bogus"]
    );
    fs::create_dir(fixture.path("run-once-exists")).unwrap();
    let run = fixture.invoke("Error", &[], "run-once-exists");
    assert_eq!(stated(&run.stderr()).len(), 1, "{}", run.stderr());
    fixture.write_exporter("document");
    let run = fixture.invoke(
        "Inappropriate",
        &["--casc", "--output", "tstp"],
        "run-once-casc",
    );
    assert_eq!(stated(&run.stderr()).len(), 1, "{}", run.stderr());
}

// The independent review's adversarial cases (B-M1, B-M2), adapted to the fixed behaviour.

/// Live processes whose command line contains `pattern` (zombies have an empty command line).
fn alive_with(pattern: &str) -> Vec<i32> {
    let mut found = Vec::new();
    for entry in fs::read_dir("/proc").unwrap().flatten() {
        let Some(pid) = entry
            .file_name()
            .to_str()
            .and_then(|name| name.parse::<i32>().ok())
        else {
            continue;
        };
        let Ok(bytes) = fs::read(format!("/proc/{pid}/cmdline")) else {
            continue;
        };
        if String::from_utf8_lossy(&bytes)
            .replace('\0', " ")
            .contains(pattern)
        {
            found.push(pid);
        }
    }
    found
}

fn kill_all(pids: &[i32]) {
    for pid in pids {
        let _ = Command::new("/bin/kill")
            .args(["-s", "KILL", "--", &pid.to_string()])
            .status();
    }
}

/// A model finder that first leaves a double-forked orphan, then behaves as MODEL_FIND in its mode.
fn orphaning_finder(delay: &str, marker: &str) -> String {
    format!("sleep {delay}\n(sleep {marker} >/dev/null 2>&1 </dev/null &)\n{MODEL_FIND}")
}

impl Fixture {
    fn models_with_finder(&mut self, find_body: &str, find_mode: &str, check: &str) {
        let producer = self.script("model-find", find_body, find_mode);
        let checker = self.script("model-check", MODEL_CHECK, check);
        let mut model = Object::new();
        model.set("producer", producer);
        model.set("checker", checker);
        self.config.set("model", Value::Object(model));
        self.save();
    }
}

#[test]
fn a_checker_rejection_during_a_lane_stop_keeps_its_error() {
    // The lane's candidate arrives while the search's checker runs, and the checker then rejects the search's
    // certificate: the run ends with the rejection, as in the sequential order, and the model is not claimed.
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow-first", "accept");
    let checker = fixture.script(
        "checker",
        "sleep 3\necho 'logical-rejection: Fang.Equality.TraceError.inputIndex 0' >&2\nexit 1\n",
        "slow-reject",
    );
    fixture.config.set("checker", checker);
    fixture.save();
    fixture.write_models("late", "accept");
    let run = fixture.invoke("Error", &FOUR_WORKERS, "run-masked-rejection");
    let manifest = run.manifest();
    assert_eq!(
        passes(manifest),
        passes_named(&[(1, "ResourceOut"), (2, "Error")])
    );
    assert_eq!(
        at(manifest, &["compiled_check", "accepted"]).as_bool(),
        Some(false)
    );
    assert!(manifest.get("model_check").is_none());
    assert!(matches!(at(manifest, &["routes", "answered"]), Value::Null));
}

#[test]
fn a_lane_orphan_does_not_outlive_the_run() {
    let marker = "47.2511";
    kill_all(&alive_with(&format!("sleep {marker}")));
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    fixture.models_with_finder(&orphaning_finder("1", marker), "none", "accept");
    fixture.invoke("GaveUp", &FOUR_WORKERS, "run-lane-orphan");
    std::thread::sleep(Duration::from_millis(300));
    let left = alive_with(&format!("sleep {marker}"));
    kill_all(&left);
    assert!(left.is_empty(), "an orphan of the lane survived: {left:?}");
}

#[test]
fn a_lane_orphan_during_the_search_leaves_the_search_outcome() {
    let marker = "47.2512";
    kill_all(&alive_with(&format!("sleep {marker}")));
    let mut fixture = Fixture::new();
    fixture.write_binaries("unknown", "accept");
    let engine = fixture.script("engine", &format!("sleep 2\n{ENGINE}"), "unknown");
    fixture.config.set("engine", engine);
    fixture.save();
    fixture.models_with_finder(&orphaning_finder("0", marker), "none", "accept");
    fixture.invoke("GaveUp", &FOUR_WORKERS, "run-lane-orphan-search");
    std::thread::sleep(Duration::from_millis(300));
    let left = alive_with(&format!("sleep {marker}"));
    kill_all(&left);
    assert!(left.is_empty(), "an orphan of the lane survived: {left:?}");
}

#[test]
fn killing_the_command_kills_the_lane_group_and_the_search() {
    let marker = "47.2513";
    kill_all(&alive_with(&format!("sleep {marker}")));
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow", "accept");
    let body = format!(
        "(sleep {marker} >/dev/null 2>&1 </dev/null &)\nsleep {marker} &\nwait\n{MODEL_FIND}"
    );
    fixture.models_with_finder(&body, "none", "accept");
    let mut child = Command::new(launcher())
        .arg(&fixture.input)
        .arg("--capability")
        .arg(&fixture.capability)
        .arg("--artifacts")
        .arg(fixture.path("run-kill-lane"))
        .args(FOUR_WORKERS)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let limit = Instant::now() + Duration::from_secs(15);
    while alive_with(&format!("sleep {marker}")).len() < 2 {
        assert!(Instant::now() < limit, "the lane never started");
        std::thread::sleep(Duration::from_millis(50));
    }
    let _ = Command::new("/bin/kill")
        .args(["-s", "KILL", "--", &child.id().to_string()])
        .status();
    let _ = child.wait();
    std::thread::sleep(Duration::from_millis(500));
    let left = alive_with(&format!("sleep {marker}"));
    let engines = alive_with(&fixture.named("engine"));
    kill_all(&left);
    kill_all(&engines);
    assert!(left.is_empty(), "the lane survived: {left:?}");
    assert!(engines.is_empty(), "the search survived: {engines:?}");
}

#[test]
fn a_lane_check_that_does_not_end_is_cut_at_the_model_reserve_and_the_search_resumes() {
    // The lane's candidate stops pass 2, its checker does not end, and the check is cut after the model reserve: the
    // candidate is recorded and not claimed, and pass 3 answers. The record shows the cut, so no wall-clock bound
    // on the whole run is needed: the fake checker sleeps 30 s, and its stage ends near the 11 s cap.
    let mut fixture = Fixture::new();
    fixture.write_binaries("slow-twice", "accept");
    fixture.write_models("candidate", "slow");
    let run = fixture.invoke("Unsatisfiable", &FOUR_WORKERS, "run-slow-check");
    let manifest = run.manifest();
    let check = rows(manifest, &["processes"])
        .iter()
        .find(|row| row.get("stage").and_then(Value::as_str) == Some("model-check-single-lane"))
        .expect("the lane candidate's check ran");
    assert_eq!(
        check.get("classification").and_then(Value::as_str),
        Some("Timeout")
    );
    let elapsed = check
        .get("elapsed_seconds")
        .and_then(Value::as_f64)
        .unwrap();
    assert!((5.0..25.0).contains(&elapsed), "{elapsed}");
    assert_eq!(
        passes(manifest),
        passes_named(&[(1, "ResourceOut"), (2, "Stopped"), (3, "Unsatisfiable")])
    );
    let rejected = rows(manifest, &["model_lane", "rejected"]);
    assert_eq!(rejected.len(), 1);
    assert_eq!(rejected[0].get("route").unwrap().as_str(), Some("model"));
    assert_eq!(rejected[0].get("status").unwrap().as_str(), Some("Timeout"));
    assert_eq!(text(manifest, &["routes", "answered"]), "search");
}

impl Fixture {
    /// Declare that the signed producers take the first call, as the installer does.
    fn first_call(&mut self) {
        self.config
            .set("first_call", fang_launcher::capability::FIRST_CALL);
        self.save();
    }

    fn first_calls(&self) -> Vec<String> {
        fs::read_to_string(self.path("first-calls.log"))
            .map(|text| text.lines().map(str::to_string).collect())
            .unwrap_or_default()
    }
}

/// A signed fixture with model stages, the EPR step and the first call.
fn first_fixture(producer: &str, checker: &str, single: bool, epr: &str) -> Fixture {
    let mut fixture = Fixture::new();
    fixture.write_signed(producer, checker, single);
    fixture.write_models("none", "accept");
    fixture.write_epr(epr, "accept");
    fixture.first_call();
    fixture
}

#[test]
fn first_call_lists_classifies_and_searches_in_one_process_under_casc() {
    let fixture = first_fixture("candidate", "one-goal", true, "not-epr");
    let run = fixture.invoke("Theorem", &["--casc"], "run-first");
    let manifest = run.manifest();
    assert_eq!(stages(manifest), ["produce-first"]);
    assert_eq!(fixture.first_calls().len(), 1);
    assert!(fixture.first_calls()[0].starts_with("first yes base problem.p "));
    // The classification is the EPR producer's own, called once for the one task, and its record says who made it.
    assert_eq!(fixture.epr_calls(), ["yes goal-0 "]);
    let classified = rows(manifest, &["epr", "classified"]);
    assert_eq!(classified.len(), 1);
    assert_eq!(
        text(classified[0].as_object().unwrap(), &["by"]),
        "first producer call"
    );
    assert_eq!(text(manifest, &["epr", "outcome"]), "existing-order");
    assert_eq!(
        at(manifest, &["signed", "listing"]),
        &Value::Array(vec![Value::Array(vec![
            Value::from(0u64),
            Value::from(1u64)
        ])])
    );
    assert_eq!(passes(manifest), [(1, "Theorem".to_string())]);
    assert_eq!(rows(manifest, &["signed", "tasks"]).len(), 1);
    assert!(fs::read(fixture.path("run-first/proof-goal-0.fang")).is_ok());
}

#[test]
fn first_call_stops_on_epr_input_and_the_epr_step_produces() {
    let fixture = first_fixture("candidate", "one-goal", true, "proof");
    let run = fixture.invoke("Theorem", &["--casc"], "run-first-epr");
    let manifest = run.manifest();
    assert_eq!(stages(manifest), ["produce-first", "epr-produce-goal-0"]);
    assert_eq!(text(manifest, &["epr", "outcome"]), "result");
    let calls = fixture.epr_calls();
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0], "yes goal-0 ");
    assert!(calls[1].starts_with("no goal-0 "));
    // Compiled mode: the checker lists the goals, the first call classifies, the EPR checker accepts.
    let run = fixture.invoke("Theorem", &COMPILED, "run-first-epr-compiled");
    assert_eq!(
        stages(run.manifest()),
        [
            "goals",
            "produce-first",
            "epr-produce-goal-0",
            "epr-check-goal-0"
        ]
    );
}

#[test]
fn first_call_covers_the_first_task_and_later_tasks_run_as_before() {
    let fixture = first_fixture("candidate", "two-goals", false, "not-epr");
    let run = fixture.invoke("Theorem", &["--casc"], "run-first-two");
    assert_eq!(stages(run.manifest()), ["produce-first", "produce-goal-1"]);
    let run = fixture.invoke("Theorem", &COMPILED, "run-first-two-compiled");
    assert_eq!(
        stages(run.manifest()),
        [
            "goals",
            "produce-first",
            "check-goal-0",
            "produce-goal-1",
            "check-goal-1"
        ]
    );
}

#[test]
fn first_call_pass_one_timeout_goes_on_to_pass_two() {
    let fixture = first_fixture("time-first", "one-goal", true, "not-epr");
    let run = fixture.invoke("Theorem", &["--casc"], "run-first-time");
    let manifest = run.manifest();
    assert_eq!(stages(manifest)[0], "produce-first");
    assert!(stages(manifest).contains(&"produce-goal-0-pass2".to_string()));
    assert_eq!(passes(manifest)[0], (1, "ResourceOut".to_string()));
}

#[test]
fn first_call_listing_refusal_gives_the_listing_stage_status() {
    let mut fixture = first_fixture("too-deep", "one-goal", true, "not-epr");
    let first = fixture.invoke("ResourceOut", &["--casc"], "run-first-deep");
    assert_eq!(stages(first.manifest()), ["produce-first"]);
    fixture.config.remove("first_call");
    fixture.save();
    let staged = fixture.invoke("ResourceOut", &["--casc"], "run-staged-deep");
    assert_eq!(stages(staged.manifest())[0], "goals");
    assert_eq!(
        text(first.manifest(), &["reason"]),
        text(staged.manifest(), &["reason"])
    );
}

#[test]
fn first_call_contract_errors_end_the_run() {
    let fixture = first_fixture("bad-envelope", "one-goal", true, "not-epr");
    let run = fixture.invoke("Error", &["--casc"], "run-first-bad");
    assert!(text(run.manifest(), &["reason"]).contains("envelope"));
    // Compiled mode: a producer listing that differs from the checker's is an error.
    let fixture = first_fixture("candidate", "one-goal", true, "not-epr");
    fs::write(fixture.path("unchecked-goals.txt"), "goals 0\n").unwrap();
    let run = fixture.invoke("Error", &COMPILED, "run-first-differs");
    assert!(text(run.manifest(), &["reason"]).contains("listed other conjectures"));
}

#[test]
fn first_call_task_output_keeps_the_certificate_limit() {
    let fixture = first_fixture("candidate", "one-goal", true, "not-epr");
    let cap = fs::read(fixture.path("certificate.bin"))
        .unwrap()
        .len()
        .to_string();
    let run = fixture.invoke(
        "ResourceOut",
        &["--casc", "--max-certificate-bytes", &cap],
        "run-first-capped",
    );
    let manifest = run.manifest();
    assert_eq!(stages(manifest)[0], "produce-first");
    assert_eq!(passes(manifest)[0], (1, "ResourceOut".to_string()));
}

#[test]
fn identity_record_verifies_settled_binaries_without_hashing() {
    let fixture = Fixture::new();
    // Entries are written only for files whose ctime is two seconds older than their hash.
    std::thread::sleep(std::time::Duration::from_millis(2200));
    let first = fixture.invoke("Unsatisfiable", &COMPILED, "run-record-1");
    assert!(rows(first.manifest(), &["verified_by_identity"]).is_empty());
    let record = fixture.capability.with_file_name("v8-identity-record.json");
    assert!(record.is_file());
    let second = fixture.invoke("Unsatisfiable", &COMPILED, "run-record-2");
    let by_identity: Vec<String> = rows(second.manifest(), &["verified_by_identity"])
        .iter()
        .map(|row| row.as_str().unwrap().to_string())
        .collect();
    assert!(by_identity.contains(&fixture.named("engine")));
    assert!(by_identity.contains(&fixture.named("checker")));
    assert_eq!(verified(second.manifest()), verified(first.manifest()));
    // A changed binary is hashed again: the same bytes pass, other bytes are refused.
    let checker = fixture.path("checker");
    let bytes = fs::read(&checker).unwrap();
    fs::write(&checker, &bytes).unwrap();
    let third = fixture.invoke("Unsatisfiable", &COMPILED, "run-record-3");
    assert!(
        !rows(third.manifest(), &["verified_by_identity"])
            .iter()
            .any(|row| row.as_str() == Some(fixture.named("checker").as_str()))
    );
    fs::write(&checker, [bytes.as_slice(), b"\n"].concat()).unwrap();
    let refused = fixture.invoke("Error", &COMPILED, "run-record-4");
    assert!(text(refused.manifest(), &["reason"]).contains("Pinned version-8 dependency changed"));
}

#[test]
fn casc_in_process_runs_the_producers_as_threads_without_children_or_snapshots() {
    let mut fixture = first_fixture("candidate", "one-goal", true, "not-epr");
    fixture.config.set(
        "casc_in_process",
        fang_launcher::v8::inproc::CASC_IN_PROCESS,
    );
    fixture.save();
    let run = fixture.invoke("Theorem", &["--casc"], "run-inproc");
    let manifest = run.manifest();
    assert_eq!(stages(manifest)[0], "produce-first");
    for row in rows(manifest, &["processes"]) {
        assert_eq!(
            row.get("stdout").and_then(Value::as_str),
            Some("in process")
        );
    }
    // The installed producer files never ran: the launcher carries their code.
    assert!(fixture.first_calls().is_empty());
    assert!(fixture.epr_calls().is_empty());
    assert_eq!(
        text(manifest, &["producers"]),
        "in process (single-process --casc)"
    );
    // No snapshot or stage directory: only the run record and the producers' statistics records.
    let names: Vec<String> = fs::read_dir(fixture.path("run-inproc"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert!(
        names
            .iter()
            .all(|name| name == "manifest.json" || name.ends_with("-stats.json")),
        "{names:?}"
    );
}

#[test]
fn casc_in_process_single_route_checks_its_sealed_input_in_memory() {
    // Axiom-only and not EPR: the single route's engine, in process.
    let mut fixture = Fixture::new();
    fixture.set_source(b"cnf(a,axiom,p(f(X))). cnf(b,axiom,~p(f(c))).");
    fixture.write_models("none", "accept");
    fixture.write_epr("not-epr", "accept");
    fixture.config.set(
        "casc_in_process",
        fang_launcher::v8::inproc::CASC_IN_PROCESS,
    );
    fixture.save();
    let run = fixture.invoke("Unsatisfiable", &["--casc"], "run-inproc-single");
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["path"]), "single");
    assert!(fixture.epr_calls().is_empty());
    for row in rows(manifest, &["processes"]) {
        assert_eq!(
            row.get("stdout").and_then(Value::as_str),
            Some("in process")
        );
    }
}

#[test]
fn a_saturation_claim_is_reported_only_unchecked_and_never_for_assumptions() {
    let mut fixture = Fixture::new();
    fixture.write_binaries("saturated", "accept");
    let run = fixture.invoke("Satisfiable", &["--check", "none"], "run-saturated-none");
    let manifest = run.manifest();
    assert_eq!(text(manifest, &["unchecked", "route"]), "saturation");
    assert_eq!(text(manifest, &["producer_outcome"]), "saturated");
    assert!(!fixture.path("run-saturated-none/checker").exists());
    // A checked run has no checker for the claim: the search gives up.
    let checked = fixture.invoke("GaveUp", &COMPILED, "run-saturated-checked");
    assert_eq!(text(checked.manifest(), &["producer_outcome"]), "saturated");
    assert!(checked.manifest().get("unchecked").is_none());
    // A goal task is the axioms and that negated conjecture: CounterSatisfiable.
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "saturated",
        "one-goal",
        &[("problem.p", b"fof(a,axiom,p). fof(g,conjecture,q).")],
    );
    let goal = fixture.invoke("CounterSatisfiable", &["--casc"], "run-saturated-goal");
    assert_eq!(text(goal.manifest(), &["unchecked", "route"]), "saturation");
    // Assumption roles get no claim in any mode.
    let mut fixture = Fixture::new();
    fixture.write_signed_files(
        "saturated",
        "one-goal",
        &[("problem.p", b"fof(a,assumption,p). fof(g,conjecture,q).")],
    );
    let assumed = fixture.invoke("GaveUp", &["--casc"], "run-saturated-assumption");
    assert_eq!(text(assumed.manifest(), &["producer_outcome"]), "saturated");
    assert!(assumed.manifest().get("unchecked").is_none());
}

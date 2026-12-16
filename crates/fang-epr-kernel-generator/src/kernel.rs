/// One module per input for kernel mode: the stage modules of a chain, concatenated
/// in order, with the imports of every stage hoisted to the top and the imports
/// between the chain's own modules dropped. Each stage body keeps its own namespace
/// block, so its options and opens stay scoped as in the separate modules.
pub(crate) fn merge(stages: &[String]) -> String {
    let mut imports: Vec<String> = Vec::new();
    let mut bodies = String::new();
    for text in stages {
        let mut lines = text.lines().peekable();
        let mut leading = String::new();
        while let Some(line) = lines.peek() {
            let trimmed = line.trim();
            if let Some(module) = trimmed.strip_prefix("import ") {
                let module = module.trim();
                if !module.starts_with("Generated") && !imports.iter().any(|known| known == module)
                {
                    imports.push(module.to_owned());
                }
            } else if trimmed.starts_with("--") {
                leading.push_str(line);
                leading.push('\n');
            } else if !trimmed.is_empty() {
                break;
            }
            lines.next();
        }
        bodies.push('\n');
        bodies.push_str(&leading);
        for line in lines {
            bodies.push_str(line);
            bodies.push('\n');
        }
    }
    let mut out = String::new();
    for module in imports {
        out.push_str("import ");
        out.push_str(&module);
        out.push('\n');
    }
    out.push_str(&bodies);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imports_are_hoisted_and_chain_imports_dropped() {
        let first = "-- note\nimport A\nimport B\n\nnamespace N\ndef x := 1\nend N\n".to_owned();
        let second =
            "import GeneratedFirst\nimport B\nimport C\n\nnamespace N\ndef y := x\nend N\n"
                .to_owned();
        assert_eq!(
            merge(&[first, second]),
            "import A\nimport B\nimport C\n\n-- note\nnamespace N\ndef x := 1\nend N\n\nnamespace N\ndef y := x\nend N\n"
        );
    }
}

# Independent Multi-Kernel Verification Report — JSP-000679

## Summary

At immutable Proof Commit A **`60a15dfa248a29a99a96e6a0ed9124701a04c3b1`** (`https://github.com/haoruilee/jsp-000679-lean`, immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000679-lean/releases/tag/v1.0.0-proof)), the exported transitive proof cone for `verification.SemanticBridge` (covering all 4 target and pure-`Mathlib` bridge theorems) was independently typechecked and accepted by **three distinct Lean 4 kernels** under the three standard Lean axioms `["propext", "Classical.choice", "Quot.sound"]` only:

1. **Lean 4 kernel (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)**: clean build + `lake env lean --trust=0 -DwarningAsError=true` (5/5 authored non-Challenge files) + per-leaf `lake env leanchecker` (4/4 leaf modules) + single-module `Environment.replay` (`trustLevel := 0`) on `JSP000679` + `skills/lean-verify/scripts/audit.py` (`exit 0`, `standard_axioms_only`, `inputs_stable = true`).
2. **`con-ron --verified`** (independent formally verified Rust kernel, invoked with `--verified --jobs=8`): **`con-ron: accepted 73507 declarations (--verified)`** (`exit 0`, `24.950s`).
3. **`nanoda_bin`** (independent Rust kernel with `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `nat_extension: true`, `string_extension: true`): **`Checked 76100 declarations with no typechecker errors, 1 pretty printer errors: ["Unable to print axioms"]`** (`exit 0`, `38.443s`).

Additionally, `lake comparator --inadvisably-no-sandbox` (checking `Challenge.lean` against `Solution.lean` via `comparator.json`) reported:
`nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!`.

## Audited Target Declarations

All 4 target declarations were verified present as `thm` records in the exported NDJSON:

- `Erdos823.erdos_823`
- `JSP000679.erdos_823_main`
- `JSP000679.exists_two_primes_linear_sub_one`
- `JSP000679Bridge.erdos_823_unfolded`

## Export Provenance & Scan

- **Proof Commit A**: `60a15dfa248a29a99a96e6a0ed9124701a04c3b1`
- **Exporter**: `lean4export 3.1.0` (`format 3.1.0`, `lean 4.36.0`, githash `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export command**:
  ```bash
  lake env leanexport verification.SemanticBridge -- \
    Erdos823.erdos_823 \
    JSP000679.exists_two_primes_linear_sub_one \
    JSP000679.erdos_823_main \
    JSP000679Bridge.erdos_823_unfolded \
    > /tmp/JSP-000679.ndjson
  ```
- **Export elapsed**: `17.670s` (deterministic across 3 independent runs)
- **Export size**: `608544604` bytes (`580.4 MiB`), `11324462` lines
- **Export SHA-256**: `a8f7f193957606e742f26827c736c8bb79ad63b64486de1e6ea35abd6eea07ed`
- **NDJSON declaration summary**: `73511` total (`inductive: 1238`, `def: 13759`, `thm: 58505`, `axiom: 3`, `quot: 4`, `opaque: 2`)
- **NDJSON axioms (resolved via `in` name table)**: `['Classical.choice', 'Quot.sound', 'propext']` (strictly standard; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
- **Verification date**: `2026-12-23` (UTC)

*(The temporary `/tmp/JSP-000679.ndjson` export was deleted immediately after verification.)*

## Kernel Outputs

### `con-ron --verified`
```bash
con-ron --verified --jobs=8 /tmp/JSP-000679.ndjson
```
Output (`exit 0`, `24.950s`):
```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 73507 declarations (--verified)
```

*(Note: `73511 - 4 = 73507`; the 4 `quot` records are built-in quotient declarations.)*

### `nanoda_bin`
```bash
nanoda_bin /tmp/nanoda_679_config.json
```
Config:
```json
{
  "export_file_path": "/tmp/JSP-000679.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
```
Output (`exit 0`, `38.443s`):
```text
Checked 76100 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```

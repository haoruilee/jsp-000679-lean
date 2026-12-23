# Pre-Submission `lean-verify` Report — JSP-000679 (Erdős Problem #823)

## Verdict

**Verification passed.**

At immutable Proof Commit A **`60a15dfa248a29a99a96e6a0ed9124701a04c3b1`** (`https://github.com/haoruilee/jsp-000679-lean`, PR #1 server-signed merge `69801aaf6f8c06abf9d9f2dda7e478f82f281bfd`, immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000679-lean/releases/tag/v1.0.0-proof)), this clean-room Lean 4 (`leanprover/lean4:v4.36.0`) formalization unconditionally proves **JSP-000679** ([Erdős Problem #823](https://www.erdosproblems.com/823)):

> For every real number $\alpha \ge 1$, there exist sequences of positive integers $n_k, m_k$ such that $\sigma(n_k) = \sigma(m_k)$ for all $k$ and $n_k / m_k \to \alpha$ as $k \to \infty$.

All 101 `.lean` files (6 authored files + minimal vendored 95-file Apache-2.0 slice `PaperLib=25` / `TauCeti=70`, zero external git proof dependencies beyond the pure 9-package `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842` cache) use `module` headers from line 1, build cleanly (`lake build JSP000679 Solution Challenge verification.SemanticBridge`, 18,452 jobs, 0 errors, 0 warnings in authored modules), pass `lake env lean --trust=0 -DwarningAsError=true` on all 5 authored non-Challenge files, pass per-leaf `lake env leanchecker` on all 4 leaf modules plus single-module `Environment.replay` (`trustLevel := 0`) on `JSP000679`, pass `lake comparator --inadvisably-no-sandbox` (both `nanoda` and Lean default kernels), pass the official `skills/lean-verify/scripts/audit.py` preflight and target-scoped run from `TheJustinSunPrize/awards` (`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: post-Commit-A updates on `main` add this report, `verification/multi-kernel-report.md`, `README.md`, `.github/workflows/verify-commit-a.yml`, align `formalization.yaml` to the Palomar `v0.4` schema, and pin `lakefile.toml`'s `mathlib` `rev` to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` to match `lake-manifest.json` cleanly. Every `.lean` proof file, `Challenge.lean`, `Solution.lean`, `verification/SemanticBridge.lean`, `comparator.json`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, `THIRD_PARTY.md`, Commit A `60a15dfa248a29a99a96e6a0ed9124701a04c3b1`, and immutable release `v1.0.0-proof` remain untouched.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000679` asks: *"Which positive real numbers can be approximated arbitrarily closely by ratios of integers having equal divisor sums?"* and cites `[Er74b]` and `[Po15b]`.
   - `Erdos823.erdos_823` (in `JSP000679.lean` and `Solution.lean`) matches `FormalConjectures/ErdosProblems/823.lean` (`google-deepmind/formal-conjectures`) verbatim.
   - `verification/SemanticBridge.lean` proves `JSP000679Bridge.erdos_823_unfolded`, unfolding `σ 1` to the explicit divisor sum `∑ d ∈ n.divisors, d` and `Filter.Tendsto` to the standard `ε`-`K` inequality `|(n k : ℝ) / (m k : ℝ) - α| < ε`, with zero repository-local symbols in its type.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact commit: `60a15dfa248a29a99a96e6a0ed9124701a04c3b1` (tree-identical to PR #1 merge commit `69801aaf6f8c06abf9d9f2dda7e478f82f281bfd`).
   - Build: `lake build JSP000679 Solution Challenge verification.SemanticBridge` → `Build completed successfully (18452 jobs)` (`0:08.84` incremental, `2.83 GiB` peak RSS; cold slice `44.09s`, `2.71 GiB` peak RSS).
   - `lake env lean --trust=0 -DwarningAsError=true`: **5/5 PASS** (`JSP000679/LinearMaynard.lean`, `JSP000679/Pollack.lean`, `JSP000679.lean`, `Solution.lean`, `verification/SemanticBridge.lean`).
   - Per-leaf `lake env leanchecker` (**4/4 PASS**; note root `JSP000679` is omitted from prefix-mode `leanchecker` because Lean v4.36.0 `leanchecker` segfaults in prefix mode with exit 139 on root modules with submodules, and is instead checked via single-module `Environment.replay` with `trustLevel := 0`):
     - `JSP000679.LinearMaynard`: `OK` (`3s`)
     - `JSP000679.Pollack`: `OK` (`3s`)
     - `Solution`: `OK` (`exit 0`)
     - `verification.SemanticBridge`: `OK` (`exit 0`)
     - `JSP000679` single-module `Environment.replay` (`trustLevel := 0`): `REPLAY_OK JSP000679 constants=1 checked=true`
   - `lake comparator --inadvisably-no-sandbox` (using `comparator.json`): `Your solution is okay!` (`nanoda` kernel + Lean default kernel accept `Erdos823.erdos_823`).
   - Official `skills/lean-verify/scripts/audit.py` (`TheJustinSunPrize/awards` commit `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`):
     - `script_sha256`: `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`
     - `manifest_sha256`: `00a81c896cca4a34c8e2a74c7eb34c3d690aa329006a6affeb9e2a54514607cb`
     - `preflight`: `ready_for_target_checks = true`, `issues = []`, `exit_code = 0`
     - `run` (`Lake version 5.0.0-src+611c117`, `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`): `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`, `after.ready_for_target_checks = true`, `exit_code = 0`, `semantic_verdict = "not_determined"` (as designed by `audit.py`).
   - Independent multi-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin`): see [`verification/multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully solve the original problem?** **Yes** — covers every real $\alpha \ge 1$ unconditionally (and by symmetry $m_k / n_k \to 1/\alpha$ covers all positive reals).
4. **Does it meet the Lean completeness requirements?** **Meets** — zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies in all non-Challenge files (`Challenge.lean` carries the Palomar challenge `sorry` placeholder only).

## Commit A File Hashes (`60a15dfa248a29a99a96e6a0ed9124701a04c3b1`)

| File | SHA-256 |
| --- | --- |
| `.gitignore` | `6cd87e79cdcd999578992aecb4ff485911cc28fa6d980767a8f472ab5cbb30c6` |
| `Challenge.lean` | `c38b664234889e16116f95733bea07533661b3d2531bd56d6702dcb7f9752a88` |
| `JSP000679.lean` | `25cc501f99e3eac14421e3e5a08d5f10a0232ed1d210a932049de0f96266291c` |
| `JSP000679/LinearMaynard.lean` | `12b876a3632a0e5e905420342980280ca36c899200957f85db193e37e651e12e` |
| `JSP000679/Pollack.lean` | `4a723f9f9e37ddad96fe840ee08e52c5cd06743eafbd3fc6d324195d0724a188` |
| `Solution.lean` | `63f9c6be37be5d9f6c0c4384dfb4da6608ba7f1d1ea327564f8f90d100bfa3c` |
| `LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| `THIRD_PARTY.md` | `5c027d2e6c160e47ba768ccbed21ebfbab09685064164e0849c0fa0d173faccf` |
| `comparator.json` | `e71b7ee3da336aeed202af4c7ff87e73b5eca772492bdf2f439f1f19b57f08cd` |
| `formalization.yaml` (at Commit A) | `a125cbb05bda86a2ec80149ae0d7bc067866e01edf6301361d4ff92abc0abd72` |
| `lake-manifest.json` | `3263157aebdb28eec56a571d45d9198ca5c70070b9ac996aa06adeec97ab3aa9` |
| `lakefile.toml` (at Commit A) | `ba3483c03c179518737e594fb6c1762eda97c8224e11f2cf068415daeffefab2` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verification/SemanticBridge.lean` | `39ebd62467144d7302b27f7c8ad430e9165a755161b075a828dd6ed48366de56` |

## Per-Target `audit.py` Results

| Target ID | Declaration | Status | Transitive Axioms | `audit_sha256` | Step Seconds (`build`, `lean`, `audit`) |
| --- | --- | --- | --- | --- | --- |
| `erdos_823` | `Erdos823.erdos_823` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `6ad382e0e6a85fe893ca5b7289ccd0d1cad578bc767f7fcbd6de78a9c277fd82` | `2.768, 1.567, 2.067` |
| `erdos_823_main` | `JSP000679.erdos_823_main` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `1000a6bb2fc0cab0ffc9a8d1b4111649dfeab3c89712df22fa29974d0ff3fe9b` | `2.769, 3.471, 2.069` |
| `exists_two_primes_linear_sub_one` | `JSP000679.exists_two_primes_linear_sub_one` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `7e6c00f31ef8b5edd1d1da967ecdc7571b8092b135c7756c464cd73e8f75155a` | `2.869, 9.984, 2.018` |
| `erdos_823_unfolded` | `JSP000679Bridge.erdos_823_unfolded` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` | `3290df17f26291ced0181cfda761e2eecdcafd0104c4edf3f833ec7b951a7888` | `2.719, 1.718, 2.118` |

## Cache & Dependency Provenance

- Pure 9-package `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`); zero external git proof dependencies.
- Minimal 95-file Apache-2.0 vendored slice (`PaperLib=25` from `google-deepmind/formal-papers@91adefe6461210c45db016e24d90cbff62062886`, `TauCeti=70` from `TauCetiProject/TauCeti@d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), credited in `THIRD_PARTY.md` with upstream Apache-2.0 licenses in `licenses/`.
- All authored modules (`JSP000679.*`, `Solution`, `verification.SemanticBridge`) and vendored slice modules were compiled from source and verified independently with `leanchecker` / `Environment.replay`, `con-ron --verified`, and `nanoda_bin`.

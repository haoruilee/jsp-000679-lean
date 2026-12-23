# JSP-000679: Erdős Problem #823 (Lean 4 Formalization)

Clean-room Lean 4 (`v4.36.0`) formalization of **Erdős Problem #823** (`JSP-000679`), following Paul Pollack (2015), *Remarks on fibers of the sum-of-divisors function* (*Analytic Number Theory*, Springer, Cham, pp. 305–320, DOI: `10.1007/978-3-319-22240-0_18`):

> For every real number $\alpha \ge 1$, there exist sequences of positive integers $n_k, m_k$ such that $\sigma(n_k) = \sigma(m_k)$ for all $k$ and $n_k / m_k \to \alpha$ as $k \to \infty$.

## Immutable Priority Anchor

- **Proof Commit A**: [`60a15dfa248a29a99a96e6a0ed9124701a04c3b1`](https://github.com/haoruilee/jsp-000679-lean/commit/60a15dfa248a29a99a96e6a0ed9124701a04c3b1)
- **PR #1 (server-signed merge)**: [`#1`](https://github.com/haoruilee/jsp-000679-lean/pull/1) → `69801aaf6f8c06abf9d9f2dda7e478f82f281bfd`
- **Immutable Release**: [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000679-lean/releases/tag/v1.0.0-proof) (`immutable: true`)
- **Toolchain**: `leanprover/lean4:v4.36.0` with pure 9-package `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (zero external git proof dependencies)

## Repository Structure

| Path | Description |
| --- | --- |
| `Challenge.lean` | Palomar challenge statement matching `FormalConjectures/ErdosProblems/823.lean` verbatim (`Erdos823.erdos_823`, pure Mathlib). |
| `JSP000679/LinearMaynard.lean` | Unconditional linear-form Maynard–Tao two-prime theorem (`JSP000679.exists_two_primes_linear_sub_one`) for linear forms $a_i n - 1$ using the vendored Apache-2.0 Selberg sieve, simplex concentration, and composite-modulus Bombieri–Vinogradov slice. |
| `JSP000679/Pollack.lean` | Density of $\log(\sigma(n)/n)$ over squarefree integers coprime to any finite set, Pollack's Lemma 1 (handling equal and distinct $\sigma(A_i)$ cases), and `JSP000679.erdos_823_main`. |
| `JSP000679.lean` | Public entrypoint exporting `Erdos823.erdos_823`. |
| `Solution.lean` | Palomar solution entrypoint re-exporting `JSP000679`. |
| `verification/SemanticBridge.lean` | Pure-Mathlib unfolded theorem `JSP000679Bridge.erdos_823_unfolded` (explicit `∑ d ∈ n.divisors, d` and `ε`-`K` convergence). |
| `PaperLib/`, `TauCeti/`, `licenses/` | Minimal vendored 95-file Apache-2.0 slice (`PaperLib=25`, `TauCeti=70`); full provenance in [`THIRD_PARTY.md`](THIRD_PARTY.md). |
| `comparator.json`, `formalization.yaml` | Palomar Registry comparator configuration and `v0.4` metadata. |
| `verification/lean-verify-report.md` | Full `audit.py`, `--trust=0`, `leanchecker`, `Environment.replay`, and SHA-256 report. |
| `verification/multi-kernel-report.md` | Full `lean4export 3.1.0`, `con-ron --verified`, and `nanoda_bin` replay report. |

## Verification Summary

All 4 theorems (`Erdos823.erdos_823`, `JSP000679.erdos_823_main`, `JSP000679.exists_two_primes_linear_sub_one`, `JSP000679Bridge.erdos_823_unfolded`) depend strictly on **`[propext, Classical.choice, Quot.sound]`** with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`:

- **Build**: `lake build JSP000679 Solution Challenge verification.SemanticBridge` (`18,452` jobs, clean).
- **Strict Lean check**: `lake env lean --trust=0 -DwarningAsError=true` passed 5/5 authored non-Challenge files.
- **Per-leaf `leanchecker`**: passed 4/4 leaf modules + single-module `Environment.replay` (`trustLevel := 0`) on `JSP000679`.
- **Official `audit.py`**: `standard_axioms_only`, `inputs_stable = true`, `exit 0`.
- **Multi-kernel replay** (`608,544,604` B NDJSON, SHA-256 `a8f7f193957606e742f26827c736c8bb79ad63b64486de1e6ea35abd6eea07ed`):
  - `con-ron --verified --jobs=8`: `accepted 73507 declarations (--verified)` (`24.950s`).
  - `nanoda_bin`: `Checked 76100 declarations with no typechecker errors` (`38.443s`).
- **`lake comparator --inadvisably-no-sandbox`**: `Your solution is okay!` (`nanoda` + Lean default kernel).

## Build & Reproduce

```bash
lake exe cache get
lake build JSP000679 Solution Challenge verification.SemanticBridge
for f in JSP000679/LinearMaynard.lean JSP000679/Pollack.lean JSP000679.lean Solution.lean verification/SemanticBridge.lean; do
  lake env lean --trust=0 -DwarningAsError=true "$f"
done
for m in JSP000679.LinearMaynard JSP000679.Pollack Solution verification.SemanticBridge; do
  lake env leanchecker "$m"
done
```

## License

Apache License 2.0 ([`LICENSE`](LICENSE)). Third-party Apache-2.0 attributions are listed in [`THIRD_PARTY.md`](THIRD_PARTY.md).

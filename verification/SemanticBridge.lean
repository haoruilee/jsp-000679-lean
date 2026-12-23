/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import JSP000679

/-!
# Semantic Bridge for JSP-000679 (Erdős Problem #823)

Confirms that `Erdos823.erdos_823` directly implies the fully unfolded statement using the
explicit sum of divisors $\sum_{d \mid n} d$ and the $\varepsilon$-$N$ definition of convergence.
No project-local definitions appear in the public bridge theorem types.
-/

@[expose] public section

namespace JSP000679Bridge

/-- Unfolded sum-of-divisors and $\varepsilon$-$N$ form of Erdős Problem #823. -/
theorem erdos_823_unfolded (α : ℝ) (hα : 1 ≤ α) :
    ∃ n m : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, 0 < m k) ∧
      (∀ k, (∑ d ∈ (n k).divisors, d) = ∑ d ∈ (m k).divisors, d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → |(n k : ℝ) / (m k : ℝ) - α| < ε := by
  obtain ⟨n, m, hn, hm, hσ, htend⟩ := Erdos823.erdos_823 α hα
  refine ⟨n, m, hn, hm, fun k ↦ ?_, ?_⟩
  · simpa only [ArithmeticFunction.sigma_one_apply] using hσ k
  · intro ε hε
    simpa only [Metric.tendsto_atTop, Real.dist_eq] using
      (Metric.tendsto_atTop.mp htend ε hε)

end JSP000679Bridge

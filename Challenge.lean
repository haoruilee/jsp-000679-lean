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

@[expose] public section

/-!
# JSP-000679 / Erdős Problem #823 (Palomar Challenge)

Exact statement of `Erdos823.erdos_823` matching
`FormalConjectures/ErdosProblems/823.lean` in `google-deepmind/formal-conjectures`.
-/

open Filter Topology
open scoped ArithmeticFunction.sigma

namespace Erdos823

/--
Let $\alpha\geq 1$. There exist sequences of positive integers $n_k, m_k$ such that
$n_k/m_k \to \alpha$ and $\sigma(n_k)=\sigma(m_k)$ for all $k$.
-/
theorem erdos_823 : ∀ α : ℝ, 1 ≤ α →
    ∃ n m : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, 0 < m k) ∧ (∀ k, σ 1 (n k) = σ 1 (m k)) ∧
      Tendsto (fun k ↦ (n k : ℝ) / m k) atTop (𝓝 α) := by
  sorry

end Erdos823

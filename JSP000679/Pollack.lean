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
import JSP000679.LinearMaynard

/-!
# Pollack's Proof of Erdős Problem #823 (`JSP-000679`)

Following Paul Pollack (2015), *Remarks on fibers of the sum-of-divisors function* (Section 2,
Lemma 1 and Theorem 1), we combine `JSP000679.exists_two_primes_linear_sub_one` with the density
of $\{\log(\sigma(n)/n) : n \text{ squarefree, coprime to } P\}$ in $[0, \infty)$ to prove that
for every real $\alpha \ge 1$, there exist sequences of positive integers $n_k, m_k$ such that
$\sigma(n_k) = \sigma(m_k)$ for all $k$ and $n_k / m_k \to \alpha$.
-/

public section

namespace JSP000679

open Filter Topology
open scoped ArithmeticFunction.sigma

/-! ### 1. Elementary properties of $\sigma_1$ -/

private lemma sigma_one_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private lemma sigma_one_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    σ 1 (m * n) = σ 1 m * σ 1 n :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_one_ge_self (n : ℕ) : n ≤ σ 1 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn)

private lemma log_sigma_div_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ Real.log ((σ 1 n : ℝ) / (n : ℝ)) :=
  Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (sigma_one_ge_self n)))

/-! ### 2. Density of $\log(\sigma(n)/n)$ for integers coprime to a finite set -/

private lemma not_summable_log_one_add_inv_primes_gt (M : ℕ) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ M < p} ↦ Real.log (1 + 1 / (p.1 : ℝ))) := by
  intro hsum
  -- For x ∈ [0, 1], x / 2 ≤ log (1 + x)
  have hlog_ge : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x / 2 ≤ Real.log (1 + x) := by
    intro x hx0 hx1
    have h1 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (1 + x)⁻¹ by positivity)
      rw [Real.log_inv] at this; linarith
    have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
      have hp : 0 < 1 + x := by linarith
      have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hp.ne']; ring
      rw [this]; exact div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
    linarith
  have hhalf_sum : Summable (fun p : {p : ℕ // p.Prime ∧ M < p} ↦ (1 / 2 : ℝ) * (1 / (p.1 : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun p ↦ by
        have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.1.pos
        have hle1 : 1 / (p.1 : ℝ) ≤ 1 := by
          rw [div_le_one hp_pos]; exact_mod_cast p.2.1.one_lt.le
        have := hlog_ge (1 / (p.1 : ℝ)) (by positivity) hle1
        linarith)
      hsum
  have htail_sum : Summable (fun p : {p : ℕ // p.Prime ∧ M < p} ↦ (1 / (p.1 : ℝ))) := by
    have := hhalf_sum.mul_left 2
    convert this using 1; ext p; ring
  let S : Set ℕ := {p : ℕ | p.Prime ∧ M < p}
  have hf_sum : Summable (S.indicator fun n : ℕ ↦ (1 / (n : ℝ))) :=
    summable_subtype_iff_indicator.mp htail_sum
  let T : Set ℕ := {p : ℕ | p.Prime ∧ p ≤ M}
  have hg_sum : Summable (T.indicator fun n : ℕ ↦ (1 / (n : ℝ))) :=
    summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun n hn ↦ by
      have : n ∉ T := fun h ↦ hn (Finset.mem_range.mpr (by have := h.2; omega))
      simp [Set.indicator, this]
  have hall_sum : Summable ({p : ℕ | p.Prime}.indicator fun n : ℕ ↦ (1 / (n : ℝ))) := by
    have heq : (fun n : ℕ ↦ ({p : ℕ | p.Prime}.indicator fun n : ℕ ↦ (1 / (n : ℝ))) n) =
        fun n : ℕ ↦ (S.indicator fun n : ℕ ↦ (1 / (n : ℝ))) n +
          (T.indicator fun n : ℕ ↦ (1 / (n : ℝ))) n := by
      ext n
      by_cases hp : n.Prime
      · by_cases hM : M < n
        · have hnS : n ∈ S := ⟨hp, hM⟩
          have hnT : n ∉ T := fun h ↦ by have := h.2; omega
          simp [Set.indicator, hp, hnS, hnT]
        · have hnS : n ∉ S := fun h ↦ hM h.2
          have hnT : n ∈ T := ⟨hp, by omega⟩
          simp [Set.indicator, hp, hnS, hnT]
      · have hnS : n ∉ S := fun h ↦ hp h.1
        have hnT : n ∉ T := fun h ↦ hp h.1
        simp [Set.indicator, hp, hnS, hnT]
    convert hf_sum.add hg_sum using 1
  exact not_summable_one_div_on_primes hall_sum

private lemma exists_coprime_gt_log_sigma_close {M : ℕ} {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    ∃ A : ℕ, 0 < A ∧ (∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ A) ∧
      |Real.log ((σ 1 A : ℝ) / (A : ℝ)) - α| < ε := by
  -- Choose M' ≥ M so that log(1 + 1/p) < ε for every prime p > M'
  let M' : ℕ := max M (⌈1 / ε⌉₊ + 1)
  have hstep_lt : ∀ p : ℕ, M' < p → Real.log (1 + 1 / (p : ℝ)) < ε := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (1 + 1 / (p : ℝ)) ≤ 1 / (p : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (p : ℝ) by positivity)
      linarith
    have hinv_lt : 1 / (p : ℝ) < ε := by
      have hceil : 1 / ε < (p : ℝ) := by
        have h1 := Nat.le_ceil (1 / ε)
        have h2 : ⌈1 / ε⌉₊ + 1 < p := lt_of_le_of_lt (le_max_right M _) hp
        have h3 : (⌈1 / ε⌉₊ : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ < p)
        linarith
      exact (div_lt_iff₀ hp_pos).mpr (by
        have := (div_lt_iff₀ hε).mp hceil; linarith)
    linarith
  -- Find a finite set of primes > M' whose sum of log(1 + 1/p) exceeds α
  have hnsum := not_summable_log_one_add_inv_primes_gt M'
  have hex_big : ∃ s : Finset {p : ℕ // p.Prime ∧ M' < p},
      α < ∑ p ∈ s, Real.log (1 + 1 / (p.1 : ℝ)) := by
    by_contra hall
    push Not at hall
    exact hnsum (summable_of_sum_le
      (fun p ↦ Real.log_nonneg (by
        have hnn : (0 : ℝ) ≤ 1 / (p.1 : ℝ) := by positivity
        linarith)) hall)
  obtain ⟨s₀, hs₀⟩ := hex_big
  -- Take a minimal subset of s₀ with sum > α (or empty if α = 0)
  have hex_s : ∃ s : Finset {p : ℕ // p.Prime ∧ M' < p},
      α ≤ ∑ p ∈ s, Real.log (1 + 1 / (p.1 : ℝ)) ∧
        ∑ p ∈ s, Real.log (1 + 1 / (p.1 : ℝ)) < α + ε := by
    by_cases hα0 : α = 0
    · exact ⟨∅, by simp [hα0], by simp [hα0, hε]⟩
    · classical
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hmin_ex : ∃ n : ℕ, ∃ s : Finset {p : ℕ // p.Prime ∧ M' < p},
          s.card = n ∧ α ≤ ∑ p ∈ s, Real.log (1 + 1 / (p.1 : ℝ)) :=
        ⟨s₀.card, s₀, rfl, hs₀.le⟩
      let m := Nat.find hmin_ex
      obtain ⟨s, hscard, hssum⟩ := Nat.find_spec hmin_ex
      have hne : s.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hssum
        linarith
      obtain ⟨q, hq⟩ := hne
      have hlt : ∑ p ∈ s.erase q, Real.log (1 + 1 / (p.1 : ℝ)) < α := by
        by_contra hge; push Not at hge
        have hm_le : m ≤ (s.erase q).card := Nat.find_min' hmin_ex ⟨s.erase q, rfl, hge⟩
        have : (s.erase q).card < s.card := Finset.card_erase_lt_of_mem hq
        omega
      have hsum_eq := Finset.add_sum_erase s (fun p ↦ Real.log (1 + 1 / (p.1 : ℝ))) hq
      have hq_lt : Real.log (1 + 1 / (q.1 : ℝ)) < ε := hstep_lt q.1 q.2.2
      exact ⟨s, hssum, by linarith⟩
  obtain ⟨s, hlo, hhi⟩ := hex_s
  let A : ℕ := ∏ p ∈ s, p.1
  have hA_pos : 0 < A := Finset.prod_pos fun p _ ↦ p.2.1.pos
  have hA_cop : ∀ q : ℕ, q.Prime → q ≤ M → ¬ q ∣ A := by
    intro q hq hqM hqdvd
    have hmem : ∀ t : Finset {p : ℕ // p.Prime ∧ M' < p}, q ∣ ∏ p ∈ t, p.1 → ∃ p ∈ t, q ∣ p.1 := by
      intro t; induction t using Finset.induction_on with
      | empty => intro h; simp only [Finset.prod_empty] at h; exact absurd (isUnit_of_dvd_one h) hq.not_isUnit
      | @insert x u hx ih =>
        intro h; rw [Finset.prod_insert hx] at h
        rcases hq.dvd_mul.mp h with h1 | h2
        · exact ⟨x, Finset.mem_insert_self x u, h1⟩
        · obtain ⟨p, hp, hqp⟩ := ih h2; exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
    obtain ⟨p, _, hqp⟩ := hmem s hqdvd
    have heq : q = p.1 := (Nat.prime_dvd_prime_iff_eq hq p.2.1).mp hqp
    have : M < p.1 := lt_of_le_of_lt (le_max_left M _) p.2.2
    omega
  -- Compute σ(A) = ∏ (p + 1) by induction on s
  have hsigma_eq : ∀ t : Finset {p : ℕ // p.Prime ∧ M' < p},
      σ 1 (∏ p ∈ t, p.1) = ∏ p ∈ t, (p.1 + 1) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert q u hq ih =>
      have hcop : q.1.Coprime (∏ p ∈ u, p.1) :=
        Nat.Coprime.prod_right fun p hp ↦
          (Nat.coprime_primes q.2.1 p.2.1).mpr (fun heq ↦ hq (Subtype.ext heq ▸ hp))
      rw [Finset.prod_insert hq, sigma_one_mul_of_coprime hcop, sigma_one_prime q.2.1,
        Finset.prod_insert hq, ih]
  have hlog_eq : Real.log ((σ 1 A : ℝ) / (A : ℝ)) = ∑ p ∈ s, Real.log (1 + 1 / (p.1 : ℝ)) := by
    have hdiv_eq : (σ 1 A : ℝ) / (A : ℝ) = ∏ p ∈ s, (1 + 1 / (p.1 : ℝ)) := by
      dsimp [A]; rw [hsigma_eq s, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.1.pos
      push_cast; field_simp [hp_pos.ne']
    rw [hdiv_eq, Real.log_prod fun p _ ↦ by positivity]
  refine ⟨A, hA_pos, hA_cop, ?_⟩
  rw [hlog_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Pollack's Lemma 1 (difference in the closure of $\log(m/n)$ for $\sigma(m)=\sigma(n)$) -/

private lemma exists_coprime_sigma_eq_log_ratio_in_Ioo {K : ℕ} (hK2 : 2 ≤ K)
    (hMT : ∀ (a : Fin K → ℕ), (∀ i, 0 < a i) → Function.Injective a →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ i j : Fin K, i ≠ j ∧
        (a i * n - 1).Prime ∧ (a j * n - 1).Prime)
    {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ m) ∧
      (∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ n) ∧
      σ 1 m = σ 1 n ∧
      ε / (2 * (K : ℝ)) < Real.log ((m : ℝ) / (n : ℝ)) ∧
      Real.log ((m : ℝ) / (n : ℝ)) < ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := ε / (16 * (K : ℝ))
  have hδ_pos : 0 < δ := by positivity
  -- Choose A_i > 0 coprime to primes ≤ M with |log(σ(A_i)/A_i) - (i+1)*ε/K| < δ
  have hex_A : ∀ i : Fin K, ∃ A : ℕ, 0 < A ∧ (∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ A) ∧
      |Real.log ((σ 1 A : ℝ) / (A : ℝ)) - (((i.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε| < δ := fun i ↦
    exists_coprime_gt_log_sigma_close (by positivity) hδ_pos
  choose A hA_pos hA_cop hA_close using hex_A
  have hgap_bounds : ∀ i₁ i₂ : Fin K, i₁.1 < i₂.1 →
      ε / (K : ℝ) ≤
        (((i₂.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε - (((i₁.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε ∧
      (((i₂.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε - (((i₁.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε ≤
        ε - ε / (K : ℝ) := by
    intro i₁ i₂ hi₁₂
    have h1 := i₁.isLt; have h2 := i₂.isLt
    constructor
    · have hnat : (1 : ℝ) ≤ ((i₂.1 + 1 : ℕ) : ℝ) - ((i₁.1 + 1 : ℕ) : ℝ) := by
        have hsub : 1 ≤ (i₂.1 + 1) - (i₁.1 + 1) := by omega
        have hc : ((1 : ℕ) : ℝ) ≤ (((i₂.1 + 1) - (i₁.1 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hsub
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hc
      have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnat hK_pos.le) hε.le
      have heq1 : ((((i₂.1 + 1 : ℕ) : ℝ) - ((i₁.1 + 1 : ℕ) : ℝ)) / (K : ℝ)) * ε =
          (((i₂.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε - (((i₁.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε := by ring
      have heq2 : (1 : ℝ) / (K : ℝ) * ε = ε / (K : ℝ) := by ring
      linarith
    · have hnat : ((i₂.1 + 1 : ℕ) : ℝ) - ((i₁.1 + 1 : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        have hsub : (i₂.1 + 1) - (i₁.1 + 1) ≤ K - 1 := by omega
        have hc : (((i₂.1 + 1) - (i₁.1 + 1) : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
        rwa [Nat.cast_sub (by omega)] at hc
      have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnat hK_pos.le) hε.le
      have heq1 : ((((i₂.1 + 1 : ℕ) : ℝ) - ((i₁.1 + 1 : ℕ) : ℝ)) / (K : ℝ)) * ε =
          (((i₂.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε - (((i₁.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * ε := by ring
      have hKsub : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ε = ε - ε / (K : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; field_simp [hK_pos.ne']
      linarith
  have h4δ : 4 * δ < ε / (2 * (K : ℝ)) := by dsimp [δ]; field_simp [hK_pos.ne']; linarith
  by_cases hinj : Function.Injective (fun i : Fin K ↦ σ 1 (A i))
  · let A_max : ℕ := Finset.univ.sup A
    let N_min : ℕ := max (M + 2) (max (A_max + 2) (⌈1 / δ⌉₊ + 3))
    obtain ⟨t, ht_ge, i, j, hij, hpi, hpj⟩ :=
      hMT (fun l ↦ σ 1 (A l)) (fun l ↦ sigma_one_pos (hA_pos l)) hinj N_min
    have hex_ord : ∃ i₁ i₂ : Fin K, i₁.1 < i₂.1 ∧
        (σ 1 (A i₁) * t - 1).Prime ∧ (σ 1 (A i₂) * t - 1).Prime := by
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · exact ⟨i, j, hlt, hpi, hpj⟩
      · exact ⟨j, i, hgt, hpj, hpi⟩
    obtain ⟨i₁, i₂, hi₁₂, hp₁, hp₂⟩ := hex_ord
    set p₁ := σ 1 (A i₁) * t - 1
    set p₂ := σ 1 (A i₂) * t - 1
    have hσ_ge1 : ∀ l : Fin K, 1 ≤ σ 1 (A l) := fun l ↦ sigma_one_pos (hA_pos l)
    have hpl_ge : ∀ l : Fin K, t - 1 ≤ σ 1 (A l) * t - 1 := fun l ↦ by
      have : 1 * t ≤ σ 1 (A l) * t := Nat.mul_le_mul_right t (hσ_ge1 l); omega
    have hM_lt_p1 : M < p₁ := by
      have h1 : M + 2 ≤ t := (le_max_left _ _).trans ht_ge
      have h2 := hpl_ge i₁; omega
    have hM_lt_p2 : M < p₂ := by
      have h1 : M + 2 ≤ t := (le_max_left _ _).trans ht_ge
      have h2 := hpl_ge i₂; omega
    have hA_lt_p1 : A i₂ < p₁ := by
      have h1 : A i₂ ≤ A_max := Finset.le_sup (f := A) (Finset.mem_univ i₂)
      have h2 : A_max + 2 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_ge
      have h3 := hpl_ge i₁; omega
    have hA_lt_p2 : A i₁ < p₂ := by
      have h1 : A i₁ ≤ A_max := Finset.le_sup (f := A) (Finset.mem_univ i₁)
      have h2 : A_max + 2 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_ge
      have h3 := hpl_ge i₂; omega
    have hp1_cop_A2 : p₁.Coprime (A i₂) :=
      hp₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hA_pos i₂) hA_lt_p1)
    have hp2_cop_A1 : p₂.Coprime (A i₁) :=
      hp₂.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hA_pos i₁) hA_lt_p2)
    have hp1_add : p₁ + 1 = σ 1 (A i₁) * t := by
      have h1 : M + 2 ≤ t := (le_max_left _ _).trans ht_ge
      have h2 : 1 * t ≤ σ 1 (A i₁) * t := Nat.mul_le_mul_right t (hσ_ge1 i₁)
      omega
    have hp2_add : p₂ + 1 = σ 1 (A i₂) * t := by
      have h1 : M + 2 ≤ t := (le_max_left _ _).trans ht_ge
      have h2 : 1 * t ≤ σ 1 (A i₂) * t := Nat.mul_le_mul_right t (hσ_ge1 i₂)
      omega
    have hσ_eq : σ 1 (p₂ * A i₁) = σ 1 (p₁ * A i₂) := by
      rw [sigma_one_mul_of_coprime hp2_cop_A1, sigma_one_mul_of_coprime hp1_cop_A2,
        sigma_one_prime hp₂, sigma_one_prime hp₁, hp2_add, hp1_add]
      ring
    have hcop_m : ∀ q : ℕ, q.Prime → q ≤ M → ¬ q ∣ (p₂ * A i₁) := fun q hq hqM hdvd ↦ by
      rcases hq.dvd_mul.mp hdvd with hqp | hqA
      · have heq : q = p₂ := (Nat.prime_dvd_prime_iff_eq hq hp₂).mp hqp; omega
      · exact hA_cop i₁ q hq hqM hqA
    have hcop_n : ∀ q : ℕ, q.Prime → q ≤ M → ¬ q ∣ (p₁ * A i₂) := fun q hq hqM hdvd ↦ by
      rcases hq.dvd_mul.mp hdvd with hqp | hqA
      · have heq : q = p₁ := (Nat.prime_dvd_prime_iff_eq hq hp₁).mp hqp; omega
      · exact hA_cop i₂ q hq hqM hqA
    have hlog_err : ∀ p : ℕ, p.Prime → t - 1 ≤ p → Real.log (((p + 1 : ℕ) : ℝ) / (p : ℝ)) < δ := by
      intro p hp hp_ge
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hlog_le : Real.log (((p + 1 : ℕ) : ℝ) / (p : ℝ)) ≤ 1 / (p : ℝ) := by
        have h1 : ((p + 1 : ℕ) : ℝ) / (p : ℝ) = 1 + 1 / (p : ℝ) := by
          push_cast; field_simp [hp_pos.ne']
        rw [h1]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (p : ℝ) by positivity)
        linarith
      have hinv_lt : 1 / (p : ℝ) < δ := by
        have hceil : 1 / δ < (p : ℝ) := by
          have h1 := Nat.le_ceil (1 / δ)
          have h2 : ⌈1 / δ⌉₊ + 3 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht_ge
          have h3 : (⌈1 / δ⌉₊ : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : ⌈1 / δ⌉₊ < p)
          linarith
        exact (div_lt_iff₀ hp_pos).mpr (by
          have := (div_lt_iff₀ hδ_pos).mp hceil; linarith)
      linarith
    have hlog_p1_pos : 0 < Real.log (((p₁ + 1 : ℕ) : ℝ) / (p₁ : ℝ)) :=
      Real.log_pos (by
        have hp_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
        rw [one_lt_div hp_pos]; push_cast; linarith)
    have hlog_p2_pos : 0 < Real.log (((p₂ + 1 : ℕ) : ℝ) / (p₂ : ℝ)) :=
      Real.log_pos (by
        have hp_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂.pos
        rw [one_lt_div hp_pos]; push_cast; linarith)
    have hlog_p1_lt : Real.log (((p₁ + 1 : ℕ) : ℝ) / (p₁ : ℝ)) < δ := hlog_err p₁ hp₁ (hpl_ge i₁)
    have hlog_p2_lt : Real.log (((p₂ + 1 : ℕ) : ℝ) / (p₂ : ℝ)) < δ := hlog_err p₂ hp₂ (hpl_ge i₂)
    have hlog_ratio : Real.log (((p₂ * A i₁ : ℕ) : ℝ) / ((p₁ * A i₂ : ℕ) : ℝ)) =
        Real.log ((σ 1 (A i₂) : ℝ) / (A i₂ : ℝ)) -
          Real.log ((σ 1 (A i₁) : ℝ) / (A i₁ : ℝ)) +
          Real.log (((p₁ + 1 : ℕ) : ℝ) / (p₁ : ℝ)) -
          Real.log (((p₂ + 1 : ℕ) : ℝ) / (p₂ : ℝ)) := by
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
      have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂.pos
      have hA1_pos : (0 : ℝ) < (A i₁ : ℝ) := Nat.cast_pos.mpr (hA_pos i₁)
      have hA2_pos : (0 : ℝ) < (A i₂ : ℝ) := Nat.cast_pos.mpr (hA_pos i₂)
      have hσ1_pos : (0 : ℝ) < (σ 1 (A i₁) : ℝ) := Nat.cast_pos.mpr (sigma_one_pos (hA_pos i₁))
      have hσ2_pos : (0 : ℝ) < (σ 1 (A i₂) : ℝ) := Nat.cast_pos.mpr (sigma_one_pos (hA_pos i₂))
      have ht_pos : (0 : ℝ) < (t : ℝ) := by
        have h1 : M + 2 ≤ t := (le_max_left _ _).trans ht_ge; exact_mod_cast (by omega : 0 < t)
      have hp1_eq : ((p₁ + 1 : ℕ) : ℝ) = (σ 1 (A i₁) : ℝ) * (t : ℝ) := by exact_mod_cast hp1_add
      have hp2_eq : ((p₂ + 1 : ℕ) : ℝ) = (σ 1 (A i₂) : ℝ) * (t : ℝ) := by exact_mod_cast hp2_add
      rw [Nat.cast_mul, Nat.cast_mul,
        Real.log_div (mul_pos hp2_pos hA1_pos).ne' (mul_pos hp1_pos hA2_pos).ne',
        Real.log_mul hp2_pos.ne' hA1_pos.ne', Real.log_mul hp1_pos.ne' hA2_pos.ne',
        Real.log_div hσ2_pos.ne' hA2_pos.ne', Real.log_div hσ1_pos.ne' hA1_pos.ne',
        Real.log_div (by positivity) hp1_pos.ne', Real.log_div (by positivity) hp2_pos.ne',
        hp1_eq, hp2_eq, Real.log_mul hσ1_pos.ne' ht_pos.ne', Real.log_mul hσ2_pos.ne' ht_pos.ne']
      ring
    have ⟨hdiff_lo, hdiff_hi⟩ := hgap_bounds i₁ i₂ hi₁₂
    have hc1 := abs_lt.mp (hA_close i₁)
    have hc2 := abs_lt.mp (hA_close i₂)
    have hεK_split : ε / (K : ℝ) = 2 * (ε / (2 * (K : ℝ))) := by ring
    have hεK_pos : 0 < ε / (2 * (K : ℝ)) := by positivity
    refine ⟨p₂ * A i₁, p₁ * A i₂, Nat.mul_pos hp₂.pos (hA_pos i₁),
      Nat.mul_pos hp₁.pos (hA_pos i₂), hcop_m, hcop_n, hσ_eq, ?_, ?_⟩
    · rw [hlog_ratio]; linarith
    · rw [hlog_ratio]; linarith
  · rw [Function.Injective] at hinj; push Not at hinj
    obtain ⟨i, j, heq, hne⟩ := hinj
    have hex_ord : ∃ i₁ i₂ : Fin K, i₁.1 < i₂.1 ∧ σ 1 (A i₁) = σ 1 (A i₂) := by
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact ⟨i, j, hlt, heq⟩
      · exact ⟨j, i, hgt, heq.symm⟩
    obtain ⟨i₁, i₂, hi₁₂, hσeq⟩ := hex_ord
    have hAi1_pos : (0 : ℝ) < (A i₁ : ℝ) := Nat.cast_pos.mpr (hA_pos i₁)
    have hAi2_pos : (0 : ℝ) < (A i₂ : ℝ) := Nat.cast_pos.mpr (hA_pos i₂)
    have hσ1_pos : (0 : ℝ) < (σ 1 (A i₁) : ℝ) := Nat.cast_pos.mpr (sigma_one_pos (hA_pos i₁))
    have hlog_ratio : Real.log ((A i₁ : ℝ) / (A i₂ : ℝ)) =
        Real.log ((σ 1 (A i₂) : ℝ) / (A i₂ : ℝ)) - Real.log ((σ 1 (A i₁) : ℝ) / (A i₁ : ℝ)) := by
      rw [hσeq, Real.log_div hAi1_pos.ne' hAi2_pos.ne',
        Real.log_div (by rw [← hσeq]; exact hσ1_pos.ne') hAi2_pos.ne',
        Real.log_div (by rw [← hσeq]; exact hσ1_pos.ne') hAi1_pos.ne']
      ring
    have ⟨hdiff_lo, hdiff_hi⟩ := hgap_bounds i₁ i₂ hi₁₂
    have hc1 := abs_lt.mp (hA_close i₁)
    have hc2 := abs_lt.mp (hA_close i₂)
    have hεK_split : ε / (K : ℝ) = 2 * (ε / (2 * (K : ℝ))) := by ring
    have hεK_pos : 0 < ε / (2 * (K : ℝ)) := by positivity
    refine ⟨A i₁, A i₂, hA_pos i₁, hA_pos i₂, hA_cop i₁, hA_cop i₂, hσeq, ?_, ?_⟩
    · rw [hlog_ratio]; linarith
    · rw [hlog_ratio]; linarith

/-! ### 4. Main theorem (Pollack 2015, Theorem 1 / Erdős Problem #823) -/

private lemma exists_coprime_sigma_eq_log_in_Ico {K : ℕ} (hK2 : 2 ≤ K)
    (hMT : ∀ (a : Fin K → ℕ), (∀ i, 0 < a i) → Function.Injective a →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ i j : Fin K, i ≠ j ∧
        (a i * n - 1).Prime ∧ (a j * n - 1).Prime)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ (r M : ℕ) (target : ℝ), 0 ≤ target → target ≤ (r : ℝ) * (ε / (2 * (K : ℝ))) →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        (∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ m ∧ ¬ p ∣ n) ∧
        σ 1 m = σ 1 n ∧
        target ≤ Real.log ((m : ℝ) / (n : ℝ)) ∧
        Real.log ((m : ℝ) / (n : ℝ)) < target + ε
  | 0, M, target, ht0, htle => by
    have ht_eq : target = 0 := le_antisymm (by simpa using htle) ht0
    subst ht_eq
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun p hp _ ↦ ⟨hp.not_dvd_one, hp.not_dvd_one⟩,
      rfl, by simp, by simp [hε]⟩
  | r + 1, M, target, ht0, htle => by
    by_cases hzero : target = 0
    · subst hzero
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun p hp _ ↦ ⟨hp.not_dvd_one, hp.not_dvd_one⟩,
        rfl, by simp, by simp [hε]⟩
    · obtain ⟨m₁, n₁, hm₁, hn₁, hcop_m₁, hcop_n₁, hσ₁, hlo₁, hhi₁⟩ :=
        exists_coprime_sigma_eq_log_ratio_in_Ioo hK2 hMT (M := M) hε
      by_cases hdone : target ≤ Real.log ((m₁ : ℝ) / (n₁ : ℝ))
      · exact ⟨m₁, n₁, hm₁, hn₁, fun p hp hpM ↦ ⟨hcop_m₁ p hp hpM, hcop_n₁ p hp hpM⟩,
          hσ₁, hdone, by linarith⟩
      · push Not at hdone
        set target' := target - Real.log ((m₁ : ℝ) / (n₁ : ℝ))
        have ht'_nn : 0 ≤ target' := by linarith
        have ht'_le : target' ≤ (r : ℝ) * (ε / (2 * (K : ℝ))) := by
          push_cast at htle; linarith
        let M' := max M (max m₁ n₁)
        obtain ⟨m₂, n₂, hm₂, hn₂, hcop₂, hσ₂, hlo₂, hhi₂⟩ :=
          exists_coprime_sigma_eq_log_in_Ico hK2 hMT hε r M' target' ht'_nn ht'_le
        have hcm : m₁.Coprime m₂ := Nat.coprime_of_dvd fun p hp hpm₁ hpm₂ ↦
          (hcop₂ p hp ((Nat.le_of_dvd hm₁ hpm₁).trans
            ((le_max_left m₁ n₁).trans (le_max_right M _)))).1 hpm₂
        have hcn : n₁.Coprime n₂ := Nat.coprime_of_dvd fun p hp hpn₁ hpn₂ ↦
          (hcop₂ p hp ((Nat.le_of_dvd hn₁ hpn₁).trans
            ((le_max_right m₁ n₁).trans (le_max_right M _)))).2 hpn₂
        have hlog_mul : Real.log (((m₁ * m₂ : ℕ) : ℝ) / ((n₁ * n₂ : ℕ) : ℝ)) =
            Real.log ((m₁ : ℝ) / (n₁ : ℝ)) + Real.log ((m₂ : ℝ) / (n₂ : ℝ)) := by
          have hm₁R : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
          have hn₁R : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
          have hm₂R : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
          have hn₂R : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
          rw [Nat.cast_mul, Nat.cast_mul,
            show (m₁ : ℝ) * m₂ / (n₁ * n₂) = ((m₁ : ℝ) / n₁) * ((m₂ : ℝ) / n₂) by ring,
            Real.log_mul (div_pos hm₁R hn₁R).ne' (div_pos hm₂R hn₂R).ne']
        refine ⟨m₁ * m₂, n₁ * n₂, Nat.mul_pos hm₁ hm₂, Nat.mul_pos hn₁ hn₂, ?_, ?_, ?_, ?_⟩
        · intro p hp hpM
          have hpM' : p ≤ M' := hpM.trans (le_max_left M _)
          exact ⟨fun h ↦ (hp.dvd_mul.mp h).elim (hcop_m₁ p hp hpM) (hcop₂ p hp hpM').1,
            fun h ↦ (hp.dvd_mul.mp h).elim (hcop_n₁ p hp hpM) (hcop₂ p hp hpM').2⟩
        · rw [sigma_one_mul_of_coprime hcm, sigma_one_mul_of_coprime hcn, hσ₁, hσ₂]
        · rw [hlog_mul]; linarith
        · rw [hlog_mul]; linarith

/-- Main theorem proving Erdős Problem #823 (`JSP-000679`). -/
theorem erdos_823_main : ∀ α : ℝ, 1 ≤ α →
    ∃ n m : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, 0 < m k) ∧ (∀ k, σ 1 (n k) = σ 1 (m k)) ∧
      Tendsto (fun k ↦ (n k : ℝ) / m k) atTop (𝓝 α) := by
  obtain ⟨K, hK2, hMT⟩ := exists_two_primes_linear_sub_one
  intro α hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hβ_nn : 0 ≤ Real.log α := Real.log_nonneg hα
  have hstep : ∀ k : ℕ, ∃ p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ σ 1 p.1 = σ 1 p.2 ∧
      α ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ α * Real.exp (1 / ((k : ℝ) + 1)) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    let r : ℕ := ⌈Real.log α / (ε / (2 * (K : ℝ)))⌉₊
    have hle : Real.log α ≤ (r : ℝ) * (ε / (2 * (K : ℝ))) := by
      have h1 := Nat.le_ceil (Real.log α / (ε / (2 * (K : ℝ))))
      exact (div_le_iff₀ (by positivity : 0 < ε / (2 * (K : ℝ)))).mp h1
    obtain ⟨m, n, hm, hn, _, hσ, hlo, hhi⟩ :=
      exists_coprime_sigma_eq_log_in_Ico hK2 hMT hε_pos r 0 (Real.log α) hβ_nn hle
    have hdiv_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    refine ⟨(m, n), hm, hn, hσ, ?_, ?_⟩
    · rw [← Real.exp_log hα_pos, ← Real.exp_log hdiv_pos]
      exact Real.exp_le_exp.mpr hlo
    · have h1 : (m : ℝ) / (n : ℝ) ≤ Real.exp (Real.log α + ε) := by
        rw [← Real.exp_log hdiv_pos]; exact Real.exp_le_exp.mpr hhi.le
      rwa [Real.exp_add, Real.exp_log hα_pos] at h1
  choose p hp1 hp2 hσ hlo hhi using hstep
  refine ⟨fun k ↦ (p k).1, fun k ↦ (p k).2, hp1, hp2, hσ, ?_⟩
  have htend_hi : Tendsto (fun k : ℕ ↦ α * Real.exp (1 / ((k : ℝ) + 1))) atTop (𝓝 α) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ Real.exp (1 / ((k : ℝ) + 1))) atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.tendsto 0 |>.comp h1
    simpa [Real.exp_zero] using h2.const_mul α
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hlo hhi

end JSP000679

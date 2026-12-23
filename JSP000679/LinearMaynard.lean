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

import PaperLib.NumberTheory.CongruentPrimes.SelbergMatrix
import PaperLib.NumberTheory.CongruentPrimes.SimplexConcentration
import PaperLib.NumberTheory.CongruentPrimes.WeightedThetaBombieri

/-!
# Linear-Form Maynard–Tao Two-Prime Theorem

Unconditional proof of Proposition 1 of Paul Pollack (2015), *Remarks on fibers of the sum-of-
divisors function*, in the form needed for Erdős Problem #823 (`JSP-000679`):

there exists an absolute constant $K \ge 2$ such that for any $K$ pairwise distinct positive
integers $a_1, \dots, a_K$ and any $N \in \mathbb{N}$, there exists $n \ge N$ and distinct indices
$i \neq j$ for which both $a_i n - 1$ and $a_j n - 1$ are prime.

We derive this directly by applying the multidimensional Selberg sieve, Maynard simplex
concentration, and composite-modulus Bombieri–Vinogradov equidistribution from
`PaperLib.NumberTheory.CongruentPrimes` to the admissible linear forms $L_i(n) = a_i n - 1$
along multiples of a primorial $W = \prod_{p \le B_0} p$ with $B_0 > \max_i a_i$.
-/

public section

namespace JSP000679

open Nat Finset

/-! ### 1. Basic primorial and totient helpers -/

private def primorialLe (B₀ : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (B₀ + 1)).filter Nat.Prime, p

private lemma primorialLe_pos (B₀ : ℕ) : 1 ≤ primorialLe B₀ :=
  Finset.prod_pos fun _ hp ↦ Nat.Prime.pos (Finset.mem_filter.mp hp).2

private lemma two_le_primorialLe {B₀ : ℕ} (hB₀ : 2 ≤ B₀) : 2 ≤ primorialLe B₀ :=
  Nat.le_of_dvd (primorialLe_pos B₀)
    (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.prime_two⟩))

private lemma prime_dvd_primorialLe {B₀ p : ℕ} (hp : p.Prime) (hpB : p ≤ B₀) :
    p ∣ primorialLe B₀ :=
  Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma coprime_mul_iff_of_primeFactors_dvd {m a W : ℕ} (_ha : 0 < a)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ W) :
    m.Coprime (a * W) ↔ m.Coprime W := by
  refine ⟨fun h ↦ h.coprime_dvd_right (dvd_mul_left W a), fun h ↦ ?_⟩
  refine Nat.coprime_of_dvd fun p hp hpm hp_mul ↦ ?_
  have hpW : p ∣ W := (hp.dvd_mul.mp hp_mul).elim (hdiv p hp) id
  exact hp.not_isUnit (isUnit_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpm hpW))

private lemma selbergSupportFinset_mul_eq {d a W R : ℕ} (ha : 0 < a)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ W) :
    selbergSupportFinset d (a * W) R = selbergSupportFinset d W R := by
  ext v
  simp only [mem_selbergSupportFinset_iff, coprime_mul_iff_of_primeFactors_dvd ha hdiv]

private lemma totient_mul_eq_of_primeFactors_dvd {a W : ℕ} (ha : 0 < a) (hW : 0 < W)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ W) :
    (a * W).totient = a * W.totient := by
  have hpf : (a * W).primeFactors = W.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Nat.mul_eq_zero, ha.ne', hW.ne', or_self,
      not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, (hp.dvd_mul.mp hd).elim (hdiv p hp) id⟩,
      fun ⟨hp, hd⟩ ↦ ⟨hp, hd.trans (dvd_mul_left W a)⟩⟩
  have h1 := Nat.totient_mul_prod_primeFactors (a * W)
  have h2 := Nat.totient_mul_prod_primeFactors W
  rw [hpf] at h1
  have hprod_pos : 0 < ∏ p ∈ W.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod_p_pos : 0 < ∏ p ∈ W.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hEq : (a * W).totient * ∏ p ∈ W.primeFactors, p =
      (a * W.totient) * ∏ p ∈ W.primeFactors, p := by
    calc (a * W).totient * ∏ p ∈ W.primeFactors, p
        = a * W * ∏ p ∈ W.primeFactors, (p - 1) := h1
      _ = a * (W * ∏ p ∈ W.primeFactors, (p - 1)) := by ring
      _ = a * (W.totient * ∏ p ∈ W.primeFactors, p) := by rw [← h2]
      _ = (a * W.totient) * ∏ p ∈ W.primeFactors, p := by ring
  exact Nat.eq_of_mul_eq_mul_right hprod_p_pos hEq

private lemma abs_card_Ioc_modEq_sub_le (lo hi c q : ℕ) (hq : 1 ≤ q) (hlohi : lo ≤ hi) :
    |((((Finset.Ioc lo hi).filter (fun n ↦ n ≡ c [MOD q])).card : ℕ) : ℝ) -
      ((hi - lo : ℕ) : ℝ) / (q : ℝ)| ≤ 2 := by
  have hq_pos : 0 < q := hq
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  let S := (Finset.Ioc lo hi).filter (fun n ↦ n ≡ c [MOD q])
  let r := c % q
  have hr : r < q := Nat.mod_lt c hq_pos
  let mLo := lo / q + 1
  let mHi := hi / q + 1
  let f : ℕ → ℕ := fun n ↦ (n - r) / q
  -- Count via explicit injection into `[lo / q, hi / q + 1)` and surjection from `(lo / q, hi / q]`
  have hcard_le : S.card ≤ (hi - lo) / q + 1 := by
    by_cases hne : S.Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      have hmin : S.min' ⟨n₀, hn₀⟩ ∈ S := Finset.min'_mem S ⟨n₀, hn₀⟩
      let a := S.min' ⟨n₀, hn₀⟩
      have hsub : S ⊆ (Finset.range ((hi - lo) / q + 1)).image (fun k ↦ a + k * q) := by
        intro n hn
        have han : a ≤ n := Finset.min'_le S n hn
        have hmod : n ≡ a [MOD q] :=
          (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hmin).2.symm
        have hdvd : q ∣ n - a := (Nat.modEq_iff_dvd' han).mp hmod.symm
        obtain ⟨k, hk⟩ := hdvd
        have hlo_a : lo < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmin).1).1
        have hn_hi : n ≤ hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
        have hkq : k * q ≤ hi - lo := by
          have : q * k ≤ hi - lo := by omega
          linarith
        have hk_le : k ≤ (hi - lo) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hkq
        refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
        have : n = a + q * k := by omega
        linarith
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcard_ge : (hi - lo) / q ≤ S.card := by
    let first := lo + 1 + (q - ((lo + 1 + q - r) % q)) % q
    have hfirst_lo : lo < first := by dsimp [first]; omega
    have hfirst_le : first < lo + 1 + q := by
      have : (q - ((lo + 1 + q - r) % q)) % q < q := Nat.mod_lt _ hq_pos
      dsimp [first]; omega
    have hfirst_mod : first ≡ c [MOD q] := by
      rw [Nat.ModEq]
      have h1 : (lo + 1 + q - r) % q < q := Nat.mod_lt _ hq_pos
      have h2 : (first + q - r) % q = 0 := by
        dsimp [first]
        by_cases hz : (lo + 1 + q - r) % q = 0
        · rw [hz]; simp [hz]
        · have hsub : q - (lo + 1 + q - r) % q < q := by omega
          rw [Nat.mod_eq_of_lt hsub]
          have : lo + 1 + (q - (lo + 1 + q - r) % q) + q - r =
              (lo + 1 + q - r) + (q - (lo + 1 + q - r) % q) := by omega
          rw [this, Nat.add_mod, Nat.mod_eq_of_lt hsub]
          have hdiv := Nat.div_add_mod (lo + 1 + q - r) q
          have : (lo + 1 + q - r) % q + (q - (lo + 1 + q - r) % q) = q := by omega
          rw [this, Nat.mod_self]
      have h3 : q ∣ first + q - r := Nat.dvd_of_mod_eq_zero h2
      have h4 : first ≡ r [MOD q] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨1 - (((first + q - r) / q : ℕ) : ℤ), ?_⟩
        have h5 : first + q - r = q * ((first + q - r) / q) :=
          (Nat.mul_div_cancel' h3).symm
        have h5Z : ((first : ℤ) + (q : ℤ) - (r : ℤ)) = (q : ℤ) * (((first + q - r) / q : ℕ) : ℤ) := by
          have := congr_arg (Nat.cast : ℕ → ℤ) h5
          rw [Nat.cast_sub (by omega : r ≤ first + q), Nat.cast_add, Nat.cast_mul] at this
          exact this
        have h6 : (r : ℤ) - (first : ℤ) = (q : ℤ) - ((first : ℤ) + (q : ℤ) - (r : ℤ)) := by ring
        rw [h6, h5Z]; ring
      exact h4.trans (Nat.mod_modEq c q)
    let img := (Finset.range ((hi - lo) / q)).image (fun k ↦ first + k * q)
    have hsub : img ⊆ S := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hk_lt : k < (hi - lo) / q := Finset.mem_range.mp hk
      have hkq : (k + 1) * q ≤ hi - lo := by
        have := Nat.mul_le_mul_right q (show k + 1 ≤ (hi - lo) / q by omega)
        exact this.trans (Nat.div_mul_le_self (hi - lo) q)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have hfirst_le' : first ≤ lo + q := by omega
        have hk_mul : k * q + q = (k + 1) * q := by ring
        omega
      calc first + k * q ≡ first + 0 [MOD q] :=
            Nat.ModEq.add_left first (Nat.modEq_zero_iff_dvd.mpr ⟨k, by ring⟩)
        _ = first := by ring
        _ ≡ c [MOD q] := hfirst_mod
    have hinj : Function.Injective (fun k ↦ first + k * q) := fun k₁ k₂ h ↦
      Nat.eq_of_mul_eq_mul_right hq_pos (Nat.add_left_cancel h)
    calc (hi - lo) / q
        = (Finset.range ((hi - lo) / q)).card := (Finset.card_range _).symm
      _ = img.card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hdiv_le : (((hi - lo) / q : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hq_real]; exact_mod_cast Nat.div_mul_le_self (hi - lo) q
  have hdiv_ge : ((hi - lo : ℕ) : ℝ) / (q : ℝ) - 1 ≤ (((hi - lo) / q : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hq_real]
    have hnat : hi - lo < q * ((hi - lo) / q + 1) := by
      have := Nat.div_add_mod (hi - lo) q
      have := Nat.mod_lt (hi - lo) hq_pos
      nlinarith
    have hreal : ((hi - lo : ℕ) : ℝ) ≤ (q : ℝ) * ((((hi - lo) / q : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat.le
    linarith
  have hcard_le_r : (S.card : ℝ) ≤ (((hi - lo) / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
  have hcard_ge_r : (((hi - lo) / q : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma pos_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : 1 ≤ v i := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  exact Nat.pos_of_ne_zero
    (hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i))).ne_zero

private lemma coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) (i : Fin r) : (v i).Coprime W :=
  (mem_selbergSupportFinset_iff.mp hv).2.2.coprime_dvd_left
    (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

private lemma pairwise_coprime_of_mem_selbergSupportFinset {r W R : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ selbergSupportFinset r W R) : Pairwise fun i₁ i₂ ↦ (v i₁).Coprime (v i₂) := by
  obtain ⟨_, hsq, _⟩ := mem_selbergSupportFinset_iff.mp hv
  intro i₁ i₂ hne
  refine Nat.coprime_of_dvd fun p hp hp₁ hp₂ ↦ ?_
  have hdvd : v i₁ * v i₂ ∣ ∏ j, v j := by
    simpa only [Finset.prod_pair hne] using
      Finset.prod_dvd_prod_of_subset ({i₁, i₂} : Finset (Fin r)) Finset.univ v
        (Finset.subset_univ _)
  exact hp.not_isUnit (hsq p ((mul_dvd_mul hp₁ hp₂).trans hdvd))

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i₁ i₂ ↦ (f i₁).Coprime (f i₂)) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hcop_a : (f a).Coprime (∏ b ∈ t, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [Finset.prod_insert ha, Nat.totient_mul hcop_a, Finset.prod_insert ha,
      ih (hcop.mono (Finset.subset_insert a t))]

private lemma totient_mul_prod_lcm_of_crossCoprime {d W W' R : ℕ}
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R)
    (hW'_cop : ∀ m : ℕ, m.Coprime W → m.Coprime W')
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (W' * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)).totient =
      W'.totient * ∏ i : Fin d, (Nat.lcm (v₁' i) (v₂' i)).totient := by
  let m : Fin d → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hm_cop_W' : ∀ i : Fin d, W'.Coprime (m i) := fun i ↦
    (hW'_cop (m i) (((coprime_of_mem_selbergSupportFinset hv₁' i).mul_left
      (coprime_of_mem_selbergSupportFinset hv₂' i)).coprime_dvd_left
      (Nat.lcm_dvd_mul (v₁' i) (v₂' i)))).symm
  have hW'_prod : W'.Coprime (∏ i : Fin d, m i) := Nat.Coprime.prod_right fun i _ ↦ hm_cop_W' i
  have hm_pair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      fun i₁ i₂ ↦ (m i₁).Coprime (m i₂) := by
    intro i₁ _ i₂ _ hne
    have hc1 := pairwise_coprime_of_mem_selbergSupportFinset hv₁' hne
    have hc2 := pairwise_coprime_of_mem_selbergSupportFinset hv₂' hne
    have hmul : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      (hc1.mul_right (hcross i₁ i₂ hne)).mul_left (((hcross i₂ i₁ hne.symm).symm).mul_right hc2)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  rw [Nat.totient_mul hW'_prod, totient_finset_prod_of_pairwise_coprime Finset.univ m hm_pair]

/-! ### 2. CRT lifting for linear forms $a_i n - 1$ -/

private lemma not_exists_dvd_linear_of_not_crossCoprime {r B₀ W R : ℕ}
    {a : Fin r → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    (ha_lt : ∀ i, a i < B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {v₁ v₂ : Fin r → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset r W R)
    (_hv₂ : v₂ ∈ selbergSupportFinset r W R)
    (hnot : ¬ ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ W ∣ n ∧ ∀ i : Fin r, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1) := by
  rintro ⟨n, hn_pos, hnW, hdvd⟩
  push Not at hnot
  obtain ⟨i₁, i₂, hne, hnc⟩ := hnot
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hd1 : p ∣ a i₁ * n - 1 := hp1.trans (hdvd i₁).1
  have hd2 : p ∣ a i₂ * n - 1 := hp2.trans (hdvd i₂).2
  have ha1n : 1 ≤ a i₁ * n := Nat.mul_pos (ha_pos i₁) hn_pos
  have ha2n : 1 ≤ a i₂ * n := Nat.mul_pos (ha_pos i₂) hn_pos
  have hp_diff : p ∣ Int.natAbs ((a i₁ : ℤ) - a i₂) := by
    have hz1 : (p : ℤ) ∣ (a i₁ : ℤ) * n - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd1; rwa [Nat.cast_sub ha1n, Nat.cast_mul, Nat.cast_one] at this
    have hz2 : (p : ℤ) ∣ (a i₂ : ℤ) * n - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd2; rwa [Nat.cast_sub ha2n, Nat.cast_mul, Nat.cast_one] at this
    have hsub : (p : ℤ) ∣ ((a i₁ : ℤ) - a i₂) * n := by
      have := dvd_sub hz1 hz2
      convert this using 1; ring
    have hp_ndvd_n : ¬ p ∣ n := by
      intro hpn
      have hz_n : (p : ℤ) ∣ (a i₁ : ℤ) * n :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) _
      have hz_one : (p : ℤ) ∣ 1 := by
        have := dvd_sub hz_n hz1
        convert this using 1; ring
      exact hp.not_isUnit (isUnit_of_dvd_one (Int.natCast_dvd_natCast.mp hz_one))
    have hp_ndvd_nZ : ¬ (p : ℤ) ∣ (n : ℤ) := fun h ↦ hp_ndvd_n (Int.natCast_dvd_natCast.mp h)
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdZ : (p : ℤ) ∣ (a i₁ : ℤ) - a i₂ := (hp_primeZ.dvd_or_dvd hsub).resolve_right hp_ndvd_nZ
    have hd_abs : (p : ℤ) ∣ ((Int.natAbs ((a i₁ : ℤ) - a i₂) : ℕ) : ℤ) :=
      Int.dvd_natAbs.mpr hdZ
    exact Int.natCast_dvd_natCast.mp hd_abs
  have hdiff_pos : 0 < Int.natAbs ((a i₁ : ℤ) - a i₂) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (fun h ↦ hne (ha_inj h))))
  have hdiff_le : Int.natAbs ((a i₁ : ℤ) - a i₂) ≤ B₀ := by
    have h1 := ha_lt i₁; have h2 := ha_lt i₂; omega
  have hp_le : p ≤ B₀ := (Nat.le_of_dvd hdiff_pos hp_diff).trans hdiff_le
  have hpW : p ∣ W := hW_primes p hp hp_le
  exact hp.not_isUnit (isUnit_of_dvd_one ((coprime_of_mem_selbergSupportFinset hv₁ i₁).gcd_eq_one ▸
    Nat.dvd_gcd hp1 hpW))

private lemma exists_linear_s1_crt_residue {r B₀ W R : ℕ} (_hW : 1 ≤ W)
    {a : Fin r → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {v₁ v₂ : Fin r → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset r W R)
    (hv₂ : v₂ ∈ selbergSupportFinset r W R)
    (hcross : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)) :
    let M := ∏ i : Fin r, Nat.lcm (v₁ i) (v₂ i)
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((W ∣ n ∧ ∀ i : Fin r, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1)) ↔
        n ≡ c [MOD W * M]) := by
  intro M
  let m : Fin r → ℕ := fun i ↦ Nat.lcm (v₁ i) (v₂ i)
  have hm_pos : ∀ i, 0 < m i := fun i ↦
    Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁ i) (pos_of_mem_selbergSupportFinset hv₂ i)
  have hm_cop_W : ∀ i, (m i).Coprime W := fun i ↦
    ((coprime_of_mem_selbergSupportFinset hv₁ i).mul_left
      (coprime_of_mem_selbergSupportFinset hv₂ i)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have hm_pair : Pairwise fun i₁ i₂ ↦ (m i₁).Coprime (m i₂) := by
    intro i₁ i₂ hne
    have hc1 := pairwise_coprime_of_mem_selbergSupportFinset hv₁ hne
    have hc2 := pairwise_coprime_of_mem_selbergSupportFinset hv₂ hne
    have hmul : (v₁ i₁ * v₂ i₁).Coprime (v₁ i₂ * v₂ i₂) :=
      (hc1.mul_right (hcross i₁ i₂ hne)).mul_left (((hcross i₂ i₁ hne.symm).symm).mul_right hc2)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  have ha_cop_m : ∀ i, (a i).Coprime (m i) := fun i ↦
    Nat.coprime_of_dvd fun p hp hpa hpm ↦
      hp.not_isUnit (isUnit_of_dvd_one ((hm_cop_W i).gcd_eq_one ▸
        Nat.dvd_gcd hpm (hW_primes p hp ((Nat.le_of_dvd (ha_pos i) hpa).trans (ha_lt i).le))))
  -- Build residue for each i: n ≡ (a i)⁻¹ mod m i
  let res : Fin r → ℕ := fun i ↦
    letI : NeZero (m i) := ⟨(hm_pos i).ne'⟩
    ((a i : ZMod (m i))⁻¹).val
  have hres_iff : ∀ (i : Fin r) (n : ℕ), 1 ≤ n →
      ((v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1)) ↔ n ≡ res i [MOD m i]) := by
    intro i n hn
    rw [← Nat.lcm_dvd_iff]
    let _ : NeZero (m i) := ⟨(hm_pos i).ne'⟩
    have hunit : IsUnit (a i : ZMod (m i)) := (ZMod.isUnit_iff_coprime (a i) (m i)).mpr (ha_cop_m i)
    have han_pos : 1 ≤ a i * n := Nat.mul_pos (ha_pos i) hn
    have hdvd_zmod : m i ∣ (a i * n - 1) ↔ (a i : ZMod (m i)) * (n : ZMod (m i)) = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub han_pos, Nat.cast_mul, Nat.cast_one,
        sub_eq_zero]
    rw [hdvd_zmod, ← ZMod.natCast_eq_natCast_iff]
    change (a i : ZMod (m i)) * (n : ZMod (m i)) = 1 ↔
      (n : ZMod (m i)) = (((a i : ZMod (m i))⁻¹).val : ZMod (m i))
    rw [ZMod.natCast_zmod_val]
    constructor
    · intro h
      have := congr_arg (fun z : ZMod (m i) ↦ (a i : ZMod (m i))⁻¹ * z) h
      simpa [← mul_assoc, ZMod.inv_mul_of_unit _ hunit] using this
    · intro h
      rw [h, ZMod.mul_inv_of_unit _ hunit]
  -- Combine `res` across `Fin r` via `Nat.chineseRemainderOfFinset`
  have hcrt_r := Nat.chineseRemainderOfFinset res m Finset.univ
    (fun i _ ↦ (hm_pos i).ne')
    (fun i₁ _ i₂ _ hne ↦ hm_pair hne)
  let c₀ := hcrt_r.val
  have hc₀ : ∀ i, c₀ ≡ res i [MOD m i] := fun i ↦ hcrt_r.property i (Finset.mem_univ i)
  have hM_cop_W : W.Coprime M := Nat.Coprime.prod_right fun i _ ↦ (hm_cop_W i).symm
  let c := (Nat.chineseRemainder hM_cop_W 0 c₀).val
  have hcW : c ≡ 0 [MOD W] := (Nat.chineseRemainder hM_cop_W 0 c₀).property.1
  have hcM : c ≡ c₀ [MOD M] := (Nat.chineseRemainder hM_cop_W 0 c₀).property.2
  refine ⟨c, fun n hn ↦ ?_⟩
  rw [Nat.modEq_and_modEq_iff_modEq_mul hM_cop_W |>.symm]
  refine and_congr ?_ ?_
  · rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hcW.symm, fun h ↦ h.trans hcW⟩
  · constructor
    · intro hall
      have hmi : ∀ i ∈ (Finset.univ : Finset (Fin r)), n ≡ c [MOD m i] := fun i _ ↦
        (((hres_iff i n hn).mp (hall i)).trans (hc₀ i).symm).trans
          (hcM.symm.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i)))
      have hdvdZ : (M : ℤ) ∣ (c : ℤ) - n := by
        have h := Finset.prod_dvd_of_coprime
          (fun i₁ _ i₂ _ hne ↦ Nat.isCoprime_iff_coprime.mpr (hm_pair hne)) fun i hi ↦ by
            have h1 : (m i : ℤ) ∣ -((n : ℤ) - c) := (Nat.modEq_iff_dvd.mp (hmi i hi).symm).neg_right
            convert h1 using 1
        simpa [M, m, Nat.cast_prod] using h
      exact (Nat.modEq_iff_dvd.mpr (by convert hdvdZ.neg_right using 1; ring)).symm
    · intro hnM i
      refine (hres_iff i n hn).mpr ?_
      exact ((hnM.trans hcM).of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i))).trans (hc₀ i)

private lemma exists_linear_s2_crt_residue {d B₀ W R : ℕ} (hW : 1 ≤ W)
    {a : Fin (d + 1) → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    (ha_lt : ∀ i, a i < B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (j : Fin (d + 1))
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    let Wj := a j * W
    let M := ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)
    ∃ c : ℕ, c.Coprime (Wj * M) ∧
      ∀ p : ℕ,
        (p ≡ c [MOD Wj * M] ↔
          ∃ n : ℕ, 1 ≤ n ∧ p + 1 = a j * n ∧ W ∣ n ∧
            ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) ∧
              v₂' i ∣ (a (j.succAbove i) * n - 1)) := by
  intro Wj M
  let a' : Fin d → ℕ := fun i ↦ a (j.succAbove i)
  let m : Fin d → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hWj_pos : 1 ≤ Wj := Nat.mul_pos (ha_pos j) hW
  have hm_pos : ∀ i, 0 < m i := fun i ↦
    Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁' i) (pos_of_mem_selbergSupportFinset hv₂' i)
  have hm_cop_W : ∀ i, (m i).Coprime W := fun i ↦
    ((coprime_of_mem_selbergSupportFinset hv₁' i).mul_left
      (coprime_of_mem_selbergSupportFinset hv₂' i)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have ha_dvd_W : ∀ l : Fin (d + 1), ∀ q : ℕ, q.Prime → q ∣ a l → q ∣ W := fun l q hq hqa ↦
    hW_primes q hq ((Nat.le_of_dvd (ha_pos l) hqa).trans (ha_lt l).le)
  have hm_cop_Wj : ∀ i, (m i).Coprime Wj := fun i ↦
    (coprime_mul_iff_of_primeFactors_dvd (ha_pos j) (ha_dvd_W j)).mpr (hm_cop_W i)
  have hm_cop_al : ∀ (i : Fin d) (l : Fin (d + 1)), (m i).Coprime (a l) := fun i l ↦
    Nat.coprime_of_dvd fun q hq hqm hqa ↦
      hq.not_isUnit (isUnit_of_dvd_one ((hm_cop_W i).gcd_eq_one ▸ Nat.dvd_gcd hqm (ha_dvd_W l q hq hqa)))
  have hm_pair : Pairwise fun i₁ i₂ ↦ (m i₁).Coprime (m i₂) := by
    intro i₁ i₂ hne
    have hc1 := pairwise_coprime_of_mem_selbergSupportFinset hv₁' hne
    have hc2 := pairwise_coprime_of_mem_selbergSupportFinset hv₂' hne
    have hmul : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      (hc1.mul_right (hcross i₁ i₂ hne)).mul_left (((hcross i₂ i₁ hne.symm).symm).mul_right hc2)
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  -- Residue modulo m i: a' i * (p + 1) ≡ a j [MOD m i]
  let res : Fin d → ℕ := fun i ↦
    letI : NeZero (m i) := ⟨(hm_pos i).ne'⟩
    ((a' i : ZMod (m i))⁻¹ * (a j : ZMod (m i)) - 1).val
  have hres_iff : ∀ (i : Fin d) (p : ℕ),
      (p ≡ res i [MOD m i] ↔ (m i : ℤ) ∣ (a' i : ℤ) * (p + 1) - a j) := by
    intro i p
    let _ : NeZero (m i) := ⟨(hm_pos i).ne'⟩
    have hunit : IsUnit (a' i : ZMod (m i)) :=
      (ZMod.isUnit_iff_coprime (a' i) (m i)).mpr (hm_cop_al i (j.succAbove i)).symm
    rw [← ZMod.natCast_eq_natCast_iff]
    change (p : ZMod (m i)) = ((a' i : ZMod (m i))⁻¹ * (a j : ZMod (m i)) - 1).val ↔ _
    rw [ZMod.natCast_zmod_val, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor
    · intro h
      rw [h, sub_add_cancel, ← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul, sub_self]
    · intro h
      have h1 : (a' i : ZMod (m i)) * ((p : ZMod (m i)) + 1) = (a j : ZMod (m i)) :=
        sub_eq_zero.mp h
      have h2 := congr_arg (fun z : ZMod (m i) ↦ (a' i : ZMod (m i))⁻¹ * z) h1
      simp only [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] at h2
      exact eq_sub_of_add_eq h2
  have hcrt_d := Nat.chineseRemainderOfFinset res m Finset.univ
    (fun i _ ↦ (hm_pos i).ne')
    (fun i₁ _ i₂ _ hne ↦ hm_pair hne)
  let c₀ := hcrt_d.val
  have hc₀ : ∀ i, c₀ ≡ res i [MOD m i] := fun i ↦ hcrt_d.property i (Finset.mem_univ i)
  have hWj_cop_M : Wj.Coprime M := Nat.Coprime.prod_right fun i _ ↦ (hm_cop_Wj i).symm
  let c := (Nat.chineseRemainder hWj_cop_M (Wj - 1) c₀).val
  have hc_Wj : c ≡ Wj - 1 [MOD Wj] := (Nat.chineseRemainder hWj_cop_M (Wj - 1) c₀).property.1
  have hc_M : c ≡ c₀ [MOD M] := (Nat.chineseRemainder hWj_cop_M (Wj - 1) c₀).property.2
  have hc_cop : c.Coprime (Wj * M) := by
    refine Nat.coprime_of_dvd fun q hq hqc hqWM ↦ ?_
    rcases hq.dvd_mul.mp hqWM with hqWj | hqM
    · have hmod := hc_Wj.of_dvd hqWj
      have hc1 : q ∣ c + 1 := by
        have hsum : c + 1 ≡ Wj - 1 + 1 [MOD q] := hmod.add_right 1
        rw [Nat.sub_add_cancel hWj_pos] at hsum
        exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr hqWj))
      exact hq.not_isUnit (isUnit_of_dvd_one ((Nat.dvd_add_right hqc).mp hc1))
    · have hex_i : ∃ i ∈ (Finset.univ : Finset (Fin d)), q ∣ m i := by
        have hmem : ∀ s : Finset (Fin d), q ∣ ∏ i ∈ s, m i → ∃ i ∈ s, q ∣ m i := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h; simp only [Finset.prod_empty] at h; exact absurd (isUnit_of_dvd_one h) hq.not_isUnit
          | @insert x t hx ih =>
            intro h; rw [Finset.prod_insert hx] at h
            rcases hq.dvd_mul.mp h with h1 | h2
            · exact ⟨x, Finset.mem_insert_self x t, h1⟩
            · obtain ⟨i, hi, hqi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
        exact hmem Finset.univ hqM
      obtain ⟨i, _, hqmi⟩ := hex_i
      have hmod_i : c ≡ res i [MOD m i] :=
        (hc_M.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i))).trans (hc₀ i)
      have hz_dvd : (q : ℤ) ∣ (a' i : ℤ) * (c + 1) - a j :=
        (Int.natCast_dvd_natCast.mpr hqmi).trans ((hres_iff i c).mp hmod_i)
      have hq_diff : (q : ℤ) ∣ (a' i : ℤ) - a j := by
        have hqcZ : (q : ℤ) ∣ (a' i : ℤ) * c :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqc) _
        have := dvd_sub hz_dvd hqcZ
        convert this using 1; ring
      have hdiff_pos : 0 < Int.natAbs ((a' i : ℤ) - a j) :=
        Int.natAbs_pos.mpr (sub_ne_zero.mpr (by
          exact_mod_cast (fun heq ↦ (Fin.succAbove_ne j i) (ha_inj heq))))
      have hdiff_le : Int.natAbs ((a' i : ℤ) - a j) ≤ B₀ := by
        have h1 : a' i < B₀ := ha_lt (j.succAbove i); have h2 : a j < B₀ := ha_lt j; omega
      have hqW : q ∣ W :=
        hW_primes q hq ((Nat.le_of_dvd hdiff_pos
          (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq_diff))).trans hdiff_le)
      exact hq.not_isUnit (isUnit_of_dvd_one ((hm_cop_W i).gcd_eq_one ▸ Nat.dvd_gcd hqmi hqW))
  refine ⟨c, hc_cop, fun p ↦ ?_⟩
  rw [(Nat.modEq_and_modEq_iff_modEq_mul hWj_cop_M).symm]
  constructor
  · rintro ⟨hpWj, hpM⟩
    have hp1_Wj : Wj ∣ p + 1 := by
      have hsum : p + 1 ≡ Wj - 1 + 1 [MOD Wj] := (hpWj.trans hc_Wj).add_right 1
      rw [Nat.sub_add_cancel hWj_pos] at hsum
      exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    obtain ⟨t, ht⟩ := hp1_Wj
    refine ⟨W * t, ?_, ?_, dvd_mul_right W t, ?_⟩
    · by_contra h0
      have : t = 0 := by
        have : W * t = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
      subst this; omega
    · dsimp [Wj] at ht; linarith
    · intro i
      have hmod_i : p ≡ res i [MOD m i] :=
        ((hpM.trans hc_M).of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i))).trans (hc₀ i)
      have hz_dvd : (m i : ℤ) ∣ (a' i : ℤ) * (p + 1) - a j := (hres_iff i p).mp hmod_i
      have hmul_eq : (a' i : ℤ) * (p + 1) - a j = (a j : ℤ) * ((a' i : ℤ) * (W * t) - 1) := by
        have htZ : (p : ℤ) + 1 = (a j : ℤ) * ((W : ℤ) * t) := by
          have := congr_arg (Nat.cast : ℕ → ℤ) ht
          push_cast [Wj] at this; linarith
        rw [htZ]; ring
      rw [hmul_eq] at hz_dvd
      have hcopZ : IsCoprime (m i : ℤ) (a j : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (hm_cop_al i j)
      have hmi_dvdZ : (m i : ℤ) ∣ (a' i : ℤ) * (W * t) - 1 :=
        IsCoprime.dvd_of_dvd_mul_left hcopZ hz_dvd
      have hn_pos : 1 ≤ W * t := by
        by_contra h0
        have : t = 0 := (Nat.mul_eq_zero.mp (by omega : W * t = 0)).resolve_left (by omega)
        subst this; omega
      have han_pos : 1 ≤ a' i * (W * t) := Nat.mul_pos (ha_pos (j.succAbove i)) hn_pos
      have hmi_dvd : m i ∣ a' i * (W * t) - 1 := by
        refine Int.natCast_dvd_natCast.mp ?_
        rwa [Nat.cast_sub han_pos, Nat.cast_mul, Nat.cast_one]
      exact Nat.lcm_dvd_iff.mp hmi_dvd
  · rintro ⟨n, hn1, hp1, hnW, hdvd⟩
    obtain ⟨t, rfl⟩ := hnW
    refine ⟨?_, ?_⟩
    · have hp1_Wj : Wj ∣ p + 1 := ⟨t, by dsimp [Wj]; linarith⟩
      have hsum : p + 1 ≡ c + 1 [MOD Wj] := by
        have h1 : p + 1 ≡ 0 [MOD Wj] := Nat.modEq_zero_iff_dvd.mpr hp1_Wj
        have h2 : c + 1 ≡ 0 [MOD Wj] := by
          have := hc_Wj.add_right 1
          rw [Nat.sub_add_cancel hWj_pos] at this
          exact this.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
        exact h1.trans h2.symm
      exact Nat.ModEq.add_right_cancel' 1 hsum
    · have hmi : ∀ i ∈ (Finset.univ : Finset (Fin d)), p ≡ c [MOD m i] := fun i _ ↦ by
        have hmi_dvd : m i ∣ a' i * (W * t) - 1 := Nat.lcm_dvd_iff.mpr (hdvd i)
        have han_pos : 1 ≤ a' i * (W * t) := Nat.mul_pos (ha_pos (j.succAbove i)) hn1
        have hmi_dvdZ : (m i : ℤ) ∣ (a' i : ℤ) * (W * t) - 1 := by
          have := Int.natCast_dvd_natCast.mpr hmi_dvd
          rwa [Nat.cast_sub han_pos, Nat.cast_mul, Nat.cast_one] at this
        have hz_dvd : (m i : ℤ) ∣ (a' i : ℤ) * (p + 1) - a j := by
          have hp1Z : (p : ℤ) + 1 = (a j : ℤ) * ((W : ℤ) * t) := by
            have := congr_arg (Nat.cast : ℕ → ℤ) hp1
            push_cast at this; linarith
          rw [hp1Z]
          convert dvd_mul_of_dvd_right hmi_dvdZ (a j : ℤ) using 1; ring
        have hmod_res := (hres_iff i p).mpr hz_dvd
        exact (hmod_res.trans (hc₀ i).symm).trans
          (hc_M.symm.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i)))
      have hdvdM : (M : ℤ) ∣ (c : ℤ) - p := by
        have h := Finset.prod_dvd_of_coprime
          (fun i₁ _ i₂ _ hne ↦ Nat.isCoprime_iff_coprime.mpr (hm_pair hne)) fun i hi ↦
            Nat.modEq_iff_dvd.mp (hmi i hi)
        simpa [M, m, Nat.cast_prod] using h
      exact (Nat.modEq_iff_dvd.mpr (by convert hdvdM.neg_right using 1; ring)).symm

/-! ### 3. Linear-form Selberg sieve moments $S_1$ and $S_2$ -/

private def linWindow (N W : ℕ) : Finset ℕ :=
  (Finset.Ioc N (4 * N)).filter (fun n ↦ W ∣ n)

private noncomputable def linSieveSum (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (a : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  ∑ v ∈ selbergSupportFinset (d + 1) W R,
    if ∀ i, v i ∣ (a i * n - 1) then selbergTupleLambda W R y v else 0

private noncomputable def linSieveWeight (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (a : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  (linSieveSum d W R y a n) ^ 2

private noncomputable def linDForm (d W R : ℕ) : ℝ :=
  ∑ u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ sqfreeCoprimeFinset W R),
    (maynardSimplexTuple (d + 1) W R u) ^ 2 / ∏ i : Fin (d + 1), ((u i).totient : ℝ)

private noncomputable def linNDiagForm (d W R : ℕ) : ℝ :=
  ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
    (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
      (∑ r₀ ∈ sqfreeCoprimeFinset W R,
        maynardSimplexTuple (d + 1) W R (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2

private lemma sum_linSieveWeight_eq {d W R N : ℕ} (y : (Fin (d + 1) → ℕ) → ℝ)
    (a : Fin (d + 1) → ℕ) :
    (∑ n ∈ linWindow N W, linSieveWeight d W R y a n) =
      ∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
        ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ *
            ((((linWindow N W).filter
              (fun n ↦ ∀ i, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1))).card : ℕ) : ℝ) := by
  have hpt : ∀ n : ℕ, linSieveWeight d W R y a n =
      ∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
        ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
          if ∀ i, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1) then
            selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂
          else 0 := fun n ↦ by
    unfold linSieveWeight linSieveSum
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    by_cases h1 : ∀ i, v₁ i ∣ (a i * n - 1) <;>
      by_cases h2 : ∀ i, v₂ i ∣ (a i * n - 1) <;> simp [forall_and, h1, h2]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma lin_s1_pair_le {d B₀ W R N : ℕ} (hW : 1 ≤ W)
    {a : Fin (d + 1) → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    (ha_lt : ∀ i, a i < B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (y : (Fin (d + 1) → ℕ) → ℝ)
    {v₁ v₂ : Fin (d + 1) → ℕ} (hv₁ : v₁ ∈ selbergSupportFinset (d + 1) W R)
    (hv₂ : v₂ ∈ selbergSupportFinset (d + 1) W R) :
    let lam₁ := selbergTupleLambda W R y v₁
    let lam₂ := selbergTupleLambda W R y v₂
    lam₁ * lam₂ *
      ((((linWindow N W).filter
        (fun n ↦ ∀ i, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1))).card : ℕ) : ℝ) ≤
      (3 * (N : ℝ) / (W : ℝ)) *
        (if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) + 2 * (|lam₁| * |lam₂|) := by
  intro lam₁ lam₂
  by_cases hcross : ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
  · obtain ⟨c, hc_iff⟩ :=
      exists_linear_s1_crt_residue hW ha_pos ha_lt hW_primes hv₁ hv₂ hcross
    set M := ∏ i : Fin (d + 1), Nat.lcm (v₁ i) (v₂ i)
    have hM_pos : 1 ≤ M := Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁ i) (pos_of_mem_selbergSupportFinset hv₂ i)
    have hfilt_eq : (linWindow N W).filter
        (fun n ↦ ∀ i, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1)) =
        (Finset.Ioc N (4 * N)).filter (fun n ↦ n ≡ c [MOD W * M]) := by
      ext n
      simp only [linWindow, Finset.mem_filter, and_assoc]
      exact and_congr_right fun hn_Ioc ↦
        hc_iff n (by have := (Finset.mem_Ioc.mp hn_Ioc).1; omega)
    rw [hfilt_eq, ite_eq_left hcross]
    set cnt : ℝ :=
      ((((Finset.Ioc N (4 * N)).filter (fun n ↦ n ≡ c [MOD W * M])).card : ℕ) : ℝ)
    have habs := abs_card_Ioc_modEq_sub_le N (4 * N) c (W * M) (Nat.mul_pos hW hM_pos) (by omega)
    have hlen : ((4 * N - N : ℕ) : ℝ) / ((W * M : ℕ) : ℝ) =
        (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ) := by
      rw [show 4 * N - N = 3 * N by omega]; push_cast; ring
    rw [hlen] at habs
    set δ : ℝ := cnt - (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ)
    have hcnt_eq : cnt = (3 * (N : ℝ) / (W : ℝ)) / (M : ℝ) + δ := by dsimp [δ]; ring
    have hM_cast : (M : ℝ) = ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ) := by
      dsimp [M]; push_cast; rfl
    have hprod_err : lam₁ * lam₂ * δ ≤ 2 * (|lam₁| * |lam₂|) := by
      calc lam₁ * lam₂ * δ ≤ |lam₁ * lam₂ * δ| := le_abs_self _
        _ = (|lam₁| * |lam₂|) * |δ| := by rw [abs_mul, abs_mul]
        _ ≤ (|lam₁| * |lam₂|) * 2 := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 2 * (|lam₁| * |lam₂|) := mul_comm _ _
    have hmain_eq : lam₁ * lam₂ * ((3 * (N : ℝ) / (W : ℝ)) / (M : ℝ)) =
        (3 * (N : ℝ) / (W : ℝ)) *
          (lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)) := by
      rw [hM_cast]; ring
    change lam₁ * lam₂ * cnt ≤ _
    rw [hcnt_eq, mul_add, hmain_eq]
    linarith
  · have hemp : (linWindow N W).filter
        (fun n ↦ ∀ i, v₁ i ∣ (a i * n - 1) ∧ v₂ i ∣ (a i * n - 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_dvd⟩
      exact not_exists_dvd_linear_of_not_crossCoprime ha_pos ha_inj ha_lt hW_primes hv₁ hv₂ hcross
        ⟨n, by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_I).1).1; omega,
          (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
    rw [hemp, ite_eq_right hcross]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
    positivity

private lemma sum_linSieveWeight_le {d B₀ W R N : ℕ} {c_base : ℝ}
    (hW : 2 ≤ W) (hR : 2 ≤ R) (hc_pos : 0 < c_base)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {a : Fin (d + 1) → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    (ha_lt : ∀ i, a i < B₀)
    (hQ1_le : (∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
      ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) v₁ *
            selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (3 / 2 : ℝ) * linDForm d W R)
    (hD_low : c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) ≤ linDForm d W R)
    (hrem_S1 : 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
      (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 ≤
        ((N : ℝ) / (W : ℝ)) * (c_base / 2)) :
    (∑ n ∈ linWindow N W,
      linSieveWeight d W R (maynardSimplexTuple (d + 1) W R) a n) ≤
      6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R := by
  have hR1 : 1 ≤ R := by omega
  set y := maynardSimplexTuple (d + 1) W R
  set S_sup := selbergSupportFinset (d + 1) W R
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦ abs_le.mpr
    ⟨by linarith [maynardSimplexTuple_nonneg (d + 1) W R r],
      maynardSimplexTuple_le_one (d + 1) W R r⟩
  have hsum_lam_abs : (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ≤
      (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) := by
    calc ∑ v ∈ S_sup, |selbergTupleLambda W R y v|
        ≤ ∑ _v ∈ S_sup, (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
          Finset.sum_le_sum fun v _ ↦ abs_selbergTupleLambda_le (by omega) hR1 hy_abs v
      _ = (S_sup.card : ℝ) * (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
            (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
          mul_le_mul_of_nonneg_right (card_selbergSupportFinset_le (d + 1) W hR1)
            (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
  have hc_le_D : c_base ≤ linDForm d W R :=
    (le_mul_of_one_le_right hc_pos.le
      (one_le_pow₀ (one_le_sqfreeTotientSum (by exact_mod_cast hR1)))).trans hD_low
  have herr_sum : 2 * ((∑ v ∈ S_sup, |selbergTupleLambda W R y v|) *
      (∑ v ∈ S_sup, |selbergTupleLambda W R y v|)) ≤
        ((N : ℝ) / (W : ℝ)) * (linDForm d W R / 2) := by
    rw [← sq]
    calc 2 * (∑ v ∈ S_sup, |selbergTupleLambda W R y v|) ^ 2
        ≤ 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
            (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_lam_abs 2)
            (by norm_num)
      _ ≤ ((N : ℝ) / (W : ℝ)) * (c_base / 2) := hrem_S1
      _ ≤ ((N : ℝ) / (W : ℝ)) * (linDForm d W R / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [sum_linSieveWeight_eq]
  have hpair_sum := Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun v₂ hv₂ ↦
    lin_s1_pair_le (R := R) (N := N) (by omega) ha_pos ha_inj ha_lt hW_primes y hv₁ hv₂
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hpair_sum
  refine hpair_sum.trans ?_
  have hmain_mul : (3 * (N : ℝ) / (W : ℝ)) *
      (∑ v₁ ∈ S_sup, ∑ v₂ ∈ S_sup,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * linDForm d W R := by
    calc _ ≤ (3 * (N : ℝ) / (W : ℝ)) * ((3 / 2 : ℝ) * linDForm d W R) :=
          mul_le_mul_of_nonneg_left hQ1_le (by positivity)
      _ = (9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * linDForm d W R := by ring
  have hNW_D_nn : 0 ≤ ((N : ℝ) / (W : ℝ)) * linDForm d W R :=
    mul_nonneg (by positivity) (le_trans hc_pos.le hc_le_D)
  have hdiff : 6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R -
      ((9 / 2 : ℝ) * ((N : ℝ) / (W : ℝ)) * linDForm d W R +
        ((N : ℝ) / (W : ℝ)) * (linDForm d W R / 2)) =
      ((N : ℝ) / (W : ℝ)) * linDForm d W R := by ring
  linarith

private lemma sum_Ioc_prime_log_modEq_eq_thetaIntMod_sub_le {lo hi : ℕ} (hlohi : lo ≤ hi)
    (c q : ℕ) :
    (∑ p ∈ (Finset.Ioc lo hi).filter (fun p ↦ p.Prime ∧ p ≡ c [MOD q]), Real.log (p : ℝ)) =
      Chebyshev.thetaIntMod (hi : ℝ) q (c : ℤ) -
        Chebyshev.thetaIntMod (lo : ℝ) q (c : ℤ) := by
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def,
    Nat.floor_natCast hi, Nat.floor_natCast lo]
  have hsplit : (Finset.Ioc 0 hi).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD q]) =
      (Finset.Ioc 0 lo).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD q]) ∪
        (Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD q]) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hhi⟩, hpr⟩
      by_cases hle : p ≤ lo
      · exact Or.inl ⟨⟨h0, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hhi⟩, hpr⟩
    · rintro (⟨⟨h0, hle⟩, hpr⟩ | ⟨⟨hlo, hhi⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
  have hdisj : Disjoint
      ((Finset.Ioc 0 lo).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD q]))
      ((Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD q])) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hmod_eq : (Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ p ≡ c [MOD q]) =
      (Finset.Ioc lo hi).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD q]) := by
    ext p; simp only [Finset.mem_filter, Int.natCast_modEq_iff]
  rw [hsplit, Finset.sum_union hdisj, hmod_eq]; ring

private lemma sum_prime_log_linSieveWeight_coord_eq {d W R N : ℕ}
    (hN1 : 1 ≤ N) (hRN : R ≤ N) (y : (Fin (d + 1) → ℕ) → ℝ)
    {a : Fin (d + 1) → ℕ} (ha_pos : ∀ i, 0 < a i) (j : Fin (d + 1)) :
    (∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
      Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n) =
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          selbergTupleLambda W R y (j.insertNth 1 v₁') *
            selbergTupleLambda W R y (j.insertNth 1 v₂') *
            (∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime ∧
              ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) ∧
                v₂' i ∣ (a (j.succAbove i) * n - 1)),
              Real.log ((a j * n - 1 : ℕ) : ℝ)) := by
  set P_j := (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime)
  have hpt : ∀ n ∈ P_j,
      Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n =
        ∑ v₁' ∈ selbergSupportFinset d W R,
          ∑ v₂' ∈ selbergSupportFinset d W R,
            if ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) ∧
                v₂' i ∣ (a (j.succAbove i) * n - 1) then
              selbergTupleLambda W R y (j.insertNth 1 v₁') *
                selbergTupleLambda W R y (j.insertNth 1 v₂') *
                Real.log ((a j * n - 1 : ℕ) : ℝ)
            else 0 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_I, hn_pr⟩
    have hNn : N < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_I).1).1
    have hR_le : R ≤ a j * n - 1 := by
      have h1 : 1 * n ≤ a j * n := Nat.mul_le_mul_right n (ha_pos j)
      omega
    have hred := sum_selbergTupleLambda_of_prime (W := W) (R := R) y j
      (n := fun l ↦ a l * n - 1) (fun l ↦ by
        have h1 : 1 * (N + 1) ≤ a l * n := Nat.mul_le_mul (ha_pos l) (by omega)
        omega) hn_pr hR_le
    unfold linSieveWeight linSieveSum
    rw [hred, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
    by_cases h1 : ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) <;>
      by_cases h2 : ∀ i : Fin d, v₂' i ∣ (a (j.succAbove i) * n - 1) <;>
        simp [forall_and, h1, h2]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₂' _ ↦ ?_
  have hflt : P_j.filter (fun n ↦ ∀ i : Fin d,
      v₁' i ∣ (a (j.succAbove i) * n - 1) ∧ v₂' i ∣ (a (j.succAbove i) * n - 1)) =
      (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime ∧ ∀ i : Fin d,
        v₁' i ∣ (a (j.succAbove i) * n - 1) ∧ v₂' i ∣ (a (j.succAbove i) * n - 1)) := by
    dsimp [P_j]; rw [Finset.filter_filter]
  rw [← Finset.sum_filter, hflt, ← Finset.mul_sum]

private lemma lin_s2_pair_theta_ge {d B₀ W R N : ℕ} (hW : 1 ≤ W) (hN1 : 1 ≤ N)
    (hR1 : 1 ≤ R) {a : Fin (d + 1) → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    (ha_lt : ∀ i, a i < B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) (j : Fin (d + 1))
    {v₁' v₂' : Fin d → ℕ} (hv₁' : v₁' ∈ selbergSupportFinset d W R)
    (hv₂' : v₂' ∈ selbergSupportFinset d W R) :
    let Wj := a j * W
    let x₁ : ℝ := ((a j * N - 1 : ℕ) : ℝ)
    let x₂ : ℝ := ((4 * a j * N - 1 : ℕ) : ℝ)
    let Δθ : ℝ := Chebyshev.theta x₂ - Chebyshev.theta x₁
    let Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
    let lam₁' := selbergTupleLambda W R y (j.insertNth 1 v₁')
    let lam₂' := selbergTupleLambda W R y (j.insertNth 1 v₂')
    let q' := Wj * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)
    (Δθ / (Wj.totient : ℝ)) *
        (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
        else 0) -
      Λ_sq *
        ((if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₂ q' else 0) +
          (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₁ q' else 0)) ≤
      lam₁' * lam₂' *
        (∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime ∧
          ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) ∧
            v₂' i ∣ (a (j.succAbove i) * n - 1)),
          Real.log ((a j * n - 1 : ℕ) : ℝ)) := by
  intro Wj x₁ x₂ Δθ Λ_sq lam₁' lam₂' q'
  have ha_dvd_W : ∀ q : ℕ, q.Prime → q ∣ a j → q ∣ W := fun q hq hqa ↦
    hW_primes q hq ((Nat.le_of_dvd (ha_pos j) hqa).trans (ha_lt j).le)
  by_cases hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)
  · obtain ⟨c, hc_cop, hc_iff⟩ :=
      exists_linear_s2_crt_residue hW ha_pos ha_inj ha_lt hW_primes j hv₁' hv₂' hcross
    have hq'_pos : 1 ≤ q' := Nat.mul_pos (Nat.mul_pos (ha_pos j) hW) (Finset.prod_pos fun i _ ↦
      Nat.lcm_pos (pos_of_mem_selbergSupportFinset hv₁' i)
        (pos_of_mem_selbergSupportFinset hv₂' i))
    have hiscop : IsCoprime (c : ℤ) (q' : ℤ) := Nat.isCoprime_iff_coprime.mpr hc_cop
    -- Reindex the n-sum to a p-sum via n ↦ a j * n - 1
    let S_n := (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime ∧
      ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) ∧
        v₂' i ∣ (a (j.succAbove i) * n - 1))
    let S_p := (Finset.Ioc (a j * N - 1) (4 * a j * N - 1)).filter
      (fun p ↦ p.Prime ∧ p ≡ c [MOD q'])
    have hsum_bij : (∑ n ∈ S_n, Real.log ((a j * n - 1 : ℕ) : ℝ)) =
        ∑ p ∈ S_p, Real.log (p : ℝ) := by
      refine Finset.sum_bij (fun n _ ↦ a j * n - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_W, hn_pr, hn_dvd⟩
        rcases Finset.mem_filter.mp hn_W with ⟨hn_Ioc, hn_div⟩
        rcases Finset.mem_Ioc.mp hn_Ioc with ⟨hN_lt, hn_le⟩
        have hlo : a j * N - 1 < a j * n - 1 := by
          have : a j * N < a j * n := Nat.mul_lt_mul_of_pos_left hN_lt (ha_pos j)
          have : 1 ≤ a j * N := Nat.mul_pos (ha_pos j) hN1
          omega
        have hhi : a j * n - 1 ≤ 4 * a j * N - 1 := by
          have : a j * n ≤ 4 * a j * N := by
            have := Nat.mul_le_mul_left (a j) hn_le; linarith
          omega
        have hp_mod : a j * n - 1 ≡ c [MOD q'] :=
          (hc_iff (a j * n - 1)).mpr ⟨n, by omega,
            by have : 1 ≤ a j * n := Nat.mul_pos (ha_pos j) (by omega); omega,
            hn_div, hn_dvd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hn_pr, hp_mod⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 : 1 ≤ a j * n₁ := Nat.mul_pos (ha_pos j)
          (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).1).1; omega)
        have h2 : 1 ≤ a j * n₂ := Nat.mul_pos (ha_pos j)
          (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).1).1; omega)
        exact Nat.eq_of_mul_eq_mul_left (ha_pos j) (by omega)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_Ioc, hp_pr, hp_mod⟩
        rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hlo, hhi⟩
        obtain ⟨n, hn1, hpn, hnW, hdvd⟩ := (hc_iff p).mp hp_mod
        have hN_lt : N < n := by
          by_contra hle; push Not at hle
          have : a j * n ≤ a j * N := Nat.mul_le_mul_left (a j) hle
          omega
        have hn_le : n ≤ 4 * N := by
          by_contra hgt; push Not at hgt
          have : 4 * a j * N < a j * n := by
            have := Nat.mul_lt_mul_of_pos_left hgt (ha_pos j); linarith
          omega
        have hp_eq : a j * n - 1 = p := by omega
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN_lt, hn_le⟩, hnW⟩,
          hp_eq ▸ hp_pr, hdvd⟩, hp_eq⟩
    have hlo_hi : a j * N - 1 ≤ 4 * a j * N - 1 := by
      have : a j * N ≤ 4 * (a j * N) := Nat.le_mul_of_pos_left _ (by decide)
      rw [show 4 * a j * N = 4 * (a j * N) by ring]; omega
    rw [hsum_bij, sum_Ioc_prime_log_modEq_eq_thetaIntMod_sub_le hlo_hi c q',
      ite_eq_left hcross, ite_eq_left hcross, ite_eq_left hcross]
    set T_diff := Chebyshev.thetaIntMod x₂ q' (c : ℤ) - Chebyshev.thetaIntMod x₁ q' (c : ℤ)
    have herr₂ := Chebyshev.abs_thetaIntMod_sub_le_maxThetaModError x₂ hq'_pos hiscop
    have herr₁ := Chebyshev.abs_thetaIntMod_sub_le_maxThetaModError x₁ hq'_pos hiscop
    set δ_θ : ℝ := T_diff - Δθ / (q'.totient : ℝ)
    have hδ_abs : |δ_θ| ≤
        Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q' := by
      have hsplit : δ_θ =
          (Chebyshev.thetaIntMod x₂ q' (c : ℤ) - Chebyshev.theta x₂ / (q'.totient : ℝ)) -
          (Chebyshev.thetaIntMod x₁ q' (c : ℤ) - Chebyshev.theta x₁ / (q'.totient : ℝ)) := by
        dsimp [δ_θ, T_diff, Δθ]; ring
      rw [hsplit]
      exact (abs_sub _ _).trans (_root_.add_le_add herr₂ herr₁)
    have hlam₁_abs : |lam₁'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
      abs_selbergTupleLambda_le (by omega) hR1 hy_abs _
    have hlam₂_abs : |lam₂'| ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
      abs_selbergTupleLambda_le (by omega) hR1 hy_abs _
    have hlam_prod_le : |lam₁' * lam₂'| ≤ Λ_sq := by
      rw [abs_mul]
      calc |lam₁'| * |lam₂'|
          ≤ (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) *
              (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1)) :=
            mul_le_mul hlam₁_abs hlam₂_abs (abs_nonneg _)
              (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
        _ = Λ_sq := by dsimp [Λ_sq]; rw [← _root_.pow_add]; ring_nf
    have hprod_err : -(Λ_sq *
        (Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q')) ≤
        lam₁' * lam₂' * δ_θ := by
      have habs_mul : |lam₁' * lam₂' * δ_θ| ≤
          Λ_sq * (Chebyshev.maxThetaModError x₂ q' + Chebyshev.maxThetaModError x₁ q') := by
        rw [abs_mul]
        exact mul_le_mul hlam_prod_le hδ_abs (abs_nonneg _)
          (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
      linarith [neg_abs_le (lam₁' * lam₂' * δ_θ)]
    have htot_eq : (q'.totient : ℝ) =
        (Wj.totient : ℝ) * ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ) := by
      have hnat := totient_mul_prod_lcm_of_crossCoprime (W' := Wj) hv₁' hv₂'
        (fun m hm ↦ (coprime_mul_iff_of_primeFactors_dvd (ha_pos j) ha_dvd_W).mpr hm) hcross
      dsimp [q']; rw [hnat, Nat.cast_mul, Nat.cast_prod]
    have hmain_eq : lam₁' * lam₂' * (Δθ / (q'.totient : ℝ)) =
        (Δθ / (Wj.totient : ℝ)) *
          (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) := by
      rw [htot_eq]; ring
    have hT_eq : T_diff = Δθ / (q'.totient : ℝ) + δ_θ := by dsimp [δ_θ]; ring
    have hRHS : lam₁' * lam₂' * T_diff =
        (Δθ / (Wj.totient : ℝ)) *
          (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) +
          lam₁' * lam₂' * δ_θ := by
      rw [hT_eq, mul_add, hmain_eq]
    change _ ≤ lam₁' * lam₂' * T_diff
    rw [hRHS]
    linarith
  · have hemp : (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime ∧
        ∀ i : Fin d, v₁' i ∣ (a (j.succAbove i) * n - 1) ∧
          v₂' i ∣ (a (j.succAbove i) * n - 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_I, _, hn_dvd⟩
      have hN_lt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_I).1).1
      exact not_exists_dvd_linear_of_not_crossCoprime (r := d) (a := fun i ↦ a (j.succAbove i))
        (fun i ↦ ha_pos _) (ha_inj.comp j.succAbove_right_injective) (fun i ↦ ha_lt _)
        hW_primes hv₁' hv₂' hcross ⟨n, by omega, (Finset.mem_filter.mp hn_I).2, hn_dvd⟩
    rw [hemp, ite_eq_right hcross, ite_eq_right hcross, ite_eq_right hcross]
    simp

private lemma lin_s2_coord_ge {d B₀ W R N : ℕ}
    {B_BV C_BV : ℝ} (hW : 2 ≤ W) (hR : 3 ≤ R) (hRN : R ≤ N)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {a : Fin (d + 1) → ℕ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a)
    (ha_lt : ∀ i, a i < B₀) (j : Fin (d + 1))
    (hQ2_ge : linNDiagForm d W R / 2 ≤
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) (j.insertNth 1 v₁') *
              selbergTupleLambda W R (maynardSimplexTuple (d + 1) W R) (j.insertNth 1 v₂') /
              ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0)
    (hC_BV_pos : 0 < C_BV)
    (hBV : ∀ {x : ℝ}, 3 ≤ x →
      (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      (∑ v₁' ∈ selbergSupportFinset d (a j * W) R,
        ∑ v₂' ∈ selbergSupportFinset d (a j * W) R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x ((a j * W) * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C_BV * x / (Real.log x) ^ (((4 * (d + 1) : ℕ) : ℝ)))
    (hR4_le_N : R ^ 4 ≤ N - 1)
    (hWR_x : (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt (((a j * N - 1 : ℕ) : ℝ)) /
          (Real.log (((a j * N - 1 : ℕ) : ℝ))) ^ B_BV ∧
      (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt (((4 * a j * N - 1 : ℕ) : ℝ)) /
          (Real.log (((4 * a j * N - 1 : ℕ) : ℝ))) ^ B_BV)
    (htheta_ge : Real.log 2 * ((a j * N : ℕ) : ℝ) ≤
      Chebyshev.theta (((4 * a j * N - 1 : ℕ) : ℝ)) -
        Chebyshev.theta (((a j * N - 1 : ℕ) : ℝ))) :
    ((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (linNDiagForm d W R / 2) -
        10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) ≤
      ∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
        Real.log ((a j * n - 1 : ℕ) : ℝ) *
          linSieveWeight d W R (maynardSimplexTuple (d + 1) W R) a n := by
  have hN1 : 1 ≤ N := by
    have : 1 ≤ R ^ 4 := Nat.one_le_pow 4 R (by omega); omega
  set Wj := a j * W
  set y := maynardSimplexTuple (d + 1) W R
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦ abs_le.mpr
    ⟨by linarith [maynardSimplexTuple_nonneg (d + 1) W R r],
      maynardSimplexTuple_le_one (d + 1) W R r⟩
  set x₁ : ℝ := ((a j * N - 1 : ℕ) : ℝ)
  set x₂ : ℝ := ((4 * a j * N - 1 : ℕ) : ℝ)
  set Δθ : ℝ := Chebyshev.theta x₂ - Chebyshev.theta x₁
  set Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
  set S_d := selbergSupportFinset d W R
  have ha_dvd_W : ∀ q : ℕ, q.Prime → q ∣ a j → q ∣ W := fun q hq hqa ↦
    hW_primes q hq ((Nat.le_of_dvd (ha_pos j) hqa).trans (ha_lt j).le)
  have hS_eq : selbergSupportFinset d Wj R = S_d :=
    selbergSupportFinset_mul_eq (ha_pos j) ha_dvd_W
  have htot_Wj : Wj.totient = a j * W.totient :=
    totient_mul_eq_of_primeFactors_dvd (ha_pos j) (by omega) ha_dvd_W
  rw [sum_prime_log_linSieveWeight_coord_eq hN1 hRN y ha_pos j]
  have hpt_sum := Finset.sum_le_sum fun v₁' hv₁' ↦ Finset.sum_le_sum fun v₂' hv₂' ↦
    lin_s2_pair_theta_ge (B₀ := B₀) (W := W) (R := R) (N := N)
      (by omega) hN1 (by omega) ha_pos ha_inj ha_lt hW_primes hy_abs j hv₁' hv₂'
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hpt_sum
  have hN_diag_nn : 0 ≤ linNDiagForm d W R :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg zero_le_one
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (sq_nonneg _)
  have hΔθ_div_ge : (Real.log 2 * (N : ℝ)) / (W.totient : ℝ) ≤ Δθ / (Wj.totient : ℝ) := by
    have haj_pos : (0 : ℝ) < (a j : ℝ) := Nat.cast_pos.mpr (ha_pos j)
    have hcancel : (Real.log 2 * (N : ℝ)) / (W.totient : ℝ) =
        (Real.log 2 * ((a j * N : ℕ) : ℝ)) / (Wj.totient : ℝ) := by
      rw [htot_Wj]; push_cast; field_simp [haj_pos.ne']
    rw [hcancel]
    exact div_le_div_of_nonneg_right htheta_ge (Nat.cast_nonneg _)
  have hmain_ge := mul_le_mul hΔθ_div_ge hQ2_ge (by linarith)
    (div_nonneg (le_trans (mul_nonneg (Real.log_nonneg one_le_two) (Nat.cast_nonneg _)) htheta_ge)
      (Nat.cast_nonneg _))
  have hx_err : ∀ x : ℝ, ((R ^ 4 : ℕ) : ℝ) ≤ x → x ≤ 5 * (B₀ : ℝ) * (N : ℝ) →
      ((Wj * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      Λ_sq *
        (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (Wj * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤
        5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) := by
    intro x hx_lo hx_hi hx_WR
    have hR4_ge81 : (81 : ℝ) ≤ ((R ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left hR 4 : 3 ^ 4 ≤ R ^ 4)
    have hx3 : 3 ≤ x := by linarith
    have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (Real.exp_one_lt_three.le.trans (by exact_mod_cast hR))
    have h4logR_le : 4 * Real.log (R : ℝ) ≤ Real.log x := by
      have hpow : Real.log (((R ^ 4 : ℕ) : ℝ)) = 4 * Real.log (R : ℝ) := by
        push_cast; rw [Real.log_pow]; norm_num
      rw [← hpow]; exact Real.log_le_log (by linarith) hx_lo
    have hlogx_pos : 0 < Real.log x := by linarith
    have hΛ_le : Λ_sq ≤ (2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1)) := by
      dsimp [Λ_sq]
      calc (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
          ≤ (2 * Real.log x) ^ (4 * (d + 1)) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (4 * (d + 1))
        _ = (2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1)) :=
            mul_pow 2 (Real.log x) (4 * (d + 1))
    have hBV_x := hBV hx3 hx_WR
    rw [hS_eq, Real.rpow_natCast] at hBV_x
    have hpow_ne : (Real.log x) ^ (4 * (d + 1)) ≠ 0 := pow_ne_zero _ hlogx_pos.ne'
    calc Λ_sq * (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d, _)
        ≤ ((2 : ℝ) ^ (4 * (d + 1)) * (Real.log x) ^ (4 * (d + 1))) *
            (C_BV * x / (Real.log x) ^ (4 * (d + 1))) :=
          mul_le_mul hΛ_le hBV_x
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              split_ifs; exacts [Chebyshev.maxThetaModError_nonneg _ _, le_rfl])
            (by positivity)
      _ = (2 : ℝ) ^ (4 * (d + 1)) * C_BV * x := by field_simp [hpow_ne]
      _ ≤ (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (5 * (B₀ : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hx_hi (by positivity)
      _ = 5 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) := by ring
  have hN_le_aN : N ≤ a j * N := by
    have := Nat.mul_le_mul_right N (ha_pos j); linarith
  have hx₁_lo : ((R ^ 4 : ℕ) : ℝ) ≤ x₁ :=
    Nat.cast_le.mpr (hR4_le_N.trans (by omega : N - 1 ≤ a j * N - 1))
  have hx₂_lo : ((R ^ 4 : ℕ) : ℝ) ≤ x₂ :=
    hx₁_lo.trans (Nat.cast_le.mpr (by
      have : a j * N ≤ 4 * (a j * N) := Nat.le_mul_of_pos_left _ (by decide)
      rw [show 4 * a j * N = 4 * (a j * N) by ring]; omega : a j * N - 1 ≤ 4 * a j * N - 1))
  have hx₂_hi : x₂ ≤ 5 * (B₀ : ℝ) * (N : ℝ) := by
    dsimp [x₂]
    have hnat : 4 * a j * N - 1 ≤ 5 * B₀ * N := by
      have h1 : a j * N ≤ B₀ * N := Nat.mul_le_mul_right N (ha_lt j).le
      rw [show 4 * a j * N = 4 * (a j * N) by ring, show 5 * B₀ * N = 5 * (B₀ * N) by ring]
      omega
    exact_mod_cast hnat
  have hx₁_hi : x₁ ≤ 5 * (B₀ : ℝ) * (N : ℝ) :=
    (Nat.cast_le.mpr (by
      have : a j * N ≤ 4 * (a j * N) := Nat.le_mul_of_pos_left _ (by decide)
      rw [show 4 * a j * N = 4 * (a j * N) by ring]; omega : a j * N - 1 ≤ 4 * a j * N - 1)).trans hx₂_hi
  have herr₁ := hx_err x₁ hx₁_lo hx₁_hi hWR_x.1
  have herr₂ := hx_err x₂ hx₂_lo hx₂_hi hWR_x.2
  have herr12 : Λ_sq *
      ((∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₂ (Wj * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) +
        (∑ v₁' ∈ S_d, ∑ v₂' ∈ S_d,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x₁ (Wj * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0)) ≤
      10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) := by
    rw [mul_add]; linarith
  linarith

/-! ### 4. Scale selection and unconditional linear-form Maynard–Tao theorem -/

private lemma exists_lin_sieve_scale {d B₀ W R₀ N_min : ℕ}
    {c_base B_BV C_BV : ℝ} (hd : 1 ≤ d) (hB₀ : 1 ≤ B₀) (hW : 2 ≤ W)
    (hc_pos : 0 < c_base) (hB_BV_pos : 0 < B_BV) (hC_BV_pos : 0 < C_BV)
    (a : Fin (d + 1) → ℕ) (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < B₀) :
    ∃ R N : ℕ, R₀ ≤ R ∧ 5 ≤ R ∧ R ≤ N ∧ N_min ≤ N ∧ R ^ 4 ≤ N - 1 ∧
      (1 / 6 : ℝ) * Real.log (5 * (B₀ : ℝ) * (N : ℝ)) ≤ Real.log (R : ℝ) ∧
      (∀ j : Fin (d + 1),
        (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤
          Real.sqrt (((a j * N - 1 : ℕ) : ℝ)) /
            (Real.log (((a j * N - 1 : ℕ) : ℝ))) ^ B_BV ∧
        (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤
          Real.sqrt (((4 * a j * N - 1 : ℕ) : ℝ)) /
            (Real.log (((4 * a j * N - 1 : ℕ) : ℝ))) ^ B_BV) ∧
      2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 ≤
          ((N : ℝ) / (W : ℝ)) * (c_base / 2) ∧
      10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) ≤
        (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * c_base := by
  let _ := hB_BV_pos
  let _ := hC_BV_pos
  let b : ℕ := ⌈B_BV⌉₊ + 1
  let E : ℕ := max b (d + 1)
  have hb_ge : B_BV ≤ (E : ℝ) :=
    (Nat.le_ceil B_BV).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_left b (d + 1))))
  have hdE : d + 1 ≤ E := le_max_right b (d + 1)
  have hE_pos : 1 ≤ E := by omega
  have hlog_d1_pos : 0 < Real.log ((d + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < d + 1))
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_W1 : ℝ := 2 * ((B₀ * W : ℕ) : ℝ) * (24 * (E : ℝ)) ^ E
  let C_W2 : ℝ :=
    (2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E)) / (c_base / (2 * (W : ℝ)))
  let M_BV : ℝ :=
    (10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (W : ℝ)) /
      ((Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base)
  let m_nat : ℕ := max (5 * B₀) (max R₀ N_min)
  let m_real : ℕ := max ⌈C_W1⌉₊ (max ⌈C_W2⌉₊ ⌈Real.exp M_BV⌉₊)
  let m_u : ℕ := max m_nat m_real
  have hm_5B₀ : 5 * B₀ ≤ m_u := (le_max_left (5 * B₀) _).trans (le_max_left m_nat m_real)
  have hm5 : 5 ≤ m_u := (by omega : 5 ≤ 5 * B₀).trans hm_5B₀
  have hm_R₀ : R₀ ≤ m_u :=
    ((le_max_left R₀ N_min).trans (le_max_right (5 * B₀) _)).trans (le_max_left m_nat m_real)
  have hm_Nmin : N_min ≤ m_u :=
    ((le_max_right R₀ N_min).trans (le_max_right (5 * B₀) _)).trans (le_max_left m_nat m_real)
  have hm_CW1 : C_W1 ≤ (m_u : ℝ) :=
    (Nat.le_ceil C_W1).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right m_nat m_real)))
  have hm_CW2 : C_W2 ≤ (m_u : ℝ) :=
    (Nat.le_ceil C_W2).trans (Nat.cast_le.mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right m_nat m_real)))
  have hm_exp : Real.exp M_BV ≤ (m_u : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right m_nat m_real)))
  let R : ℕ := m_u ^ (4 * E)
  let N : ℕ := R ^ 5
  have hmu_le_R : m_u ≤ R := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < m_u) (by omega : 1 ≤ 4 * E)
  have hR5 : 5 ≤ R := hm5.trans hmu_le_R
  have hR_le_N : R ≤ N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 1 ≤ 5)
  have hR4_N : R ^ 4 ≤ N - 1 := by
    have hpow5 : R ^ 5 = R * R ^ 4 := by ring
    have hR4_pos : 1 ≤ R ^ 4 := Nat.one_le_pow 4 R (by omega)
    have hmul : 5 * R ^ 4 ≤ R * R ^ 4 := Nat.mul_le_mul_right (R ^ 4) hR5
    dsimp [N]; omega
  have h5B₀N_le_R6 : 5 * (B₀ : ℝ) * (N : ℝ) ≤ (R : ℝ) ^ 6 := by
    have h5B₀_R : 5 * (B₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hm_5B₀.trans hmu_le_R
    have hN_eq : (N : ℝ) = (R : ℝ) ^ 5 := by dsimp [N]; push_cast; rfl
    rw [hN_eq, show (R : ℝ) ^ 6 = (R : ℝ) * (R : ℝ) ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h5B₀_R (by positivity)
  have hlog5N_le : (1 / 6 : ℝ) * Real.log (5 * (B₀ : ℝ) * (N : ℝ)) ≤ Real.log (R : ℝ) := by
    have h1 : Real.log (5 * (B₀ : ℝ) * (N : ℝ)) ≤ Real.log ((R : ℝ) ^ 6) :=
      Real.log_le_log (by positivity) h5B₀N_le_R6
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogR_le : Real.log (R : ℝ) ≤ (4 * (E : ℝ)) * ((m_u : ℝ) - 1) := by
    have hR_cast : (R : ℝ) = (m_u : ℝ) ^ (4 * E) := by dsimp [R]; push_cast; rfl
    rw [hR_cast, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by positivity)
  have hone_add_logR : 1 + Real.log (R : ℝ) ≤ (4 * (E : ℝ)) * (m_u : ℝ) := by
    have hE1 : (1 : ℝ) ≤ 4 * (E : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * E)
    nlinarith
  refine ⟨R, N, hm_R₀.trans hmu_le_R, hR5, hR_le_N,
    (hm_Nmin.trans hmu_le_R).trans hR_le_N,
    hR4_N, hlog5N_le, ?_, ?_, ?_⟩
  · intro j
    have hsingle : ∀ x : ℝ, ((N - 1 : ℕ) : ℝ) ≤ x → x ≤ 5 * (B₀ : ℝ) * (N : ℝ) →
        (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV := by
      intro x hx_lo hx_hi
      have hN_ge5 : 5 ≤ N := hR5.trans hR_le_N
      have hx_ge_half : (N : ℝ) / 2 ≤ x := by
        have hsub : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hN5_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge5
        linarith
      have hx3 : 3 ≤ x := by
        have hN6 : (6 : ℝ) ≤ (N : ℝ) := by
          have : 5 ^ 5 ≤ N := Nat.pow_le_pow_left hR5 5
          exact_mod_cast (by omega : 6 ≤ N)
        linarith
      have hlogx_ge1 : 1 ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx3)
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B_BV)]
      have hrpow_le : (Real.log x) ^ B_BV ≤ (Real.log x) ^ E := by
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hb_ge
      have hlogx_le : Real.log x ≤ (24 * (E : ℝ)) * (m_u : ℝ) := by
        have h1 : Real.log x ≤ Real.log (5 * (B₀ : ℝ) * (N : ℝ)) :=
          Real.log_le_log (by linarith) hx_hi
        nlinarith [hlog5N_le, hlogR_le, show (0 : ℝ) ≤ (E : ℝ) by positivity]
      have hpowE_le : (Real.log x) ^ B_BV ≤ (24 * (E : ℝ)) ^ E * (m_u : ℝ) ^ E :=
        hrpow_le.trans ((pow_le_pow_left₀ hlogx_pos.le hlogx_le E).trans_eq (mul_pow _ _ E))
      have hWR_le : (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤
          ((B₀ * W : ℕ) : ℝ) * (m_u : ℝ) ^ (8 * E) := by
        have hnat : a j * W ≤ B₀ * W := Nat.mul_le_mul_right W (ha_lt j).le
        have hR2 : (R : ℝ) ^ 2 = (m_u : ℝ) ^ (8 * E) := by
          dsimp [R]; push_cast; rw [← pow_mul, show 4 * E * 2 = 8 * E by ring]
        rw [Nat.cast_mul, Nat.cast_pow, hR2]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) (by positivity)
      have hsqrt_ge : (1 / 2 : ℝ) * (m_u : ℝ) ^ (10 * E) ≤ Real.sqrt x := by
        refine Real.le_sqrt_of_sq_le ?_
        have hN_cast : (N : ℝ) = (m_u : ℝ) ^ (20 * E) := by
          dsimp [N, R]; push_cast; rw [← pow_mul, show 4 * E * 5 = 20 * E by ring]
        have hsq : ((1 / 2 : ℝ) * (m_u : ℝ) ^ (10 * E)) ^ 2 = (1 / 4 : ℝ) * (N : ℝ) := by
          rw [mul_pow, ← pow_mul, show 10 * E * 2 = 20 * E by ring, hN_cast]; norm_num
        linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      have hmu_pow1 : (m_u : ℝ) ≤ (m_u : ℝ) ^ E := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m_u)) hE_pos
      calc (((a j * W) * R ^ 2 : ℕ) : ℝ) * (Real.log x) ^ B_BV
          ≤ (((B₀ * W : ℕ) : ℝ) * (m_u : ℝ) ^ (8 * E)) *
              ((24 * (E : ℝ)) ^ E * (m_u : ℝ) ^ E) :=
            mul_le_mul hWR_le hpowE_le (by positivity) (by positivity)
        _ = ((1 / 2 : ℝ) * C_W1) * (m_u : ℝ) ^ (9 * E) := by
            dsimp [C_W1]
            rw [show ((B₀ * W : ℕ) : ℝ) * (m_u : ℝ) ^ (8 * E) *
                  ((24 * (E : ℝ)) ^ E * (m_u : ℝ) ^ E) =
                (1 / 2 : ℝ) * (2 * ((B₀ * W : ℕ) : ℝ) * (24 * (E : ℝ)) ^ E) *
                  ((m_u : ℝ) ^ (8 * E) * (m_u : ℝ) ^ E) by ring,
              ← _root_.pow_add, show 8 * E + E = 9 * E by ring]
        _ ≤ ((1 / 2 : ℝ) * (m_u : ℝ)) * (m_u : ℝ) ^ (9 * E) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ ((1 / 2 : ℝ) * (m_u : ℝ) ^ E) * (m_u : ℝ) ^ (9 * E) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2 : ℝ) * (m_u : ℝ) ^ (10 * E) := by
            rw [mul_assoc, ← _root_.pow_add, show E + 9 * E = 10 * E by ring]
        _ ≤ Real.sqrt x := hsqrt_ge
    have hN_le_aN : N ≤ a j * N := by
      have := Nat.mul_le_mul_right N (ha_pos j); linarith
    have haN_le : a j * N ≤ B₀ * N := Nat.mul_le_mul_right N (ha_lt j).le
    have h4aN_le : 4 * a j * N - 1 ≤ 5 * B₀ * N := by
      rw [show 4 * a j * N = 4 * (a j * N) by ring, show 5 * B₀ * N = 5 * (B₀ * N) by ring]; omega
    have haN_le5 : a j * N - 1 ≤ 5 * B₀ * N := by
      rw [show 5 * B₀ * N = 5 * (B₀ * N) by ring]; omega
    exact ⟨hsingle _ (Nat.cast_le.mpr (by omega)) (by exact_mod_cast haN_le5),
      hsingle _ (Nat.cast_le.mpr (by
        have : a j * N ≤ 4 * (a j * N) := Nat.le_mul_of_pos_left _ (by decide)
        rw [show 4 * a j * N = 4 * (a j * N) by ring]; omega)) (by exact_mod_cast h4aN_le)⟩
  · have h1_ge1 : (1 : ℝ) ≤ (4 * (E : ℝ)) * (m_u : ℝ) := by
      have : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_pos
      have : (5 : ℝ) ≤ (m_u : ℝ) := by exact_mod_cast hm5
      nlinarith
    have hpow_log : (1 + Real.log (R : ℝ)) ^ (6 * (d + 1)) ≤
        (8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E) := by
      have h1 : 1 + Real.log (R : ℝ) ≤ (8 * (E : ℝ)) * (m_u : ℝ) := by
        nlinarith [hone_add_logR, show (0 : ℝ) ≤ (E : ℝ) * (m_u : ℝ) by positivity]
      calc (1 + Real.log (R : ℝ)) ^ (6 * (d + 1))
          ≤ ((8 * (E : ℝ)) * (m_u : ℝ)) ^ (6 * (d + 1)) :=
            pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity) h1 _
        _ ≤ ((8 * (E : ℝ)) * (m_u : ℝ)) ^ (6 * E) :=
            pow_le_pow_right₀ (by linarith) (by omega : 6 * (d + 1) ≤ 6 * E)
        _ = (8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E) := mul_pow _ _ _
    have hlhs_eq : 2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 =
        (2 * (4 : ℝ) ^ (4 * (d + 1))) * (R : ℝ) ^ 2 *
          (1 + Real.log (R : ℝ)) ^ (6 * (d + 1)) := by
      set t : ℝ := 1 + Real.log (R : ℝ)
      have hinner : (R : ℝ) * t ^ (d + 1) * (4 * t) ^ (2 * (d + 1)) =
          (R : ℝ) * (4 : ℝ) ^ (2 * (d + 1)) * t ^ (3 * (d + 1)) := by
        rw [mul_pow 4 t (2 * (d + 1)),
          show (R : ℝ) * t ^ (d + 1) * ((4 : ℝ) ^ (2 * (d + 1)) * t ^ (2 * (d + 1))) =
            (R : ℝ) * (4 : ℝ) ^ (2 * (d + 1)) * (t ^ (d + 1) * t ^ (2 * (d + 1))) by ring,
          ← _root_.pow_add, show (d + 1) + 2 * (d + 1) = 3 * (d + 1) by ring]
      rw [hinner, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    have hR2_eq : (R : ℝ) ^ 2 = (m_u : ℝ) ^ (8 * E) := by
      dsimp [R]; push_cast; rw [← pow_mul, show 4 * E * 2 = 8 * E by ring]
    have hN_eq : (N : ℝ) = (m_u : ℝ) ^ (20 * E) := by
      dsimp [N, R]; push_cast; rw [← pow_mul, show 4 * E * 5 = 20 * E by ring]
    have hmu_pow6 : (m_u : ℝ) ≤ (m_u : ℝ) ^ (6 * E) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m_u)) (by omega : 1 ≤ 6 * E)
    have hcW_pos : 0 < c_base / (2 * (W : ℝ)) := by positivity
    have hCW2_mul : 2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E) ≤
        (c_base / (2 * (W : ℝ))) * (m_u : ℝ) := by
      have := (div_le_iff₀ hcW_pos).mp hm_CW2; linarith
    rw [hlhs_eq, hR2_eq]
    calc (2 * (4 : ℝ) ^ (4 * (d + 1))) * (m_u : ℝ) ^ (8 * E) *
          (1 + Real.log (R : ℝ)) ^ (6 * (d + 1))
        ≤ (2 * (4 : ℝ) ^ (4 * (d + 1))) * (m_u : ℝ) ^ (8 * E) *
            ((8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E)) :=
          mul_le_mul_of_nonneg_left hpow_log (by positivity)
      _ = (2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E)) *
            (m_u : ℝ) ^ (14 * E) := by
          rw [show (2 * (4 : ℝ) ^ (4 * (d + 1))) * (m_u : ℝ) ^ (8 * E) *
              ((8 * (E : ℝ)) ^ (6 * E) * (m_u : ℝ) ^ (6 * E)) =
            (2 * (4 : ℝ) ^ (4 * (d + 1)) * (8 * (E : ℝ)) ^ (6 * E)) *
              ((m_u : ℝ) ^ (8 * E) * (m_u : ℝ) ^ (6 * E)) by ring,
            ← _root_.pow_add, show 8 * E + 6 * E = 14 * E by ring]
      _ ≤ ((c_base / (2 * (W : ℝ))) * (m_u : ℝ)) * (m_u : ℝ) ^ (14 * E) :=
          mul_le_mul_of_nonneg_right hCW2_mul (by positivity)
      _ ≤ ((c_base / (2 * (W : ℝ))) * (m_u : ℝ) ^ (6 * E)) * (m_u : ℝ) ^ (14 * E) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmu_pow6 hcW_pos.le) (by positivity)
      _ = ((N : ℝ) / (W : ℝ)) * (c_base / 2) := by
          rw [mul_assoc, ← _root_.pow_add, show 6 * E + 14 * E = 20 * E by ring, ← hN_eq]
          ring
  · have hMBV_le : M_BV ≤ Real.log (R : ℝ) :=
      ((Real.log_exp M_BV ▸ Real.log_le_log (Real.exp_pos M_BV) hm_exp) :
        M_BV ≤ Real.log (m_u : ℝ)).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast hmu_le_R))
    have hden_pos : 0 < (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base := by
      positivity
    have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
    have hcoef : 10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) ≤
        (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base *
          Real.log (R : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hW_pos]
      have hmul := (div_le_iff₀ hden_pos).mp hMBV_le; linarith
    calc 10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ)
        ≤ ((Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * c_base *
            Real.log (R : ℝ) / (W : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N)
      _ = (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
            ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * c_base := by ring

private lemma sum_lin_coord_prime_log_le {d W R N B₀ : ℕ}
    (y : (Fin (d + 1) → ℕ) → ℝ) (a : Fin (d + 1) → ℕ) (ha_lt : ∀ i, a i < B₀) :
    (∑ j : Fin (d + 1),
      ∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
        Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n) ≤
      Real.log (5 * (B₀ : ℝ) * (N : ℝ)) *
        ∑ n ∈ linWindow N W,
          (((Finset.univ.filter (fun j : Fin (d + 1) ↦ (a j * n - 1).Prime)).card : ℕ) : ℝ) *
            linSieveWeight d W R y a n := by
  have hcoord_le : ∀ j : Fin (d + 1),
      (∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
        Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n) ≤
      Real.log (5 * (B₀ : ℝ) * (N : ℝ)) *
        ∑ n ∈ linWindow N W,
          (if (a j * n - 1).Prime then linSieveWeight d W R y a n else 0) := by
    intro j
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    split_ifs with hp
    · rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1 with ⟨_, hn_le⟩
      have hpos : (0 : ℝ) < ((a j * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp.pos
      have hhi : ((a j * n - 1 : ℕ) : ℝ) ≤ 5 * (B₀ : ℝ) * (N : ℝ) := by
        have h1 : a j * n ≤ B₀ * (4 * N) := Nat.mul_le_mul (ha_lt j).le hn_le
        have hnat : a j * n - 1 ≤ 5 * B₀ * N := by
          rw [show B₀ * (4 * N) = 4 * (B₀ * N) by ring] at h1
          rw [show 5 * B₀ * N = 5 * (B₀ * N) by ring]; omega
        have hcast : ((a j * n - 1 : ℕ) : ℝ) ≤ ((5 * B₀ * N : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hcast; linarith
      exact mul_le_mul_of_nonneg_right (Real.log_le_log hpos hhi) (sq_nonneg _)
    · simp only [mul_zero, le_refl]
  calc ∑ j : Fin (d + 1), _
      ≤ ∑ j : Fin (d + 1), Real.log (5 * (B₀ : ℝ) * (N : ℝ)) *
          ∑ n ∈ linWindow N W,
            (if (a j * n - 1).Prime then linSieveWeight d W R y a n else 0) :=
        Finset.sum_le_sum fun j _ ↦ hcoord_le j
    _ = Real.log (5 * (B₀ : ℝ) * (N : ℝ)) *
          ∑ n ∈ linWindow N W,
            ∑ j : Fin (d + 1),
              (if (a j * n - 1).Prime then linSieveWeight d W R y a n else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma exists_pair_primes_of_weighted_sum_lt {d W R N : ℕ}
    {y : (Fin (d + 1) → ℕ) → ℝ} {a : Fin (d + 1) → ℕ} {B₀ : ℕ}
    (ha_lt : ∀ i, a i < B₀) (hlog_pos : 0 < Real.log (5 * (B₀ : ℝ) * (N : ℝ)))
    (hgt : (2 : ℝ) * Real.log (5 * (B₀ : ℝ) * (N : ℝ)) *
        (∑ n ∈ linWindow N W, linSieveWeight d W R y a n) <
      ∑ j : Fin (d + 1),
        ∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
          Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n) :
    ∃ n ∈ linWindow N W, ∃ i j : Fin (d + 1), i ≠ j ∧
      (a i * n - 1).Prime ∧ (a j * n - 1).Prime := by
  have hup := sum_lin_coord_prime_log_le (W := W) (R := R) (N := N) (B₀ := B₀) y a ha_lt
  have hstrict :
      ∑ n ∈ linWindow N W, (2 : ℝ) * linSieveWeight d W R y a n <
        ∑ n ∈ linWindow N W,
          (((Finset.univ.filter (fun j : Fin (d + 1) ↦ (a j * n - 1).Prime)).card : ℕ) : ℝ) *
            linSieveWeight d W R y a n := by
    rw [← Finset.mul_sum]
    exact lt_of_mul_lt_mul_left
      (by rw [← mul_assoc, mul_comm (Real.log (5 * (B₀ : ℝ) * (N : ℝ))) 2]
          exact lt_of_lt_of_le hgt hup)
      hlog_pos.le
  obtain ⟨n, hn_mem, hn_card⟩ : ∃ n ∈ linWindow N W,
      2 ≤ (Finset.univ.filter (fun j : Fin (d + 1) ↦ (a j * n - 1).Prime)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ n ∈ linWindow N W,
          (((Finset.univ.filter (fun j : Fin (d + 1) ↦ (a j * n - 1).Prime)).card : ℕ) : ℝ) *
            linSieveWeight d W R y a n ≤
        ∑ n ∈ linWindow N W, (2 : ℝ) * linSieveWeight d W R y a n :=
      Finset.sum_le_sum fun n hn ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast (hall n hn).le) (sq_nonneg _)
    exact not_lt_of_ge hle hstrict
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hn_card)
  exact ⟨n, hn_mem, i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- **Linear-form Maynard–Tao theorem (Pollack 2015, Proposition 1)**: there exists an absolute
integer $K \ge 2$ such that for any $K$ pairwise distinct positive integers $a_0, \dots, a_{K-1}$
and any $N \in \mathbb{N}$, there exist $n \ge N$ and distinct indices $i \neq j$ such that both
$a_i n - 1$ and $a_j n - 1$ are prime. -/
theorem exists_two_primes_linear_sub_one :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (a : Fin K → ℕ), (∀ i, 0 < a i) → Function.Injective a →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ i j : Fin K, i ≠ j ∧
        (a i * n - 1).Prime ∧ (a j * n - 1).Prime := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ⟨d, hd7, hd_log_gt⟩ : ∃ d : ℕ, 7 ≤ d ∧
      (2 : ℝ) < (Real.log 2 / 10000000) * Real.log ((d + 1 : ℕ) : ℝ) := by
    refine ⟨max 7 ⌈Real.exp (30000000 / Real.log 2)⌉₊, le_max_left _ _, ?_⟩
    set d₀ := max 7 ⌈Real.exp (30000000 / Real.log 2)⌉₊
    have h1 : Real.exp (30000000 / Real.log 2) ≤ ((d₀ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (Real.exp (30000000 / Real.log 2))
      have hd_ge : ⌈Real.exp (30000000 / Real.log 2)⌉₊ ≤ d₀ := le_max_right _ _
      exact this.trans (Nat.cast_le.mpr (by omega))
    have h2 : 30000000 / Real.log 2 ≤ Real.log ((d₀ + 1 : ℕ) : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : (3 : ℝ) ≤ (Real.log 2 / 10000000) * Real.log ((d₀ + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.log 2 / 10000000)
      have heq : (Real.log 2 / 10000000) * (30000000 / Real.log 2) = 3 := by
        field_simp [hl2_pos.ne']; norm_num
      linarith
    linarith
  obtain ⟨C₁, hC₁_pos, hS1_diag⟩ := selbergS1QuadForm_le d
  obtain ⟨C₂, hC₂_pos, hS2_diag⟩ := selbergS2QuadForm_ge (d := d) (by omega)
  obtain ⟨c_base, hc_pos, hconc⟩ := exists_maynardSimplexTuple_concentration hd7
  refine ⟨d + 1, by omega, fun a ha_pos ha_inj N_in ↦ ?_⟩
  let a_max : ℕ := Finset.univ.sup a
  let B₀ : ℕ := max 9 (max (a_max + 1) (max (100 * (d + 1) ^ 2) (⌈2 * (C₁ + C₂) / c_base⌉₊ + 2)))
  have hB₀_9 : 9 ≤ B₀ := le_max_left _ _
  have ha_lt : ∀ i : Fin (d + 1), a i < B₀ := fun i ↦ by
    have h1 : a i ≤ a_max := Finset.le_sup (f := a) (Finset.mem_univ i)
    have h2 : a_max + 1 ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hB₀_100 : 100 * (d + 1) ^ 2 ≤ B₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB₀_C : 2 * (C₁ + C₂) / c_base ≤ (B₀ : ℝ) - 1 := by
    have hceil := Nat.le_ceil (2 * (C₁ + C₂) / c_base)
    have hle : ⌈2 * (C₁ + C₂) / c_base⌉₊ + 2 ≤ B₀ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hleR : ((⌈2 * (C₁ + C₂) / c_base⌉₊ : ℕ) : ℝ) + 1 ≤ (B₀ : ℝ) - 1 := by
      have : ((⌈2 * (C₁ + C₂) / c_base⌉₊ + 2 : ℕ) : ℝ) ≤ (B₀ : ℝ) := Nat.cast_le.mpr hle
      push_cast at this; linarith
    linarith
  have hC₁_half : C₁ / ((B₀ : ℝ) - 1) ≤ c_base / 2 := by
    have hBsub : 0 < (B₀ : ℝ) - 1 := by
      have : (9 : ℝ) ≤ (B₀ : ℝ) := Nat.cast_le.mpr hB₀_9; linarith
    rw [div_le_iff₀ hBsub]
    have hmul := (div_le_iff₀ hc_pos).mp hB₀_C
    linarith
  have hC₂_half : C₂ / ((B₀ : ℝ) - 1) ≤ c_base / 2 := by
    have hBsub : 0 < (B₀ : ℝ) - 1 := by
      have : (9 : ℝ) ≤ (B₀ : ℝ) := Nat.cast_le.mpr hB₀_9; linarith
    rw [div_le_iff₀ hBsub]
    have hmul := (div_le_iff₀ hc_pos).mp hB₀_C
    linarith
  let W : ℕ := primorialLe B₀
  have hW2 : 2 ≤ W := two_le_primorialLe (by omega)
  have hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W := fun _ hp hpB ↦ prime_dvd_primorialLe hp hpB
  obtain ⟨R₀, hR₀_2, hconc_R⟩ := hconc hB₀_100 hW2 hW_primes
  obtain ⟨N₀_theta, _, htheta_lb⟩ := exists_theta_four_mul_sub_ge 1
  -- Get Bombieri-Vinogradov constants for each W_j = a j * W
  have hBV_each : ∀ j : Fin (d + 1), ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      ∀ {R : ℕ} {x : ℝ}, 2 ≤ R → 3 ≤ x →
        (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ p.1 →
        (∑ v₁' ∈ selbergSupportFinset d (a j * W) R,
          ∑ v₂' ∈ selbergSupportFinset d (a j * W) R,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Chebyshev.maxThetaModError x ((a j * W) * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
            else 0) ≤ p.2 * x / (Real.log x) ^ (((4 * (d + 1) : ℕ) : ℝ)) := by
    intro j
    obtain ⟨B, C, hB, hC, hBV⟩ := exists_sum_selbergSupport_maxThetaModError_le
      (d := d) (W := a j * W) (by omega) (Nat.mul_pos (ha_pos j) (by omega))
      (((4 * (d + 1) : ℕ) : ℝ)) (by positivity)
    exact ⟨(B, C), hB, hC, hBV⟩
  choose BC hB_pos hC_pos hBV_spec using hBV_each
  let B_BV : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (BC j).1)
  let C_BV : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (BC j).2)
  have hB_BV_pos : 0 < B_BV :=
    lt_of_lt_of_le (hB_pos 0) (Finset.le_sup' (f := fun j ↦ (BC j).1) (Finset.mem_univ 0))
  have hC_BV_pos : 0 < C_BV :=
    lt_of_lt_of_le (hC_pos 0) (Finset.le_sup' (f := fun j ↦ (BC j).2) (Finset.mem_univ 0))
  obtain ⟨R, N, hR₀_R, hR5, hRN, hN_min, hR4_N, hlog5N_R, hWR_x, hrem_S1, hrem_BV⟩ :=
    exists_lin_sieve_scale (R₀ := R₀) (N_min := max N_in N₀_theta)
      (by omega) (by omega) hW2 hc_pos hB_BV_pos hC_BV_pos a ha_pos ha_lt
  have hNin_N : N_in ≤ N := (le_max_left _ _).trans hN_min
  have hN0_N : N₀_theta ≤ N := (le_max_right _ _).trans hN_min
  set y := maynardSimplexTuple (d + 1) W R
  obtain ⟨hD_low, hNdiag_low, hratio⟩ := hconc_R hR₀_R
  have hy_supp : ∀ r, y r ≠ 0 →
      (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W :=
    fun _ ↦ maynardSimplexTuple_support
  have hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1 :=
    fun r ↦ ⟨maynardSimplexTuple_nonneg _ _ _ r, maynardSimplexTuple_le_one _ _ _ r⟩
  have hQ1_le : (∑ v₁ ∈ selbergSupportFinset (d + 1) W R,
      ∑ v₂ ∈ selbergSupportFinset (d + 1) W R,
        if ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R y v₁ * selbergTupleLambda W R y v₂ /
            ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (3 / 2 : ℝ) * linDForm d W R := by
    have h1 := hS1_diag hB₀_9 hW2 (by omega) hW_primes hy_supp hy_bounds
    have hG_nn : 0 ≤ (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) :=
      pow_nonneg (sqfreeTotientSum_nonneg W (R : ℝ)) _
    have h2 : C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) ≤
        (1 / 2 : ℝ) * linDForm d W R := by
      calc C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1)
          ≤ (c_base / 2) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1) :=
            mul_le_mul_of_nonneg_right hC₁_half hG_nn
        _ = (1 / 2 : ℝ) * (c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 1)) := by ring
        _ ≤ (1 / 2 : ℝ) * linDForm d W R := mul_le_mul_of_nonneg_left hD_low (by norm_num)
    change _ ≤ linDForm d W R + _ at h1
    linarith
  have hS1_bound : (∑ n ∈ linWindow N W, linSieveWeight d W R y a n) ≤
      6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R :=
    sum_linSieveWeight_le hW2 (by omega) hc_pos hW_primes ha_pos ha_inj ha_lt
      hQ1_le hD_low hrem_S1
  have hQ2_ge : ∀ j : Fin (d + 1), linNDiagForm d W R / 2 ≤
      ∑ v₁' ∈ selbergSupportFinset d W R,
        ∑ v₂' ∈ selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            selbergTupleLambda W R y (j.insertNth 1 v₁') *
              selbergTupleLambda W R y (j.insertNth 1 v₂') /
              ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
          else 0 := by
    intro j
    have h1 := hS2_diag hB₀_9 hW2 (by omega) hW_primes hy_supp hy_bounds
      (fun j' r₀ u' ↦ maynardSimplexTuple_insertNth j' r₀ u') j
    have hG_nn : 0 ≤ (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) :=
      pow_nonneg (sqfreeTotientSum_nonneg W (R : ℝ)) _
    have h2 : C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) ≤
        linNDiagForm d W R / 2 := by
      calc C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2)
          ≤ (c_base / 2) * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2) :=
            mul_le_mul_of_nonneg_right hC₂_half hG_nn
        _ = (c_base * (sqfreeTotientSum W (R : ℝ)) ^ (d + 2)) / 2 := by ring
        _ ≤ linNDiagForm d W R / 2 := div_le_div_of_nonneg_right hNdiag_low (by norm_num)
    change linNDiagForm d W R - _ ≤ _ at h1
    linarith
  set S₁ := ∑ n ∈ linWindow N W, linSieveWeight d W R y a n
  set S₂ := ∑ j : Fin (d + 1),
    ∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
      Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n
  have hS2_coord : ∀ j : Fin (d + 1),
      ((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (linNDiagForm d W R / 2) -
          10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) ≤
        ∑ n ∈ (linWindow N W).filter (fun n ↦ (a j * n - 1).Prime),
          Real.log ((a j * n - 1 : ℕ) : ℝ) * linSieveWeight d W R y a n := by
    intro j
    have hBV_j : ∀ {x : ℝ}, 3 ≤ x →
        (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
        (∑ v₁' ∈ selbergSupportFinset d (a j * W) R,
          ∑ v₂' ∈ selbergSupportFinset d (a j * W) R,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Chebyshev.maxThetaModError x ((a j * W) * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
            else 0) ≤ C_BV * x / (Real.log x) ^ (((4 * (d + 1) : ℕ) : ℝ)) := by
      intro x hx3 hxWR
      have hlogx1 : 1 ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hx3)
      have hBj_le : (BC j).1 ≤ B_BV := Finset.le_sup' (f := fun k ↦ (BC k).1) (Finset.mem_univ j)
      have hCj_le : (BC j).2 ≤ C_BV := Finset.le_sup' (f := fun k ↦ (BC k).2) (Finset.mem_univ j)
      have hWRj : (((a j * W) * R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (BC j).1 :=
        hxWR.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
          (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow_of_exponent_le hlogx1 hBj_le))
      exact (hBV_spec j (by omega) hx3 hWRj).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCj_le (by linarith))
          (Real.rpow_nonneg (by linarith) _))
    have haN_ge : N₀_theta ≤ a j * N :=
      hN0_N.trans (by have := Nat.mul_le_mul_right N (ha_pos j); linarith)
    have htheta_j : Real.log 2 * ((a j * N : ℕ) : ℝ) ≤
        Chebyshev.theta (((4 * a j * N - 1 : ℕ) : ℝ)) -
          Chebyshev.theta (((a j * N - 1 : ℕ) : ℝ)) := by
      have := htheta_lb (N := a j * N) (h := 0) haN_ge (by decide : 0 < 1)
      convert this using 2; ring_nf
    exact lin_s2_coord_ge (B₀ := B₀) hW2 (by omega) hRN hW_primes ha_pos ha_inj ha_lt j
      (hQ2_ge j) hC_BV_pos hBV_j hR4_N (hWR_x j) htheta_j
  have hS2_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hS2_coord j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS2_sum
  have hD_pos : 0 < linDForm d W R :=
    lt_of_lt_of_le (mul_pos hc_pos (pow_pos (by
      exact lt_of_lt_of_le zero_lt_one (one_le_sqfreeTotientSum (by exact_mod_cast (by omega : 1 ≤ R)))) _))
      hD_low
  have hc_le_D : c_base ≤ linDForm d W R :=
    (le_mul_of_one_le_right hc_pos.le
      (one_le_pow₀ (one_le_sqfreeTotientSum (by exact_mod_cast (by omega : 1 ≤ R))))).trans hD_low
  have hS2_main : (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
      ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * linDForm d W R ≤ S₂ := by
    have hphi_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hratio' : (Real.log ((d + 1 : ℕ) : ℝ) / 40000) *
        ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) * linDForm d W R ≤
        ((d + 1 : ℕ) : ℝ) * linNDiagForm d W R := hratio
    have hmain_step : (Real.log 2 / 80000) * Real.log ((d + 1 : ℕ) : ℝ) *
        ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * linDForm d W R ≤
        ((d + 1 : ℕ) : ℝ) *
          (((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (linNDiagForm d W R / 2)) := by
      have hfac := mul_le_mul_of_nonneg_left hratio'
        (by positivity : 0 ≤ (Real.log 2 * (N : ℝ)) / (2 * (W.totient : ℝ)))
      have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
      have hL_eq : (Real.log 2 * (N : ℝ)) / (2 * (W.totient : ℝ)) *
          ((Real.log ((d + 1 : ℕ) : ℝ) / 40000) *
            ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) * linDForm d W R) =
          (Real.log 2 / 80000) * Real.log ((d + 1 : ℕ) : ℝ) *
            ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * linDForm d W R := by
        field_simp [hphi_pos.ne', hW_pos.ne']; ring
      have hR_eq : (Real.log 2 * (N : ℝ)) / (2 * (W.totient : ℝ)) *
          (((d + 1 : ℕ) : ℝ) * linNDiagForm d W R) =
          ((d + 1 : ℕ) : ℝ) *
            (((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * (linNDiagForm d W R / 2)) := by ring
      linarith
    have herr_step : ((d + 1 : ℕ) : ℝ) *
        (10 * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ)) ≤
        (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
          ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * linDForm d W R := by
      have h1 : 10 * ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (d + 1)) * C_BV * (B₀ : ℝ) * (N : ℝ) ≤
          (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) *
            ((N : ℝ) / (W : ℝ)) * Real.log (R : ℝ) * linDForm d W R :=
        hrem_BV.trans (mul_le_mul_of_nonneg_left hc_le_D (by positivity))
      linarith
    linarith
  have hlog5N_pos : 0 < Real.log (5 * (B₀ : ℝ) * (N : ℝ)) := by
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hR5.trans hRN)
    have hB9 : (9 : ℝ) ≤ (B₀ : ℝ) := Nat.cast_le.mpr hB₀_9
    exact Real.log_pos (by nlinarith)
  have hNW_D_pos : 0 < 6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hS2_gt : (2 : ℝ) * Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * S₁ < S₂ := by
    have hlog_d1_pos : 0 < Real.log ((d + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < d + 1))
    have hstep1 : (Real.log 2 / 5760000) * Real.log ((d + 1 : ℕ) : ℝ) *
        Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R) ≤ S₂ := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog5N_R
          (by positivity :
            0 ≤ (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * ((N : ℝ) / (W : ℝ))))
        hD_pos.le
      have heq : (Real.log 2 / 5760000) * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R) =
          (Real.log 2 / 160000) * Real.log ((d + 1 : ℕ) : ℝ) * ((N : ℝ) / (W : ℝ)) *
            ((1 / 6 : ℝ) * Real.log (5 * (B₀ : ℝ) * (N : ℝ))) * linDForm d W R := by ring
      rw [heq]; exact h1.trans hS2_main
    have hstep2 : (Real.log 2 / 10000000) * Real.log ((d + 1 : ℕ) : ℝ) *
        Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R) <
        (Real.log 2 / 5760000) * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R) := by
      have hfac_pos : 0 < Real.log 2 * Real.log ((d + 1 : ℕ) : ℝ) *
          Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R) := by
        positivity
      have hlt : (1 / 10000000 : ℝ) < 1 / 5760000 := by norm_num
      have := mul_lt_mul_of_pos_right hlt hfac_pos
      calc (Real.log 2 / 10000000) * Real.log ((d + 1 : ℕ) : ℝ) *
              Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R)
          = (1 / 10000000 : ℝ) * (Real.log 2 * Real.log ((d + 1 : ℕ) : ℝ) *
              Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R)) := by ring
        _ < (1 / 5760000 : ℝ) * (Real.log 2 * Real.log ((d + 1 : ℕ) : ℝ) *
              Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R)) := this
        _ = (Real.log 2 / 5760000) * Real.log ((d + 1 : ℕ) : ℝ) *
              Real.log (5 * (B₀ : ℝ) * (N : ℝ)) * (6 * ((N : ℝ) / (W : ℝ)) * linDForm d W R) := by ring
    have hstep3 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd_log_gt hlog5N_pos) hNW_D_pos
    have hstep4 := mul_le_mul_of_nonneg_left hS1_bound
      (by positivity : 0 ≤ (2 : ℝ) * Real.log (5 * (B₀ : ℝ) * (N : ℝ)))
    exact lt_of_le_of_lt hstep4 (lt_of_lt_of_le (hstep3.trans hstep2) hstep1)
  obtain ⟨n, hn_mem, i, j, hij, hip, hjp⟩ :=
    exists_pair_primes_of_weighted_sum_lt ha_lt hlog5N_pos hS2_gt
  have hNn : N_in ≤ n := hNin_N.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_mem).1).1.le
  exact ⟨n, hNn, i, j, hij, hip, hjp⟩

end JSP000679

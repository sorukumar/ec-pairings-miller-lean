/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M3.GaloisDescent
public import EcPairingsMiller.M2_WeilReciprocity
import Mathlib.Tactic

/-!
# Non-Degeneracy of the Weil Pairing (`char K ∤ n`)

Proves **Theorem 6** (`weil_pairing_nondegenerate`) in ALL characteristics (including char 2 and
char 3) for any smooth Weierstrass curve `W` over `[IsAlgClosed K]` with `W.Δ ≠ 0`, `1 ≤ n`, and
`(n : K) ≠ 0`:
1. **Abel-Jacobi on `W.Point`** (`exists_fun_of_divDegree_zero_and_sum_zero`): every degree-zero
   divisor with vanishing point sum `D.sum (fun P k => k • P) = 0` is principal.
2. **No function with a single simple pole** (`eq_zero_of_principalDivisor_eq_single_sub_zero`):
   if `principalDivisor W h = [P] - [0]`, then `P = 0` (via `CoordinateRing.natDegree_norm_ne_one`).
3. **Descent characterization of `weilPairing`** (`weil_pairing_nondegenerate_proof`):
   Given `P ∈ E[n]` (`P ≠ 0`), construct `g_P` with `div(g_P) = [n]^*(P - 0)`. Using Weil
   reciprocity on `g_P` and an auxiliary function `k`, prove that for every `Q ∈ E[n]`,
   `transAut Q g_P = weilPairing W n P Q • g_P`. Hence if `weilPairing W n P Q = 1` for all
   `Q ∈ E[n]`, Galois descent (`fixed_by_torsion_iff_mem_range_mulEnd`) gives `g_P = [n]^* h`
   with `principalDivisor W h = [P] - [0]`, forcing `P = 0`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial nonZeroDivisors
open WeierstrassCurve.Affine IsDedekindDomain

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

section AbelJacobiAndSimplePole

/-- The point sum `∑ P, D P • P` of a divisor `D : W.Point →₀ ℤ`. -/
noncomputable def divSum [DecidableEq K] (D : W.Point →₀ ℤ) : W.Point :=
  D.sum (fun P k => k • P)

lemma divSum_zero [DecidableEq K] : divSum W (0 : W.Point →₀ ℤ) = 0 := by
  simp [divSum]

lemma divSum_add [DecidableEq K] (D₁ D₂ : W.Point →₀ ℤ) :
    divSum W (D₁ + D₂) = divSum W D₁ + divSum W D₂ := by
  unfold divSum
  exact Finsupp.sum_add_index' (fun P => zero_zsmul P) (fun P k₁ k₂ => add_zsmul P k₁ k₂)

lemma divSum_neg [DecidableEq K] (D : W.Point →₀ ℤ) :
    divSum W (-D) = -divSum W D := by
  apply eq_neg_of_add_eq_zero_left
  rw [← divSum_add, neg_add_cancel, divSum_zero]

lemma divSum_sub [DecidableEq K] (D₁ D₂ : W.Point →₀ ℤ) :
    divSum W (D₁ - D₂) = divSum W D₁ - divSum W D₂ := by
  rw [sub_eq_add_neg, divSum_add, divSum_neg, ← sub_eq_add_neg]

lemma divSum_single [DecidableEq K] (P : W.Point) (k : ℤ) :
    divSum W (Finsupp.single P k) = k • P := by
  unfold divSum
  exact Finsupp.sum_single_index (zero_zsmul P)

lemma divSum_finset_sum [DecidableEq K] {ι : Type*} (s : Finset ι) (f : ι → (W.Point →₀ ℤ)) :
    divSum W (∑ i ∈ s, f i) = ∑ i ∈ s, divSum W (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, divSum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divSum_add, ih]

lemma divDegree_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (W.Point →₀ ℤ)) :
    divDegree (∑ i ∈ s, f i) = ∑ i ∈ s, divDegree (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, divDegree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divDegree_add, ih]

/-- Every divisor `D : W.Point →₀ ℤ` is linearly equivalent to `[divSum D] + (divDegree D - 1)[0]`. -/
lemma exists_fun_divisor_equiv_single [DecidableEq K] (hΔ : W.Δ ≠ 0) (D : W.Point →₀ ℤ) :
    ∃ g : W.FunctionField, g ≠ 0 ∧
      D - principalDivisor W g =
        Finsupp.single (divSum W D) (1 : ℤ) + Finsupp.single 0 (divDegree D - 1) := by
  have hstep_add : ∀ (E : W.Point →₀ ℤ) (P : W.Point),
      (∃ g : W.FunctionField, g ≠ 0 ∧
        E - principalDivisor W g =
          Finsupp.single (divSum W E) (1 : ℤ) + Finsupp.single 0 (divDegree E - 1)) →
      ∃ g : W.FunctionField, g ≠ 0 ∧
        (E + Finsupp.single P 1) - principalDivisor W g =
          Finsupp.single (divSum W (E + Finsupp.single P 1)) (1 : ℤ) +
            Finsupp.single 0 (divDegree (E + Finsupp.single P 1) - 1) := by
    rintro E P ⟨g, hg0, hg_eq⟩
    refine ⟨g * chordTangentFun W (divSum W E) P,
      mul_ne_zero hg0 (chordTangentFun_ne_zero W _ _), ?_⟩
    rw [principalDivisor_mul W hΔ hg0 (chordTangentFun_ne_zero W _ _),
      principalDivisor_chordTangentFun W hΔ (divSum W E) P,
      divSum_add, divSum_single, one_zsmul, divDegree_add, divDegree_single]
    have hsplit : (E + Finsupp.single P 1) -
        (principalDivisor W g +
          (Finsupp.single (divSum W E) (1 : ℤ) + Finsupp.single P 1 -
            Finsupp.single (divSum W E + P) 1 - Finsupp.single 0 1)) =
        (E - principalDivisor W g) + Finsupp.single (divSum W E + P) 1 +
          Finsupp.single 0 1 - Finsupp.single (divSum W E) 1 := by abel
    rw [hsplit, hg_eq]
    ext R
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hstep_sub : ∀ (E : W.Point →₀ ℤ) (P : W.Point),
      (∃ g : W.FunctionField, g ≠ 0 ∧
        E - principalDivisor W g =
          Finsupp.single (divSum W E) (1 : ℤ) + Finsupp.single 0 (divDegree E - 1)) →
      ∃ g : W.FunctionField, g ≠ 0 ∧
        (E - Finsupp.single P 1) - principalDivisor W g =
          Finsupp.single (divSum W (E - Finsupp.single P 1)) (1 : ℤ) +
            Finsupp.single 0 (divDegree (E - Finsupp.single P 1) - 1) := by
    rintro E P ⟨g, hg0, hg_eq⟩
    refine ⟨g * (chordTangentFun W (divSum W E - P) P)⁻¹,
      mul_ne_zero hg0 (inv_ne_zero (chordTangentFun_ne_zero W _ _)), ?_⟩
    rw [principalDivisor_mul W hΔ hg0 (inv_ne_zero (chordTangentFun_ne_zero W _ _)),
      principalDivisor_inv W hΔ (chordTangentFun_ne_zero W _ _),
      principalDivisor_chordTangentFun W hΔ (divSum W E - P) P,
      sub_add_cancel, divSum_sub, divSum_single, one_zsmul, divDegree_sub, divDegree_single]
    have hsplit : (E - Finsupp.single P 1) -
        (principalDivisor W g +
          -(Finsupp.single (divSum W E - P) (1 : ℤ) + Finsupp.single P 1 -
            Finsupp.single (divSum W E) 1 - Finsupp.single 0 1)) =
        (E - principalDivisor W g) + Finsupp.single (divSum W E - P) 1 -
          Finsupp.single (divSum W E) 1 - Finsupp.single 0 1 := by abel
    rw [hsplit, hg_eq]
    ext R
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring
  induction D using Finsupp.induction with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [principalDivisor_one W hΔ, divSum_zero, divDegree_zero, sub_zero, zero_sub]
    ext R
    simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  | single_add P k E _ _ ih =>
    suffices ∀ m : ℤ, ∃ g : W.FunctionField, g ≠ 0 ∧
        (Finsupp.single P m + E) - principalDivisor W g =
          Finsupp.single (divSum W (Finsupp.single P m + E)) (1 : ℤ) +
            Finsupp.single 0 (divDegree (Finsupp.single P m + E) - 1) from this k
    intro m
    induction m using Int.induction_on with
    | zero => simpa using ih
    | succ j ihj =>
      have heq : Finsupp.single P ((j : ℤ) + 1) + E =
          (Finsupp.single P (j : ℤ) + E) + Finsupp.single P 1 := by
        ext R; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> ring
      rw [heq]
      exact hstep_add _ P ihj
    | pred j ihj =>
      have heq : Finsupp.single P (-(j : ℤ) - 1) + E =
          (Finsupp.single P (-(j : ℤ)) + E) - Finsupp.single P 1 := by
        ext R; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
        split_ifs <;> ring
      rw [heq]
      exact hstep_sub _ P ihj

/-- **Abel-Jacobi theorem on `W.Point`:** Every degree-zero divisor whose point sum vanishes is the
principal divisor of a nonzero rational function. -/
theorem exists_fun_of_divDegree_zero_and_sum_zero [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {D : W.Point →₀ ℤ} (hdeg : divDegree D = 0) (hsum : divSum W D = 0) :
    ∃ g : W.FunctionField, g ≠ 0 ∧ principalDivisor W g = D := by
  obtain ⟨g, hg0, hg_eq⟩ := exists_fun_divisor_equiv_single W hΔ D
  rw [hdeg, hsum] at hg_eq
  have hrhs : Finsupp.single (0 : W.Point) (1 : ℤ) + Finsupp.single 0 (0 - 1) = 0 := by
    ext R; simp
  rw [hrhs] at hg_eq
  exact ⟨g, hg0, (sub_eq_zero.mp hg_eq).symm⟩

/-- On a smooth elliptic curve, no nonzero rational function has principal divisor `[P] - [0]`
for `P ≠ 0` (by `CoordinateRing.natDegree_norm_ne_one`). -/
theorem eq_zero_of_principalDivisor_eq_single_sub_zero [IsAlgClosed K] (hΔ : W.Δ ≠ 0)
    {h : W.FunctionField} (hh0 : h ≠ 0) {P : W.Point}
    (hdiv : principalDivisor W h = Finsupp.single P (1 : ℤ) - Finsupp.single 0 1) :
    P = 0 := by
  by_contra hP0
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  have hval_le : ∀ v : HeightOneSpectrum W.CoordinateRing, v.valuation W.FunctionField h ≤ 1 := by
    intro v
    obtain ⟨x, y, hns, hv⟩ := heightOneSpectrum_eq_pointHeightOneSpectrum W hΔ v
    rw [← hv, valuation_eq_exp_neg_ordAt W hΔ hns hh0, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have hord : ordAt W (.some x y hns) h =
        ((Finsupp.single P (1 : ℤ) - Finsupp.single 0 1 : W.Point →₀ ℤ) (.some x y hns)) := by
      rw [← principalDivisor_apply W hΔ h, hdiv]
    rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_eq_of_ne (Point.some_ne_zero hns)] at hord
    split_ifs at hord <;> omega
  obtain ⟨r, hr_eq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one W.FunctionField h hval_le
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr_eq; exact hh0 hr_eq.symm
  have hord0 : ordAt W 0 h = -1 := by
    rw [← principalDivisor_apply W hΔ h 0, hdiv, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne (Ne.symm hP0), Finsupp.single_eq_same]
    norm_num
  rw [← hr_eq, ordAt_algebraMap W hΔ, ordCoord_zero_eq W hr0] at hord0
  have hnd1 : (Algebra.norm K[X] r).natDegree = 1 := by omega
  exact CoordinateRing.natDegree_norm_ne_one r hnd1

end AbelJacobiAndSimplePole

section EvalDivAndProductHelpers

lemma principalDivisor_pow (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) (k : ℕ) :
    principalDivisor W (f ^ k) = (k : ℤ) • principalDivisor W f := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_smul, principalDivisor_one W hΔ]
  | succ k ih =>
    rw [pow_succ, principalDivisor_mul W hΔ (pow_ne_zero k hf) hf, ih, Nat.cast_succ,
      add_smul, one_smul]

lemma principalDivisor_finset_prod (hΔ : W.Δ ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → W.FunctionField) (hf : ∀ i ∈ s, f i ≠ 0) :
    principalDivisor W (∏ i ∈ s, f i) = ∑ i ∈ s, principalDivisor W (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, principalDivisor_one W hΔ]
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      principalDivisor_mul W hΔ ha0 hprod0, ih hs0]

lemma evalDiv_one (hΔ : W.Δ ≠ 0) (D : W.Point →₀ ℤ) :
    evalDiv W 1 D = 1 := by
  unfold evalDiv
  rw [Finsupp.prod]
  exact Finset.prod_eq_one (fun P _ => by rw [evalAt_one W hΔ P, one_zpow])

lemma evalDiv_finset_sum (f : W.FunctionField) {ι : Type*} (s : Finset ι)
    (D : ι → (W.Point →₀ ℤ))
    (hne : ∀ i ∈ s, ∀ R ∈ (D i).support, evalAt W R f ≠ 0) :
    evalDiv W f (∑ i ∈ s, D i) = ∏ i ∈ s, evalDiv W f (D i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, evalDiv_zero]
  | insert a s ha ih =>
    have ha_ne : ∀ R ∈ (D a).support, evalAt W R f ≠ 0 :=
      hne a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, ∀ R ∈ (D i).support, evalAt W R f ≠ 0 :=
      fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hsum_ne : ∀ R ∈ (∑ i ∈ s, D i).support, evalAt W R f ≠ 0 := by
      intro R hR
      obtain ⟨i, hi, hRi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hR)
      exact hs_ne i hi R hRi
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      evalDiv_add W f (D a) (∑ i ∈ s, D i) ha_ne hsum_ne, ih hs_ne]

lemma evalDiv_finset_prod (hΔ : W.Δ ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → W.FunctionField) (D : W.Point →₀ ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0)
    (hord : ∀ i ∈ s, ∀ R ∈ D.support, ordAt W R (f i) = 0) :
    evalDiv W (∏ i ∈ s, f i) D = ∏ i ∈ s, evalDiv W (f i) D := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, evalDiv_one W hΔ]
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    have hord_a : ∀ R ∈ D.support, f a = 0 ∨ 0 ≤ ordAt W R (f a) := fun R hR =>
      Or.inr (le_of_eq (hord a (Finset.mem_insert_self a s) R hR).symm)
    have hord_s : ∀ R ∈ D.support, (∏ i ∈ s, f i) = 0 ∨ 0 ≤ ordAt W R (∏ i ∈ s, f i) := by
      intro R hR
      right
      rw [← principalDivisor_apply W hΔ, principalDivisor_finset_prod W hΔ s f hs0,
        Finsupp.finsetSum_apply]
      have h0 : ∑ i ∈ s, principalDivisor W (f i) R = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          rw [principalDivisor_apply W hΔ]
          exact hord i (Finset.mem_insert_of_mem hi) R hR)
      omega
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalDiv_mul W hΔ D hord_a hord_s,
      ih hs0 (fun i hi => hord i (Finset.mem_insert_of_mem hi))]

lemma evalDiv_transAut_single_sub_single [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    (Q A B : W.Point) {f : W.FunctionField} (hf : f ≠ 0)
    (hA : ordAt W (A + Q) f = 0) (hB : ordAt W (B + Q) f = 0) :
    evalDiv W (transAut W hΔ Q f) (Finsupp.single A (1 : ℤ) - Finsupp.single B 1) =
      evalDiv W f (Finsupp.single (A + Q) (1 : ℤ) - Finsupp.single (B + Q) 1) := by
  have htf : transAut W hΔ Q f ≠ 0 :=
    (map_ne_zero_iff _ (transAut W hΔ Q).injective).mpr hf
  have hA' : ordAt W A (transAut W hΔ Q f) = 0 := by rw [ordAt_transAut W hΔ Q A f, hA]
  have hB' : ordAt W B (transAut W hΔ Q f) = 0 := by rw [ordAt_transAut W hΔ Q B f, hB]
  rw [evalDiv_single_sub_single W _
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ A htf hA')
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ B htf hB'),
    evalDiv_single_sub_single W _
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ (A + Q) hf hA)
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ (B + Q) hf hB),
    evalAt_transAut W hΔ Q A (le_of_eq hA.symm),
    evalAt_transAut W hΔ Q B (le_of_eq hB.symm)]

lemma evalDiv_mulEnd_single_sub_single [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hchar : (n : K) ≠ 0) (A B : W.Point) {f : W.FunctionField} (hf : f ≠ 0)
    (hA : ordAt W (n • A) f = 0) (hB : ordAt W (n • B) f = 0) :
    evalDiv W (mulEnd W hΔ hchar f) (Finsupp.single A (1 : ℤ) - Finsupp.single B 1) =
      evalDiv W f (Finsupp.single (n • A) (1 : ℤ) - Finsupp.single (n • B) 1) := by
  have hmf : mulEnd W hΔ hchar f ≠ 0 :=
    (map_ne_zero_iff _ (mulEnd W hΔ hchar).injective).mpr hf
  have hA' : ordAt W A (mulEnd W hΔ hchar f) = 0 := by rw [ordAt_mulEnd W hΔ hchar A f, hA]
  have hB' : ordAt W B (mulEnd W hΔ hchar f) = 0 := by rw [ordAt_mulEnd W hΔ hchar B f, hB]
  rw [evalDiv_single_sub_single W _
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ A hmf hA')
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ B hmf hB'),
    evalDiv_single_sub_single W _
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ (n • A) hf hA)
      (evalAt_ne_zero_of_ordAt_eq_zero W hΔ (n • B) hf hB),
    evalAt_mulEnd W hΔ hchar A (le_of_eq hA.symm),
    evalAt_mulEnd W hΔ hchar B (le_of_eq hB.symm)]

/-- Helper: counting solutions to `R + T = C` as `T` varies over `E_n = torsionFinset`. -/
lemma sum_torsion_single_eq [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hchar : (n : K) ≠ 0) (C R : W.Point) :
    (∑ T ∈ torsionFinset W hΔ hchar, (Finsupp.single C (1 : ℤ)) (R + T)) =
      if n • R = n • C then (1 : ℤ) else 0 := by
  by_cases hC : n • R = n • C
  · simp only [hC, ↓reduceIte]
    have hT0 : C - R ∈ torsionFinset W hΔ hchar := by
      rw [mem_torsionFinset W hΔ hchar, smul_sub, hC, sub_self]
    rw [Finset.sum_eq_single (C - R)]
    · rw [add_sub_cancel, Finsupp.single_eq_same]
    · intro T _ hne
      rw [Finsupp.single_eq_of_ne]
      intro hEq
      exact hne (eq_sub_of_add_eq' hEq)
    · intro hnot; exact absurd hT0 hnot
  · simp only [hC, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro T hT
    rw [Finsupp.single_eq_of_ne]
    intro hEq
    apply hC
    have hT0 : n • T = 0 := (mem_torsionFinset W hΔ hchar T).mp hT
    calc n • R = n • R + n • T := by rw [hT0, add_zero]
      _ = n • (R + T) := (smul_add n R T).symm
      _ = n • C := by rw [hEq]

end EvalDivAndProductHelpers

section NonDegeneracyMain

/-- **Theorem 6 (Non-degeneracy of the Weil pairing):**
Over an algebraically closed field `K` with `W.Δ ≠ 0`, `1 ≤ n`, and `(n : K) ≠ 0`, if
`P ∈ E[n]` satisfies `weilPairing W n P Q = 1` for all `Q ∈ E[n]`, then `P = 0`. -/
theorem weil_pairing_nondegenerate_proof [IsAlgClosed K] [DecidableEq K]
    (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hchar : (n : K) ≠ 0)
    {P : W.Point} (hP : n • P = 0)
    (hker : ∀ Q : W.Point, n • Q = 0 → weilPairing W n P Q = 1) : P = 0 := by
  by_contra hP0
  -- Step 1: Pick `P'` with `n • P' = P` and construct `g_P` with `div(g_P) = ∑_{T ∈ E[n]} ([P'+T] - [T])`.
  obtain ⟨P', hP'⟩ := nsmul_surjective_points W hΔ hchar P
  dsimp only at hP'
  set E_n : Finset W.Point := torsionFinset W hΔ hchar
  set D_P : W.Point →₀ ℤ := ∑ T ∈ E_n, (Finsupp.single (P' + T) (1 : ℤ) - Finsupp.single T 1)
  have hDP_apply : ∀ R : W.Point,
      D_P R = (if n • R = P then (1 : ℤ) else 0) - (if n • R = 0 then (1 : ℤ) else 0) := by
    intro R
    dsimp only [D_P]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.sub_apply, Finset.sum_sub_distrib]
    congr 1
    · by_cases hRP : n • R = P
      · simp only [hRP, ↓reduceIte]
        have hT0 : R - P' ∈ E_n := by
          dsimp only [E_n]; rw [mem_torsionFinset W hΔ hchar, smul_sub, hRP, hP', sub_self]
        rw [Finset.sum_eq_single (R - P')]
        · rw [add_sub_cancel, Finsupp.single_eq_same]
        · intro T _ hne
          rw [Finsupp.single_eq_of_ne]
          intro hEq; exact hne (eq_sub_of_add_eq' hEq.symm)
        · intro hnot; exact absurd hT0 hnot
      · simp only [hRP, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro T hT
        rw [Finsupp.single_eq_of_ne]
        intro hEq
        apply hRP
        have hT0 : n • T = 0 := (mem_torsionFinset W hΔ hchar T).mp hT
        rw [hEq, smul_add, hP', hT0, add_zero]
    · by_cases hR0 : n • R = 0
      · simp only [hR0, ↓reduceIte]
        have hRmem : R ∈ E_n := (mem_torsionFinset W hΔ hchar R).mpr hR0
        rw [Finset.sum_eq_single R]
        · rw [Finsupp.single_eq_same]
        · intro T _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
        · intro hnot; exact absurd hRmem hnot
      · simp only [hR0, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro T hT
        rw [Finsupp.single_eq_of_ne]
        intro hEq
        exact hR0 (hEq ▸ (mem_torsionFinset W hΔ hchar T).mp hT)
  have hDP_deg : divDegree D_P = 0 := by
    dsimp only [D_P]
    rw [divDegree_finset_sum]
    apply Finset.sum_eq_zero
    intro T _
    rw [divDegree_sub, divDegree_single, divDegree_single, sub_self]
  have hDP_sum : divSum W D_P = 0 := by
    dsimp only [D_P]
    rw [divSum_finset_sum]
    calc ∑ T ∈ E_n, divSum W (Finsupp.single (P' + T) (1 : ℤ) - Finsupp.single T 1)
        = ∑ _T ∈ E_n, P' := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [divSum_sub, divSum_single, divSum_single, one_zsmul, one_zsmul, add_sub_cancel_right]
      _ = E_n.card • P' := Finset.sum_const _
      _ = (n ^ 2) • P' := by rw [card_torsion_eq_sq W hΔ hn hchar]
      _ = n • (n • P') := by rw [sq, mul_nsmul']
      _ = n • P := by rw [hP']
      _ = 0 := hP
  obtain ⟨g_P, hgP0, hgP_div⟩ :=
    exists_fun_of_divDegree_zero_and_sum_zero W hΔ hDP_deg hDP_sum
  -- Step 2: `principalDivisor W (g_P ^ n) = principalDivisor W (mulEnd (millerFun W n P))`.
  have hgP_pow_div : principalDivisor W (g_P ^ n) =
      principalDivisor W (mulEnd W hΔ hchar (millerFun W n P)) := by
    ext R
    rw [principalDivisor_pow W hΔ hgP0 n, Finsupp.smul_apply, smul_eq_mul, hgP_div, hDP_apply R,
      principalDivisor_apply W hΔ, ordAt_mulEnd W hΔ hchar R,
      ← principalDivisor_apply W hΔ,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P hn hP,
      Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
    have h1 : (P = n • R) ↔ (n • R = P) := eq_comm
    have h2 : ((0 : W.Point) = n • R) ↔ (n • R = 0) := eq_comm
    simp only [h1, h2]
    split_ifs <;> ring
  -- Step 3: For every `Q ∈ E[n]`, `transAut Q g_P = ζ_Q • g_P` with `ζ_Q = weilPairing W n P Q = 1`!
  have hfix_gP : ∀ Q : W.Point, n • Q = 0 → transAut W hΔ Q g_P = g_P := by
    intro Q hQ
    by_cases hQ0 : Q = 0
    · rw [hQ0, transAut_zero]
    -- Show `transAut Q g_P` has the same divisor as `g_P`, so differs by a constant `ζ_Q ≠ 0`.
    have htgP0 : transAut W hΔ Q g_P ≠ 0 :=
      (map_ne_zero_iff _ (transAut W hΔ Q).injective).mpr hgP0
    have hdiv_trans : principalDivisor W (transAut W hΔ Q g_P) = principalDivisor W g_P := by
      ext R
      rw [principalDivisor_apply W hΔ, ordAt_transAut W hΔ Q R g_P,
        ← principalDivisor_apply W hΔ, hgP_div, hDP_apply (R + Q), hDP_apply R,
        smul_add, hQ, add_zero]
    have hdiv_ratio : principalDivisor W (transAut W hΔ Q g_P / g_P) = 0 := by
      rw [principalDivisor_div W hΔ htgP0 hgP0, hdiv_trans, sub_self]
    obtain ⟨ζ, hζ0, hζ_eq⟩ :=
      eq_const_of_principalDivisor_eq_zero W hΔ (div_ne_zero htgP0 hgP0) hdiv_ratio
    have htrans_eq : transAut W hΔ Q g_P = algebraMap K W.FunctionField ζ * g_P :=
      (div_eq_iff hgP0).mp hζ_eq
    -- Prove `ζ = weilPairing W n P Q` via Weil reciprocity on `g_P` and `k`.
    have hζ_weil : ζ = weilPairing W n P Q := by
      obtain ⟨T_Q, hTQ⟩ := nsmul_surjective_points W hΔ hchar Q
      dsimp only at hTQ
      set B : Finset W.Point := E_n ∪ E_n.image (fun T => P' + T)
      have hsupp_gP : (principalDivisor W g_P).support ⊆ B := by
        intro R hR
        rw [hgP_div, Finsupp.mem_support_iff, hDP_apply R] at hR
        dsimp only [B]
        rw [Finset.mem_union, Finset.mem_image]
        by_cases hR0 : n • R = 0
        · left; exact (mem_torsionFinset W hΔ hchar R).mpr hR0
        · by_cases hRP : n • R = P
          · right
            refine ⟨R - P', ?_, add_sub_cancel _ _⟩
            dsimp only [E_n]
            rw [mem_torsionFinset W hΔ hchar, smul_sub, hRP, hP', sub_self]
          · simp [hRP, hR0] at hR
      have hord_gP_of_notB : ∀ R : W.Point, R ∉ B → ordAt W R g_P = 0 := by
        intro R hR
        rw [← principalDivisor_apply W hΔ]
        exact Finsupp.notMem_support_iff.mp (fun hmem => hR (hsupp_gP hmem))
      have hnotB_nsmul : ∀ R : W.Point, R ∉ B → n • R ≠ 0 ∧ n • R ≠ P := by
        intro R hR
        constructor
        · intro h0
          apply hR; dsimp only [B]
          exact Finset.mem_union_left _ ((mem_torsionFinset W hΔ hchar R).mpr h0)
        · intro hRP
          apply hR; dsimp only [B]
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨R - P', ?_, add_sub_cancel _ _⟩)
          dsimp only [E_n]
          rw [mem_torsionFinset W hΔ hchar, smul_sub, hRP, hP', sub_self]
      set bad : Finset W.Point :=
        B ∪ B.image (fun X => X - T_Q) ∪ B.image (fun X => X - Q)
      obtain ⟨S', hS'_not⟩ := exists_point_notMem W hΔ bad
      have hS'_notB : S' ∉ B := fun h =>
        hS'_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hTQS'_notB : T_Q + S' ∉ B := fun h =>
        hS'_not (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨T_Q + S', h, add_sub_cancel_left _ _⟩)))
      have hQS'_notB : Q + S' ∉ B := fun h =>
        hS'_not (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨Q + S', h, add_sub_cancel_left _ _⟩))
      set S : W.Point := n • S'
      have hS_valid : S ≠ 0 ∧ S ≠ P := hnotB_nsmul S' hS'_notB
      have hQS_eq : n • (T_Q + S') = Q + S := by rw [smul_add, hTQ]
      have hQS_valid : Q + S ≠ 0 ∧ Q + S ≠ P := by
        rw [← hQS_eq]; exact hnotB_nsmul (T_Q + S') hTQS'_notB
      -- Auxiliary function `k` with `div(k) = n([T_Q + S'] - [S']) - ([Q + S'] - [S'])`.
      set k : W.FunctionField :=
        millerFun W n T_Q * (chordTangentFun W T_Q S')⁻¹ ^ n * chordTangentFun W Q S'
      have hk0 : k ≠ 0 :=
        mul_ne_zero (mul_ne_zero (millerFun_ne_zero W n T_Q)
          (pow_ne_zero n (inv_ne_zero (chordTangentFun_ne_zero W T_Q S'))))
          (chordTangentFun_ne_zero W Q S')
      have hk_div : principalDivisor W k =
          (n : ℤ) • (Finsupp.single (T_Q + S') (1 : ℤ) - Finsupp.single S' 1) -
            (Finsupp.single (Q + S') (1 : ℤ) - Finsupp.single S' 1) := by
        dsimp only [k]
        rw [principalDivisor_mul W hΔ
            (mul_ne_zero (millerFun_ne_zero W n T_Q)
              (pow_ne_zero n (inv_ne_zero (chordTangentFun_ne_zero W T_Q S'))))
            (chordTangentFun_ne_zero W Q S'),
          principalDivisor_mul W hΔ (millerFun_ne_zero W n T_Q)
            (pow_ne_zero n (inv_ne_zero (chordTangentFun_ne_zero W T_Q S'))),
          (principalDivisor_millerFun W hΔ T_Q n hn), hTQ,
          principalDivisor_pow W hΔ (inv_ne_zero (chordTangentFun_ne_zero W T_Q S')) n,
          principalDivisor_inv W hΔ (chordTangentFun_ne_zero W T_Q S'),
          principalDivisor_chordTangentFun W hΔ T_Q S',
          principalDivisor_chordTangentFun W hΔ Q S']
        ext R
        simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> ring
      have hsupp_k : (principalDivisor W k).support ⊆ ({T_Q + S', Q + S', S'} : Finset W.Point) := by
        intro R hR
        rw [hk_div, Finsupp.mem_support_iff] at hR
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply hR
        simp [Finsupp.single_eq_of_ne hnot.1,
          Finsupp.single_eq_of_ne hnot.2.1,
          Finsupp.single_eq_of_ne hnot.2.2]
      have hdisj_gP_k : Disjoint (principalDivisor W g_P).support (principalDivisor W k).support := by
        refine Disjoint.mono hsupp_gP hsupp_k ?_
        rw [Finset.disjoint_right]
        intro R hR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · exact hTQS'_notB
        · exact hQS'_notB
        · exact hS'_notB
      -- Weil reciprocity: `evalDiv W g_P (div k) = evalDiv W k (div g_P)`.
      have hWR := weil_reciprocity W hΔ g_P k hgP0 hk0 hdisj_gP_k
      -- Compute LHS = `evalDiv W (millerFun W n P) ([Q + S] - [S]) / ζ`.
      have hord_gP_TQS' : ordAt W (T_Q + S') g_P = 0 := hord_gP_of_notB _ hTQS'_notB
      have hord_gP_QS' : ordAt W (Q + S') g_P = 0 := hord_gP_of_notB _ hQS'_notB
      have hord_gP_S' : ordAt W S' g_P = 0 := hord_gP_of_notB _ hS'_notB
      have hLHS : evalDiv W g_P (principalDivisor W k) =
          evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) / ζ := by
        set D₁ : W.Point →₀ ℤ := Finsupp.single (T_Q + S') (1 : ℤ) - Finsupp.single S' 1
        set D₂ : W.Point →₀ ℤ := Finsupp.single (Q + S') (1 : ℤ) - Finsupp.single S' 1
        have hD1_ord : ∀ R ∈ D₁.support, ordAt W R g_P = 0 := by
          intro R hR
          have hmem := support_weilShiftDiv_subset W T_Q S' hR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hord_gP_TQS'
          · exact hord_gP_S'
        have hD1_ne : ∀ R ∈ D₁.support, evalAt W R g_P ≠ 0 := fun R hR =>
          evalAt_ne_zero_of_ordAt_eq_zero W hΔ R hgP0 (hD1_ord R hR)
        have hD2_ne : ∀ R ∈ D₂.support, evalAt W R g_P ≠ 0 := by
          intro R hR
          have hmem := support_weilShiftDiv_subset W Q S' hR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ _ hgP0 hord_gP_QS'
          · exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ _ hgP0 hord_gP_S'
        have hnD1_ne : ∀ R ∈ ((n : ℤ) • D₁).support, evalAt W R g_P ≠ 0 := fun R hR =>
          hD1_ne R (Finsupp.support_smul hR)
        rw [hk_div, evalDiv_sub W g_P _ _ hnD1_ne hD2_ne,
          evalDiv_zsmul_natCast W g_P D₁ hD1_ne n, ← evalDiv_pow W hΔ D₁ hgP0 hD1_ord n]
        congr 1
        · -- Numerator: `evalDiv W (g_P ^ n) D₁ = evalDiv W (millerFun W n P) ([Q + S] - [S])`.
          have hD1_deg : divDegree D₁ = 0 := by
            dsimp only [D₁]; rw [divDegree_sub, divDegree_single, divDegree_single, sub_self]
          have hdisj_gPn_D1 : Disjoint (principalDivisor W (g_P ^ n)).support D₁.support := by
            rw [Finset.disjoint_right]
            intro R hR hmem
            rw [Finsupp.mem_support_iff, principalDivisor_apply W hΔ,
              ordAt_pow W hΔ R hgP0 n, hD1_ord R hR, mul_zero] at hmem
            exact hmem rfl
          rw [evalDiv_eq_of_principalDivisor_eq W hΔ (pow_ne_zero n hgP0)
              ((map_ne_zero_iff _ (mulEnd W hΔ hchar).injective).mpr (millerFun_ne_zero W n P))
              hgP_pow_div hD1_deg hdisj_gPn_D1]
          have hord_mP_QS : ordAt W (n • (T_Q + S')) (millerFun W n P) = 0 := by
            rw [hQS_eq, ← principalDivisor_apply W hΔ,
              principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P hn hP,
              Finsupp.sub_apply, Finsupp.single_eq_of_ne hQS_valid.2,
              Finsupp.single_eq_of_ne hQS_valid.1, sub_self]
          have hord_mP_S : ordAt W (n • S') (millerFun W n P) = 0 := by
            rw [← principalDivisor_apply W hΔ,
              principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P hn hP,
              Finsupp.sub_apply, Finsupp.single_eq_of_ne hS_valid.2,
              Finsupp.single_eq_of_ne hS_valid.1, sub_self]
          change evalDiv W (mulEnd W hΔ hchar (millerFun W n P))
              (Finsupp.single (T_Q + S') (1 : ℤ) - Finsupp.single S' 1) = _
          rw [evalDiv_mulEnd_single_sub_single W hΔ hchar (T_Q + S') S'
              (millerFun_ne_zero W n P) hord_mP_QS hord_mP_S, hQS_eq]
        · -- Denominator: `evalDiv W g_P ([Q + S'] - [S']) = ζ`.
          have hev_S' : evalAt W S' g_P ≠ 0 :=
            evalAt_ne_zero_of_ordAt_eq_zero W hΔ S' hgP0 hord_gP_S'
          have hev_QS' : evalAt W (Q + S') g_P ≠ 0 :=
            evalAt_ne_zero_of_ordAt_eq_zero W hΔ (Q + S') hgP0 hord_gP_QS'
          rw [evalDiv_single_sub_single W g_P hev_QS' hev_S']
          have htrans_ev : evalAt W (Q + S') g_P = ζ * evalAt W S' g_P := by
            rw [add_comm Q S',
              ← evalAt_transAut W hΔ Q S' (by rw [add_comm S' Q]; exact le_of_eq hord_gP_QS'.symm),
              htrans_eq,
              evalAt_mul W hΔ S' (ordAt_const_ge W hΔ S' ζ) (Or.inr (le_of_eq hord_gP_S'.symm)),
              evalAt_algebraMap_K W hΔ S' ζ]
          rw [htrans_ev, mul_div_cancel_right₀ _ hev_S']
      -- Compute RHS = `evalDiv W (weilShiftFun W n Q S) ([P] - [0])`.
      have hord_k_of_B : ∀ R ∈ B, ordAt W R k = 0 := by
        intro R hRB
        rw [← principalDivisor_apply W hΔ]
        apply Finsupp.notMem_support_iff.mp
        intro hmem
        have hmem' := hsupp_k hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with rfl | rfl | rfl
        · exact hTQS'_notB hRB
        · exact hQS'_notB hRB
        · exact hS'_notB hRB
      set N_k : W.FunctionField := ∏ T ∈ E_n, transAut W hΔ T k
      have hNk0 : N_k ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ =>
        (map_ne_zero_iff _ (transAut W hΔ T).injective).mpr hk0)
      have hNk_div : principalDivisor W N_k =
          principalDivisor W (mulEnd W hΔ hchar (weilShiftFun W n Q S)) := by
        ext R
        dsimp only [N_k]
        rw [principalDivisor_finset_prod W hΔ E_n _ (fun T _ =>
            (map_ne_zero_iff _ (transAut W hΔ T).injective).mpr hk0),
          Finsupp.finsetSum_apply]
        have hLHS_R : ∑ T ∈ E_n, principalDivisor W (transAut W hΔ T k) R =
            (n : ℤ) * ((if n • R = Q + S then (1 : ℤ) else 0) -
              (if n • R = S then (1 : ℤ) else 0)) := by
          have hterm : ∀ T ∈ E_n, principalDivisor W (transAut W hΔ T k) R =
              (n : ℤ) * ((Finsupp.single (T_Q + S') (1 : ℤ)) (R + T) -
                (Finsupp.single S' (1 : ℤ)) (R + T)) -
              ((Finsupp.single (Q + S') (1 : ℤ)) (R + T) -
                (Finsupp.single S' (1 : ℤ)) (R + T)) := by
            intro T _
            rw [principalDivisor_apply W hΔ, ordAt_transAut W hΔ T R k,
              ← principalDivisor_apply W hΔ, hk_div]
            simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have hsum1 := sum_torsion_single_eq W hΔ hchar (T_Q + S') R
          have hsum2 := sum_torsion_single_eq W hΔ hchar S' R
          have hsum3 := sum_torsion_single_eq W hΔ hchar (Q + S') R
          have hQS'_nsmul : n • (Q + S') = S := by rw [smul_add, hQ, zero_add]
          dsimp only [E_n]
          rw [hsum1, hsum2, hsum3, hQS_eq, hQS'_nsmul]
          ring
        rw [hLHS_R, principalDivisor_apply W hΔ, ordAt_mulEnd W hΔ hchar R,
          ← principalDivisor_apply W hΔ,
          principalDivisor_weilShiftFun W hΔ hn hQ S]
        simp only [weilShiftDiv, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
          nsmul_eq_mul]
        have h1' : (Q + S = n • R) ↔ (n • R = Q + S) := eq_comm
        have h2' : (S = n • R) ↔ (n • R = S) := eq_comm
        simp only [h1', h2']
      have hRHS : evalDiv W k (principalDivisor W g_P) =
          evalDiv W (weilShiftFun W n Q S) (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1) := by
        rw [hgP_div]
        have hDP_term_ne : ∀ T ∈ E_n,
            ∀ R ∈ (Finsupp.single (P' + T) (1 : ℤ) - Finsupp.single T 1).support,
              evalAt W R k ≠ 0 := by
          intro T hT R hR
          have hmem := support_weilShiftDiv_subset W P' T hR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ _ hk0
              (hord_k_of_B _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T, hT, rfl⟩)))
          · exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ _ hk0
              (hord_k_of_B _ (Finset.mem_union_left _ hT))
        dsimp only [D_P]
        rw [evalDiv_finset_sum W k E_n _ hDP_term_ne]
        have hrewrite : ∏ T ∈ E_n,
              evalDiv W k (Finsupp.single (P' + T) (1 : ℤ) - Finsupp.single T 1) =
            ∏ T ∈ E_n,
              evalDiv W (transAut W hΔ T k) (Finsupp.single P' (1 : ℤ) - Finsupp.single 0 1) := by
          refine Finset.prod_congr rfl (fun T hT => ?_)
          have hord1 : ordAt W (P' + T) k = 0 :=
            hord_k_of_B _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T, hT, rfl⟩))
          have hord2 : ordAt W (0 + T) k = 0 := by
            rw [zero_add]; exact hord_k_of_B _ (Finset.mem_union_left _ hT)
          have htr := evalDiv_transAut_single_sub_single W hΔ T P' 0 hk0 hord1 hord2
          rw [zero_add] at htr
          exact htr.symm
        rw [hrewrite]
        have hord_trans_P'0 : ∀ T ∈ E_n,
            ∀ R ∈ (Finsupp.single P' (1 : ℤ) - Finsupp.single 0 1).support,
              ordAt W R (transAut W hΔ T k) = 0 := by
          intro T hT R hR
          have hmem := support_weilShiftDiv_subset W P' 0
            (by simpa [weilShiftDiv, add_zero] using hR)
          rw [add_zero] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rw [ordAt_transAut W hΔ T R k]
          rcases hmem with rfl | rfl
          · exact hord_k_of_B _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T, hT, rfl⟩))
          · rw [zero_add]; exact hord_k_of_B _ (Finset.mem_union_left _ hT)
        rw [← evalDiv_finset_prod W hΔ E_n _ _
            (fun T _ => (map_ne_zero_iff _ (transAut W hΔ T).injective).mpr hk0) hord_trans_P'0]
        change evalDiv W N_k (Finsupp.single P' (1 : ℤ) - Finsupp.single 0 1) = _
        have hdeg_P'0 : divDegree (Finsupp.single P' (1 : ℤ) - Finsupp.single 0 1) = 0 := by
          rw [divDegree_sub, divDegree_single, divDegree_single, sub_self]
        have hdisj_Nk : Disjoint (principalDivisor W N_k).support
            (Finsupp.single P' (1 : ℤ) - Finsupp.single 0 1).support := by
          rw [Finset.disjoint_right]
          intro R hR hmem
          rw [Finsupp.mem_support_iff, principalDivisor_apply W hΔ] at hmem
          dsimp only [N_k] at hmem
          rw [← principalDivisor_apply W hΔ,
            principalDivisor_finset_prod W hΔ E_n _ (fun T _ =>
              (map_ne_zero_iff _ (transAut W hΔ T).injective).mpr hk0),
            Finsupp.finsetSum_apply] at hmem
          apply hmem
          exact Finset.sum_eq_zero (fun T hT => by
            rw [principalDivisor_apply W hΔ]
            exact hord_trans_P'0 T hT R hR)
        rw [evalDiv_eq_of_principalDivisor_eq W hΔ hNk0
            ((map_ne_zero_iff _ (mulEnd W hΔ hchar).injective).mpr (weilShiftFun_ne_zero W n Q S))
            hNk_div hdeg_P'0 hdisj_Nk]
        have hord_wQ_P : ordAt W (n • P') (weilShiftFun W n Q S) = 0 := by
          rw [hP', ← principalDivisor_apply W hΔ, principalDivisor_weilShiftFun W hΔ hn hQ S]
          simp [weilShiftDiv, hQS_valid.2, hS_valid.2]
        have hord_wQ_0 : ordAt W (n • (0 : W.Point)) (weilShiftFun W n Q S) = 0 := by
          rw [smul_zero, ← principalDivisor_apply W hΔ, principalDivisor_weilShiftFun W hΔ hn hQ S]
          simp [weilShiftDiv, hQS_valid.1, hS_valid.1]
        change evalDiv W (mulEnd W hΔ hchar (weilShiftFun W n Q S))
            (Finsupp.single P' (1 : ℤ) - Finsupp.single 0 1) = _
        rw [evalDiv_mulEnd_single_sub_single W hΔ hchar P' 0
            (weilShiftFun_ne_zero W n Q S) hord_wQ_P hord_wQ_0, hP', smul_zero]
      -- Equate LHS = RHS and solve for `ζ`.
      rw [hLHS, hRHS] at hWR
      have hdenom_ne :
          evalDiv W (weilShiftFun W n Q S) (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1) ≠ 0 := by
        apply evalDiv_ne_zero_of_disjoint W hΔ (weilShiftFun_ne_zero W n Q S)
        refine Disjoint.mono (support_weilShiftFun_subset W hΔ hn hQ S)
          (by simpa [weilShiftDiv] using support_weilShiftDiv_subset W P 0) ?_
        rw [Finset.disjoint_left]
        intro R h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact hQS_valid.2 h
        · exact hQS_valid.1 h
        · exact hS_valid.2 h
        · exact hS_valid.1 h
      have hζ_val : ζ =
          evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) /
            evalDiv W (weilShiftFun W n Q S) (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1) := by
        rw [eq_div_iff hdenom_ne, mul_comm, ← eq_div_iff hζ0]
        exact hWR.symm
      rw [hζ_val, weilPairing_eq_of_shift W hΔ hn hP hQ hS_valid.1 hS_valid.2 hQS_valid.1 hQS_valid.2]
      rfl
    -- Since `weilPairing W n P Q = 1`, `ζ = 1`, hence `transAut Q g_P = g_P`!
    rw [htrans_eq, hζ_weil, hker Q hQ, map_one, one_mul]
  -- Step 4: By Galois descent, `g_P = mulEnd h` for some `h ≠ 0`.
  obtain ⟨h, hh_eq⟩ := (fixed_by_torsion_iff_mem_range_mulEnd W hΔ hn hchar g_P).mp hfix_gP
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hh_eq; exact hgP0 hh_eq.symm
  -- Step 5: Compute `principalDivisor W h = [P] - [0]`, contradicting `natDegree_norm_ne_one`!
  have hh_div : principalDivisor W h = Finsupp.single P (1 : ℤ) - Finsupp.single 0 1 := by
    ext A
    obtain ⟨R, hR⟩ := nsmul_surjective_points W hΔ hchar A
    dsimp only at hR
    rw [principalDivisor_apply W hΔ, ← hR, ← ordAt_mulEnd W hΔ hchar R h, hh_eq,
      ← principalDivisor_apply W hΔ, hgP_div, hDP_apply R, hR,
      Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
    have h1 : (P = A) ↔ (A = P) := eq_comm
    have h2 : ((0 : W.Point) = A) ↔ (A = 0) := eq_comm
    simp only [h1, h2]
  exact hP0 (eq_zero_of_principalDivisor_eq_single_sub_zero W hΔ hh0 hh_div)

end NonDegeneracyMain

end EcPairingsMiller

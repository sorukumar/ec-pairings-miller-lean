/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M2_WeilReciprocity
public import EcPairingsMiller.M3.MillerDivisors
import Mathlib.Tactic

/-!
# Weil Pairing: Shift Independence, Bilinearity, Skew-Symmetry, and Alternation

Proves Theorem 5 of `Challenge.lean`:
- Over `[IsAlgClosed K]` with `W.Δ ≠ 0`, `W.Point` is infinite, so valid shift points `S` avoiding
  any finite set always exist.
- Shift independence (`weilPairing_eq_of_shift`) and symmetric two-shift formula
  (`weilPairing_eq_symmetric`) via `weil_reciprocity`.
- Nonvanishing, skew-symmetry `e_n(Q, P) = e_n(P, Q)⁻¹`, bilinearity in both arguments,
  and `e_n(P, Q)^n = 1`.
- Alternation `e_n(P, P) = 1` via `tameProd_eq_one` applied to `millerFun W n P` and
  `chordTangentFun W P S`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section InfinitePoints

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K)

lemma exists_y_nonsingular (hΔ : W.Δ ≠ 0) (x : K) :
    ∃ y : K, W.Nonsingular x y := by
  let p : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X -
    C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hmonic : p.Monic := by
    have h1 : (X ^ 2 : K[X]).degree = 2 := degree_X_pow 2
    have h2 : (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree <
        (X ^ 2 : K[X]).degree := by
      rw [h1]
      refine lt_of_le_of_lt (degree_sub_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, lt_of_le_of_lt degree_C_le (by decide)⟩
      calc (C (W.a₁ * x + W.a₃) * X).degree
          ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree := degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
        _ < 2 := by decide
    have hadd : p = X ^ 2 + (C (W.a₁ * x + W.a₃) * X -
        C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
    rw [hadd]
    exact (monic_X_pow 2).add_of_left h2
  have hdeg : p.degree ≠ 0 := by
    have hnd : p.natDegree = 2 := by
      have h1 : (X ^ 2 : K[X]).natDegree = 2 := natDegree_X_pow 2
      have h2 : (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree <
          (X ^ 2 : K[X]).degree := by
        rw [degree_X_pow]
        refine lt_of_le_of_lt (degree_sub_le _ _) ?_
        rw [max_lt_iff]
        refine ⟨?_, lt_of_le_of_lt degree_C_le (by decide)⟩
        calc (C (W.a₁ * x + W.a₃) * X).degree
            ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
          _ < 2 := by decide
      have hadd : p = X ^ 2 + (C (W.a₁ * x + W.a₃) * X -
          C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
      rw [hadd, natDegree_add_eq_left_of_degree_lt h2, h1]
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hnd]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨y, (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  have hroot : p.eval y = 0 := hy
  simp only [p, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hroot
  linear_combination hroot

lemma infinite_point_of_isAlgClosed (hΔ : W.Δ ≠ 0) : Infinite W.Point := by
  let f : K → W.Point := fun x =>
    Point.some x (Classical.choose (exists_y_nonsingular W hΔ x))
      (Classical.choose_spec (exists_y_nonsingular W hΔ x))
  have hf : Function.Injective f := by
    intro x₁ x₂ h
    exact (Point.some.inj h).1
  exact Infinite.of_injective f hf

lemma exists_point_notMem (hΔ : W.Δ ≠ 0) (S : Finset W.Point) :
    ∃ P : W.Point, P ∉ S := by
  have : Infinite W.Point := infinite_point_of_isAlgClosed W hΔ
  exact Infinite.exists_notMem_finset S

lemma exists_valid_shift [DecidableEq K] (hΔ : W.Δ ≠ 0) (P Q : W.Point) :
    ∃ S : W.Point, S ≠ 0 ∧ S ≠ P ∧ Q + S ≠ 0 ∧ Q + S ≠ P := by
  obtain ⟨S, hS⟩ := exists_point_notMem W hΔ ({0, P, -Q, P - Q} : Finset W.Point)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  refine ⟨S, hS.1, hS.2.1, ?_, ?_⟩
  · intro h0
    apply hS.2.2.1
    calc S = -Q + (Q + S) := by abel
      _ = -Q := by rw [h0, add_zero]
  · intro hP
    apply hS.2.2.2
    calc S = (Q + S) - Q := by abel
      _ = P - Q := by rw [hP]

end InfinitePoints

section EvalDivHelpers

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma evalDiv_const_of_divDegree_zero (hΔ : W.Δ ≠ 0) {c : K} (hc : c ≠ 0)
    {D : W.Point →₀ ℤ} (hdeg : divDegree D = 0) :
    evalDiv W (algebraMap K W.FunctionField c) D = 1 := by
  unfold evalDiv
  have hprod : (D.prod fun P n => (evalAt W P (algebraMap K W.FunctionField c)) ^ n) =
      D.prod fun _ n => c ^ n := by
    apply Finsupp.prod_congr
    intro P _
    rw [evalAt_algebraMap_K W hΔ P c]
  rw [hprod, Finsupp.prod]
  have hpow : ∀ (s : Finset W.Point) (g : W.Point → ℤ),
      ∏ a ∈ s, c ^ g a = c ^ (∑ a ∈ s, g a) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hc]
  rw [hpow]
  have hsum : (∑ x ∈ D.support, D x) = 0 := hdeg
  rw [hsum, zpow_zero]

lemma evalDiv_inv (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (D : W.Point →₀ ℤ)
    (hf : f ≠ 0) (hord : ∀ P ∈ D.support, ordAt W P f = 0) :
    evalDiv W f⁻¹ D = (evalDiv W f D)⁻¹ := by
  unfold evalDiv
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  rw [evalAt_inv W hΔ P hf (hord P hP), inv_zpow]

lemma evalDiv_div (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (D : W.Point →₀ ℤ)
    (hg : g ≠ 0)
    (hordf : ∀ P ∈ D.support, ordAt W P f = 0)
    (hordg : ∀ P ∈ D.support, ordAt W P g = 0) :
    evalDiv W (f / g) D = evalDiv W f D / evalDiv W g D := by
  rw [div_eq_mul_inv, evalDiv_mul W hΔ D
    (fun P hP => Or.inr (le_of_eq (hordf P hP).symm))
    (fun P hP => Or.inr (by rw [ordAt_inv W hΔ P hg, hordg P hP, neg_zero])),
    evalDiv_inv W hΔ D hg hordg, div_eq_mul_inv]

lemma evalDiv_pow (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (D : W.Point →₀ ℤ)
    (hf : f ≠ 0) (hord : ∀ P ∈ D.support, ordAt W P f = 0) (n : ℕ) :
    evalDiv W (f ^ n) D = (evalDiv W f D) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    unfold evalDiv
    rw [Finsupp.prod]
    apply Finset.prod_eq_one
    intro P _
    rw [evalAt_one W hΔ P, one_zpow]
  | succ n ih =>
    rw [pow_succ, pow_succ, evalDiv_mul W hΔ D
      (fun P hP => Or.inr (by rw [ordAt_pow W hΔ P hf n, hord P hP, mul_zero]))
      (fun P hP => Or.inr (le_of_eq (hord P hP).symm)), ih]

lemma evalDiv_nsmul (f : W.FunctionField) (D : W.Point →₀ ℤ)
    (hne : ∀ P ∈ D.support, evalAt W P f ≠ 0) (n : ℕ) :
    evalDiv W f (n • D) = (evalDiv W f D) ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, evalDiv_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, evalDiv_add W f (n • D) D
      (fun P hP => hne P (Finsupp.support_smul hP)) hne, ih]

lemma evalDiv_zsmul_natCast (f : W.FunctionField) (D : W.Point →₀ ℤ)
    (hne : ∀ P ∈ D.support, evalAt W P f ≠ 0) (n : ℕ) :
    evalDiv W f ((n : ℤ) • D) = (evalDiv W f D) ^ n := by
  rw [natCast_zsmul]
  exact evalDiv_nsmul W f D hne n

lemma evalDiv_single_sub_single (f : W.FunctionField) {A B : W.Point}
    (hA : evalAt W A f ≠ 0) (hB : evalAt W B f ≠ 0) :
    evalDiv W f (Finsupp.single A (1 : ℤ) - Finsupp.single B 1) =
      evalAt W A f / evalAt W B f := by
  rw [evalDiv_sub W f _ _
    (fun P hP => by
      have hPA : P = A := Finset.mem_singleton.mp (Finsupp.support_single_subset hP)
      subst hPA; exact hA)
    (fun P hP => by
      have hPB : P = B := Finset.mem_singleton.mp (Finsupp.support_single_subset hP)
      subst hPB; exact hB),
    evalDiv_single, evalDiv_single, zpow_one, zpow_one]

lemma evalDiv_eq_of_principalDivisor_eq [IsAlgClosed K] (hΔ : W.Δ ≠ 0)
    {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdiv : principalDivisor W f = principalDivisor W g)
    {D : W.Point →₀ ℤ} (hdeg : divDegree D = 0)
    (hdisj : Disjoint (principalDivisor W f).support D.support) :
    evalDiv W f D = evalDiv W g D := by
  have hdiv0 : principalDivisor W (f / g) = 0 := by
    rw [principalDivisor_div W hΔ hf hg, hdiv, sub_self]
  obtain ⟨c, hc0, hceq⟩ := eq_const_of_principalDivisor_eq_zero W hΔ (div_ne_zero hf hg) hdiv0
  have hfeq : f = algebraMap K W.FunctionField c * g := (div_eq_iff hg).mp hceq
  have hordg : ∀ P ∈ D.support, ordAt W P g = 0 := by
    intro P hP
    have hnot : P ∉ (principalDivisor W f).support := Finset.disjoint_right.mp hdisj hP
    rw [hdiv] at hnot
    rw [← principalDivisor_apply W hΔ g P]
    exact Finsupp.notMem_support_iff.mp hnot
  rw [hfeq, evalDiv_mul W hΔ D
    (fun P _ => Or.inr (le_of_eq (ordAt_algebraMap_K W hΔ P c).symm))
    (fun P hP => Or.inr (le_of_eq (hordg P hP).symm)),
    evalDiv_const_of_divDegree_zero W hΔ hc0 hdeg, one_mul]

lemma ordAt_eq_zero_of_disjoint (hΔ : W.Δ ≠ 0) {f : W.FunctionField} {D : W.Point →₀ ℤ}
    (hdisj : Disjoint (principalDivisor W f).support D.support) :
    ∀ P ∈ D.support, ordAt W P f = 0 := by
  intro P hP
  have hnot : P ∉ (principalDivisor W f).support := Finset.disjoint_right.mp hdisj hP
  rw [← principalDivisor_apply W hΔ f P]
  exact Finsupp.notMem_support_iff.mp hnot

lemma evalAt_ne_zero_of_disjoint (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    {D : W.Point →₀ ℤ} (hdisj : Disjoint (principalDivisor W f).support D.support) :
    ∀ P ∈ D.support, evalAt W P f ≠ 0 := by
  intro P hP
  exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ P hf (ordAt_eq_zero_of_disjoint W hΔ hdisj P hP)

lemma evalDiv_ne_zero_of_disjoint (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    {D : W.Point →₀ ℤ} (hdisj : Disjoint (principalDivisor W f).support D.support) :
    evalDiv W f D ≠ 0 :=
  evalDiv_ne_zero W f D (evalAt_ne_zero_of_disjoint W hΔ hf hdisj)

end EvalDivHelpers

section WeilBasicProperties

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

/-- Shifted Miller function `f_{n, Q} * (g_{Q, S})⁻¹ ^ n` with divisor `n([Q + S] - [S])`. -/
noncomputable def weilShiftFun (n : ℕ) (Q S : W.Point) : W.FunctionField :=
  millerFun W n Q * (chordTangentFun W Q S)⁻¹ ^ n

/-- Degree-0 divisor `[Q + S] - [S]`. -/
noncomputable def weilShiftDiv (Q S : W.Point) : W.Point →₀ ℤ :=
  Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1

lemma weilShiftFun_ne_zero (n : ℕ) (Q S : W.Point) : weilShiftFun W n Q S ≠ 0 :=
  mul_ne_zero (millerFun_ne_zero W n Q) (pow_ne_zero n (inv_ne_zero (chordTangentFun_ne_zero W Q S)))

lemma weilShiftFun_zero_shift (n : ℕ) (Q : W.Point) :
    weilShiftFun W n Q 0 = millerFun W n Q := by
  unfold weilShiftFun
  have h1 : chordTangentFun W Q 0 = 1 := by cases Q <;> rfl
  rw [h1, inv_one, one_pow, mul_one]

lemma divDegree_weilShiftDiv (Q S : W.Point) : divDegree (weilShiftDiv W Q S) = 0 := by
  rw [weilShiftDiv, divDegree_sub, divDegree_single, divDegree_single, sub_self]

lemma support_weilShiftDiv_subset (Q S : W.Point) :
    (weilShiftDiv W Q S).support ⊆ ({Q + S, S} : Finset W.Point) := by
  intro R hR
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h
  push Not at h
  have h0 : weilShiftDiv W Q S R = 0 := by
    simp [weilShiftDiv, Ne.symm h.1, Ne.symm h.2]
  exact Finsupp.mem_support_iff.mp hR h0

lemma principalDivisor_weilShiftFun (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {Q : W.Point} (hQ : n • Q = 0) (S : W.Point) :
    principalDivisor W (weilShiftFun W n Q S) = n • weilShiftDiv W Q S := by
  unfold weilShiftFun
  have hpow : ∀ (f : W.FunctionField) (hf : f ≠ 0) (k : ℕ),
      principalDivisor W (f ^ k) = k • principalDivisor W f := by
    intro f hf k
    induction k with
    | zero => rw [pow_zero, zero_smul, principalDivisor_one W hΔ]
    | succ k ih =>
      rw [pow_succ, succ_nsmul, principalDivisor_mul W hΔ (pow_ne_zero k hf) hf, ih]
  rw [principalDivisor_mul W hΔ (millerFun_ne_zero W n Q)
      (pow_ne_zero n (inv_ne_zero (chordTangentFun_ne_zero W Q S))),
    principalDivisor_millerFun_of_nsmul_eq_zero W hΔ Q hn hQ,
    hpow _ (inv_ne_zero (chordTangentFun_ne_zero W Q S)) n,
    principalDivisor_inv W hΔ (chordTangentFun_ne_zero W Q S),
    principalDivisor_chordTangentFun W hΔ Q S]
  ext R
  simp only [weilShiftDiv, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, Finsupp.single_apply, nsmul_eq_mul]
  split_ifs <;> ring

lemma support_weilShiftFun_subset (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {Q : W.Point} (hQ : n • Q = 0) (S : W.Point) :
    (principalDivisor W (weilShiftFun W n Q S)).support ⊆ ({Q + S, S} : Finset W.Point) := by
  rw [principalDivisor_weilShiftFun W hΔ hn hQ S]
  exact Finsupp.support_smul.trans (support_weilShiftDiv_subset W Q S)

lemma support_millerFun_subset (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P : W.Point} (hP : n • P = 0) :
    (principalDivisor W (millerFun W n P)).support ⊆ ({P, 0} : Finset W.Point) := by
  have h := support_weilShiftFun_subset W hΔ hn hP 0
  rwa [weilShiftFun_zero_shift, add_zero] at h

variable [IsAlgClosed K]

/-- Core shift-invariance lemma: changing the second shift `S₁ → S₂` preserves the pairing ratio
when both `{Q + S₁, S₁}` and `{Q + S₂, S₂}` are disjoint from `{P + T, T}`. -/
lemma weilRatio_shift_right (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q T S₁ S₂ : W.Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (h1 : Disjoint ({P + T, T} : Finset W.Point) {Q + S₁, S₁})
    (h2 : Disjoint ({P + T, T} : Finset W.Point) {Q + S₂, S₂}) :
    evalDiv W (weilShiftFun W n P T) (weilShiftDiv W Q S₁) /
        evalDiv W (weilShiftFun W n Q S₁) (weilShiftDiv W P T) =
      evalDiv W (weilShiftFun W n P T) (weilShiftDiv W Q S₂) /
        evalDiv W (weilShiftFun W n Q S₂) (weilShiftDiv W P T) := by
  set fP := weilShiftFun W n P T
  set fQ1 := weilShiftFun W n Q S₁
  set fQ2 := weilShiftFun W n Q S₂
  set DP := weilShiftDiv W P T
  set DQ1 := weilShiftDiv W Q S₁
  set DQ2 := weilShiftDiv W Q S₂
  have hfP : fP ≠ 0 := weilShiftFun_ne_zero W n P T
  have hfQ1 : fQ1 ≠ 0 := weilShiftFun_ne_zero W n Q S₁
  have hfQ2 : fQ2 ≠ 0 := weilShiftFun_ne_zero W n Q S₂
  have hdisjP1 : Disjoint (principalDivisor W fP).support DQ1.support :=
    h1.mono (support_weilShiftFun_subset W hΔ hn hP T) (support_weilShiftDiv_subset W Q S₁)
  have hdisjP2 : Disjoint (principalDivisor W fP).support DQ2.support :=
    h2.mono (support_weilShiftFun_subset W hΔ hn hP T) (support_weilShiftDiv_subset W Q S₂)
  have hdisjQ1 : Disjoint (principalDivisor W fQ1).support DP.support :=
    h1.symm.mono (support_weilShiftFun_subset W hΔ hn hQ S₁) (support_weilShiftDiv_subset W P T)
  have hdisjQ2 : Disjoint (principalDivisor W fQ2).support DP.support :=
    h2.symm.mono (support_weilShiftFun_subset W hΔ hn hQ S₂) (support_weilShiftDiv_subset W P T)
  have hden1 : evalDiv W fQ1 DP ≠ 0 := evalDiv_ne_zero_of_disjoint W hΔ hfQ1 hdisjQ1
  have hden2 : evalDiv W fQ2 DP ≠ 0 := evalDiv_ne_zero_of_disjoint W hΔ hfQ2 hdisjQ2
  -- Define u = g_{Q, S₂} / g_{Q, S₁}, with div(u) = DQ1 - DQ2 and fQ1 / fQ2 = u ^ n
  set u := chordTangentFun W Q S₂ / chordTangentFun W Q S₁
  have hu : u ≠ 0 := div_ne_zero (chordTangentFun_ne_zero W Q S₂) (chordTangentFun_ne_zero W Q S₁)
  have hdiv_u : principalDivisor W u = DQ1 - DQ2 := by
    rw [principalDivisor_div W hΔ (chordTangentFun_ne_zero W Q S₂) (chordTangentFun_ne_zero W Q S₁),
      principalDivisor_chordTangentFun W hΔ Q S₂, principalDivisor_chordTangentFun W hΔ Q S₁]
    ext R
    simp only [DQ1, DQ2, weilShiftDiv, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hsupp_u : (principalDivisor W u).support ⊆ ({Q + S₁, S₁} ∪ {Q + S₂, S₂} : Finset W.Point) := by
    rw [hdiv_u]
    intro R hR
    have hsub := Finsupp.support_sub hR
    rcases Finset.mem_union.mp hsub with hR1 | hR2
    · exact Finset.mem_union_left _ (support_weilShiftDiv_subset W Q S₁ hR1)
    · exact Finset.mem_union_right _ (support_weilShiftDiv_subset W Q S₂ hR2)
  have hdisj_Pu : Disjoint (principalDivisor W fP).support (principalDivisor W u).support := by
    refine (Finset.disjoint_union_right.mpr ⟨h1, h2⟩).mono
      (support_weilShiftFun_subset W hΔ hn hP T) hsupp_u
  have hrec := weil_reciprocity W hΔ fP u hfP hu hdisj_Pu
  have hratio_Q : fQ1 / fQ2 = u ^ n := by
    dsimp only [fQ1, fQ2, weilShiftFun, u]
    have hmf := millerFun_ne_zero W n Q
    have hg1 := chordTangentFun_ne_zero W Q S₁
    have hg2 := chordTangentFun_ne_zero W Q S₂
    rw [mul_div_mul_left _ _ hmf, ← div_pow, inv_div_inv]
  have hord_u_DP : ∀ R ∈ DP.support, ordAt W R u = 0 := by
    intro R hR
    have hR' : R ∉ (principalDivisor W u).support := by
      have hdisj' : Disjoint DP.support (principalDivisor W u).support :=
        (Finset.disjoint_union_right.mpr ⟨h1, h2⟩).mono (support_weilShiftDiv_subset W P T) hsupp_u
      exact Finset.disjoint_left.mp hdisj' hR
    rw [← principalDivisor_apply W hΔ u R]
    exact Finsupp.notMem_support_iff.mp hR'
  have hlhs : evalDiv W fP (principalDivisor W u) = evalDiv W fP DQ1 / evalDiv W fP DQ2 := by
    rw [hdiv_u, evalDiv_sub W fP DQ1 DQ2
      (evalAt_ne_zero_of_disjoint W hΔ hfP hdisjP1)
      (evalAt_ne_zero_of_disjoint W hΔ hfP hdisjP2)]
  have hrhs : evalDiv W u (principalDivisor W fP) = evalDiv W fQ1 DP / evalDiv W fQ2 DP := by
    rw [principalDivisor_weilShiftFun W hΔ hn hP T,
      evalDiv_nsmul W u DP (fun R hR => evalAt_ne_zero_of_ordAt_eq_zero W hΔ R hu (hord_u_DP R hR)) n,
      ← evalDiv_pow W hΔ DP hu hord_u_DP n, ← hratio_Q,
      evalDiv_div W hΔ DP hfQ2
        (ordAt_eq_zero_of_disjoint W hΔ hdisjQ1)
        (ordAt_eq_zero_of_disjoint W hΔ hdisjQ2)]
  rw [hlhs, hrhs] at hrec
  have hnum2 : evalDiv W fP DQ2 ≠ 0 := evalDiv_ne_zero_of_disjoint W hΔ hfP hdisjP2
  rw [div_eq_div_iff hden1 hden2]
  rw [div_eq_div_iff hnum2 hden2] at hrec
  linear_combination hrec

/-- Changing the first shift `T₁ → T₂` preserves the pairing ratio by symmetry. -/
lemma weilRatio_shift_left (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q T₁ T₂ S : W.Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (h1 : Disjoint ({P + T₁, T₁} : Finset W.Point) {Q + S, S})
    (h2 : Disjoint ({P + T₂, T₂} : Finset W.Point) {Q + S, S}) :
    evalDiv W (weilShiftFun W n P T₁) (weilShiftDiv W Q S) /
        evalDiv W (weilShiftFun W n Q S) (weilShiftDiv W P T₁) =
      evalDiv W (weilShiftFun W n P T₂) (weilShiftDiv W Q S) /
        evalDiv W (weilShiftFun W n Q S) (weilShiftDiv W P T₂) := by
  have hinv := weilRatio_shift_right W hΔ hn hQ hP h1.symm h2.symm
  have h := congrArg Inv.inv hinv
  simpa only [inv_div] using h

/-- **Shift independence** of `weilPairing`: any valid shift `S` yields the exact same value. -/
theorem weilPairing_eq_of_shift (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q S : W.Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (hS0 : S ≠ 0) (hSP : S ≠ P) (hQS0 : Q + S ≠ 0) (hQSP : Q + S ≠ P) :
    weilPairing W n P Q =
      evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) /
        evalDiv W (millerFun W n Q * (chordTangentFun W Q S)⁻¹ ^ n)
          (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1) := by
  have hcond : 1 ≤ n ∧ n • P = 0 ∧ n • Q = 0 ∧
      ∃ S' : W.Point, S' ≠ 0 ∧ S' ≠ P ∧ Q + S' ≠ 0 ∧ Q + S' ≠ P :=
    ⟨hn, hP, hQ, S, hS0, hSP, hQS0, hQSP⟩
  unfold weilPairing
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  set S₀ := Classical.choose hcond.2.2.2
  have hS₀ : S₀ ≠ 0 ∧ S₀ ≠ P ∧ Q + S₀ ≠ 0 ∧ Q + S₀ ≠ P := Classical.choose_spec hcond.2.2.2
  have hdisj0 : Disjoint ({P + 0, 0} : Finset W.Point) {Q + S₀, S₀} := by
    rw [add_zero, Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hS₀.2.2.2.symm
    · exact hS₀.2.1.symm
    · exact hS₀.2.2.1.symm
    · exact hS₀.1.symm
  have hdisj1 : Disjoint ({P + 0, 0} : Finset W.Point) {Q + S, S} := by
    rw [add_zero, Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hQSP.symm
    · exact hSP.symm
    · exact hQS0.symm
    · exact hS0.symm
  have hshift := weilRatio_shift_right W hΔ hn hP hQ hdisj0 hdisj1
  rw [weilShiftFun_zero_shift] at hshift
  simpa only [weilShiftFun, weilShiftDiv, add_zero] using hshift

/-- **Symmetric two-shift formula** for the Weil pairing: for ANY `T, S` with `{P + T, T}` disjoint
from `{Q + S, S}`, `e_n(P, Q) = H(P, T)(D(Q, S)) / H(Q, S)(D(P, T))`. -/
theorem weilPairing_eq_symmetric (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q T S : W.Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (hdisj : Disjoint ({P + T, T} : Finset W.Point) {Q + S, S}) :
    weilPairing W n P Q =
      evalDiv W (weilShiftFun W n P T) (weilShiftDiv W Q S) /
        evalDiv W (weilShiftFun W n Q S) (weilShiftDiv W P T) := by
  -- Pick intermediate shift S₀ avoiding {0, P, T, P + T} and their translates by -Q
  let bad : Finset W.Point := {0, P, T, P + T, -Q, P - Q, T - Q, P + T - Q}
  obtain ⟨S₀, hS₀⟩ := exists_point_notMem W hΔ bad
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hS₀
  have hS₀0 : S₀ ≠ 0 := hS₀.1
  have hS₀P : S₀ ≠ P := hS₀.2.1
  have hS₀T : S₀ ≠ T := hS₀.2.2.1
  have hS₀PT : S₀ ≠ P + T := hS₀.2.2.2.1
  have hQS₀0 : Q + S₀ ≠ 0 := fun h => hS₀.2.2.2.2.1 (by abel_nf at h ⊢; exact eq_neg_of_add_eq_zero_right h)
  have hQS₀P : Q + S₀ ≠ P := fun h => hS₀.2.2.2.2.2.1 (by rw [← h]; abel)
  have hQS₀T : Q + S₀ ≠ T := fun h => hS₀.2.2.2.2.2.2.1 (by rw [← h]; abel)
  have hQS₀PT : Q + S₀ ≠ P + T := fun h => hS₀.2.2.2.2.2.2.2 (by rw [← h]; abel)
  have hdisj0 : Disjoint ({P + 0, 0} : Finset W.Point) {Q + S₀, S₀} := by
    rw [add_zero, Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hQS₀P.symm
    · exact hS₀P.symm
    · exact hQS₀0.symm
    · exact hS₀0.symm
  have hdisjT0 : Disjoint ({P + T, T} : Finset W.Point) {Q + S₀, S₀} := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hQS₀PT.symm
    · exact hS₀PT.symm
    · exact hQS₀T.symm
    · exact hS₀T.symm
  calc weilPairing W n P Q
      = evalDiv W (weilShiftFun W n P 0) (weilShiftDiv W Q S₀) /
          evalDiv W (weilShiftFun W n Q S₀) (weilShiftDiv W P 0) := by
        rw [weilPairing_eq_of_shift W hΔ hn hP hQ hS₀0 hS₀P hQS₀0 hQS₀P,
          weilShiftFun_zero_shift]
        simp only [weilShiftFun, weilShiftDiv, add_zero]
    _ = evalDiv W (weilShiftFun W n P T) (weilShiftDiv W Q S₀) /
          evalDiv W (weilShiftFun W n Q S₀) (weilShiftDiv W P T) :=
        weilRatio_shift_left W hΔ hn hP hQ hdisj0 hdisjT0
    _ = evalDiv W (weilShiftFun W n P T) (weilShiftDiv W Q S) /
          evalDiv W (weilShiftFun W n Q S) (weilShiftDiv W P T) :=
        weilRatio_shift_right W hΔ hn hP hQ hdisjT0 hdisj

theorem weilPairing_ne_zero (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q : W.Point} (hP : n • P = 0) (hQ : n • Q = 0) :
    weilPairing W n P Q ≠ 0 := by
  obtain ⟨S, hS0, hSP, hQS0, hQSP⟩ := exists_valid_shift W hΔ P Q
  rw [weilPairing_eq_of_shift W hΔ hn hP hQ hS0 hSP hQS0 hQSP]
  have hdisj : Disjoint ({P, 0} : Finset W.Point) {Q + S, S} := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hQSP.symm
    · exact hSP.symm
    · exact hQS0.symm
    · exact hS0.symm
  refine div_ne_zero ?_ ?_
  · exact evalDiv_ne_zero_of_disjoint W hΔ (millerFun_ne_zero W n P)
      (hdisj.mono (support_millerFun_subset W hΔ hn hP) (support_weilShiftDiv_subset W Q S))
  · exact evalDiv_ne_zero_of_disjoint W hΔ (weilShiftFun_ne_zero W n Q S)
      (hdisj.symm.mono (support_weilShiftFun_subset W hΔ hn hQ S)
        (by simpa [weilShiftDiv] using support_weilShiftDiv_subset W P 0))

theorem weilPairing_skew (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q : W.Point} (hP : n • P = 0) (hQ : n • Q = 0) :
    weilPairing W n Q P = (weilPairing W n P Q)⁻¹ := by
  obtain ⟨S, hS0, hSP, hQS0, hQSP⟩ := exists_valid_shift W hΔ P Q
  have hdisj : Disjoint ({P + 0, 0} : Finset W.Point) {Q + S, S} := by
    rw [add_zero, Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hQSP.symm
    · exact hSP.symm
    · exact hQS0.symm
    · exact hS0.symm
  rw [weilPairing_eq_symmetric W hΔ hn hQ hP hdisj.symm,
    weilPairing_eq_symmetric W hΔ hn hP hQ hdisj, inv_div]

theorem weilPairing_add_left (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P₁ P₂ Q : W.Point} (hP₁ : n • P₁ = 0) (hP₂ : n • P₂ = 0) (hQ : n • Q = 0) :
    weilPairing W n (P₁ + P₂) Q = weilPairing W n P₁ Q * weilPairing W n P₂ Q := by
  have hP₁₂ : n • (P₁ + P₂) = 0 := by rw [smul_add, hP₁, hP₂, add_zero]
  let bad : Finset W.Point := {0, P₁, P₂, P₁ + P₂, -Q, P₁ - Q, P₂ - Q, P₁ + P₂ - Q}
  obtain ⟨S, hS⟩ := exists_point_notMem W hΔ bad
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  have hS0 : S ≠ 0 := hS.1
  have hSP₁ : S ≠ P₁ := hS.2.1
  have hSP₂ : S ≠ P₂ := hS.2.2.1
  have hSP₁₂ : S ≠ P₁ + P₂ := hS.2.2.2.1
  have hQS0 : Q + S ≠ 0 := fun h => hS.2.2.2.2.1 (eq_neg_of_add_eq_zero_right h)
  have hQSP₁ : Q + S ≠ P₁ := fun h => hS.2.2.2.2.2.1 (by rw [← h]; abel)
  have hQSP₂ : Q + S ≠ P₂ := fun h => hS.2.2.2.2.2.2.1 (by rw [← h]; abel)
  have hQSP₁₂ : Q + S ≠ P₁ + P₂ := fun h => hS.2.2.2.2.2.2.2 (by rw [← h]; abel)
  rw [weilPairing_eq_of_shift W hΔ hn hP₁₂ hQ hS0 hSP₁₂ hQS0 hQSP₁₂,
    weilPairing_eq_of_shift W hΔ hn hP₁ hQ hS0 hSP₁ hQS0 hQSP₁,
    weilPairing_eq_of_shift W hΔ hn hP₂ hQ hS0 hSP₂ hQS0 hQSP₂]
  set f₁ := millerFun W n P₁
  set f₂ := millerFun W n P₂
  set f₁₂ := millerFun W n (P₁ + P₂)
  set hQfun := weilShiftFun W n Q S
  set DQ := weilShiftDiv W Q S
  set g := chordTangentFun W P₁ P₂
  have hf₁ : f₁ ≠ 0 := millerFun_ne_zero W n P₁
  have hf₂ : f₂ ≠ 0 := millerFun_ne_zero W n P₂
  have hf₁₂ : f₁₂ ≠ 0 := millerFun_ne_zero W n (P₁ + P₂)
  have hhQ : hQfun ≠ 0 := weilShiftFun_ne_zero W n Q S
  have hg : g ≠ 0 := chordTangentFun_ne_zero W P₁ P₂
  have hdisj_bad : Disjoint ({0, P₁, P₂, P₁ + P₂} : Finset W.Point) {Q + S, S} := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact hQS0.symm
    · exact hS0.symm
    · exact hQSP₁.symm
    · exact hSP₁.symm
    · exact hQSP₂.symm
    · exact hSP₂.symm
    · exact hQSP₁₂.symm
    · exact hSP₁₂.symm
  -- Compare divisors: div(f₁₂ / (f₁ * f₂)) = div((g⁻¹)^n)
  have hdiv_eq : principalDivisor W (f₁₂ / (f₁ * f₂)) = principalDivisor W (g⁻¹ ^ n) := by
    have hpow : principalDivisor W (g⁻¹ ^ n) = n • principalDivisor W g⁻¹ := by
      clear * - hΔ hg
      induction n with
      | zero => rw [pow_zero, zero_smul, principalDivisor_one W hΔ]
      | succ k ih =>
        rw [pow_succ, succ_nsmul,
          principalDivisor_mul W hΔ (pow_ne_zero k (inv_ne_zero hg)) (inv_ne_zero hg), ih]
    rw [principalDivisor_div W hΔ hf₁₂ (mul_ne_zero hf₁ hf₂),
      principalDivisor_mul W hΔ hf₁ hf₂,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ (P₁ + P₂) hn hP₁₂,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P₁ hn hP₁,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P₂ hn hP₂,
      hpow, principalDivisor_inv W hΔ hg, principalDivisor_chordTangentFun W hΔ P₁ P₂]
    ext R
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.single_apply, nsmul_eq_mul]
    split_ifs <;> ring
  have hsupp_g : (principalDivisor W g⁻¹).support ⊆ ({0, P₁, P₂, P₁ + P₂} : Finset W.Point) := by
    rw [principalDivisor_inv W hΔ hg, principalDivisor_chordTangentFun W hΔ P₁ P₂]
    intro R hR
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    have h0 : (-(Finsupp.single P₁ (1 : ℤ) + Finsupp.single P₂ 1 -
        Finsupp.single (P₁ + P₂) 1 - Finsupp.single 0 1) : W.Point →₀ ℤ) R = 0 := by
      simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]
    exact Finsupp.mem_support_iff.mp hR h0
  have hdisj_g_hQ : Disjoint (principalDivisor W g⁻¹).support (principalDivisor W hQfun).support :=
    hdisj_bad.mono hsupp_g (support_weilShiftFun_subset W hΔ hn hQ S)
  have hsub1 : ({P₁, 0} : Finset W.Point) ⊆ {0, P₁, P₂, P₁ + P₂} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hsub2 : ({P₂, 0} : Finset W.Point) ⊆ {0, P₁, P₂, P₁ + P₂} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hsub12 : ({P₁ + P₂, 0} : Finset W.Point) ⊆ {0, P₁, P₂, P₁ + P₂} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hdisj_f1 : Disjoint (principalDivisor W f₁).support DQ.support :=
    hdisj_bad.mono ((support_millerFun_subset W hΔ hn hP₁).trans hsub1)
      (support_weilShiftDiv_subset W Q S)
  have hdisj_f2 : Disjoint (principalDivisor W f₂).support DQ.support :=
    hdisj_bad.mono ((support_millerFun_subset W hΔ hn hP₂).trans hsub2)
      (support_weilShiftDiv_subset W Q S)
  have hdisj_f12 : Disjoint (principalDivisor W f₁₂).support DQ.support :=
    hdisj_bad.mono ((support_millerFun_subset W hΔ hn hP₁₂).trans hsub12)
      (support_weilShiftDiv_subset W Q S)
  have hdisj_g_DQ : Disjoint (principalDivisor W g⁻¹).support DQ.support :=
    hdisj_bad.mono hsupp_g (support_weilShiftDiv_subset W Q S)
  have hdisj_ratio_DQ : Disjoint (principalDivisor W (f₁₂ / (f₁ * f₂))).support DQ.support := by
    rw [hdiv_eq]
    have hsub : (principalDivisor W (g⁻¹ ^ n)).support ⊆ (principalDivisor W g⁻¹).support := by
      have hpow : principalDivisor W (g⁻¹ ^ n) = n • principalDivisor W g⁻¹ := by
        clear * - hΔ hg
        induction n with
        | zero => rw [pow_zero, zero_smul, principalDivisor_one W hΔ]
        | succ k ih =>
          rw [pow_succ, succ_nsmul,
            principalDivisor_mul W hΔ (pow_ne_zero k (inv_ne_zero hg)) (inv_ne_zero hg), ih]
      rw [hpow]
      exact Finsupp.support_smul
    exact hdisj_g_DQ.mono_left hsub
  -- Evaluate f₁₂ / (f₁ * f₂) on DQ = g⁻¹^n on DQ = g⁻¹(div hQfun) = hQfun(div g⁻¹)
  have hnum_eq : evalDiv W f₁₂ DQ / (evalDiv W f₁ DQ * evalDiv W f₂ DQ) =
      evalDiv W hQfun (principalDivisor W g⁻¹) := by
    calc evalDiv W f₁₂ DQ / (evalDiv W f₁ DQ * evalDiv W f₂ DQ)
        = evalDiv W (f₁₂ / (f₁ * f₂)) DQ := by
          rw [evalDiv_div W hΔ DQ (mul_ne_zero hf₁ hf₂)
              (ordAt_eq_zero_of_disjoint W hΔ hdisj_f12)
              (fun R hR => by
                rw [ordAt_mul W hΔ R hf₁ hf₂,
                  ordAt_eq_zero_of_disjoint W hΔ hdisj_f1 R hR,
                  ordAt_eq_zero_of_disjoint W hΔ hdisj_f2 R hR, add_zero]),
            evalDiv_mul W hΔ DQ
              (fun R hR => Or.inr (le_of_eq (ordAt_eq_zero_of_disjoint W hΔ hdisj_f1 R hR).symm))
              (fun R hR => Or.inr (le_of_eq (ordAt_eq_zero_of_disjoint W hΔ hdisj_f2 R hR).symm))]
      _ = evalDiv W (g⁻¹ ^ n) DQ :=
          evalDiv_eq_of_principalDivisor_eq W hΔ (div_ne_zero hf₁₂ (mul_ne_zero hf₁ hf₂))
            (pow_ne_zero n (inv_ne_zero hg)) hdiv_eq (divDegree_weilShiftDiv W Q S) hdisj_ratio_DQ
      _ = (evalDiv W g⁻¹ DQ) ^ n :=
          evalDiv_pow W hΔ DQ (inv_ne_zero hg) (ordAt_eq_zero_of_disjoint W hΔ hdisj_g_DQ) n
      _ = evalDiv W g⁻¹ (principalDivisor W hQfun) := by
          rw [principalDivisor_weilShiftFun W hΔ hn hQ S,
            evalDiv_nsmul W g⁻¹ DQ (evalAt_ne_zero_of_disjoint W hΔ (inv_ne_zero hg) hdisj_g_DQ) n]
      _ = evalDiv W hQfun (principalDivisor W g⁻¹) :=
          weil_reciprocity W hΔ g⁻¹ hQfun (inv_ne_zero hg) hhQ hdisj_g_hQ
  -- Compute evalDiv W hQfun (principalDivisor W g⁻¹) = den₁₂ / (den₁ * den₂)
  have hEval_hQ_ne : ∀ R ∈ ({0, P₁, P₂, P₁ + P₂} : Finset W.Point), evalAt W R hQfun ≠ 0 := by
    intro R hR
    have hnot : R ∉ (principalDivisor W hQfun).support :=
      Finset.disjoint_left.mp (hdisj_bad.mono_right (support_weilShiftFun_subset W hΔ hn hQ S)) hR
    exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ R hhQ
      (by rw [← principalDivisor_apply W hΔ hQfun R]; exact Finsupp.notMem_support_iff.mp hnot)
  have hden_eq : evalDiv W hQfun (principalDivisor W g⁻¹) =
      evalDiv W hQfun (Finsupp.single (P₁ + P₂) (1 : ℤ) - Finsupp.single 0 1) /
        (evalDiv W hQfun (Finsupp.single P₁ (1 : ℤ) - Finsupp.single 0 1) *
          evalDiv W hQfun (Finsupp.single P₂ (1 : ℤ) - Finsupp.single 0 1)) := by
    have hdiv_g : principalDivisor W g⁻¹ =
        (Finsupp.single (P₁ + P₂) (1 : ℤ) - Finsupp.single 0 1) -
          ((Finsupp.single P₁ (1 : ℤ) - Finsupp.single 0 1) +
            (Finsupp.single P₂ (1 : ℤ) - Finsupp.single 0 1)) := by
      rw [principalDivisor_inv W hΔ hg, principalDivisor_chordTangentFun W hΔ P₁ P₂]
      ext R
      simp only [Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> ring
    have hne0 := hEval_hQ_ne 0 (by simp)
    have hne1 := hEval_hQ_ne P₁ (by simp)
    have hne2 := hEval_hQ_ne P₂ (by simp)
    have hne12 := hEval_hQ_ne (P₁ + P₂) (by simp)
    have hsupp_sub : ∀ (A : W.Point), evalAt W A hQfun ≠ 0 →
        ∀ R ∈ (Finsupp.single A (1 : ℤ) - Finsupp.single 0 1).support, evalAt W R hQfun ≠ 0 := by
      intro A hA R hR
      rcases Finset.mem_union.mp (Finsupp.support_sub hR) with hR1 | hR2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hR1)]; exact hA
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hR2)]; exact hne0
    rw [hdiv_g, evalDiv_sub W hQfun _ _ (hsupp_sub (P₁ + P₂) hne12)
      (fun R hR => by
        rcases Finset.mem_union.mp (Finsupp.support_add hR) with h1 | h2
        · exact hsupp_sub P₁ hne1 R h1
        · exact hsupp_sub P₂ hne2 R h2),
      evalDiv_add W hQfun _ _ (hsupp_sub P₁ hne1) (hsupp_sub P₂ hne2)]
  have h1 : evalDiv W f₁ DQ ≠ 0 := evalDiv_ne_zero_of_disjoint W hΔ hf₁ hdisj_f1
  have h2 : evalDiv W f₂ DQ ≠ 0 := evalDiv_ne_zero_of_disjoint W hΔ hf₂ hdisj_f2
  have hd1 : evalDiv W hQfun (Finsupp.single P₁ (1 : ℤ) - Finsupp.single 0 1) ≠ 0 := by
    rw [evalDiv_single_sub_single W hQfun (hEval_hQ_ne P₁ (by simp)) (hEval_hQ_ne 0 (by simp))]
    exact div_ne_zero (hEval_hQ_ne P₁ (by simp)) (hEval_hQ_ne 0 (by simp))
  have hd2 : evalDiv W hQfun (Finsupp.single P₂ (1 : ℤ) - Finsupp.single 0 1) ≠ 0 := by
    rw [evalDiv_single_sub_single W hQfun (hEval_hQ_ne P₂ (by simp)) (hEval_hQ_ne 0 (by simp))]
    exact div_ne_zero (hEval_hQ_ne P₂ (by simp)) (hEval_hQ_ne 0 (by simp))
  have hd12 : evalDiv W hQfun (Finsupp.single (P₁ + P₂) (1 : ℤ) - Finsupp.single 0 1) ≠ 0 := by
    rw [evalDiv_single_sub_single W hQfun (hEval_hQ_ne (P₁ + P₂) (by simp)) (hEval_hQ_ne 0 (by simp))]
    exact div_ne_zero (hEval_hQ_ne (P₁ + P₂) (by simp)) (hEval_hQ_ne 0 (by simp))
  rw [hden_eq] at hnum_eq
  change evalDiv W f₁₂ DQ / evalDiv W hQfun (Finsupp.single (P₁ + P₂) (1 : ℤ) - Finsupp.single 0 1) =
    (evalDiv W f₁ DQ / evalDiv W hQfun (Finsupp.single P₁ (1 : ℤ) - Finsupp.single 0 1)) *
      (evalDiv W f₂ DQ / evalDiv W hQfun (Finsupp.single P₂ (1 : ℤ) - Finsupp.single 0 1))
  field_simp [h1, h2, hd1, hd2, hd12] at hnum_eq ⊢
  linear_combination hnum_eq

theorem weilPairing_add_right (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q₁ Q₂ : W.Point} (hP : n • P = 0) (hQ₁ : n • Q₁ = 0) (hQ₂ : n • Q₂ = 0) :
    weilPairing W n P (Q₁ + Q₂) = weilPairing W n P Q₁ * weilPairing W n P Q₂ := by
  have hQ₁₂ : n • (Q₁ + Q₂) = 0 := by rw [smul_add, hQ₁, hQ₂, add_zero]
  rw [weilPairing_skew W hΔ hn hQ₁₂ hP,
    weilPairing_add_left W hΔ hn hQ₁ hQ₂ hP,
    weilPairing_skew W hΔ hn hP hQ₁, weilPairing_skew W hΔ hn hP hQ₂,
    mul_inv, inv_inv, inv_inv]

theorem weilPairing_zero_left (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {Q : W.Point} (hQ : n • Q = 0) :
    weilPairing W n 0 Q = 1 := by
  have hadd := weilPairing_add_left W hΔ hn (nsmul_zero n) (nsmul_zero n) hQ
  rw [add_zero] at hadd
  have hne := weilPairing_ne_zero W hΔ hn (nsmul_zero n) hQ
  exact mul_left_cancel₀ hne (by rw [← hadd, mul_one])

theorem weilPairing_zero_right (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P : W.Point} (hP : n • P = 0) :
    weilPairing W n P 0 = 1 := by
  rw [weilPairing_skew W hΔ hn (nsmul_zero n) hP, weilPairing_zero_left W hΔ hn hP, inv_one]

theorem weilPairing_pow_eq_one (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q : W.Point} (hP : n • P = 0) (hQ : n • Q = 0) :
    (weilPairing W n P Q) ^ n = 1 := by
  have hmul : ∀ k : ℕ, weilPairing W n (k • P) Q = (weilPairing W n P Q) ^ k := by
    intro k
    induction k with
    | zero => rw [zero_smul, pow_zero, weilPairing_zero_left W hΔ hn hQ]
    | succ k ih =>
      have hkP : n • (k • P) = 0 := by rw [smul_comm, hP, smul_zero]
      rw [succ_nsmul, weilPairing_add_left W hΔ hn hkP hP hQ, ih, pow_succ]
  rw [← hmul n, hP, weilPairing_zero_left W hΔ hn hQ]

/-- **Alternation of the Weil pairing** (`e_n(P, P) = 1`), proved directly from `tameProd_eq_one`
applied to `millerFun W n P` and `chordTangentFun W P S`. -/
theorem weilPairing_self (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P : W.Point} (hP : n • P = 0) :
    weilPairing W n P P = 1 := by
  by_cases hP0 : P = 0
  · subst hP0; exact weilPairing_zero_left W hΔ hn hP
  obtain ⟨S, hS0, hSP, hPS0, hPSP⟩ := exists_valid_shift W hΔ P P
  rw [weilPairing_eq_of_shift W hΔ hn hP hP hS0 hSP hPS0 hPSP]
  set f := millerFun W n P
  set g := chordTangentFun W P S
  set h := weilShiftFun W n P S
  have hf : f ≠ 0 := millerFun_ne_zero W n P
  have hg : g ≠ 0 := chordTangentFun_ne_zero W P S
  have hh : h ≠ 0 := weilShiftFun_ne_zero W n P S
  have hdiv_f : principalDivisor W f = Finsupp.single P (n : ℤ) - Finsupp.single 0 (n : ℤ) :=
    principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P hn hP
  have hdiv_g : principalDivisor W g =
      Finsupp.single P (1 : ℤ) + Finsupp.single S 1 - Finsupp.single (P + S) 1 - Finsupp.single 0 1 :=
    principalDivisor_chordTangentFun W hΔ P S
  have hPSS : P + S ≠ S := fun heq => hP0 (add_right_cancel (heq.trans (zero_add S).symm))
  -- Evaluate ordAt W R f and ordAt W R g at all 4 distinct points {P, 0, S, P + S}
  have hord_f : ∀ R : W.Point, ordAt W R f =
      (if P = R then (n : ℤ) else 0) - (if (0 : W.Point) = R then (n : ℤ) else 0) := by
    intro R
    rw [← principalDivisor_apply W hΔ f R, hdiv_f]
    simp [Finsupp.single_apply]
  have hord_g : ∀ R : W.Point, ordAt W R g =
      (if P = R then (1 : ℤ) else 0) + (if S = R then 1 else 0) -
        (if P + S = R then 1 else 0) - (if (0 : W.Point) = R then 1 else 0) := by
    intro R
    rw [← principalDivisor_apply W hΔ g R, hdiv_g]
    simp [Finsupp.single_apply]
  have hord_fP : ordAt W P f = (n : ℤ) := by
    rw [hord_f]; simp [Ne.symm hP0]
  have hord_f0 : ordAt W 0 f = -(n : ℤ) := by
    rw [hord_f]; simp [hP0]
  have hord_fS : ordAt W S f = 0 := by
    rw [hord_f]; simp [Ne.symm hSP, Ne.symm hS0]
  have hord_fPS : ordAt W (P + S) f = 0 := by
    rw [hord_f]; simp [Ne.symm hPSP, Ne.symm hPS0]
  have hord_gP : ordAt W P g = 1 := by
    rw [hord_g]; simp [hSP, hPSP, Ne.symm hP0]
  have hord_g0 : ordAt W 0 g = -1 := by
    rw [hord_g]; simp [hP0, hS0, hPS0]
  have hord_gS : ordAt W S g = 1 := by
    rw [hord_g]; simp [Ne.symm hSP, hPSS, Ne.symm hS0]
  have hord_gPS : ordAt W (P + S) g = -1 := by
    rw [hord_g]; simp [Ne.symm hPSP, Ne.symm hPSS, Ne.symm hPS0]
  -- Product of tame symbols over {P, 0, S, P + S} equals 1
  have hprod : ∏ R ∈ ({P, 0, S, P + S} : Finset W.Point), tameSymbol W R f g = 1 := by
    have hsub : ∀ R, R ∈ (principalDivisor W f).support ∨ R ∈ (principalDivisor W g).support →
        R ∈ ({P, 0, S, P + S} : Finset W.Point) := by
      intro R hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      rcases hR with hRf | hRg
      · have h0 : ordAt W R f = 0 := by
          rw [hord_f]; simp [Ne.symm hnot.1, Ne.symm hnot.2.1]
        exact Finsupp.mem_support_iff.mp hRf (by rw [principalDivisor_apply W hΔ]; exact h0)
      · have h0 : ordAt W R g = 0 := by
          rw [hord_g]
          simp [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2]
        exact Finsupp.mem_support_iff.mp hRg (by rw [principalDivisor_apply W hΔ]; exact h0)
    have htp := tameProd_eq_prod_of_subset W hΔ (f := f) (g := g) (S := {P, 0, S, P + S}) (by
      intro R hR
      have hR' : R ∈ (principalDivisor W f).support ∨ R ∈ (principalDivisor W g).support := by
        simpa [Finset.mem_union] using hR
      exact hsub R hR')
    rw [← htp, tameProd_eq_one W hΔ hf hg]
  have hprod_expand :
      tameSymbol W P f g * (tameSymbol W 0 f g * (tameSymbol W S f g * tameSymbol W (P + S) f g)) = 1 := by
    have h1 : P ∉ ({0, S, P + S} : Finset W.Point) := by
      simp [hP0, Ne.symm hSP, Ne.symm hPSP]
    have h2 : (0 : W.Point) ∉ ({S, P + S} : Finset W.Point) := by
      simp [Ne.symm hS0, Ne.symm hPS0]
    have h3 : S ∉ ({P + S} : Finset W.Point) := by
      simp [Ne.symm hPSS]
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton] at hprod
    exact hprod
  -- Compute each of the 4 tame symbols explicitly
  have hts_P : tameSymbol W P f g = (-1 : K) ^ (n : ℤ) * evalAt W P h := by
    rw [tameSymbol_eq W P hf hg, hord_fP, hord_gP, mul_one, zpow_one, zpow_natCast]
    congr 2
    dsimp only [h, weilShiftFun]
    rw [div_eq_mul_inv, inv_pow]
    rfl
  have hts_0 : tameSymbol W 0 f g = (-1 : K) ^ (n : ℤ) * (evalAt W 0 h)⁻¹ := by
    rw [tameSymbol_eq W 0 hf hg, hord_f0, hord_g0, neg_mul_neg, mul_one]
    have hord_h0 : ordAt W 0 h = 0 := by
      dsimp only [h, weilShiftFun]
      rw [ordAt_mul W hΔ 0 hf (pow_ne_zero n (inv_ne_zero hg)),
        ordAt_pow W hΔ 0 (inv_ne_zero hg) n, ordAt_inv W hΔ 0 hg, hord_f0, hord_g0]
      ring
    have hratio : f ^ (-1 : ℤ) / g ^ (-(n : ℤ)) = h⁻¹ := by
      dsimp only [h, weilShiftFun]
      rw [zpow_neg_one, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_inv, inv_pow, inv_inv, mul_comm]
    rw [hratio, evalAt_inv W hΔ 0 hh hord_h0]
  have hts_S : tameSymbol W S f g = evalAt W S f := by
    rw [tameSymbol_of_ordAt_left_zero W hΔ S hf hg hord_fS, hord_gS, zpow_one]
  have hts_PS : tameSymbol W (P + S) f g = (evalAt W (P + S) f)⁻¹ := by
    rw [tameSymbol_of_ordAt_left_zero W hΔ (P + S) hf hg hord_fPS, hord_gPS, zpow_neg_one]
  rw [hts_P, hts_0, hts_S, hts_PS] at hprod_expand
  -- Connect with the numerator and denominator of weilPairing
  have hord_hP : ordAt W P h = 0 := by
    dsimp only [h, weilShiftFun]
    rw [ordAt_mul W hΔ P hf (pow_ne_zero n (inv_ne_zero hg)),
      ordAt_pow W hΔ P (inv_ne_zero hg) n, ordAt_inv W hΔ P hg, hord_fP, hord_gP]
    ring
  have hord_h0 : ordAt W 0 h = 0 := by
    dsimp only [h, weilShiftFun]
    rw [ordAt_mul W hΔ 0 hf (pow_ne_zero n (inv_ne_zero hg)),
      ordAt_pow W hΔ 0 (inv_ne_zero hg) n, ordAt_inv W hΔ 0 hg, hord_f0, hord_g0]
    ring
  have hev_fPS : evalAt W (P + S) f ≠ 0 := evalAt_ne_zero_of_ordAt_eq_zero W hΔ (P + S) hf hord_fPS
  have hev_fS : evalAt W S f ≠ 0 := evalAt_ne_zero_of_ordAt_eq_zero W hΔ S hf hord_fS
  have hev_hP : evalAt W P h ≠ 0 := evalAt_ne_zero_of_ordAt_eq_zero W hΔ P hh hord_hP
  have hev_h0 : evalAt W 0 h ≠ 0 := evalAt_ne_zero_of_ordAt_eq_zero W hΔ 0 hh hord_h0
  change evalDiv W f (Finsupp.single (P + S) (1 : ℤ) - Finsupp.single S 1) /
      evalDiv W h (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1) = 1
  rw [evalDiv_single_sub_single W f hev_fPS hev_fS, evalDiv_single_sub_single W h hev_hP hev_h0]
  have hsign : ((-1 : K) ^ (n : ℤ)) * ((-1 : K) ^ (n : ℤ)) = 1 := neg_one_zpow_sq (n : ℤ)
  have hclean : evalAt W P h * (evalAt W 0 h)⁻¹ * (evalAt W S f * (evalAt W (P + S) f)⁻¹) = 1 := by
    calc evalAt W P h * (evalAt W 0 h)⁻¹ * (evalAt W S f * (evalAt W (P + S) f)⁻¹)
        = (((-1 : K) ^ (n : ℤ)) * ((-1 : K) ^ (n : ℤ))) *
            (evalAt W P h * (evalAt W 0 h)⁻¹ * (evalAt W S f * (evalAt W (P + S) f)⁻¹)) := by
          rw [hsign, one_mul]
      _ = (-1 : K) ^ (n : ℤ) * evalAt W P h *
            ((-1 : K) ^ (n : ℤ) * (evalAt W 0 h)⁻¹ * (evalAt W S f * (evalAt W (P + S) f)⁻¹)) := by
          ring
      _ = 1 := hprod_expand
  field_simp [hev_fPS, hev_fS, hev_hP, hev_h0] at hclean ⊢
  linear_combination -hclean

end WeilBasicProperties

end EcPairingsMiller

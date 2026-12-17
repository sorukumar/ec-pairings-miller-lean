/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M1.Valuations
import Mathlib.Tactic

/-!
# Line, Vertical, and Chord-and-Tangent Principal Divisors

Proves over ANY field `K` (with `[DecidableEq K]`) and any nonsingular affine Weierstrass curve
`W` (`W.Δ ≠ 0`) the exact divisor identities:
- `div(vertFun W P) = [P] + [-P] - 2[0]`,
- `div(lineFun W P Q) = [P] + [Q] + [-(P + Q)] - 3[0]` for `P ≠ 0, Q ≠ 0`,
- `div(chordTangentFun W P Q) = [P] + [Q] - [P + Q] - [0]`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial IsDedekindDomain

section Helpers

open scoped Classical

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordCoord_some_eq_count [IsDedekindDomain W.CoordinateRing]
    {x y : K} (h : W.Nonsingular x y) {r : W.CoordinateRing} (hr : r ≠ 0) :
    ordCoord W (.some x y h) r =
      FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W h)
        ((Ideal.span {r} : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  have hI0 : (Ideal.span {r} : Ideal W.CoordinateRing) ≠ 0 :=
    Submodule.span_singleton_eq_bot.not.mpr hr
  rw [FractionalIdeal.count_coe W.FunctionField (pointHeightOneSpectrum W h) hI0]
  have hv := (pointHeightOneSpectrum W h).intValuation_if_neg hr
  rw [intValuation_eq_exp_neg_ordCoord W h hr, WithZero.exp_inj] at hv
  linarith

lemma count_pointHeightOneSpectrum [IsDedekindDomain W.CoordinateRing]
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) :
    FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W h₁)
        ((CoordinateRing.XYIdeal W x₂ (C y₂) : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      if (Point.some x₂ y₂ h₂ : W.Point) = Point.some x₁ y₁ h₁ then 1 else 0 := by
  by_cases heq : (Point.some x₂ y₂ h₂ : W.Point) = Point.some x₁ y₁ h₁
  · rw [ite_eq_left heq]
    have hxy : x₂ = x₁ ∧ y₂ = y₁ := by simpa [Point.some.injEq] using heq
    rcases hxy with ⟨rfl, rfl⟩
    exact FractionalIdeal.count_self W.FunctionField (pointHeightOneSpectrum W h₁)
  · rw [ite_eq_right heq]
    have hne : pointHeightOneSpectrum W h₂ ≠ pointHeightOneSpectrum W h₁ := by
      intro hspec
      obtain ⟨rfl, rfl⟩ := (pointHeightOneSpectrum_eq_iff W h₂ h₁).mp hspec
      exact heq rfl
    exact FractionalIdeal.count_maximal_coprime W.FunctionField (pointHeightOneSpectrum W h₁) hne

lemma ordCoord_XClass_zero (x : K) :
    ordCoord W 0 (CoordinateRing.XClass W x) = -2 := by
  have hne : CoordinateRing.XClass W x ≠ 0 := CoordinateRing.XClass_ne_zero x
  rw [ordCoord_zero_eq W hne]
  have hrep : CoordinateRing.XClass W x =
      (X - C x) • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y := by
    simp [CoordinateRing.XClass, CoordinateRing.smul]
  have hdeg : (Algebra.norm K[X] (CoordinateRing.XClass W x)).degree = 2 := by
    rw [hrep, CoordinateRing.degree_norm_smul_basis, Polynomial.degree_X_sub_C,
      Polynomial.degree_zero]
    simp
  have hnd : (Algebra.norm K[X] (CoordinateRing.XClass W x)).natDegree = 2 := by
    have hnorm0 : Algebra.norm K[X] (CoordinateRing.XClass W x) ≠ 0 :=
      (norm_ne_zero_iff W _).mpr hne
    rw [Polynomial.degree_eq_natDegree hnorm0] at hdeg
    exact_mod_cast hdeg
  rw [hnd]
  norm_num

lemma ordCoord_YClass_linePolynomial_zero (x y ℓ : K) :
    ordCoord W 0 (CoordinateRing.YClass W (linePolynomial x y ℓ)) = -3 := by
  let L : K[X] := linePolynomial x y ℓ
  have hne : CoordinateRing.YClass W L ≠ 0 := CoordinateRing.YClass_ne_zero L
  rw [ordCoord_zero_eq W hne]
  have hrep : CoordinateRing.YClass W L =
      (-L) • (1 : W.CoordinateRing) + (1 : K[X]) • CoordinateRing.mk W Y := by
    simp [CoordinateRing.YClass, CoordinateRing.smul, sub_eq_add_neg, add_comm]
  have hdegL : (-L).degree ≤ 1 := by
    rw [Polynomial.degree_neg]
    dsimp only [L, linePolynomial]
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [Polynomial.degree_X_sub_C]
      exact (add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add 1)
    · exact Polynomial.degree_C_le.trans (by decide)
  have h2L : 2 • (-L).degree ≤ (3 : WithBot ℕ) := by
    have h1 : 2 • (-L).degree ≤ 2 • (1 : WithBot ℕ) := nsmul_le_nsmul_right hdegL 2
    exact h1.trans (by decide)
  have hdeg : (Algebra.norm K[X] (CoordinateRing.YClass W L)).degree = 3 := by
    rw [hrep, CoordinateRing.degree_norm_smul_basis, Polynomial.degree_one, smul_zero, zero_add,
      max_eq_right h2L]
  have hnd : (Algebra.norm K[X] (CoordinateRing.YClass W L)).natDegree = 3 := by
    have hnorm0 : Algebra.norm K[X] (CoordinateRing.YClass W L) ≠ 0 :=
      (norm_ne_zero_iff W _).mpr hne
    rw [Polynomial.degree_eq_natDegree hnorm0] at hdeg
    exact_mod_cast hdeg
  rw [hnd]
  norm_num

lemma vertFun_ne_zero (P : W.Point) : vertFun W P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    exact (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      (CoordinateRing.XClass_ne_zero x)

end Helpers

section LineDivisors

open scoped Classical

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

lemma lineFun_ne_zero (P Q : W.Point) : lineFun W P Q ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact one_ne_zero
    | some x₂ y₂ h₂ =>
      dsimp only [lineFun]
      split_ifs
      · exact (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
          (CoordinateRing.XClass_ne_zero x₁)
      · exact (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
          (CoordinateRing.YClass_ne_zero _)

lemma chordTangentFun_ne_zero (P Q : W.Point) : chordTangentFun W P Q ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact one_ne_zero
    | some x₂ y₂ h₂ =>
      exact div_ne_zero (lineFun_ne_zero W _ _) (vertFun_ne_zero W _)

/-- Exact divisor of a vertical function `vertFun W P`. -/
theorem principalDivisor_vertFun (hΔ : W.Δ ≠ 0) (P : W.Point) :
    principalDivisor W (vertFun W P) =
      Finsupp.single P (1 : ℤ) + Finsupp.single (-P) 1 - Finsupp.single 0 2 := by
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  cases P with
  | zero =>
    change principalDivisor W 1 =
      Finsupp.single (0 : W.Point) (1 : ℤ) + Finsupp.single (-(0 : W.Point)) 1 - Finsupp.single 0 2
    rw [principalDivisor_one W hΔ, neg_zero]
    ext R
    simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  | some x y h =>
    ext R
    rw [principalDivisor_apply W hΔ, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    change ordAt W R (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)) = _
    rw [ordAt_algebraMap W hΔ]
    have hP0 : (Point.some x y h : W.Point) ≠ 0 := Point.some_ne_zero h
    have hnegP : -(Point.some x y h : W.Point) = Point.some x (W.negY x y) ((W.nonsingular_neg x y).mpr h) :=
      Point.neg_some h
    have hnegP0 : -(Point.some x y h : W.Point) ≠ 0 := by
      rw [hnegP]; exact Point.some_ne_zero _
    cases R with
    | zero =>
      change ordCoord W 0 (CoordinateRing.XClass W x) = _
      rw [ordCoord_XClass_zero W x, ← Point.zero_def,
        ite_eq_right hP0, ite_eq_right hnegP0, ite_eq_left rfl]
      ring
    | some xR yR hR =>
      have hR0 : (0 : W.Point) ≠ Point.some xR yR hR := (Point.some_ne_zero hR).symm
      rw [ite_eq_right hR0, sub_zero]
      rw [ordCoord_some_eq_count W hR (CoordinateRing.XClass_ne_zero x)]
      have hXeq : (Ideal.span {CoordinateRing.XClass W x} : Ideal W.CoordinateRing) =
          CoordinateRing.XYIdeal W x (C (W.negY x y)) * CoordinateRing.XYIdeal W x (C y) :=
        (CoordinateRing.XYIdeal_neg_mul h).symm
      rw [hXeq, FractionalIdeal.coeIdeal_mul]
      have h1ne : ((CoordinateRing.XYIdeal W x (C (W.negY x y)) : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
        (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
          (XYIdeal_ne_bot W x _)
      have h2ne : ((CoordinateRing.XYIdeal W x (C y) : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
        (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
          (XYIdeal_ne_bot W x _)
      rw [FractionalIdeal.count_mul W.FunctionField (pointHeightOneSpectrum W hR) h1ne h2ne,
        count_pointHeightOneSpectrum W hR ((W.nonsingular_neg x y).mpr h),
        count_pointHeightOneSpectrum W hR h, ← hnegP, add_comm]
      split_ifs <;> rfl

/-- Exact divisor of a chord/tangent line function `lineFun W P Q` for nonzero `P, Q`. -/
theorem principalDivisor_lineFun (hΔ : W.Δ ≠ 0) {P Q : W.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    principalDivisor W (lineFun W P Q) =
      Finsupp.single P (1 : ℤ) + Finsupp.single Q 1 + Finsupp.single (-(P + Q)) 1 - Finsupp.single 0 3 := by
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  cases P with
  | zero => exact False.elim (hP rfl)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact False.elim (hQ rfl)
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · -- Vertical chord: Q = -P and P + Q = 0
        have hline : lineFun W (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) = vertFun W (.some x₁ y₁ h₁) := by
          dsimp only [lineFun, vertFun]
          rw [ite_eq_left hxy]
        have hQ_eq : (Point.some x₂ y₂ h₂ : W.Point) = -(Point.some x₁ y₁ h₁) := by
          rw [Point.neg_some h₁]
          rcases hxy with ⟨rfl, rfl⟩
          simp only [Point.some.injEq, WeierstrassCurve.Affine.negY, true_and]
          ring
        rw [hline, principalDivisor_vertFun W hΔ (.some x₁ y₁ h₁), hQ_eq, add_neg_cancel, neg_zero]
        ext R
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> ring
      · -- Non-vertical chord or tangent line
        let ℓ := W.slope x₁ x₂ y₁ y₂
        let x₃ := W.addX x₁ x₂ ℓ
        let y₃ := W.addY x₁ x₂ y₁ ℓ
        have h₃ : W.Nonsingular x₃ y₃ := W.nonsingular_add h₁ h₂ hxy
        have h₃' : W.Nonsingular x₃ (W.negY x₃ y₃) := (W.nonsingular_neg x₃ y₃).mpr h₃
        have hPQ : (Point.some x₁ y₁ h₁ : W.Point) + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ :=
          Point.add_some hxy
        have hnegPQ : -((Point.some x₁ y₁ h₁ : W.Point) + Point.some x₂ y₂ h₂) =
            Point.some x₃ (W.negY x₃ y₃) h₃' := by
          rw [hPQ, Point.neg_some h₃]
        have hline : lineFun W (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) =
            algebraMap W.CoordinateRing W.FunctionField
              (CoordinateRing.YClass W (linePolynomial x₁ y₁ ℓ)) := by
          dsimp only [lineFun, ℓ]
          rw [ite_eq_right hxy]
        ext R
        rw [hline, principalDivisor_apply W hΔ, ordAt_algebraMap W hΔ,
          Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
        cases R with
        | zero =>
          change ordCoord W 0 (CoordinateRing.YClass W (linePolynomial x₁ y₁ ℓ)) = _
          rw [ordCoord_YClass_linePolynomial_zero W x₁ y₁ ℓ, ← Point.zero_def,
            ite_eq_right (Point.some_ne_zero h₁), ite_eq_right (Point.some_ne_zero h₂),
            ite_eq_right (by rw [hnegPQ]; exact Point.some_ne_zero h₃'), ite_eq_left rfl]
          ring
        | some xR yR hR =>
          have hR0 : (0 : W.Point) ≠ Point.some xR yR hR := (Point.some_ne_zero hR).symm
          rw [ite_eq_right hR0, sub_zero]
          rw [ordCoord_some_eq_count W hR (CoordinateRing.YClass_ne_zero _)]
          -- Use Mathlib's XYIdeal_mul_XYIdeal and XYIdeal_neg_mul
          have hMul : CoordinateRing.XIdeal W x₃ *
              (CoordinateRing.XYIdeal W x₁ (C y₁) * CoordinateRing.XYIdeal W x₂ (C y₂)) =
              CoordinateRing.YIdeal W (linePolynomial x₁ y₁ ℓ) * CoordinateRing.XYIdeal W x₃ (C y₃) :=
            CoordinateRing.XYIdeal_mul_XYIdeal h₁.1 h₂.1 hxy
          rw [← CoordinateRing.XYIdeal_neg_mul h₃] at hMul
          have hMulF := congrArg
            (fun I : Ideal W.CoordinateRing =>
              (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) hMul
          simp only [FractionalIdeal.coeIdeal_mul] at hMulF
          have hCount := congrArg (FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W hR)) hMulF
          have hne_neg3 : ((CoordinateRing.XYIdeal W x₃ (C (W.negY x₃ y₃)) : Ideal W.CoordinateRing) :
              FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
            (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
              (XYIdeal_ne_bot W x₃ _)
          have hne_3 : ((CoordinateRing.XYIdeal W x₃ (C y₃) : Ideal W.CoordinateRing) :
              FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
            (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
              (XYIdeal_ne_bot W x₃ _)
          have hne_1 : ((CoordinateRing.XYIdeal W x₁ (C y₁) : Ideal W.CoordinateRing) :
              FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
            (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
              (XYIdeal_ne_bot W x₁ _)
          have hne_2 : ((CoordinateRing.XYIdeal W x₂ (C y₂) : Ideal W.CoordinateRing) :
              FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
            (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
              (XYIdeal_ne_bot W x₂ _)
          have hne_Y : ((CoordinateRing.YIdeal W (linePolynomial x₁ y₁ ℓ) : Ideal W.CoordinateRing) :
              FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
            (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
              (Submodule.span_singleton_eq_bot.not.mpr (CoordinateRing.YClass_ne_zero _))
          rw [FractionalIdeal.count_mul W.FunctionField _ (mul_ne_zero hne_neg3 hne_3) (mul_ne_zero hne_1 hne_2),
            FractionalIdeal.count_mul W.FunctionField _ hne_neg3 hne_3,
            FractionalIdeal.count_mul W.FunctionField _ hne_1 hne_2,
            FractionalIdeal.count_mul W.FunctionField _ hne_Y hne_3] at hCount
          have hY_eq : FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W hR)
              ((Ideal.span {CoordinateRing.YClass W (linePolynomial x₁ y₁ ℓ)} : Ideal W.CoordinateRing) :
                FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
              FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W hR)
                ((CoordinateRing.XYIdeal W x₁ (C y₁) : Ideal W.CoordinateRing) :
                  FractionalIdeal W.CoordinateRing⁰ W.FunctionField) +
              FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W hR)
                ((CoordinateRing.XYIdeal W x₂ (C y₂) : Ideal W.CoordinateRing) :
                  FractionalIdeal W.CoordinateRing⁰ W.FunctionField) +
              FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W hR)
                ((CoordinateRing.XYIdeal W x₃ (C (W.negY x₃ y₃)) : Ideal W.CoordinateRing) :
                  FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
            change FractionalIdeal.count W.FunctionField (pointHeightOneSpectrum W hR)
              ((CoordinateRing.YIdeal W (linePolynomial x₁ y₁ ℓ) : Ideal W.CoordinateRing) :
                FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = _
            linarith
          rw [hY_eq, count_pointHeightOneSpectrum W hR h₁, count_pointHeightOneSpectrum W hR h₂,
            count_pointHeightOneSpectrum W hR h₃', ← hnegPQ]
          split_ifs <;> rfl

/-- Exact divisor of the chord-and-tangent function `chordTangentFun W P Q` for ALL `P, Q`. -/
theorem principalDivisor_chordTangentFun (hΔ : W.Δ ≠ 0) (P Q : W.Point) :
    principalDivisor W (chordTangentFun W P Q) =
      Finsupp.single P (1 : ℤ) + Finsupp.single Q 1 - Finsupp.single (P + Q) 1 - Finsupp.single 0 1 := by
  cases P with
  | zero =>
    change principalDivisor W 1 =
      Finsupp.single (0 : W.Point) (1 : ℤ) + Finsupp.single Q 1 - Finsupp.single (0 + Q) 1 - Finsupp.single 0 1
    rw [principalDivisor_one W hΔ, zero_add]
    abel
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change principalDivisor W 1 =
        Finsupp.single (Point.some x₁ y₁ h₁) (1 : ℤ) + Finsupp.single 0 1 -
          Finsupp.single (Point.some x₁ y₁ h₁ + 0) 1 - Finsupp.single 0 1
      rw [principalDivisor_one W hΔ, add_zero]
      abel
    | some x₂ y₂ h₂ =>
      change principalDivisor W (lineFun W (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) /
        vertFun W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)) = _
      rw [principalDivisor_div W hΔ (lineFun_ne_zero W _ _) (vertFun_ne_zero W _),
        principalDivisor_lineFun W hΔ (Point.some_ne_zero h₁) (Point.some_ne_zero h₂),
        principalDivisor_vertFun W hΔ (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)]
      ext R
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> ring

end LineDivisors

end EcPairingsMiller

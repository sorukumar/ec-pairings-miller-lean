/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Tactic

/-!
# Dedekind Domain Structure & Maximal Ideal Classification on `W.CoordinateRing`

Proves that for any field `K` and any nonsingular affine Weierstrass curve `W` (`W.Δ ≠ 0`),
the affine coordinate ring `W.CoordinateRing` is a Dedekind domain. Over an algebraically closed
field, classifies all height-one prime ideals as `CoordinateRing.XYIdeal W x (Polynomial.C y)`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section BasicAlgebra

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma isNoetherianRing_coordinateRing : IsNoetherianRing W.CoordinateRing := by
  have : Module.Finite K[X] W.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis W)
  have : IsNoetherian K[X] W.CoordinateRing :=
    isNoetherian_of_isNoetherianRing_of_finite K[X] W.CoordinateRing
  exact isNoetherian_of_tower K[X] (inferInstance : IsNoetherian K[X] W.CoordinateRing)

lemma dimensionLEOne_coordinateRing : Ring.DimensionLEOne W.CoordinateRing := by
  have : Module.Finite K[X] W.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis W)
  have : Algebra.IsIntegral K[X] W.CoordinateRing := Algebra.IsIntegral.of_finite K[X] _
  exact Ring.DimensionLEOne.of_isIntegral K[X] W.CoordinateRing

lemma norm_ne_zero_iff (r : W.CoordinateRing) :
    Algebra.norm K[X] r ≠ 0 ↔ r ≠ 0 := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  constructor
  · intro h hr
    rw [hr] at h
    have h0 : Algebra.norm K[X] (0 : W.CoordinateRing) = 0 := by
      have := CoordinateRing.norm_smul_basis (W' := W) (0 : K[X]) 0
      simpa using this
    exact h h0
  · intro hr hnorm
    have hdeg : (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)).degree = ⊥ := by
      rw [hnorm, degree_zero]
    rw [CoordinateRing.degree_norm_smul_basis] at hdeg
    have hp : 2 • p.degree = ⊥ := le_bot_iff.mp ((le_max_left _ _).trans_eq hdeg)
    have hq : 2 • q.degree + 3 = ⊥ := le_bot_iff.mp ((le_max_right _ _).trans_eq hdeg)
    have hp0 : p = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne, two_nsmul] at hp
      exact WithBot.coe_ne_bot hp
    have hq0 : q = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne, two_nsmul] at hq
      exact WithBot.coe_ne_bot hq
    exact hr (by simp [hp0, hq0])

lemma coordinateRing_conjugate_mul_eq_norm (p q : K[X]) :
    (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) *
      ((p - q * (C W.a₁ * X + C W.a₃)) • (1 : W.CoordinateRing) + (-q) • CoordinateRing.mk W Y) =
      (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)) • (1 : W.CoordinateRing) := by
  rw [CoordinateRing.norm_smul_basis]
  simp only [CoordinateRing.smul, mul_one, ← map_mul, ← map_add]
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨-(C q) ^ 2, ?_⟩
  simp only [WeierstrassCurve.Affine.polynomial, map_sub, map_add, map_mul, map_pow, map_neg]
  ring

end BasicAlgebra

section EvalAndXYIdeal

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma evalCoord_eq_zero_iff {x y : K} (h : W.Equation x y) (r : W.CoordinateRing) :
    evalCoord W x y h r = 0 ↔ r ∈ CoordinateRing.XYIdeal W x (C y) := by
  unfold evalCoord
  rw [RingHom.comp_apply]
  have hinj : Function.Injective
      (CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := C y)
        (by simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)).toRingHom :=
    (CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := C y)
      (by simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)).injective
  rw [map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]

lemma evalCoord_algebraMap_K {x y : K} (h : W.Equation x y) (c : K) :
    evalCoord W x y h (algebraMap K W.CoordinateRing c) = c := by
  unfold evalCoord
  rw [RingHom.comp_apply]
  have hmk : Ideal.Quotient.mk (CoordinateRing.XYIdeal W x (C y)) (algebraMap K W.CoordinateRing c) =
      algebraMap K (W.CoordinateRing ⧸ CoordinateRing.XYIdeal W x (C y)) c := rfl
  rw [hmk]
  exact AlgEquiv.commutes (CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := C y)
    (by simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)) c

lemma evalCoord_mk_C_C {x y : K} (h : W.Equation x y) (c : K) :
    evalCoord W x y h (CoordinateRing.mk W (C (C c))) = c := by
  have hEq : CoordinateRing.mk W (C (C c)) = algebraMap K W.CoordinateRing c := rfl
  rw [hEq, evalCoord_algebraMap_K]

lemma evalCoord_XClass_self {x y : K} (h : W.Equation x y) :
    evalCoord W x y h (CoordinateRing.XClass W x) = 0 := by
  rw [evalCoord_eq_zero_iff]
  exact Ideal.subset_span (by simp)

lemma evalCoord_YClass_self {x y : K} (h : W.Equation x y) :
    evalCoord W x y h (CoordinateRing.YClass W (C y)) = 0 := by
  rw [evalCoord_eq_zero_iff]
  exact Ideal.subset_span (by simp)

lemma evalCoord_mk_C_X {x y : K} (h : W.Equation x y) :
    evalCoord W x y h (CoordinateRing.mk W (C X)) = x := by
  have h0 := evalCoord_XClass_self W h
  simp only [CoordinateRing.XClass, map_sub, evalCoord_mk_C_C] at h0
  exact sub_eq_zero.mp h0

lemma evalCoord_mk_Y {x y : K} (h : W.Equation x y) :
    evalCoord W x y h (CoordinateRing.mk W Y) = y := by
  have h0 := evalCoord_YClass_self W h
  simp only [CoordinateRing.YClass, map_sub, evalCoord_mk_C_C] at h0
  exact sub_eq_zero.mp h0

lemma evalCoord_mk_C {x y : K} (h : W.Equation x y) (p : K[X]) :
    evalCoord W x y h (CoordinateRing.mk W (C p)) = p.eval x := by
  induction p using Polynomial.induction_on with
  | C a => rw [evalCoord_mk_C_C, eval_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, eval_add]
  | monomial n a _ =>
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      evalCoord_mk_C_C, evalCoord_mk_C_X, eval_mul, eval_C, eval_pow, eval_X]

lemma evalCoord_XClass {x y : K} (h : W.Equation x y) (x' : K) :
    evalCoord W x y h (CoordinateRing.XClass W x') = x - x' := by
  simp only [CoordinateRing.XClass, map_sub, evalCoord_mk_C_X, evalCoord_mk_C_C]

lemma evalCoord_YClass {x y : K} (h : W.Equation x y) (p : K[X]) :
    evalCoord W x y h (CoordinateRing.YClass W p) = y - p.eval x := by
  rw [CoordinateRing.YClass, map_sub, map_sub, evalCoord_mk_Y, evalCoord_mk_C]

lemma XYIdeal_isMaximal {x y : K} (h : W.Equation x y) :
    (CoordinateRing.XYIdeal W x (C y)).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  let e := (CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := C y)
    (by simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)).toRingEquiv
  exact e.toMulEquiv.isField (Field.toIsField K)

lemma XYIdeal_ne_bot (x : K) (y : K[X]) :
    CoordinateRing.XYIdeal W x y ≠ ⊥ := by
  intro hbot
  have hmem : CoordinateRing.XClass W x ∈ CoordinateRing.XYIdeal W x y :=
    Ideal.subset_span (by simp)
  rw [hbot, Ideal.mem_bot] at hmem
  exact CoordinateRing.XClass_ne_zero x hmem

lemma XYIdeal_inj {x₁ y₁ x₂ y₂ : K} (h₂ : W.Equation x₂ y₂)
    (h : CoordinateRing.XYIdeal W x₁ (C y₁) = CoordinateRing.XYIdeal W x₂ (C y₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : CoordinateRing.XClass W x₁ ∈ CoordinateRing.XYIdeal W x₂ (C y₂) := by
    rw [← h]; exact Ideal.subset_span (by simp)
  have hy : CoordinateRing.YClass W (C y₁) ∈ CoordinateRing.XYIdeal W x₂ (C y₂) := by
    rw [← h]; exact Ideal.subset_span (by simp)
  rw [← evalCoord_eq_zero_iff W h₂, evalCoord_XClass] at hx
  rw [← evalCoord_eq_zero_iff W h₂, evalCoord_YClass, eval_C] at hy
  exact ⟨(sub_eq_zero.mp hx).symm, (sub_eq_zero.mp hy).symm⟩

/-- At every nonsingular affine point `(x, y)`, the localization of `W.CoordinateRing` at
`XYIdeal W x (C y)` is a discrete valuation ring (valid in every characteristic). -/
lemma isDiscreteValuationRing_atPrime_XYIdeal {x y : K} (h : W.Nonsingular x y)
    [hPrime : (CoordinateRing.XYIdeal W x (C y)).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (CoordinateRing.XYIdeal W x (C y))) := by
  let P := CoordinateRing.XYIdeal W x (C y)
  have : IsNoetherianRing W.CoordinateRing := isNoetherianRing_coordinateRing W
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hnf : ¬IsField (Localization.AtPrime P) :=
    IsLocalization.AtPrime.not_isField W.CoordinateRing (XYIdeal_ne_bot W x (C y))
      (Localization.AtPrime P)
  have hPrinc : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
    let f : W.CoordinateRing →+* Localization.AtPrime P := algebraMap _ _
    have hmap : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
        Ideal.span {f (CoordinateRing.XClass W x), f (CoordinateRing.YClass W (C y))} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
      exact (Ideal.map_span f {CoordinateRing.XClass W x, CoordinateRing.YClass W (C y)}).trans
        (by rw [Set.image_pair])
    let uPoly : K[X][Y] :=
      C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y
    let u : W.CoordinateRing := CoordinateRing.mk W uPoly
    have hRel : CoordinateRing.YClass W (C y) * CoordinateRing.YClass W (C (W.negY x y)) =
        CoordinateRing.XClass W x * u := by
      simp only [CoordinateRing.YClass, CoordinateRing.XClass, u, uPoly, ← map_mul]
      apply AdjoinRoot.mk_eq_mk.mpr
      refine ⟨1, ?_⟩
      have heq0 : C (C (y ^ 2 + W.a₁ * x * y + W.a₃ * y)) =
          (C (C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) : K[X][Y]) :=
        congrArg (fun t => (C (C t) : K[X][Y])) ((WeierstrassCurve.Affine.equation_iff ..).mp h.1)
      simp only [map_add, map_mul, map_pow] at heq0
      rw [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.polynomial]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg]
      linear_combination -heq0
    rcases ((WeierstrassCurve.Affine.nonsingular_iff' ..).mp h).right with hWX | hWY
    · have hu_eval : evalCoord W x y h.1 u = -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by
        simp only [u, uPoly, map_sub, map_mul, evalCoord_mk_C, evalCoord_mk_Y,
          eval_add, eval_mul, eval_pow, eval_X, eval_C]
        ring
      have hu_not_mem : u ∉ P := by
        rw [← evalCoord_eq_zero_iff W h.1, hu_eval]
        exact neg_ne_zero.mpr hWX
      have hu_unit : IsUnit (f u) :=
        IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨u, hu_not_mem⟩
      refine ⟨⟨f (CoordinateRing.YClass W (C y)), ?_⟩⟩
      rw [hmap]
      apply le_antisymm
      · rw [Ideal.span_le]
        intro z hz
        rcases hz with rfl | rfl
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          obtain ⟨v, hv⟩ := hu_unit
          refine ⟨f (CoordinateRing.YClass W (C (W.negY x y))) * ↑v⁻¹, ?_⟩
          have hfRel := congr_arg f hRel
          rw [map_mul, map_mul] at hfRel
          calc f (CoordinateRing.XClass W x)
              = f (CoordinateRing.XClass W x) * (f u * ↑v⁻¹) := by
                  rw [← hv, Units.mul_inv, mul_one]
            _ = (f (CoordinateRing.XClass W x) * f u) * ↑v⁻¹ := by ring
            _ = (f (CoordinateRing.YClass W (C y)) * f (CoordinateRing.YClass W (C (W.negY x y)))) * ↑v⁻¹ := by
                  rw [← hfRel]
            _ = f (CoordinateRing.YClass W (C y)) * (f (CoordinateRing.YClass W (C (W.negY x y))) * ↑v⁻¹) := by
                  ring
        · exact Ideal.subset_span (Set.mem_singleton _)
      · exact Ideal.span_mono (by intro z hz; rcases hz with rfl; exact Set.mem_insert_of_mem _ rfl)
    · have hv_eval : evalCoord W x y h.1 (CoordinateRing.YClass W (C (W.negY x y))) =
          2 * y + W.a₁ * x + W.a₃ := by
        simp only [evalCoord_YClass, eval_C, WeierstrassCurve.Affine.negY]
        ring
      have hv_not_mem : CoordinateRing.YClass W (C (W.negY x y)) ∉ P := by
        rw [← evalCoord_eq_zero_iff W h.1, hv_eval]
        exact hWY
      have hv_unit : IsUnit (f (CoordinateRing.YClass W (C (W.negY x y)))) :=
        IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨_, hv_not_mem⟩
      refine ⟨⟨f (CoordinateRing.XClass W x), ?_⟩⟩
      rw [hmap]
      apply le_antisymm
      · rw [Ideal.span_le]
        intro z hz
        rcases hz with rfl | rfl
        · exact Ideal.subset_span (Set.mem_singleton _)
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          obtain ⟨v, hv⟩ := hv_unit
          refine ⟨f u * ↑v⁻¹, ?_⟩
          have hfRel := congr_arg f hRel
          rw [map_mul, map_mul] at hfRel
          calc f (CoordinateRing.YClass W (C y))
              = f (CoordinateRing.YClass W (C y)) * (f (CoordinateRing.YClass W (C (W.negY x y))) * ↑v⁻¹) := by
                  rw [← hv, Units.mul_inv, mul_one]
            _ = (f (CoordinateRing.YClass W (C y)) * f (CoordinateRing.YClass W (C (W.negY x y)))) * ↑v⁻¹ := by
                  ring
            _ = (f (CoordinateRing.XClass W x) * f u) * ↑v⁻¹ := by rw [hfRel]
            _ = f (CoordinateRing.XClass W x) * (f u * ↑v⁻¹) := by ring
      · exact Ideal.span_mono (by intro z hz; rcases hz with rfl; exact Set.mem_insert _ _)
  exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) hnf).out 1 5).mpr hPrinc

end EvalAndXYIdeal

section AlgClosedClassification

variable {L : Type*} [Field L] [IsAlgClosed L] (W : WeierstrassCurve.Affine L)

/-- Over an algebraically closed field with `W.Δ ≠ 0`, every nonzero prime ideal of
`W.CoordinateRing` is `CoordinateRing.XYIdeal W x (C y)` for a nonsingular affine point `(x, y)`. -/
lemma exists_XYIdeal_eq_of_isPrime (hΔ : W.Δ ≠ 0) (P : Ideal W.CoordinateRing)
    (hP0 : P ≠ ⊥) [hP : P.IsPrime] :
    ∃ (x y : L) (_ : W.Nonsingular x y), P = CoordinateRing.XYIdeal W x (C y) := by
  have : Module.Finite L[X] W.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis W)
  have : Algebra.IsIntegral L[X] W.CoordinateRing := Algebra.IsIntegral.of_finite L[X] _
  let p : Ideal L[X] := P.comap (algebraMap L[X] W.CoordinateRing)
  have hp0 : p ≠ ⊥ := Ideal.IsIntegral.under_ne_bot L[X] hP0
  have hpPrime : p.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal p
  have hg' : p = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := by
    intro h0; apply hp0; rw [hg', h0, Ideal.span_singleton_eq_bot]
  have hg_prime : Prime g := by
    rw [← Ideal.span_singleton_prime hg0, ← hg']
    exact hpPrime
  have hg_irred : Irreducible g := hg_prime.irreducible
  have hg_deg : g.degree ≠ 0 := by
    intro h0
    have hunit : IsUnit g := isUnit_iff_degree_eq_zero.mpr h0
    exact hg_irred.not_isUnit hunit
  obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root g hg_deg
  have hdvd : X - C x ∣ g := dvd_iff_isRoot.mpr hxroot
  have hnotunit : ¬IsUnit (X - C x) := by
    rw [isUnit_iff_degree_eq_zero, degree_X_sub_C]
    decide
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hg_irred.isUnit_or_isUnit hu).resolve_left hnotunit
  have hXmem_p : X - C x ∈ p := by
    rw [hg', Ideal.mem_span_singleton]
    obtain ⟨v, hv⟩ := hu_unit
    refine ⟨↑v⁻¹, ?_⟩
    calc X - C x = (X - C x) * (u * ↑v⁻¹) := by rw [← hv, Units.mul_inv, mul_one]
      _ = g * ↑v⁻¹ := by rw [← mul_assoc, ← hu]
  have hXleP : CoordinateRing.XIdeal W x ≤ P := by
    rw [CoordinateRing.XIdeal, Ideal.span_singleton_le_iff_mem]
    exact hXmem_p
  let qY : L[X] := W.polynomial.map (Polynomial.evalRingHom x)
  have hqY_eval : ∀ y : L, qY.eval y =
      y ^ 2 + (W.a₁ * x + W.a₃) * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
    intro y
    simp only [qY, WeierstrassCurve.Affine.polynomial, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, coe_evalRingHom]
  have hqY_deg : qY.degree ≠ 0 := by
    have hmon : qY.Monic := W.monic_polynomial.map (Polynomial.evalRingHom x)
    have hnd : qY.natDegree = 2 := by
      have : qY = X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
        simp only [qY, WeierstrassCurve.Affine.polynomial, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, coe_evalRingHom,
          eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rw [this]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnd]
    decide
  obtain ⟨y, hyroot⟩ := IsAlgClosed.exists_root qY hqY_deg
  have hEq : W.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have hy0 : qY.eval y = 0 := hyroot
    rw [hqY_eval] at hy0
    linear_combination hy0
  have hNS : W.Nonsingular x y := (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
  have hMulLe : CoordinateRing.XYIdeal W x (C (W.negY x y)) * CoordinateRing.XYIdeal W x (C y) ≤ P := by
    rw [CoordinateRing.XYIdeal_neg_mul hNS]
    exact hXleP
  rcases hP.mul_le.mp hMulLe with hle | hle
  · have hNS' : W.Nonsingular x (W.negY x y) := (W.nonsingular_neg x y).mpr hNS
    have hMax : (CoordinateRing.XYIdeal W x (C (W.negY x y))).IsMaximal := XYIdeal_isMaximal W hNS'.1
    exact ⟨x, W.negY x y, hNS', (hMax.eq_of_le hP.ne_top hle).symm⟩
  · have hMax : (CoordinateRing.XYIdeal W x (C y)).IsMaximal := XYIdeal_isMaximal W hNS.1
    exact ⟨x, y, hNS, (hMax.eq_of_le hP.ne_top hle).symm⟩

lemma isDedekindDomain_of_isAlgClosed (hΔ : W.Δ ≠ 0) :
    IsDedekindDomain W.CoordinateRing := by
  rw [isDedekindDomain_iff_isDiscreteValuationRing_atPrime]
  refine ⟨isNoetherianRing_coordinateRing W, fun P hP0 hP => ?_⟩
  obtain ⟨x, y, hNS, rfl⟩ := exists_XYIdeal_eq_of_isPrime W hΔ P hP0
  exact isDiscreteValuationRing_atPrime_XYIdeal W hNS

end AlgClosedClassification

section GeneralFieldDedekind

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

private lemma dvd_of_map_dvd {L : Type*} [Field L] (ι : K →+* L)
    {d p : K[X]} (hd : d ≠ 0) (h : d.map ι ∣ p.map ι) : d ∣ p := by
  have hrem := EuclideanDomain.div_add_mod p d
  have hdeg : (p % d).degree < d.degree := Polynomial.degree_mod_lt p hd
  have hmap_rem : (d.map ι) * ((p / d).map ι) + (p % d).map ι = p.map ι := by
    rw [← Polynomial.map_mul, ← Polynomial.map_add, hrem]
  have hdvd_mod : d.map ι ∣ (p % d).map ι := by
    have : (p % d).map ι = p.map ι - (d.map ι) * ((p / d).map ι) := eq_sub_of_add_eq' hmap_rem
    rw [this]
    exact dvd_sub h (dvd_mul_right _ _)
  have hmod0 : (p % d).map ι = 0 := by
    by_contra hne
    have hle : (d.map ι).degree ≤ ((p % d).map ι).degree :=
      Polynomial.degree_le_of_dvd hdvd_mod hne
    rw [Polynomial.degree_map_eq_of_injective ι.injective,
      Polynomial.degree_map_eq_of_injective ι.injective] at hle
    exact not_lt_of_ge hle hdeg
  have hmod0' : p % d = 0 := by
    apply Polynomial.map_injective ι ι.injective
    rw [hmod0, Polynomial.map_zero]
  rw [hmod0', add_zero] at hrem
  exact ⟨p / d, hrem.symm⟩

private lemma coordinateRing_map_smul_basis {L : Type*} [Field L] (ι : K →+* L) (p q : K[X]) :
    CoordinateRing.map W ι (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      (p.map ι) • (1 : (W.map ι).CoordinateRing) + (q.map ι) • CoordinateRing.mk (W.map ι) Y := by
  simp only [CoordinateRing.smul, mul_one, ← map_mul, ← map_add, CoordinateRing.map_mk]
  congr 1
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    coe_mapRingHom]

/-- For ANY field `K` (in any characteristic) and any affine Weierstrass curve `W` with `W.Δ ≠ 0`,
`W.CoordinateRing` is a Dedekind domain. -/
theorem coordinateRing_isDedekindDomain (hΔ : W.Δ ≠ 0) :
    IsDedekindDomain W.CoordinateRing := by
  rw [isDedekindDomain_iff W.CoordinateRing W.FunctionField]
  refine ⟨inferInstance, isNoetherianRing_coordinateRing W, dimensionLEOne_coordinateRing W, ?_⟩
  intro α hα
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let W_L := W.map ι
  have hΔL : W_L.Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero ι).mpr hΔ
  have : IsDedekindDomain W_L.CoordinateRing := isDedekindDomain_of_isAlgClosed W_L hΔL
  let φ : W.CoordinateRing →+* W_L.CoordinateRing := CoordinateRing.map W ι
  have hφ_inj : Function.Injective φ := CoordinateRing.map_injective (W' := W) ι.injective
  have hφ_mem : ∀ x : W.CoordinateRing⁰, φ x.1 ∈ W_L.CoordinateRing⁰ := by
    intro ⟨x, hx⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at hx ⊢
    intro h0
    exact hx (hφ_inj (h0.trans (map_zero φ).symm))
  let φ_frac : W.FunctionField →+* W_L.FunctionField :=
    IsLocalization.map W_L.FunctionField φ (M := W.CoordinateRing⁰) (T := W_L.CoordinateRing⁰)
      (fun x hx => hφ_mem ⟨x, hx⟩)
  have hφ_comm : ∀ r : W.CoordinateRing,
      φ_frac (algebraMap W.CoordinateRing W.FunctionField r) =
        algebraMap W_L.CoordinateRing W_L.FunctionField (φ r) :=
    fun r => IsLocalization.map_eq _ r
  have hαL : IsIntegral W_L.CoordinateRing (φ_frac α) := by
    obtain ⟨P, hPmon, hPeval⟩ := hα
    refine ⟨P.map φ, hPmon.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap W_L.CoordinateRing W_L.FunctionField).comp φ =
        φ_frac.comp (algebraMap W.CoordinateRing W.FunctionField) :=
      RingHom.ext fun r => (hφ_comm r).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hPeval, map_zero]
  obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff W_L.FunctionField).mp inferInstance hαL
  obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj W.CoordinateRing⁰ α
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  rcases CoordinateRing.exists_smul_basis_eq s with ⟨ps, qs, rfl⟩
  let s' : W.CoordinateRing :=
    (ps - qs * (C W.a₁ * X + C W.a₃)) • (1 : W.CoordinateRing) + (-qs) • CoordinateRing.mk W Y
  let d : K[X] := Algebra.norm K[X] (ps • (1 : W.CoordinateRing) + qs • CoordinateRing.mk W Y)
  have hd0 : d ≠ 0 := (norm_ne_zero_iff W _).mpr hs0
  have hss' : (ps • (1 : W.CoordinateRing) + qs • CoordinateRing.mk W Y) * s' = d • (1 : W.CoordinateRing) :=
    coordinateRing_conjugate_mul_eq_norm W ps qs
  have has' : α * algebraMap W.CoordinateRing W.FunctionField (d • (1 : W.CoordinateRing)) =
      algebraMap W.CoordinateRing W.FunctionField (a * s') := by
    rw [← hss', map_mul, ← mul_assoc, has, map_mul]
  rcases CoordinateRing.exists_smul_basis_eq (a * s') with ⟨p₀, q₀, hpq₀⟩
  rw [← hpq₀] at has'
  have hEqB : b * φ (d • (1 : W.CoordinateRing)) = φ (p₀ • (1 : W.CoordinateRing) + q₀ • CoordinateRing.mk W Y) := by
    apply IsFractionRing.injective W_L.CoordinateRing W_L.FunctionField
    rw [map_mul, hb, ← hφ_comm, ← map_mul, has', hφ_comm]
  rcases CoordinateRing.exists_smul_basis_eq b with ⟨pB, qB, rfl⟩
  have hφd : φ (d • (1 : W.CoordinateRing)) = (d.map ι) • (1 : W_L.CoordinateRing) := by
    have := coordinateRing_map_smul_basis W ι d 0
    simpa using this
  rw [hφd, coordinateRing_map_smul_basis W ι p₀ q₀] at hEqB
  have hLHS :
      (pB • (1 : W_L.CoordinateRing) + qB • CoordinateRing.mk W_L Y) * (d.map ι) • (1 : W_L.CoordinateRing) =
        (pB * d.map ι) • (1 : W_L.CoordinateRing) + (qB * d.map ι) • CoordinateRing.mk W_L Y := by
    rw [add_mul, mul_smul_comm, mul_smul_comm, mul_one, mul_one, smul_smul, smul_smul,
      mul_comm (d.map ι) pB, mul_comm (d.map ι) qB]
  rw [hLHS] at hEqB
  have hDiff : (pB * d.map ι - p₀.map ι) • (1 : W_L.CoordinateRing) +
      (qB * d.map ι - q₀.map ι) • CoordinateRing.mk W_L Y = 0 := by
    simp only [sub_smul]
    rw [show (pB * d.map ι) • (1 : W_L.CoordinateRing) - (p₀.map ι) • (1 : W_L.CoordinateRing) +
        ((qB * d.map ι) • CoordinateRing.mk W_L Y - (q₀.map ι) • CoordinateRing.mk W_L Y) =
        ((pB * d.map ι) • (1 : W_L.CoordinateRing) + (qB * d.map ι) • CoordinateRing.mk W_L Y) -
        ((p₀.map ι) • (1 : W_L.CoordinateRing) + (q₀.map ι) • CoordinateRing.mk W_L Y) by abel]
    exact sub_eq_zero.mpr hEqB
  have hCoeffs := CoordinateRing.smul_basis_eq_zero hDiff
  have hp_dvd : d ∣ p₀ := dvd_of_map_dvd ι hd0 ⟨pB, by rw [mul_comm]; exact (sub_eq_zero.mp hCoeffs.1).symm⟩
  have hq_dvd : d ∣ q₀ := dvd_of_map_dvd ι hd0 ⟨qB, by rw [mul_comm]; exact (sub_eq_zero.mp hCoeffs.2).symm⟩
  obtain ⟨u, hu⟩ := hp_dvd
  obtain ⟨v, hv⟩ := hq_dvd
  refine ⟨u • (1 : W.CoordinateRing) + v • CoordinateRing.mk W Y, ?_⟩
  have hd1_ne : (d • (1 : W.CoordinateRing)) ≠ 0 := by
    intro h0
    have h0' : d • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
      simpa using h0
    exact hd0 (CoordinateRing.smul_basis_eq_zero h0').1
  have halg_ne : algebraMap W.CoordinateRing W.FunctionField (d • (1 : W.CoordinateRing)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hd1_ne
  apply mul_right_cancel₀ halg_ne
  rw [has', ← map_mul]
  congr 1
  rw [add_mul, mul_smul_comm, mul_smul_comm, mul_one, mul_one, smul_smul, smul_smul, hu, hv]

/-- The height-one prime ideal associated to a nonsingular affine point `(x, y)`. -/
noncomputable def pointHeightOneSpectrum [IsDedekindDomain W.CoordinateRing]
    {x y : K} (h : W.Nonsingular x y) :
    IsDedekindDomain.HeightOneSpectrum W.CoordinateRing where
  asIdeal := CoordinateRing.XYIdeal W x (C y)
  isPrime := (XYIdeal_isMaximal W h.1).isPrime
  ne_bot := XYIdeal_ne_bot W x (C y)

@[simp]
lemma pointHeightOneSpectrum_asIdeal [IsDedekindDomain W.CoordinateRing]
    {x y : K} (h : W.Nonsingular x y) :
    (pointHeightOneSpectrum W h).asIdeal = CoordinateRing.XYIdeal W x (C y) := rfl

lemma pointHeightOneSpectrum_eq_iff [IsDedekindDomain W.CoordinateRing]
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) :
    pointHeightOneSpectrum W h₁ = pointHeightOneSpectrum W h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro heq
    exact XYIdeal_inj W h₂.1 (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq)
  · rintro ⟨rfl, rfl⟩
    rfl

end GeneralFieldDedekind

end EcPairingsMiller

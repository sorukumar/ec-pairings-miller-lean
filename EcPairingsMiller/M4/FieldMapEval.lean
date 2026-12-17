/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.Dedekind
public import EcPairingsMiller.M1.Valuations
public import EcPairingsMiller.M1.LineDivisors
public import EcPairingsMiller.M2.EvalAt
public import EcPairingsMiller.M3.MillerDivisors
import Mathlib.Tactic

/-!
# Compatibility of Valuations and Evaluations with Field Homomorphisms

For any field homomorphism `ι : K →+* L` and any smooth affine Weierstrass curve `W` over `K`,
proves that `evalCoord`, `lcInf`, `lcInfFF`, `ordCoord`, `ordAt`, `evalAt`, and `evalDiv`
commute with `CoordinateRing.map W ι`, `pointMap W ι`, and `functionFieldMap W ι`.

Also provides finite-product evaluation lemmas (`ordAt_finset_prod`, `evalAt_finset_prod`) and
a heterogeneous equality helper (`point_heq_of_curve_eq`) for transporting across curve equalities
such as `(W₀.baseChange K).map (frobAlgHom p K).toRingHom = W₀.baseChange K`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section FieldMapEval

variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve.Affine K) (ι : K →+* L)

lemma coordinateRing_map_smul_basis (p q : K[X]) :
    CoordinateRing.map W ι (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      (p.map ι) • (1 : (W.map ι).CoordinateRing) +
        (q.map ι) • CoordinateRing.mk (W.map ι) Y := by
  simp only [CoordinateRing.smul, map_add, map_mul, map_one, CoordinateRing.map_mk,
    Polynomial.map_C, Polynomial.map_X]
  rfl

lemma evalCoord_map {x y : K} (h : W.Equation x y) (r : W.CoordinateRing) :
    evalCoord (W.map ι) (ι x) (ι y) ((W.map_equation ι.injective x y).mpr h)
        (CoordinateRing.map W ι r) =
      ι (evalCoord W x y h r) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  rw [coordinateRing_map_smul_basis]
  simp only [CoordinateRing.smul, mul_one, map_add, map_mul, evalCoord_mk_C, evalCoord_mk_Y,
    Polynomial.eval_map_apply]

lemma lcInf_map (r : W.CoordinateRing) :
    lcInf (W.map ι) (CoordinateRing.map W ι r) = ι (lcInf W r) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  rw [coordinateRing_map_smul_basis, lcInf_smul_basis, lcInf_smul_basis]
  have hq0 : q.map ι = 0 ↔ q = 0 := Polynomial.map_eq_zero_iff ι.injective
  have hdegp : (p.map ι).natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective p
  have hdegq : (q.map ι).natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective q
  have hlcp : (p.map ι).leadingCoeff = ι p.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdegp, Polynomial.coeff_map]
  have hlcq : (q.map ι).leadingCoeff = ι q.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdegq, Polynomial.coeff_map]
  simp only [hq0, hdegp, hdegq, hlcp, hlcq]
  split_ifs <;> rfl

lemma lcInfFF_functionFieldMap (f : W.FunctionField) :
    lcInfFF (W.map ι) (functionFieldMap W ι f) = ι (lcInfFF W f) := by
  by_cases hf : f = 0
  · subst hf; simp [lcInfFF_zero]
  · obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbm : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero] at hab
      exact hf ((mul_eq_zero.mp hab).resolve_right hbm)
    have ha' : CoordinateRing.map W ι a ≠ 0 :=
      (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr ha0
    have hb' : CoordinateRing.map W ι b ≠ 0 :=
      (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr hb0
    have hmap : functionFieldMap W ι f *
        algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField (CoordinateRing.map W ι b) =
        algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField (CoordinateRing.map W ι a) := by
      rw [← functionFieldMap_algebraMap, ← functionFieldMap_algebraMap, ← map_mul, hab]
    rw [lcInfFF_eq_div (W.map ι) ha' hb' hmap, lcInfFF_eq_div W ha0 hb0 hab,
      lcInf_map, lcInf_map, map_div₀]

lemma ordCoord_zero_map (r : W.CoordinateRing) :
    ordCoord (W.map ι) 0 (CoordinateRing.map W ι r) = ordCoord W 0 r := by
  by_cases hr : r = 0
  · subst hr; simp [ordCoord_zero_right]
  · have hr' : CoordinateRing.map W ι r ≠ 0 :=
      (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr hr
    rw [ordCoord_zero_eq (W.map ι) hr', ordCoord_zero_eq W hr]
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
    rw [coordinateRing_map_smul_basis, natDegree_norm_smul_basis, natDegree_norm_smul_basis]
    have hq0 : q.map ι = 0 ↔ q = 0 := Polynomial.map_eq_zero_iff ι.injective
    have hdegp : (p.map ι).natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective p
    have hdegq : (q.map ι).natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective q
    simp only [hq0, hdegp, hdegq]

/-- At any nonsingular affine point `P = (x, y)`, `XClass W x` has order `1` if `y ≠ W.negY x y`,
and `YClass W (C y)` has order `1` if `y = W.negY x y`. -/
lemma ordCoord_some_XClass_of_ne_negY (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    (hne : y ≠ W.negY x y) :
    ordCoord W (.some x y h) (CoordinateRing.XClass W x) = 1 := by
  let P : W.Point := .some x y h
  have hPneg : -P ≠ P := by
    intro heq
    have hneg : -P = .some x (W.negY x y) ((W.nonsingular_neg x y).mpr h) := rfl
    rw [hneg] at heq
    exact hne (Point.some.inj heq).2.symm
  have hdiv := principalDivisor_vertFun W hΔ P
  have hval := congr_arg (fun D => D P) hdiv
  rw [principalDivisor_apply W hΔ (vertFun W P) P] at hval
  change ordAt W P (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)) = _ at hval
  rw [ordAt_algebraMap W hΔ] at hval
  simp [hPneg] at hval
  exact hval

lemma ordCoord_some_YClass_of_eq_negY (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    (heq : y = W.negY x y) :
    ordCoord W (.some x y h) (CoordinateRing.YClass W (C y)) = 1 := by
  let P : W.Point := .some x y h
  have hPneg : -P = P := by
    change Point.some x (W.negY x y) ((W.nonsingular_neg x y).mpr h) = Point.some x y h
    congr 1
    exact heq.symm
  have hX2 : ordCoord W P (CoordinateRing.XClass W x) = 2 := by
    have hdiv := principalDivisor_vertFun W hΔ P
    have hval := congr_arg (fun D => D P) hdiv
    rw [principalDivisor_apply W hΔ (vertFun W P) P] at hval
    change ordAt W P (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)) = _ at hval
    rw [ordAt_algebraMap W hΔ] at hval
    simp [hPneg] at hval
    omega
  let uPoly : K[X][Y] :=
    C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y
  let u : W.CoordinateRing := CoordinateRing.mk W uPoly
  have hRel : CoordinateRing.YClass W (C y) * CoordinateRing.YClass W (C y) =
      CoordinateRing.XClass W x * u := by
    have hRel0 : CoordinateRing.YClass W (C y) * CoordinateRing.YClass W (C (W.negY x y)) =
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
    rwa [← heq] at hRel0
  have hWY0 : 2 * y + W.a₁ * x + W.a₃ = 0 := by
    rw [WeierstrassCurve.Affine.negY] at heq
    linear_combination heq
  have hWX : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 :=
    (((WeierstrassCurve.Affine.nonsingular_iff' ..).mp h).right).resolve_right (not_not.mpr hWY0)
  have hu_eval : evalCoord W x y h.1 u ≠ 0 := by
    have : evalCoord W x y h.1 u = -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by
      simp only [u, uPoly, map_sub, map_mul, evalCoord_mk_C, evalCoord_mk_Y,
        eval_add, eval_mul, eval_pow, eval_X, eval_C]
      ring
    rw [this]
    exact neg_ne_zero.mpr hWX
  have hu0 : u ≠ 0 := fun h0 => hu_eval (by simp [h0])
  have hu_ord : ordCoord W P u = 0 :=
    (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h hu0).mpr hu_eval
  have hY0 : CoordinateRing.YClass W (C y) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hRel
    have hX0 : CoordinateRing.XClass W x ≠ 0 := CoordinateRing.XClass_ne_zero x
    exact mul_ne_zero hX0 hu0 hRel.symm
  have hX0 : CoordinateRing.XClass W x ≠ 0 := CoordinateRing.XClass_ne_zero x
  have hord := congr_arg (ordCoord W P) hRel
  rw [ordCoord_mul W hΔ P hY0 hY0, ordCoord_mul W hΔ P hX0 hu0, hX2, hu_ord] at hord
  dsimp only [P] at hord
  omega

lemma ordCoord_some_map (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y) (r : W.CoordinateRing) :
    ordCoord (W.map ι) (.some (ι x) (ι y) ((W.map_nonsingular ι.injective x y).mpr h))
        (CoordinateRing.map W ι r) =
      ordCoord W (.some x y h) r := by
  have hΔ' : (W.map ι).Δ ≠ 0 := by
    rw [W.map_Δ]; exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  let h' : (W.map ι).Nonsingular (ι x) (ι y) := (W.map_nonsingular ι.injective x y).mpr h
  let P : W.Point := .some x y h
  let P' : (W.map ι).Point := .some (ι x) (ι y) h'
  by_cases hr : r = 0
  · subst hr; simp [ordCoord_zero_right]
  -- Pick a uniformizer `t ∈ W.CoordinateRing` with order 1 at both `P` and `P'`.
  have hex_t : ∃ t : W.CoordinateRing, t ≠ 0 ∧ ordCoord W P t = 1 ∧
      ordCoord (W.map ι) P' (CoordinateRing.map W ι t) = 1 := by
    by_cases hneg : y = W.negY x y
    · refine ⟨CoordinateRing.YClass W (C y), ?_, ordCoord_some_YClass_of_eq_negY W hΔ h hneg, ?_⟩
      · intro h0
        have := ordCoord_some_YClass_of_eq_negY W hΔ h hneg
        rw [h0, ordCoord_zero_right] at this; omega
      · rw [map_YClass, Polynomial.map_C]
        exact ordCoord_some_YClass_of_eq_negY (W.map ι) hΔ' h' (by rw [W.map_negY, ← hneg])
    · refine ⟨CoordinateRing.XClass W x, CoordinateRing.XClass_ne_zero x,
        ordCoord_some_XClass_of_ne_negY W hΔ h hneg, ?_⟩
      rw [map_XClass]
      refine ordCoord_some_XClass_of_ne_negY (W.map ι) hΔ' h' fun heq => hneg ?_
      rw [W.map_negY] at heq
      exact ι.injective heq
  obtain ⟨t, ht0, ht1, ht1'⟩ := hex_t
  have hnonneg : 0 ≤ ordCoord W P r := ordCoord_some_nonneg W h r
  set k : ℕ := (ordCoord W P r).toNat
  have hk_eq : (k : ℤ) = ordCoord W P r := Int.toNat_of_nonneg hnonneg
  let f : W.FunctionField :=
    algebraMap W.CoordinateRing W.FunctionField r /
      (algebraMap W.CoordinateRing W.FunctionField t) ^ k
  have htm : algebraMap W.CoordinateRing W.FunctionField t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ht0
  have hrm : algebraMap W.CoordinateRing W.FunctionField r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr
  have hf_ord : ordAt W P f = 0 := by
    dsimp only [f]
    rw [ordAt_div W hΔ P hrm (pow_ne_zero k htm), ordAt_pow W hΔ P htm k,
      ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ, ht1, mul_one, ← hk_eq, sub_self]
  obtain ⟨a, b, hb_eval, hfab⟩ :=
    exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h (Or.inr hf_ord.ge)
  have hb0 : b ≠ 0 := fun h0 => hb_eval (by simp [h0])
  have hbm : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have hcross : r * b = t ^ k * a := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, map_mul, map_pow]
    have heq : algebraMap W.CoordinateRing W.FunctionField r /
        (algebraMap W.CoordinateRing W.FunctionField t) ^ k =
        algebraMap W.CoordinateRing W.FunctionField a /
        algebraMap W.CoordinateRing W.FunctionField b := hfab
    have hmul := (div_eq_div_iff (pow_ne_zero k htm) hbm).mp heq
    linear_combination hmul
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcross
    exact mul_ne_zero hr hb0 hcross
  have hb_ord : ordCoord W P b = 0 :=
    (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h hb0).mpr hb_eval
  have ha_ord : ordCoord W P a = 0 := by
    have ham : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha0
    have := hf_ord
    rw [hfab, ordAt_div W hΔ P ham hbm, ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ, hb_ord,
      sub_zero] at this
    exact this
  have ha_eval : evalCoord W x y h.1 a ≠ 0 :=
    (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h ha0).mp ha_ord
  have hmap_cross : CoordinateRing.map W ι r * CoordinateRing.map W ι b =
      (CoordinateRing.map W ι t) ^ k * CoordinateRing.map W ι a := by
    rw [← map_mul, ← map_pow, ← map_mul, hcross]
  have hr' : CoordinateRing.map W ι r ≠ 0 :=
    (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr hr
  have ha' : CoordinateRing.map W ι a ≠ 0 :=
    (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr ha0
  have hb' : CoordinateRing.map W ι b ≠ 0 :=
    (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr hb0
  have ht' : CoordinateRing.map W ι t ≠ 0 :=
    (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr ht0
  have ha'_ord : ordCoord (W.map ι) P' (CoordinateRing.map W ι a) = 0 := by
    rw [ordCoord_some_eq_zero_iff_evalCoord_ne_zero (W.map ι) hΔ' h' ha',
      evalCoord_map W ι h.1 a]
    exact (map_ne_zero_iff ι ι.injective).mpr ha_eval
  have hb'_ord : ordCoord (W.map ι) P' (CoordinateRing.map W ι b) = 0 := by
    rw [ordCoord_some_eq_zero_iff_evalCoord_ne_zero (W.map ι) hΔ' h' hb',
      evalCoord_map W ι h.1 b]
    exact (map_ne_zero_iff ι ι.injective).mpr hb_eval
  have htk_ord : ordCoord (W.map ι) P' ((CoordinateRing.map W ι t) ^ k) = (k : ℤ) := by
    have := ordAt_pow (W.map ι) hΔ' P'
      ((map_ne_zero_iff _ (IsFractionRing.injective (W.map ι).CoordinateRing
        (W.map ι).FunctionField)).mpr ht') k
    rw [← map_pow, ordAt_algebraMap (W.map ι) hΔ', ordAt_algebraMap (W.map ι) hΔ',
      ht1', mul_one] at this
    exact this
  have hord' := congr_arg (ordCoord (W.map ι) P') hmap_cross
  rw [ordCoord_mul (W.map ι) hΔ' P' hr' hb',
    ordCoord_mul (W.map ι) hΔ' P' (pow_ne_zero k ht') ha',
    ha'_ord, hb'_ord, htk_ord, add_zero, add_zero] at hord'
  rw [hord', hk_eq]

lemma ordCoord_map [DecidableEq K] [DecidableEq L] (hΔ : W.Δ ≠ 0) (P : W.Point)
    (r : W.CoordinateRing) :
    ordCoord (W.map ι) (pointMap W ι P) (CoordinateRing.map W ι r) = ordCoord W P r := by
  cases P with
  | zero => exact ordCoord_zero_map W ι r
  | some x y h => exact ordCoord_some_map W ι hΔ h r

lemma ordAt_functionFieldMap [DecidableEq K] [DecidableEq L] (hΔ : W.Δ ≠ 0) (P : W.Point)
    (f : W.FunctionField) :
    ordAt (W.map ι) (pointMap W ι P) (functionFieldMap W ι f) = ordAt W P f := by
  have hΔ' : (W.map ι).Δ ≠ 0 := by
    rw [W.map_Δ]; exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  by_cases hf : f = 0
  · subst hf; simp [ordAt_zero]
  · obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbm : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero] at hab
      exact hf ((mul_eq_zero.mp hab).resolve_right hbm)
    have ha' : CoordinateRing.map W ι a ≠ 0 :=
      (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr ha0
    have hb' : CoordinateRing.map W ι b ≠ 0 :=
      (map_ne_zero_iff _ (CoordinateRing.map_injective ι.injective)).mpr hb0
    have hmap : functionFieldMap W ι f *
        algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField (CoordinateRing.map W ι b) =
        algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField (CoordinateRing.map W ι a) := by
      rw [← functionFieldMap_algebraMap, ← functionFieldMap_algebraMap, ← map_mul, hab]
    rw [ordAt_eq_ordCoord_sub (W.map ι) hΔ' (pointMap W ι P) ha' hb' hmap,
      ordAt_eq_ordCoord_sub W hΔ P ha0 hb0 hab,
      ordCoord_map W ι hΔ P a, ordCoord_map W ι hΔ P b]

lemma evalAt_zero_eq_lcInfFF {F : Type*} [Field F] (C : WeierstrassCurve.Affine F)
    {g : C.FunctionField} (hg : g ≠ 0) (hord : ordAt C 0 g = 0) :
    evalAt C 0 g = lcInfFF C g := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj C.CoordinateRing⁰ g
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hg ((mul_eq_zero.mp hab).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective C.CoordinateRing C.FunctionField)).mpr hb0))
  rw [evalAt_zero_eq_div C ha0 hb0 hab hord, lcInfFF_eq_div C ha0 hb0 hab]

lemma evalAt_zero_of_ordAt_ne_zero {F : Type*} [Field F] (C : WeierstrassCurve.Affine F)
    {g : C.FunctionField} (hord : ordAt C 0 g ≠ 0) :
    evalAt C 0 g = 0 := by
  change (if g ≠ 0 ∧ ordAt C 0 g = 0 then _ else 0) = 0
  have hne : ¬ (g ≠ 0 ∧ ordAt C 0 g = 0) := fun h => hord h.2
  simp only [hne, ↓reduceIte]

lemma evalAt_functionFieldMap [DecidableEq K] [DecidableEq L] (hΔ : W.Δ ≠ 0) (P : W.Point)
    (f : W.FunctionField) :
    evalAt (W.map ι) (pointMap W ι P) (functionFieldMap W ι f) = ι (evalAt W P f) := by
  have hΔ' : (W.map ι).Δ ≠ 0 := by
    rw [W.map_Δ]; exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  cases P with
  | zero =>
    change evalAt (W.map ι) 0 (functionFieldMap W ι f) = ι (evalAt W 0 f)
    by_cases hf : f = 0
    · subst hf; simp [evalAt_zero_arg]
    · have hf' : functionFieldMap W ι f ≠ 0 :=
        (map_ne_zero_iff _ (functionFieldMap_injective W ι)).mpr hf
      have hord_eq : ordAt (W.map ι) 0 (functionFieldMap W ι f) = ordAt W 0 f :=
        ordAt_functionFieldMap W ι hΔ 0 f
      by_cases hord : ordAt W 0 f = 0
      · have hord' : ordAt (W.map ι) 0 (functionFieldMap W ι f) = 0 := by rw [hord_eq, hord]
        rw [evalAt_zero_eq_lcInfFF (W.map ι) hf' hord', evalAt_zero_eq_lcInfFF W hf hord,
          lcInfFF_functionFieldMap]
      · have hord' : ordAt (W.map ι) 0 (functionFieldMap W ι f) ≠ 0 := by rw [hord_eq]; exact hord
        rw [evalAt_zero_of_ordAt_ne_zero (W.map ι) hord', evalAt_zero_of_ordAt_ne_zero W hord,
          map_zero]
  | some x y h =>
    let h' : (W.map ι).Nonsingular (ι x) (ι y) := (W.map_nonsingular ι.injective x y).mpr h
    by_cases hnonneg : f = 0 ∨ 0 ≤ ordAt W (.some x y h) f
    · obtain ⟨a, b, hb_eval, hfab⟩ := exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h hnonneg
      have hfab' : functionFieldMap W ι f =
          algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField (CoordinateRing.map W ι a) /
          algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField (CoordinateRing.map W ι b) := by
        rw [hfab, map_div₀, functionFieldMap_algebraMap, functionFieldMap_algebraMap]
      have hb'_eval : evalCoord (W.map ι) (ι x) (ι y) h'.1 (CoordinateRing.map W ι b) ≠ 0 := by
        rw [evalCoord_map W ι h.1 b]
        exact (map_ne_zero_iff ι ι.injective).mpr hb_eval
      rw [pointMap_some, evalAt_some_eq_div (W.map ι) h' hb'_eval hfab',
        evalAt_some_eq_div W h hb_eval hfab, evalCoord_map W ι h.1 a, evalCoord_map W ι h.1 b,
        map_div₀]
    · push Not at hnonneg
      have hneg' : ordAt (W.map ι) (pointMap W ι (.some x y h)) (functionFieldMap W ι f) < 0 := by
        rw [ordAt_functionFieldMap W ι hΔ]
        exact hnonneg.2
      have hno : ¬ ∃ a b : W.CoordinateRing, evalCoord W x y h.1 b ≠ 0 ∧
          f = algebraMap W.CoordinateRing W.FunctionField a /
            algebraMap W.CoordinateRing W.FunctionField b := by
        rintro ⟨a, b, hb_eval, hfab⟩
        have hb0 : b ≠ 0 := fun h0 => hb_eval (by simp [h0])
        have hbm : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_div] at hfab; exact hnonneg.1 hfab
        have ham : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha0
        have hord := ordAt_div W hΔ (.some x y h) ham hbm
        rw [← hfab, ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ,
          (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h hb0).mpr hb_eval, sub_zero] at hord
        have := ordCoord_some_nonneg W h a
        omega
      have hno' : ¬ ∃ a b : (W.map ι).CoordinateRing, evalCoord (W.map ι) (ι x) (ι y) h'.1 b ≠ 0 ∧
          functionFieldMap W ι f =
            algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField a /
            algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField b := by
        rintro ⟨a, b, hb_eval, hfab⟩
        have hb0 : b ≠ 0 := fun h0 => hb_eval (by simp [h0])
        have hbm : algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (W.map ι).CoordinateRing
            (W.map ι).FunctionField)).mpr hb0
        have hf' : functionFieldMap W ι f ≠ 0 :=
          (map_ne_zero_iff _ (functionFieldMap_injective W ι)).mpr hnonneg.1
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_div] at hfab; exact hf' hfab
        have ham : algebraMap (W.map ι).CoordinateRing (W.map ι).FunctionField a ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (W.map ι).CoordinateRing
            (W.map ι).FunctionField)).mpr ha0
        have hord := ordAt_div (W.map ι) hΔ' (.some (ι x) (ι y) h') ham hbm
        rw [← hfab, ordAt_algebraMap (W.map ι) hΔ', ordAt_algebraMap (W.map ι) hΔ',
          (ordCoord_some_eq_zero_iff_evalCoord_ne_zero (W.map ι) hΔ' h' hb0).mpr hb_eval,
          sub_zero] at hord
        have := ordCoord_some_nonneg (W.map ι) h' a
        change ordAt (W.map ι) (.some (ι x) (ι y) h') (functionFieldMap W ι f) < 0 at hneg'
        omega
      simp only [pointMap_some, evalAt, hno, hno', ↓reduceDIte, map_zero]

lemma evalDiv_functionFieldMap [DecidableEq K] [DecidableEq L] (hΔ : W.Δ ≠ 0)
    (f : W.FunctionField) (D : W.Point →₀ ℤ) :
    evalDiv (W.map ι) (functionFieldMap W ι f) (D.mapDomain (pointMap W ι)) =
      ι (evalDiv W f D) := by
  unfold evalDiv
  rw [Finsupp.prod_mapDomain_index_inj (pointMap_injective W ι), Finsupp.prod, Finsupp.prod,
    map_prod]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [evalAt_functionFieldMap W ι hΔ P f, map_zpow₀]

end FieldMapEval

section FinsetProdAndTransport

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordAt_finset_prod {α : Type*} (hΔ : W.Δ ≠ 0) (P : W.Point) (s : Finset α)
    (f : α → W.FunctionField) (hne : ∀ i ∈ s, f i ≠ 0) :
    ordAt W P (∏ i ∈ s, f i) = ∑ i ∈ s, ordAt W P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ordAt_one W hΔ P]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ordAt_mul W hΔ P (hne a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hne i (Finset.mem_insert_of_mem hi)]

lemma evalAt_finset_prod {α : Type*} (hΔ : W.Δ ≠ 0) (P : W.Point) (s : Finset α)
    (f : α → W.FunctionField) (hne : ∀ i ∈ s, f i ≠ 0)
    (hord : ∀ i ∈ s, ordAt W P (f i) = 0) :
    evalAt W P (∏ i ∈ s, f i) = ∏ i ∈ s, evalAt W P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [evalAt_one W hΔ P]
  | insert a s ha ih =>
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hprod_ord : ordAt W P (∏ i ∈ s, f i) = 0 := by
      rw [ordAt_finset_prod W hΔ P s f (fun i hi => hne i (Finset.mem_insert_of_mem hi))]
      exact Finset.sum_eq_zero fun i hi => hord i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalAt_mul W hΔ P (Or.inr (hord a (Finset.mem_insert_self a s)).ge) (Or.inr hprod_ord.ge),
      ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))
        (fun i hi => hord i (Finset.mem_insert_of_mem hi))]

lemma point_heq_of_curve_eq {W₁ W₂ : WeierstrassCurve.Affine K} (hW : W₁ = W₂)
    (P₁ : W₁.Point) (P₂ : W₂.Point)
    (h : (P₁ = 0 ∧ P₂ = 0) ∨ (∃ x y h₁ h₂, P₁ = .some x y h₁ ∧ P₂ = .some x y h₂)) :
    HEq P₁ P₂ := by
  subst hW
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, h₁, h₂, rfl, rfl⟩
  · exact HEq.rfl
  · exact HEq.rfl

lemma evalAt_millerFunInt_of_curve_eq [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve.Affine K} (hW : W₁ = W₂)
    (u : ℤ) (Q₁ P₁ : W₁.Point) (Q₂ P₂ : W₂.Point)
    (hQ : HEq Q₁ Q₂) (hP : HEq P₁ P₂) :
    evalAt W₁ P₁ (millerFunInt W₁ u Q₁) = evalAt W₂ P₂ (millerFunInt W₂ u Q₂) := by
  subst hW
  cases eq_of_heq hQ
  cases eq_of_heq hP
  rfl

end FinsetProdAndTransport

end EcPairingsMiller

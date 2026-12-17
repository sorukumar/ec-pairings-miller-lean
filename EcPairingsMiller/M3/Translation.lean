/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.Dedekind
public import EcPairingsMiller.M1.Valuations
public import EcPairingsMiller.M1.PrincipalDivisors
public import EcPairingsMiller.M1.LineDivisors
public import EcPairingsMiller.M2.EvalAt
public import EcPairingsMiller.M3.MillerDivisors
public import EcPairingsMiller.M3.WeilBasic
import Mathlib.Tactic

/-!
# Generic Point, Point Pullbacks, and Translation Automorphisms on `W.FunctionField`

Constructs on `W.FunctionField` (over `[IsAlgClosed K]`, `W.Δ ≠ 0`):
- The generic point `genericPoint W hΔ : (W.baseChange W.FunctionField).Point` with coordinates
  `(xGen W, yGen W)` and lifting of affine points to `K`-algebra homs `W.FunctionField →ₐ[K] W.FunctionField`.
- Translation automorphisms `transAut W hΔ Q : W.FunctionField ≃ₐ[K] W.FunctionField` with:
  - `ordAt W R (transAut W hΔ Q f) = ordAt W (R + Q) f`
  - `evalAt W R (transAut W hΔ Q f) = evalAt W (R + Q) f` (for `0 ≤ ordAt W (R + Q) f`).
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section GenericPointAndLift

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- Generic `X`-coordinate in `W.FunctionField`. -/
noncomputable def xGen : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))

/-- Generic `Y`-coordinate in `W.FunctionField`. -/
noncomputable def yGen : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)

lemma mk_C_X_ne_zero : CoordinateRing.mk W (C X) ≠ 0 := by
  intro h
  have h0 : (X : K[X]) • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
    rw [zero_smul, add_zero, CoordinateRing.smul, mul_one]; exact h
  exact Polynomial.X_ne_zero (CoordinateRing.smul_basis_eq_zero h0).1

lemma mk_Y_ne_zero : CoordinateRing.mk W Y ≠ 0 := by
  intro h
  have h0 : (0 : K[X]) • (1 : W.CoordinateRing) + (1 : K[X]) • CoordinateRing.mk W Y = 0 := by
    rw [zero_smul, zero_add, one_smul]; exact h
  exact one_ne_zero (CoordinateRing.smul_basis_eq_zero h0).2

lemma xGen_ne_zero : xGen W ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
    (mk_C_X_ne_zero W)

lemma yGen_ne_zero : yGen W ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
    (mk_Y_ne_zero W)

lemma ordAt_zero_xGen (hΔ : W.Δ ≠ 0) : ordAt W 0 (xGen W) = -2 := by
  rw [xGen, ordAt_algebraMap W hΔ, ordCoord_zero_eq W (mk_C_X_ne_zero W)]
  have h : CoordinateRing.mk W (C X) = (X : K[X]) • (1 : W.CoordinateRing) +
      (0 : K[X]) • CoordinateRing.mk W Y := by
    rw [zero_smul, add_zero, CoordinateRing.smul, mul_one]
  rw [h, natDegree_norm_smul_basis]
  simp

lemma ordAt_zero_yGen (hΔ : W.Δ ≠ 0) : ordAt W 0 (yGen W) = -3 := by
  rw [yGen, ordAt_algebraMap W hΔ, ordCoord_zero_eq W (mk_Y_ne_zero W)]
  have h : CoordinateRing.mk W Y = (0 : K[X]) • (1 : W.CoordinateRing) +
      (1 : K[X]) • CoordinateRing.mk W Y := by
    rw [zero_smul, zero_add, one_smul]
  rw [h, natDegree_norm_smul_basis]
  simp

lemma xGen_ne_const (hΔ : W.Δ ≠ 0) (c : K) :
    xGen W ≠ algebraMap K W.FunctionField c := by
  intro h
  have h1 := ordAt_zero_xGen W hΔ
  rw [h, ordAt_algebraMap_K W hΔ 0 c] at h1
  omega

lemma equation_xGen_yGen :
    (W.baseChange W.FunctionField).Equation (xGen W) (yGen W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have hpoly : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  have hmap := congrArg (algebraMap W.CoordinateRing W.FunctionField) hpoly
  rw [map_zero] at hmap
  dsimp only [WeierstrassCurve.Affine.polynomial] at hmap
  simp only [map_add, map_sub, map_mul, map_pow] at hmap
  have hC : ∀ c : K, algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
      algebraMap K W.FunctionField c := fun c =>
    (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField c).symm
  change yGen W ^ 2 + algebraMap K W.FunctionField W.a₁ * xGen W * yGen W +
      algebraMap K W.FunctionField W.a₃ * yGen W =
    xGen W ^ 3 + algebraMap K W.FunctionField W.a₂ * xGen W ^ 2 +
      algebraMap K W.FunctionField W.a₄ * xGen W + algebraMap K W.FunctionField W.a₆
  simp only [xGen, yGen] at hmap ⊢
  simp only [hC] at hmap
  linear_combination hmap

lemma baseChange_Δ_ne_zero (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.FunctionField).Δ ≠ 0 := by
  change (W.map (algebraMap K W.FunctionField)).Δ ≠ 0
  rw [W.map_Δ]
  exact (map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hΔ

lemma nonsingular_xGen_yGen (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.FunctionField).Nonsingular (xGen W) (yGen W) :=
  ((W.baseChange W.FunctionField).equation_iff_nonsingular_of_Δ_ne_zero
    (baseChange_Δ_ne_zero W hΔ)).mp (equation_xGen_yGen W)

/-- The generic point `(X, Y)` on `W.baseChange W.FunctionField`. -/
noncomputable def genericPoint (hΔ : W.Δ ≠ 0) : (W.baseChange W.FunctionField).Point :=
  Point.some (xGen W) (yGen W) (nonsingular_xGen_yGen W hΔ)

/-- Lift of a `K`-rational point `Q : W.Point` to `(W.baseChange W.FunctionField).Point`. -/
noncomputable def ptLift [DecidableEq K] : W.Point →+ (W.baseChange W.FunctionField).Point :=
  pointMap W (algebraMap K W.FunctionField)

lemma ptLift_zero [DecidableEq K] : ptLift W 0 = 0 := rfl

lemma ptLift_some [DecidableEq K] {x y : K} (h : W.Nonsingular x y) :
    ptLift W (.some x y h) =
      .some (algebraMap K W.FunctionField x) (algebraMap K W.FunctionField y)
        ((W.map_nonsingular (algebraMap K W.FunctionField).injective x y).mpr h) := rfl

lemma ptLift_injective [DecidableEq K] : Function.Injective (ptLift W) :=
  pointMap_injective W (algebraMap K W.FunctionField)

/-- Over an algebraically closed field `K`, any element of `W.FunctionField` outside `K` is
transcendental over `K`. -/
lemma aeval_eq_zero_imp [IsAlgClosed K] {u : W.FunctionField}
    (htrans : ∀ c : K, u ≠ algebraMap K W.FunctionField c) (p : K[X])
    (hp : Polynomial.aeval u p = 0) : p = 0 := by
  suffices ∀ d : ℕ, ∀ p : K[X], p.natDegree = d → Polynomial.aeval u p = 0 → p = 0 from
    this _ p rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hnd hp0
    by_cases hpz : p = 0
    · exact hpz
    by_cases hd0 : d = 0
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      rw [hpC, aeval_C] at hp0
      have hc0 : p.coeff 0 = 0 := (algebraMap K W.FunctionField).injective (by simpa using hp0)
      rw [hpC, hc0, map_zero]
    · have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hpz]
        intro h0
        have : p.natDegree = 0 := by exact_mod_cast h0
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
      have hq_ne : q ≠ 0 := fun h0 => hpz (by rw [hq, h0, mul_zero])
      have hq_lt : q.natDegree < d := by
        rw [← hnd, hq, natDegree_mul (monic_X_sub_C r).ne_zero hq_ne, natDegree_X_sub_C]
        omega
      rw [hq, map_mul, map_sub, aeval_X, aeval_C] at hp0
      have hsub_ne : u - algebraMap K W.FunctionField r ≠ 0 := sub_ne_zero.mpr (htrans r)
      have hq0 : Polynomial.aeval u q = 0 := (mul_eq_zero.mp hp0).resolve_left hsub_ne
      exact absurd (ih _ hq_lt q rfl hq0) hq_ne

lemma coordHomOfPoint_root (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA) :
    W.polynomial.eval₂ (Polynomial.aeval xA).toRingHom yA = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at hEq
  change yA ^ 2 + algebraMap K W.FunctionField W.a₁ * xA * yA +
      algebraMap K W.FunctionField W.a₃ * yA =
    xA ^ 3 + algebraMap K W.FunctionField W.a₂ * xA ^ 2 +
      algebraMap K W.FunctionField W.a₄ * xA + algebraMap K W.FunctionField W.a₆ at hEq
  dsimp only [WeierstrassCurve.Affine.polynomial]
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, aeval_C, aeval_X]
  linear_combination hEq

/-- `K`-algebra hom `W.CoordinateRing →ₐ[K] W.FunctionField` evaluating `(X, Y)` at `(xA, yA)`. -/
noncomputable def coordHomOfPoint (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA) :
    W.CoordinateRing →ₐ[K] W.FunctionField :=
  { AdjoinRoot.lift (Polynomial.aeval xA).toRingHom yA (coordHomOfPoint_root W xA yA hEq) with
    commutes' := fun c => by
      change AdjoinRoot.lift (Polynomial.aeval xA).toRingHom yA (coordHomOfPoint_root W xA yA hEq)
        (AdjoinRoot.mk W.polynomial (C (C c))) = _
      rw [AdjoinRoot.lift_mk]
      simp }

lemma coordHomOfPoint_mk_C (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA) (p : K[X]) :
    coordHomOfPoint W xA yA hEq (CoordinateRing.mk W (C p)) = Polynomial.aeval xA p := by
  change AdjoinRoot.lift (Polynomial.aeval xA).toRingHom yA (coordHomOfPoint_root W xA yA hEq)
    (AdjoinRoot.mk W.polynomial (C p)) = _
  rw [AdjoinRoot.lift_mk]
  simp

lemma coordHomOfPoint_mk_Y (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA) :
    coordHomOfPoint W xA yA hEq (CoordinateRing.mk W Y) = yA := by
  change AdjoinRoot.lift (Polynomial.aeval xA).toRingHom yA (coordHomOfPoint_root W xA yA hEq)
    (AdjoinRoot.mk W.polynomial Y) = _
  rw [AdjoinRoot.lift_mk]
  simp

lemma coordHomOfPoint_injective [IsAlgClosed K] (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA)
    (htrans : ∀ c : K, xA ≠ algebraMap K W.FunctionField c) :
    Function.Injective (coordHomOfPoint W xA yA hEq) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  have hnorm := coordinateRing_conjugate_mul_eq_norm W p q
  have hmk : CoordinateRing.mk W (C (Algebra.norm K[X]
      (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y))) =
      Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) • (1 : W.CoordinateRing) := by
    conv_rhs => rw [CoordinateRing.smul, mul_one]
  have hzero : coordHomOfPoint W xA yA hEq
      (CoordinateRing.mk W (C (Algebra.norm K[X]
        (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)))) = 0 := by
    rw [hmk, ← hnorm, map_mul, hr, zero_mul]
  rw [coordHomOfPoint_mk_C] at hzero
  have hnorm0 := aeval_eq_zero_imp W htrans _ hzero
  by_contra hne
  exact ((norm_ne_zero_iff W _).mpr hne) hnorm0

/-- Lift `(xA, yA)` on `W.baseChange W.FunctionField` (with `xA ∉ K`) to a `K`-algebra
endomorphism `W.FunctionField →ₐ[K] W.FunctionField`. -/
noncomputable def algHomOfPoint [IsAlgClosed K] (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA)
    (htrans : ∀ c : K, xA ≠ algebraMap K W.FunctionField c) :
    W.FunctionField →ₐ[K] W.FunctionField :=
  { IsFractionRing.lift (g := (coordHomOfPoint W xA yA hEq).toRingHom)
      (coordHomOfPoint_injective W xA yA hEq htrans) with
    commutes' := fun c => by
      have hc : algebraMap K W.FunctionField c =
          algebraMap W.CoordinateRing W.FunctionField (algebraMap K W.CoordinateRing c) :=
        IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField c
      change IsFractionRing.lift (g := (coordHomOfPoint W xA yA hEq).toRingHom)
        (coordHomOfPoint_injective W xA yA hEq htrans) (algebraMap K W.FunctionField c) = _
      rw [hc, IsFractionRing.lift_algebraMap]
      exact (coordHomOfPoint W xA yA hEq).commutes c }

lemma algHomOfPoint_algebraMap [IsAlgClosed K] (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA)
    (htrans : ∀ c : K, xA ≠ algebraMap K W.FunctionField c) (r : W.CoordinateRing) :
    algHomOfPoint W xA yA hEq htrans (algebraMap W.CoordinateRing W.FunctionField r) =
      coordHomOfPoint W xA yA hEq r :=
  IsFractionRing.lift_algebraMap (coordHomOfPoint_injective W xA yA hEq htrans) r

lemma algHomOfPoint_xGen [IsAlgClosed K] (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA)
    (htrans : ∀ c : K, xA ≠ algebraMap K W.FunctionField c) :
    algHomOfPoint W xA yA hEq htrans (xGen W) = xA := by
  rw [xGen, algHomOfPoint_algebraMap, coordHomOfPoint_mk_C, aeval_X]

lemma algHomOfPoint_yGen [IsAlgClosed K] (xA yA : W.FunctionField)
    (hEq : (W.baseChange W.FunctionField).Equation xA yA)
    (htrans : ∀ c : K, xA ≠ algebraMap K W.FunctionField c) :
    algHomOfPoint W xA yA hEq htrans (yGen W) = yA := by
  rw [yGen, algHomOfPoint_algebraMap, coordHomOfPoint_mk_Y]

/-- Any two `K`-algebra endomorphisms of `W.FunctionField` agreeing on `xGen W` and `yGen W`
are equal. -/
lemma algHom_ext_gen {φ₁ φ₂ : W.FunctionField →ₐ[K] W.FunctionField}
    (hx : φ₁ (xGen W) = φ₂ (xGen W)) (hy : φ₁ (yGen W) = φ₂ (yGen W)) :
    φ₁ = φ₂ := by
  have hmkC : ∀ p : K[X],
      φ₁ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) =
        φ₂ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, ihp, ihq]
    | monomial n c =>
      have hmon : CoordinateRing.mk W (C (monomial n c)) =
          algebraMap K W.CoordinateRing c * (CoordinateRing.mk W (C X)) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
        rfl
      rw [hmon, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField c,
        φ₁.commutes, φ₂.commutes]
      change algebraMap K W.FunctionField c * (φ₁ (xGen W)) ^ n =
        algebraMap K W.FunctionField c * (φ₂ (xGen W)) ^ n
      rw [hx]
  have hcoord : ∀ r : W.CoordinateRing,
      φ₁ (algebraMap W.CoordinateRing W.FunctionField r) =
        φ₂ (algebraMap W.CoordinateRing W.FunctionField r) := by
    intro r
    rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
    simp only [CoordinateRing.smul, mul_one, map_add, map_mul]
    rw [hmkC p, hmkC q]
    change _ + _ * φ₁ (yGen W) = _ + _ * φ₂ (yGen W)
    rw [hy]
  refine AlgHom.ext fun f => ?_
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hf : f = algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b := eq_div_of_mul_eq hb0 hab
  rw [hf, map_div₀, map_div₀, hcoord a, hcoord b]

/-- Action of a `K`-algebra hom `φ : W.FunctionField →ₐ[K] W.FunctionField` on
`(W.baseChange W.FunctionField).Point`. -/
noncomputable def pointMapFF (φ : W.FunctionField →ₐ[K] W.FunctionField) :
    (W.baseChange W.FunctionField).Point →+ (W.baseChange W.FunctionField).Point :=
  Point.map (W' := W) φ

lemma pointMapFF_some (φ : W.FunctionField →ₐ[K] W.FunctionField)
    {x y : W.FunctionField} (h : (W.baseChange W.FunctionField).Nonsingular x y) :
    pointMapFF W φ (.some x y h) =
      .some (φ x) (φ y) ((W.baseChange_nonsingular φ.injective x y).mpr h) := rfl

lemma pointMapFF_ptLift [DecidableEq K] (φ : W.FunctionField →ₐ[K] W.FunctionField)
    (Q : W.Point) :
    pointMapFF W φ (ptLift W Q) = ptLift W Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    change Point.some (φ (algebraMap K W.FunctionField x)) (φ (algebraMap K W.FunctionField y)) _ =
      Point.some (algebraMap K W.FunctionField x) (algebraMap K W.FunctionField y) _
    simp only [φ.commutes]

lemma pointMapFF_comp (φ₁ φ₂ : W.FunctionField →ₐ[K] W.FunctionField)
    (P : (W.baseChange W.FunctionField).Point) :
    pointMapFF W (φ₁.comp φ₂) P = pointMapFF W φ₁ (pointMapFF W φ₂ P) := by
  cases P <;> rfl

lemma algHom_ext_genericPoint (hΔ : W.Δ ≠ 0)
    {φ₁ φ₂ : W.FunctionField →ₐ[K] W.FunctionField}
    (h : pointMapFF W φ₁ (genericPoint W hΔ) = pointMapFF W φ₂ (genericPoint W hΔ)) :
    φ₁ = φ₂ := by
  simp only [genericPoint, pointMapFF_some, Point.some.injEq] at h
  exact algHom_ext_gen W h.1 h.2

end GenericPointAndLift

section TranslationAutomorphisms

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K)

private lemma exists_y_const_of_x_const {xA yA : W.FunctionField} {c : K}
    (hEq : (W.baseChange W.FunctionField).Equation xA yA)
    (hx : xA = algebraMap K W.FunctionField c) :
    ∃ d : K, yA = algebraMap K W.FunctionField d ∧ W.Equation c d := by
  let p : K[X] := X ^ 2 + C (W.a₁ * c + W.a₃) * X -
    C (c ^ 3 + W.a₂ * c ^ 2 + W.a₄ * c + W.a₆)
  have hp_eval : Polynomial.aeval yA p = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at hEq
    change yA ^ 2 + algebraMap K W.FunctionField W.a₁ * xA * yA +
        algebraMap K W.FunctionField W.a₃ * yA =
      xA ^ 3 + algebraMap K W.FunctionField W.a₂ * xA ^ 2 +
        algebraMap K W.FunctionField W.a₄ * xA + algebraMap K W.FunctionField W.a₆ at hEq
    simp only [p, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    rw [hx] at hEq
    linear_combination hEq
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : K[X] => q.coeff 2) h0
    have h2 : p.coeff 2 = 1 := by
      simp only [p, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [h2, coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hmem : ∃ d : K, yA = algebraMap K W.FunctionField d := by
    by_contra hnot
    push Not at hnot
    exact hp_ne (aeval_eq_zero_imp W hnot p hp_eval)
  obtain ⟨d, hd⟩ := hmem
  refine ⟨d, hd, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff] at hEq ⊢
  change yA ^ 2 + algebraMap K W.FunctionField W.a₁ * xA * yA +
      algebraMap K W.FunctionField W.a₃ * yA =
    xA ^ 3 + algebraMap K W.FunctionField W.a₂ * xA ^ 2 +
      algebraMap K W.FunctionField W.a₄ * xA + algebraMap K W.FunctionField W.a₆ at hEq
  rw [hx, hd] at hEq
  apply (algebraMap K W.FunctionField).injective
  simpa only [map_add, map_mul, map_pow] using hEq

variable [DecidableEq K]

lemma genericPoint_add_ptLift_spec (hΔ : W.Δ ≠ 0) (Q : W.Point) :
    ∃ (xA yA : W.FunctionField) (hA : (W.baseChange W.FunctionField).Nonsingular xA yA),
      genericPoint W hΔ + ptLift W Q = Point.some xA yA hA ∧
      (∀ c : K, xA ≠ algebraMap K W.FunctionField c) := by
  cases hsum : genericPoint W hΔ + ptLift W Q with
  | zero =>
    have hG : genericPoint W hΔ = ptLift W (-Q) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hsum
    cases hQ : -Q with
    | zero =>
      rw [hQ] at hG
      change genericPoint W hΔ = ptLift W 0 at hG
      rw [ptLift_zero] at hG
      exact absurd hG (Point.some_ne_zero _)
    | some x y h =>
      rw [hQ, ptLift_some] at hG
      exact absurd (Point.some.inj hG).1 (xGen_ne_const W hΔ x)
  | some xA yA hA =>
    refine ⟨xA, yA, hA, rfl, ?_⟩
    intro c hc
    obtain ⟨d, hd, hcd⟩ := exists_y_const_of_x_const W hA.1 hc
    have hns : W.Nonsingular c d := (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hcd
    have heq : genericPoint W hΔ + ptLift W Q = ptLift W (.some c d hns) := by
      rw [hsum, ptLift_some]
      simp [hc, hd]
    have hG : genericPoint W hΔ = ptLift W (.some c d hns - Q) := by
      rw [map_sub]
      exact eq_sub_of_add_eq heq
    cases hR : Point.some c d hns - Q with
    | zero =>
      rw [hR] at hG
      change genericPoint W hΔ = ptLift W 0 at hG
      rw [ptLift_zero] at hG
      exact absurd hG (Point.some_ne_zero _)
    | some xR yR hRns =>
      rw [hR, ptLift_some] at hG
      exact absurd (Point.some.inj hG).1 (xGen_ne_const W hΔ xR)

/-- Translation endomorphism `τ_Q^* : W.FunctionField →ₐ[K] W.FunctionField` sending `G ↦ G + Q`. -/
noncomputable def transHom (hΔ : W.Δ ≠ 0) (Q : W.Point) :
    W.FunctionField →ₐ[K] W.FunctionField :=
  let spec := genericPoint_add_ptLift_spec W hΔ Q
  algHomOfPoint W (Classical.choose spec) (Classical.choose (Classical.choose_spec spec))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec spec))).1
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec))).2

lemma pointMapFF_transHom_genericPoint (hΔ : W.Δ ≠ 0) (Q : W.Point) :
    pointMapFF W (transHom W hΔ Q) (genericPoint W hΔ) = genericPoint W hΔ + ptLift W Q := by
  set spec := genericPoint_add_ptLift_spec W hΔ Q
  set xA := Classical.choose spec
  set yA := Classical.choose (Classical.choose_spec spec)
  set hA := Classical.choose (Classical.choose_spec (Classical.choose_spec spec))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec))
  have h1 : pointMapFF W (algHomOfPoint W xA yA hA.1 hspec.2) (genericPoint W hΔ) =
      Point.some xA yA hA := by
    change Point.some (algHomOfPoint W xA yA hA.1 hspec.2 (xGen W))
      (algHomOfPoint W xA yA hA.1 hspec.2 (yGen W)) _ = Point.some xA yA hA
    simp only [algHomOfPoint_xGen, algHomOfPoint_yGen]
  exact h1.trans hspec.1.symm

lemma transHom_zero (hΔ : W.Δ ≠ 0) :
    transHom W hΔ 0 = AlgHom.id K W.FunctionField := by
  apply algHom_ext_genericPoint W hΔ
  rw [pointMapFF_transHom_genericPoint, ptLift_zero, add_zero]
  rfl

lemma transHom_comp (hΔ : W.Δ ≠ 0) (Q₁ Q₂ : W.Point) :
    (transHom W hΔ Q₁).comp (transHom W hΔ Q₂) = transHom W hΔ (Q₁ + Q₂) := by
  apply algHom_ext_genericPoint W hΔ
  rw [pointMapFF_comp, pointMapFF_transHom_genericPoint, map_add,
    pointMapFF_transHom_genericPoint, pointMapFF_ptLift,
    pointMapFF_transHom_genericPoint, map_add, add_assoc]

/-- Translation `K`-algebra automorphism `τ_Q^* : W.FunctionField ≃ₐ[K] W.FunctionField`. -/
noncomputable def transAut (hΔ : W.Δ ≠ 0) (Q : W.Point) :
    W.FunctionField ≃ₐ[K] W.FunctionField :=
  AlgEquiv.ofAlgHom (transHom W hΔ Q) (transHom W hΔ (-Q))
    (by rw [transHom_comp, add_neg_cancel, transHom_zero])
    (by rw [transHom_comp, neg_add_cancel, transHom_zero])

lemma transAut_apply (hΔ : W.Δ ≠ 0) (Q : W.Point) (f : W.FunctionField) :
    transAut W hΔ Q f = transHom W hΔ Q f := rfl

lemma transAut_zero (hΔ : W.Δ ≠ 0) (f : W.FunctionField) :
    transAut W hΔ 0 f = f := by
  rw [transAut_apply, transHom_zero]; rfl

lemma transAut_add (hΔ : W.Δ ≠ 0) (Q₁ Q₂ : W.Point) (f : W.FunctionField) :
    transAut W hΔ (Q₁ + Q₂) f = transAut W hΔ Q₁ (transAut W hΔ Q₂ f) := by
  change transHom W hΔ (Q₁ + Q₂) f = ((transHom W hΔ Q₁).comp (transHom W hΔ Q₂)) f
  rw [transHom_comp]

lemma transAut_injective (hΔ : W.Δ ≠ 0) : Function.Injective (transAut W hΔ) := by
  intro Q₁ Q₂ h
  have hhom : transHom W hΔ Q₁ = transHom W hΔ Q₂ :=
    AlgHom.ext fun f => congrArg (fun e => e f) h
  have hpt : genericPoint W hΔ + ptLift W Q₁ = genericPoint W hΔ + ptLift W Q₂ := by
    rw [← pointMapFF_transHom_genericPoint, ← pointMapFF_transHom_genericPoint, hhom]
  exact ptLift_injective W (add_left_cancel hpt)

end TranslationAutomorphisms

section ValuationHelpersAtZero

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordAt_zero_ge_of_add {f g : W.FunctionField} {m : ℤ} (hΔ : W.Δ ≠ 0)
    (hf : f = 0 ∨ m ≤ ordAt W 0 f) (hg : g = 0 ∨ m ≤ ordAt W 0 g) :
    f + g = 0 ∨ m ≤ ordAt W 0 (f + g) := by
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  refine Or.inr ?_
  by_cases hf0 : f = 0
  · subst hf0; rw [zero_add] at hfg ⊢; exact hg.resolve_left hfg
  by_cases hg0 : g = 0
  · subst hg0; rw [add_zero] at hfg ⊢; exact hf.resolve_left hfg
  exact (le_min (hf.resolve_left hf0) (hg.resolve_left hg0)).trans
    (ordAt_add_min W hΔ 0 hf0 hg0 hfg)

lemma ordAt_zero_ge_of_sub {f g : W.FunctionField} {m : ℤ} (hΔ : W.Δ ≠ 0)
    (hf : f = 0 ∨ m ≤ ordAt W 0 f) (hg : g = 0 ∨ m ≤ ordAt W 0 g) :
    f - g = 0 ∨ m ≤ ordAt W 0 (f - g) := by
  rw [sub_eq_add_neg]
  apply ordAt_zero_ge_of_add W hΔ hf
  rcases hg with rfl | hg
  · exact Or.inl neg_zero
  · exact Or.inr (by rwa [ordAt_neg W hΔ 0])

lemma ordAt_zero_ge_of_mul {f g : W.FunctionField} {m₁ m₂ : ℤ} (hΔ : W.Δ ≠ 0)
    (hf : f = 0 ∨ m₁ ≤ ordAt W 0 f) (hg : g = 0 ∨ m₂ ≤ ordAt W 0 g) :
    f * g = 0 ∨ m₁ + m₂ ≤ ordAt W 0 (f * g) := by
  by_cases hfg : f * g = 0
  · exact Or.inl hfg
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg
  rw [ordAt_mul W hΔ 0 hf0 hg0]
  exact Or.inr (add_le_add (hf.resolve_left hf0) (hg.resolve_left hg0))

lemma ordAt_zero_const_ge (hΔ : W.Δ ≠ 0) (c : K) :
    algebraMap K W.FunctionField c = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (algebraMap K W.FunctionField c) := by
  rw [ordAt_algebraMap_K W hΔ 0 c]
  exact Or.inr le_rfl

lemma ordAt_zero_add_eq_left_or {f g : W.FunctionField} {m : ℤ} (hΔ : W.Δ ≠ 0)
    (hf : f ≠ 0) (hfm : ordAt W 0 f = m) (hg : g = 0 ∨ m < ordAt W 0 g) :
    f + g ≠ 0 ∧ ordAt W 0 (f + g) = m := by
  rcases hg with rfl | hgt
  · simpa [hfm] using hf
  by_cases hg0 : g = 0
  · subst hg0; simpa [hfm] using hf
  have hlt : ordAt W 0 f < ordAt W 0 g := hfm.symm ▸ hgt
  have hne : f + g ≠ 0 := by
    intro h0
    have hge : g = -f := eq_neg_of_add_eq_zero_right h0
    rw [hge, ordAt_neg W hΔ 0] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hne, (ordAt_add_eq_left_of_lt W hΔ 0 hf hg0 hlt).2.trans hfm⟩

end ValuationHelpersAtZero

section TranslationValuationCompat

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

omit [IsAlgClosed K] in
/-- Valuation of `YClass W (C y)` at a 2-torsion point `(x, y)` with `y = W.negY x y` is `1`. -/
lemma ordAt_some_YClass_eq_one_of_negY_eq (hΔ : W.Δ ≠ 0) {x y : K}
    (h : W.Nonsingular x y) (hy : y = W.negY x y) :
    ordAt W (.some x y h) (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C y))) = 1 := by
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
      rw [WeierstrassCurve.Affine.negY]
      dsimp only [WeierstrassCurve.Affine.polynomial]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg]
      linear_combination -heq0
    rwa [← hy] at hRel0
  have hWY : 2 * y + W.a₁ * x + W.a₃ = 0 := by
    rw [WeierstrassCurve.Affine.negY] at hy
    linear_combination hy
  have hWX : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 := by
    rcases ((WeierstrassCurve.Affine.nonsingular_iff' ..).mp h).right with hX | hY
    · exact hX
    · exact absurd hWY hY
  have hu_eval : evalCoord W x y h.1 u ≠ 0 := by
    have hev : evalCoord W x y h.1 u = -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) := by
      simp only [u, uPoly, map_sub, map_mul, evalCoord_mk_C, evalCoord_mk_Y,
        eval_add, eval_mul, eval_pow, eval_X, eval_C]
      ring
    rw [hev]
    exact neg_ne_zero.mpr hWX
  have hu_ne : u ≠ 0 := fun h0 => hu_eval (by rw [h0, map_zero])
  have hord_u : ordAt W (.some x y h) (algebraMap W.CoordinateRing W.FunctionField u) = 0 := by
    rw [ordAt_algebraMap W hΔ]
    exact (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h hu_ne).mpr hu_eval
  have hY_ne : CoordinateRing.YClass W (C y) ≠ 0 := by
    intro h0
    have hX0 : CoordinateRing.XClass W x * u = 0 := by rw [← hRel, h0, zero_mul]
    exact mul_ne_zero (CoordinateRing.XClass_ne_zero x) hu_ne hX0
  have hX_ord : ordAt W (.some x y h)
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)) = 2 := by
    have hdiv := principalDivisor_vertFun W hΔ (.some x y h)
    have hneg : -(Point.some x y h) = Point.some x y h := by
      rw [Point.neg_some, Point.some.injEq]
      exact ⟨rfl, hy.symm⟩
    have hord := congrArg (fun D : W.Point →₀ ℤ => D (.some x y h)) hdiv
    rw [principalDivisor_apply W hΔ, hneg] at hord
    simpa [vertFun, Finsupp.single_apply, Point.some_ne_zero] using hord
  have hY_m : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C y)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hY_ne
  have hX_m : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      (CoordinateRing.XClass_ne_zero x)
  have hu_m : algebraMap W.CoordinateRing W.FunctionField u ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hu_ne
  have hord_eq : ordAt W (.some x y h)
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C y)) *
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C y))) =
      ordAt W (.some x y h)
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x) *
          algebraMap W.CoordinateRing W.FunctionField u) := by
    rw [← map_mul, ← map_mul, hRel]
  rw [ordAt_mul W hΔ _ hY_m hY_m, ordAt_mul W hΔ _ hX_m hu_m, hX_ord, hord_u] at hord_eq
  omega

/-- Local expansion of `τ_Q^*(xGen) - xQ` and `τ_Q^*(yGen) - yQ` at infinity `0`. -/
lemma transAut_xGen_yGen_ordAt_zero (hΔ : W.Δ ≠ 0) {xQ yQ : K} (hQ : W.Nonsingular xQ yQ) :
    let Q : W.Point := .some xQ yQ hQ
    let dx := transAut W hΔ Q (xGen W) - algebraMap K W.FunctionField xQ
    let dy := transAut W hΔ Q (yGen W) - algebraMap K W.FunctionField yQ
    (dx = 0 ∨ 1 ≤ ordAt W 0 dx) ∧
    (dy = 0 ∨ 1 ≤ ordAt W 0 dy) ∧
    (yQ ≠ W.negY xQ yQ → dx ≠ 0 ∧ ordAt W 0 dx = 1) ∧
    (yQ = W.negY xQ yQ → dy ≠ 0 ∧ ordAt W 0 dy = 1) := by
  intro Q dx dy
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  set x := xGen W
  set y := yGen W
  have hx0 : x ≠ 0 := xGen_ne_zero W
  have hy0 : y ≠ 0 := yGen_ne_zero W
  have hvx : ordAt W 0 x = -2 := ordAt_zero_xGen W hΔ
  have hvy : ordAt W 0 y = -3 := ordAt_zero_yGen W hΔ
  have hne_x : x ≠ ι xQ := xGen_ne_const W hΔ xQ
  have hpt : pointMapFF W (transHom W hΔ Q) (genericPoint W hΔ) = genericPoint W hΔ + ptLift W Q :=
    pointMapFF_transHom_genericPoint W hΔ Q
  have hxy_ne : ¬ (x = ι xQ ∧ y = (W.baseChange W.FunctionField).negY (ι xQ) (ι yQ)) :=
    fun h => hne_x h.1
  have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (ι c) := ordAt_zero_const_ge W hΔ
  have hQ_ns : (W.baseChange W.FunctionField).Nonsingular (ι xQ) (ι yQ) :=
    (W.map_nonsingular (algebraMap K W.FunctionField).injective xQ yQ).mpr hQ
  have hsum : genericPoint W hΔ + ptLift W Q =
      Point.some ((W.baseChange W.FunctionField).addX x (ι xQ)
          ((W.baseChange W.FunctionField).slope x (ι xQ) y (ι yQ)))
        ((W.baseChange W.FunctionField).addY x (ι xQ) y
          ((W.baseChange W.FunctionField).slope x (ι xQ) y (ι yQ)))
        (WeierstrassCurve.Affine.nonsingular_add (nonsingular_xGen_yGen W hΔ) hQ_ns hxy_ne) := by
    change Point.some x y (nonsingular_xGen_yGen W hΔ) + Point.some (ι xQ) (ι yQ) hQ_ns = _
    rw [Point.add_some hxy_ne]
  rw [hsum] at hpt
  rw [genericPoint, pointMapFF_some] at hpt
  have hx' : transAut W hΔ Q x =
      (W.baseChange W.FunctionField).addX x (ι xQ)
        ((W.baseChange W.FunctionField).slope x (ι xQ) y (ι yQ)) :=
    (Point.some.inj hpt).1
  have hy' : transAut W hΔ Q y =
      (W.baseChange W.FunctionField).addY x (ι xQ) y
        ((W.baseChange W.FunctionField).slope x (ι xQ) y (ι yQ)) :=
    (Point.some.inj hpt).2
  set ℓ := (y - ι yQ) / (x - ι xQ)
  have hslope : (W.baseChange W.FunctionField).slope x (ι xQ) y (ι yQ) = ℓ :=
    WeierstrassCurve.Affine.slope_of_X_ne hne_x
  have hx'_eq : transAut W hΔ Q x = ℓ ^ 2 + ι W.a₁ * ℓ - ι W.a₂ - x - ι xQ := by
    rw [hx', hslope]; rfl
  have hy'_eq : transAut W hΔ Q y =
      -(ℓ * (transAut W hΔ Q x - x) + y) - ι W.a₁ * transAut W hΔ Q x - ι W.a₃ := by
    rw [hy', hx', hslope]; rfl
  set t := -x / y
  set s := -1 / y
  have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hs0 : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy0
  have hvt : ordAt W 0 t = 1 := by
    rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr hx0) hy0, ordAt_neg W hΔ 0, hvx, hvy]; norm_num
  have hvs : ordAt W 0 s = 3 := by
    rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr one_ne_zero) hy0, ordAt_neg W hΔ 0,
      ordAt_one W hΔ 0, hvy]; norm_num
  have hx_ts : x = t / s := by dsimp only [t, s]; field_simp [hy0]
  have hy_ts : y = -1 / s := by dsimp only [s]; field_simp [hy0]
  have hE_ts : s - (t ^ 3 + ι W.a₁ * t * s + ι W.a₂ * t ^ 2 * s +
      ι W.a₃ * s ^ 2 + ι W.a₄ * t * s ^ 2 + ι W.a₆ * s ^ 3) = 0 := by
    have hEq := (WeierstrassCurve.Affine.equation_iff ..).mp (equation_xGen_yGen W)
    change y ^ 2 + ι W.a₁ * x * y + ι W.a₃ * y =
      x ^ 3 + ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆ at hEq
    rw [hx_ts, hy_ts] at hEq
    field_simp [hs0] at hEq
    linear_combination hEq
  set u := t - ι xQ * s
  have hu_spec : u ≠ 0 ∧ ordAt W 0 u = 1 := by
    have hneg_xQ : -ι xQ = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (-ι xQ) := by
      rw [← map_neg]; exact hι (-xQ)
    have h2 : (-ι xQ * s) = 0 ∨ (1 : ℤ) < ordAt W 0 (-ι xQ * s) :=
      (ordAt_zero_ge_of_mul W hΔ hneg_xQ (Or.inr (le_of_eq hvs.symm))).imp id (fun h => by omega)
    have := ordAt_zero_add_eq_left_or W hΔ ht0 hvt h2
    simpa [u, sub_eq_add_neg] using this
  have hu0 : u ≠ 0 := hu_spec.1
  have hvu : ordAt W 0 u = 1 := hu_spec.2
  have hℓ_ts : ℓ = -(1 + ι yQ * s) / u := by
    dsimp only [ℓ, u]
    rw [hx_ts, hy_ts]
    field_simp [hs0, hu0]
    ring
  set cY : K := 2 * yQ + W.a₁ * xQ + W.a₃
  set cX : K := 3 * xQ ^ 2 + 2 * W.a₂ * xQ + W.a₄ - W.a₁ * yQ
  set c9 : K := yQ ^ 2 + W.a₁ * xQ * yQ - 2 * xQ ^ 3 - W.a₂ * xQ ^ 2 + W.a₆
  set num_dx := ι cY * s ^ 2 + ι cX * s ^ 2 * t + ι c9 * s ^ 3
  have hdx_eq : dx = num_dx / (s * u ^ 2) := by
    have hsu0 : s * u ^ 2 ≠ 0 := mul_ne_zero hs0 (pow_ne_zero 2 hu0)
    rw [eq_div_iff hsu0]
    dsimp only [dx, num_dx, cY, cX, c9]
    rw [hx'_eq, hℓ_ts, hx_ts]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    field_simp [hs0, hu0]
    dsimp only [u]
    linear_combination hE_ts
  have hv_den_dx : ordAt W 0 (s * u ^ 2) = 5 := by
    rw [ordAt_mul W hΔ 0 hs0 (pow_ne_zero 2 hu0), ordAt_pow W hΔ 0 hu0 2, hvs, hvu]; norm_num
  have hvs2 : ordAt W 0 (s ^ 2) = 6 := by rw [ordAt_pow W hΔ 0 hs0 2, hvs]; norm_num
  have hvs2t : ordAt W 0 (s ^ 2 * t) = 7 := by
    rw [ordAt_mul W hΔ 0 (pow_ne_zero 2 hs0) ht0, hvs2, hvt]; norm_num
  have hvs3 : ordAt W 0 (s ^ 3) = 9 := by rw [ordAt_pow W hΔ 0 hs0 3, hvs]; norm_num
  have hterm6 : ι cY * s ^ 2 = 0 ∨ (6 : ℤ) ≤ ordAt W 0 (ι cY * s ^ 2) :=
    (ordAt_zero_ge_of_mul W hΔ (hι cY) (Or.inr (le_of_eq hvs2.symm))).imp id (fun h => by omega)
  have hterm7 : ι cX * s ^ 2 * t = 0 ∨ (7 : ℤ) ≤ ordAt W 0 (ι cX * s ^ 2 * t) := by
    rw [mul_assoc]
    exact (ordAt_zero_ge_of_mul W hΔ (hι cX) (Or.inr (le_of_eq hvs2t.symm))).imp id (fun h => by omega)
  have hterm9 : ι c9 * s ^ 3 = 0 ∨ (9 : ℤ) ≤ ordAt W 0 (ι c9 * s ^ 3) :=
    (ordAt_zero_ge_of_mul W hΔ (hι c9) (Or.inr (le_of_eq hvs3.symm))).imp id (fun h => by omega)
  have hnum_dx_ge6 : num_dx = 0 ∨ (6 : ℤ) ≤ ordAt W 0 num_dx := by
    apply ordAt_zero_ge_of_add W hΔ
    · apply ordAt_zero_ge_of_add W hΔ hterm6
      exact hterm7.imp id (fun h => by omega)
    · exact hterm9.imp id (fun h => by omega)
  have hdx_ge1 : dx = 0 ∨ (1 : ℤ) ≤ ordAt W 0 dx := by
    rw [hdx_eq]
    rcases hnum_dx_ge6 with h0 | h6
    · exact Or.inl (by rw [h0, zero_div])
    · by_cases hnum0 : num_dx = 0
      · exact Or.inl (by rw [hnum0, zero_div])
      · refine Or.inr ?_
        rw [ordAt_div W hΔ 0 hnum0 (mul_ne_zero hs0 (pow_ne_zero 2 hu0)), hv_den_dx]
        omega
  have hdy_rel : dy = -(ℓ + ι W.a₁) * dx - ι cY := by
    dsimp only [dy, dx, cY]
    rw [hy'_eq]
    have hℓ_sub : ℓ * (x - ι xQ) = y - ι yQ := div_mul_cancel₀ _ (sub_ne_zero.mpr hne_x)
    simp only [map_add, map_mul, map_ofNat]
    linear_combination hℓ_sub
  have hdy_ge1 : dy = 0 ∨ (1 : ℤ) ≤ ordAt W 0 dy := by
    have hsu3 : s * u ^ 3 ≠ 0 := mul_ne_zero hs0 (pow_ne_zero 3 hu0)
    have hdy_eq : dy = ((1 + ι yQ * s - ι W.a₁ * u) * num_dx - ι cY * s * u ^ 3) / (s * u ^ 3) := by
      rw [eq_div_iff hsu3, hdy_rel, hdx_eq, hℓ_ts]
      field_simp [hs0, hu0]
      ring
    have hsplit : (1 + ι yQ * s - ι W.a₁ * u) * num_dx - ι cY * s * u ^ 3 =
        (ι yQ * s - ι W.a₁ * u) * num_dx + (ι cX * s ^ 2 * t + ι c9 * s ^ 3) +
          ι cY * s * (s - u ^ 3) := by
      dsimp only [num_dx]; ring
    have h_ys_a1u : ι yQ * s - ι W.a₁ * u = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι yQ * s - ι W.a₁ * u) :=
      ordAt_zero_ge_of_sub W hΔ
        ((ordAt_zero_ge_of_mul W hΔ (hι yQ) (Or.inr (le_of_eq hvs.symm))).imp id (fun h => by omega))
        ((ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr (le_of_eq hvu.symm))).imp id (fun h => by omega))
    have hp1 : (ι yQ * s - ι W.a₁ * u) * num_dx = 0 ∨
        (7 : ℤ) ≤ ordAt W 0 ((ι yQ * s - ι W.a₁ * u) * num_dx) :=
      ordAt_zero_ge_of_mul W hΔ h_ys_a1u hnum_dx_ge6
    have hp2 : ι cX * s ^ 2 * t + ι c9 * s ^ 3 = 0 ∨
        (7 : ℤ) ≤ ordAt W 0 (ι cX * s ^ 2 * t + ι c9 * s ^ 3) :=
      ordAt_zero_ge_of_add W hΔ hterm7 (hterm9.imp id (fun h => by omega))
    have hs_sub_t3 : s - t ^ 3 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (s - t ^ 3) := by
      have heq : s - t ^ 3 = ι W.a₁ * (t * s) + ι W.a₂ * (t ^ 2 * s) +
          ι W.a₃ * s ^ 2 + ι W.a₄ * (t * s ^ 2) + ι W.a₆ * s ^ 3 := by
        linear_combination hE_ts
      rw [heq]
      have hv_ts : ordAt W 0 (t * s) = 4 := by rw [ordAt_mul W hΔ 0 ht0 hs0, hvt, hvs]; norm_num
      have hv_t2s : ordAt W 0 (t ^ 2 * s) = 5 := by
        rw [ordAt_mul W hΔ 0 (pow_ne_zero 2 ht0) hs0, ordAt_pow W hΔ 0 ht0 2, hvt, hvs]; norm_num
      have hv_ts2 : ordAt W 0 (t * s ^ 2) = 7 := by
        rw [ordAt_mul W hΔ 0 ht0 (pow_ne_zero 2 hs0), hvt, hvs2]; norm_num
      have h1 : ι W.a₁ * (t * s) = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (ι W.a₁ * (t * s)) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr (le_of_eq hv_ts.symm))).imp id (fun h => by omega)
      have h2 : ι W.a₂ * (t ^ 2 * s) = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (ι W.a₂ * (t ^ 2 * s)) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₂) (Or.inr (le_of_eq hv_t2s.symm))).imp id (fun h => by omega)
      have h3 : ι W.a₃ * s ^ 2 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (ι W.a₃ * s ^ 2) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) (Or.inr (le_of_eq hvs2.symm))).imp id (fun h => by omega)
      have h4 : ι W.a₄ * (t * s ^ 2) = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (ι W.a₄ * (t * s ^ 2)) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) (Or.inr (le_of_eq hv_ts2.symm))).imp id (fun h => by omega)
      have h5 : ι W.a₆ * s ^ 3 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (ι W.a₆ * s ^ 3) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₆) (Or.inr (le_of_eq hvs3.symm))).imp id (fun h => by omega)
      exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ
        (ordAt_zero_ge_of_add W hΔ h1 h2) h3) h4) h5
    have ht3_sub_u3 : t ^ 3 - u ^ 3 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (t ^ 3 - u ^ 3) := by
      have heq : t ^ 3 - u ^ 3 = ι xQ * s * (t ^ 2 + t * u + u ^ 2) := by dsimp only [u]; ring
      rw [heq]
      have hxs : ι xQ * s = 0 ∨ (3 : ℤ) ≤ ordAt W 0 (ι xQ * s) :=
        (ordAt_zero_ge_of_mul W hΔ (hι xQ) (Or.inr (le_of_eq hvs.symm))).imp id (fun h => by omega)
      have htu : t ^ 2 + t * u + u ^ 2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (t ^ 2 + t * u + u ^ 2) := by
        have ht2 : ordAt W 0 (t ^ 2) = 2 := by rw [ordAt_pow W hΔ 0 ht0 2, hvt]; norm_num
        have htu1 : ordAt W 0 (t * u) = 2 := by rw [ordAt_mul W hΔ 0 ht0 hu0, hvt, hvu]; norm_num
        have hu2 : ordAt W 0 (u ^ 2) = 2 := by rw [ordAt_pow W hΔ 0 hu0 2, hvu]; norm_num
        exact ordAt_zero_ge_of_add W hΔ
          (ordAt_zero_ge_of_add W hΔ (Or.inr (le_of_eq ht2.symm)) (Or.inr (le_of_eq htu1.symm)))
          (Or.inr (le_of_eq hu2.symm))
      exact (ordAt_zero_ge_of_mul W hΔ hxs htu).imp id (fun h => by omega)
    have hs_sub_u3 : s - u ^ 3 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (s - u ^ 3) := by
      have heq : s - u ^ 3 = (s - t ^ 3) + (t ^ 3 - u ^ 3) := by ring
      rw [heq]
      exact ordAt_zero_ge_of_add W hΔ hs_sub_t3 ht3_sub_u3
    have hp3 : ι cY * s * (s - u ^ 3) = 0 ∨ (7 : ℤ) ≤ ordAt W 0 (ι cY * s * (s - u ^ 3)) :=
      (ordAt_zero_ge_of_mul W hΔ
        ((ordAt_zero_ge_of_mul W hΔ (hι cY) (Or.inr (le_of_eq hvs.symm))).imp id (fun h => by omega))
        hs_sub_u3).imp id (fun h => by omega)
    have hnum_dy_ge7 : (1 + ι yQ * s - ι W.a₁ * u) * num_dx - ι cY * s * u ^ 3 = 0 ∨
        (7 : ℤ) ≤ ordAt W 0 ((1 + ι yQ * s - ι W.a₁ * u) * num_dx - ι cY * s * u ^ 3) := by
      rw [hsplit]
      exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ hp1 hp2) hp3
    rw [hdy_eq]
    rcases hnum_dy_ge7 with h0 | h7
    · exact Or.inl (by rw [h0, zero_div])
    · by_cases hnum0 : (1 + ι yQ * s - ι W.a₁ * u) * num_dx - ι cY * s * u ^ 3 = 0
      · exact Or.inl (by rw [hnum0, zero_div])
      · refine Or.inr ?_
        have hv_su3 : ordAt W 0 (s * u ^ 3) = 6 := by
          rw [ordAt_mul W hΔ 0 hs0 (pow_ne_zero 3 hu0), ordAt_pow W hΔ 0 hu0 3, hvs, hvu]; norm_num
        rw [ordAt_div W hΔ 0 hnum0 hsu3, hv_su3]
        omega
  refine ⟨hdx_ge1, hdy_ge1, ?_, ?_⟩
  · intro hne_neg
    have hcY : cY ≠ 0 := by
      intro h0; apply hne_neg
      rw [WeierstrassCurve.Affine.negY]
      dsimp only [cY] at h0
      linear_combination h0
    have hιcY : ι cY ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hcY
    have h6_ne : ι cY * s ^ 2 ≠ 0 := mul_ne_zero hιcY (pow_ne_zero 2 hs0)
    have h6_v : ordAt W 0 (ι cY * s ^ 2) = 6 := by
      rw [ordAt_mul W hΔ 0 hιcY (pow_ne_zero 2 hs0), ordAt_algebraMap_K W hΔ 0 cY, hvs2]; norm_num
    have hrest : ι cX * s ^ 2 * t + ι c9 * s ^ 3 = 0 ∨
        (6 : ℤ) < ordAt W 0 (ι cX * s ^ 2 * t + ι c9 * s ^ 3) :=
      (ordAt_zero_ge_of_add W hΔ hterm7 (hterm9.imp id (fun h => by omega))).imp id (fun h => by omega)
    have hnum_spec := ordAt_zero_add_eq_left_or W hΔ h6_ne h6_v hrest
    have hnum_eq : num_dx = ι cY * s ^ 2 + (ι cX * s ^ 2 * t + ι c9 * s ^ 3) := by
      dsimp only [num_dx]; ring
    rw [← hnum_eq] at hnum_spec
    rw [hdx_eq]
    refine ⟨div_ne_zero hnum_spec.1 (mul_ne_zero hs0 (pow_ne_zero 2 hu0)), ?_⟩
    rw [ordAt_div W hΔ 0 hnum_spec.1 (mul_ne_zero hs0 (pow_ne_zero 2 hu0)), hnum_spec.2, hv_den_dx]
    norm_num
  · intro heq_neg
    have hcY : cY = 0 := by
      rw [WeierstrassCurve.Affine.negY] at heq_neg
      dsimp only [cY]; linear_combination heq_neg
    have hcX : cX ≠ 0 := by
      rcases ((WeierstrassCurve.Affine.nonsingular_iff' ..).mp hQ).right with hX | hY
      · intro h0; apply hX; dsimp only [cX] at h0; linear_combination -h0
      · exact absurd hcY hY
    have hιcX : ι cX ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hcX
    have h7_ne : ι cX * s ^ 2 * t ≠ 0 := mul_ne_zero (mul_ne_zero hιcX (pow_ne_zero 2 hs0)) ht0
    have h7_v : ordAt W 0 (ι cX * s ^ 2 * t) = 7 := by
      rw [mul_assoc, ordAt_mul W hΔ 0 hιcX (mul_ne_zero (pow_ne_zero 2 hs0) ht0),
        ordAt_algebraMap_K W hΔ 0 cX, hvs2t]; norm_num
    have hnum_spec := ordAt_zero_add_eq_left_or W hΔ h7_ne h7_v (hterm9.imp id (fun h => by omega))
    have hnum_eq : num_dx = ι cX * s ^ 2 * t + ι c9 * s ^ 3 := by
      dsimp only [num_dx]; rw [hcY, map_zero, zero_mul, zero_add]
    rw [← hnum_eq] at hnum_spec
    have hdx_ne : dx ≠ 0 := by
      rw [hdx_eq]; exact div_ne_zero hnum_spec.1 (mul_ne_zero hs0 (pow_ne_zero 2 hu0))
    have hdx_v : ordAt W 0 dx = 2 := by
      rw [hdx_eq, ordAt_div W hΔ 0 hnum_spec.1 (mul_ne_zero hs0 (pow_ne_zero 2 hu0)),
        hnum_spec.2, hv_den_dx]
      norm_num
    have htop : (1 : W.FunctionField) + (ι yQ * s - ι W.a₁ * u) ≠ 0 ∧
        ordAt W 0 ((1 : W.FunctionField) + (ι yQ * s - ι W.a₁ * u)) = 0 := by
      apply ordAt_zero_add_eq_left_or W hΔ one_ne_zero (ordAt_one W hΔ 0)
      have h_ys_a1u : ι yQ * s - ι W.a₁ * u = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι yQ * s - ι W.a₁ * u) :=
        ordAt_zero_ge_of_sub W hΔ
          ((ordAt_zero_ge_of_mul W hΔ (hι yQ) (Or.inr (le_of_eq hvs.symm))).imp id (fun h => by omega))
          ((ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr (le_of_eq hvu.symm))).imp id (fun h => by omega))
      exact h_ys_a1u.imp id (fun h => by omega)
    have hslope_eq : -(ℓ + ι W.a₁) = ((1 : W.FunctionField) + (ι yQ * s - ι W.a₁ * u)) / u := by
      rw [hℓ_ts]; field_simp [hu0]; ring
    have hdy_eq2 : dy = -(ℓ + ι W.a₁) * dx := by
      rw [hdy_rel, hcY, map_zero, sub_zero]
    rw [hdy_eq2, hslope_eq]
    refine ⟨mul_ne_zero (div_ne_zero htop.1 hu0) hdx_ne, ?_⟩
    rw [ordAt_mul W hΔ 0 (div_ne_zero htop.1 hu0) hdx_ne,
      ordAt_div W hΔ 0 htop.1 hu0, htop.2, hvu, hdx_v]
    norm_num

/-- At infinity `0`, `ordAt W 0 (τ_Q^* f) = ordAt W Q f` and `evalAt W 0 (τ_Q^* f) = evalAt W Q f`
when `ordAt W Q f ≥ 0`. -/
lemma ordAt_and_evalAt_zero_transAut (hΔ : W.Δ ≠ 0) (Q : W.Point) (f : W.FunctionField) :
    ordAt W 0 (transAut W hΔ Q f) = ordAt W Q f ∧
    (0 ≤ ordAt W Q f → evalAt W 0 (transAut W hΔ Q f) = evalAt W Q f) := by
  cases Q with
  | zero =>
    exact ⟨by rw [Point.zero_def.symm, transAut_zero],
      fun _ => by rw [Point.zero_def.symm, transAut_zero]⟩
  | some xQ yQ hQ =>
    set Q : W.Point := .some xQ yQ hQ
    set τ := transAut W hΔ Q
    have hxy := transAut_xGen_yGen_ordAt_zero W hΔ hQ
    have hdx_ge : τ (xGen W) - algebraMap K W.FunctionField xQ = 0 ∨
        1 ≤ ordAt W 0 (τ (xGen W) - algebraMap K W.FunctionField xQ) := hxy.1
    have hdy_ge : τ (yGen W) - algebraMap K W.FunctionField yQ = 0 ∨
        1 ≤ ordAt W 0 (τ (yGen W) - algebraMap K W.FunctionField yQ) := hxy.2.1
    have hx_ord : τ (xGen W) = 0 ∨ 0 ≤ ordAt W 0 (τ (xGen W)) := by
      have heq : τ (xGen W) = (τ (xGen W) - algebraMap K W.FunctionField xQ) +
          algebraMap K W.FunctionField xQ := by ring
      rw [heq]
      exact ordAt_zero_ge_of_add W hΔ (hdx_ge.imp id (fun h => by omega))
        (ordAt_zero_const_ge W hΔ xQ)
    have hy_ord : τ (yGen W) = 0 ∨ 0 ≤ ordAt W 0 (τ (yGen W)) := by
      have heq : τ (yGen W) = (τ (yGen W) - algebraMap K W.FunctionField yQ) +
          algebraMap K W.FunctionField yQ := by ring
      rw [heq]
      exact ordAt_zero_ge_of_add W hΔ (hdy_ge.imp id (fun h => by omega))
        (ordAt_zero_const_ge W hΔ yQ)
    have hx_ev : evalAt W 0 (τ (xGen W)) = xQ := by
      have heq : τ (xGen W) = (τ (xGen W) - algebraMap K W.FunctionField xQ) +
          algebraMap K W.FunctionField xQ := by ring
      rw [heq, evalAt_add W hΔ 0 (hdx_ge.imp id (fun h => by omega)) (ordAt_zero_const_ge W hΔ xQ),
        evalAt_algebraMap_K W hΔ 0 xQ]
      rcases hdx_ge with h0 | hpos
      · rw [h0, evalAt_zero_arg, zero_add]
      · rw [evalAt_of_ordAt_pos W hΔ 0 hpos, zero_add]
    have hy_ev : evalAt W 0 (τ (yGen W)) = yQ := by
      have heq : τ (yGen W) = (τ (yGen W) - algebraMap K W.FunctionField yQ) +
          algebraMap K W.FunctionField yQ := by ring
      rw [heq, evalAt_add W hΔ 0 (hdy_ge.imp id (fun h => by omega)) (ordAt_zero_const_ge W hΔ yQ),
        evalAt_algebraMap_K W hΔ 0 yQ]
      rcases hdy_ge with h0 | hpos
      · rw [h0, evalAt_zero_arg, zero_add]
      · rw [evalAt_of_ordAt_pos W hΔ 0 hpos, zero_add]
    have hx_pow_spec : ∀ k : ℕ,
        ((τ (xGen W)) ^ k = 0 ∨ 0 ≤ ordAt W 0 ((τ (xGen W)) ^ k)) ∧
        evalAt W 0 ((τ (xGen W)) ^ k) = xQ ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero]
        exact ⟨Or.inr (le_of_eq (ordAt_one W hΔ 0).symm), evalAt_one W hΔ 0⟩
      | succ k ihk =>
        rw [pow_succ, pow_succ]
        refine ⟨(ordAt_zero_ge_of_mul W hΔ ihk.1 hx_ord).imp id (fun h => by omega), ?_⟩
        rw [evalAt_mul W hΔ 0 ihk.1 hx_ord, ihk.2, hx_ev]
    have hcoord_eval : ∀ r : W.CoordinateRing,
        (τ (algebraMap W.CoordinateRing W.FunctionField r) = 0 ∨
          0 ≤ ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField r))) ∧
        evalAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField r)) = evalCoord W xQ yQ hQ.1 r := by
      have hpoly : ∀ p : K[X],
          (τ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) = 0 ∨
            0 ≤ ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))))) ∧
          evalAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)))) =
            p.eval xQ := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [map_add, eval_add]
          refine ⟨ordAt_zero_ge_of_add W hΔ ih₁.1 ih₂.1, ?_⟩
          rw [evalAt_add W hΔ 0 ih₁.1 ih₂.1, ih₁.2, ih₂.2]
        | monomial n c =>
          have hmon : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (monomial n c))) =
              algebraMap K W.FunctionField c * (xGen W) ^ n := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
              map_mul, map_pow]
            rfl
          rw [hmon, map_mul, map_pow, τ.commutes]
          refine ⟨(ordAt_zero_ge_of_mul W hΔ (ordAt_zero_const_ge W hΔ c) (hx_pow_spec n).1).imp
            id (fun h => by omega), ?_⟩
          rw [evalAt_mul W hΔ 0 (ordAt_zero_const_ge W hΔ c) (hx_pow_spec n).1,
            evalAt_algebraMap_K W hΔ 0 c, (hx_pow_spec n).2, eval_monomial]
      intro r
      rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
      have hsplit : algebraMap W.CoordinateRing W.FunctionField
          (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) +
          algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q)) * yGen W := by
        simp only [CoordinateRing.smul, mul_one, map_add, map_mul, yGen]
      rw [hsplit, map_add, map_mul]
      have hqy : τ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q))) * τ (yGen W) = 0 ∨
          0 ≤ ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q))) * τ (yGen W)) :=
        (ordAt_zero_ge_of_mul W hΔ (hpoly q).1 hy_ord).imp id (fun h => by omega)
      refine ⟨ordAt_zero_ge_of_add W hΔ (hpoly p).1 hqy, ?_⟩
      rw [evalAt_add W hΔ 0 (hpoly p).1 hqy, evalAt_mul W hΔ 0 (hpoly q).1 hy_ord,
        (hpoly p).2, (hpoly q).2, hy_ev]
      simp only [CoordinateRing.smul, mul_one, map_add, map_mul, evalCoord_mk_C, evalCoord_mk_Y]
    have hex_unif : ∃ u : W.FunctionField, u ≠ 0 ∧ ordAt W Q u = 1 ∧ ordAt W 0 (τ u) = 1 := by
      by_cases hy : yQ = W.negY xQ yQ
      · refine ⟨algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C yQ)), ?_, ?_, ?_⟩
        · have hord1 := ordAt_some_YClass_eq_one_of_negY_eq W hΔ hQ hy
          intro h0; rw [h0, ordAt_zero] at hord1; omega
        · exact ordAt_some_YClass_eq_one_of_negY_eq W hΔ hQ hy
        · have hYeq : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (C yQ)) =
              yGen W - algebraMap K W.FunctionField yQ := by
            rw [CoordinateRing.YClass, map_sub, map_sub]
            have hC : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C yQ))) =
                algebraMap K W.FunctionField yQ :=
              (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField yQ).symm
            rw [hC]; rfl
          rw [hYeq, map_sub, τ.commutes]
          exact (hxy.2.2.2 hy).2
      · refine ⟨vertFun W Q, vertFun_ne_zero W Q, ?_, ?_⟩
        · have hdiv := principalDivisor_vertFun W hΔ Q
          have hneg_ne : -Q ≠ Q := by
            intro h0
            have h1 := (Point.some.inj h0).2
            exact hy h1.symm
          have hord := congrArg (fun D : W.Point →₀ ℤ => D Q) hdiv
          rw [principalDivisor_apply W hΔ] at hord
          simpa [Finsupp.single_apply, Point.some_ne_zero, hneg_ne] using hord
        · have hXeq : vertFun W Q = xGen W - algebraMap K W.FunctionField xQ := by
            change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W xQ) = _
            rw [CoordinateRing.XClass, map_sub, map_sub, map_sub]
            have hC : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C xQ))) =
                algebraMap K W.FunctionField xQ :=
              (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField xQ).symm
            rw [hC]; rfl
          rw [hXeq, map_sub, τ.commutes]
          exact (hxy.2.2.1 hy).2
    obtain ⟨u, hu0, huQ, hu0_ord⟩ := hex_unif
    by_cases hf0 : f = 0
    · subst hf0; simp [map_zero, ordAt_zero, evalAt_zero_arg]
    set m := ordAt W Q f
    set w := f / u ^ m
    have hw0 : w ≠ 0 := div_ne_zero hf0 (zpow_ne_zero m hu0)
    have hwQ : ordAt W Q w = 0 := by
      rw [ordAt_div W hΔ Q hf0 (zpow_ne_zero m hu0), ordAt_zpow W hΔ Q hu0 m, huQ]; ring
    obtain ⟨a, b, hb_ev, hw_eq⟩ :=
      exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ hQ (Or.inr (le_of_eq hwQ.symm))
    have ha_ev : evalCoord W xQ yQ hQ.1 a ≠ 0 := by
      intro ha0
      have hwb : evalAt W Q w = 0 := by
        rw [evalAt_some_eq_div W hQ hb_ev hw_eq, ha0, zero_div]
      exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ Q hw0 hwQ hwb
    have ha_τ_ev : evalAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField a)) =
        evalCoord W xQ yQ hQ.1 a := (hcoord_eval a).2
    have hb_τ_ev : evalAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField b)) =
        evalCoord W xQ yQ hQ.1 b := (hcoord_eval b).2
    have ha_τ_ne : τ (algebraMap W.CoordinateRing W.FunctionField a) ≠ 0 := fun h0 =>
      ha_ev (by rw [← ha_τ_ev, h0, evalAt_zero_arg])
    have hb_τ_ne : τ (algebraMap W.CoordinateRing W.FunctionField b) ≠ 0 := fun h0 =>
      hb_ev (by rw [← hb_τ_ev, h0, evalAt_zero_arg])
    have ha_τ_ord : ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField a)) = 0 := by
      have hge := (hcoord_eval a).1.resolve_left ha_τ_ne
      by_contra hne
      have hpos : 0 < ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField a)) := by omega
      exact ha_ev (by rw [← ha_τ_ev, evalAt_of_ordAt_pos W hΔ 0 hpos])
    have hb_τ_ord : ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField b)) = 0 := by
      have hge := (hcoord_eval b).1.resolve_left hb_τ_ne
      by_contra hne
      have hpos : 0 < ordAt W 0 (τ (algebraMap W.CoordinateRing W.FunctionField b)) := by omega
      exact hb_ev (by rw [← hb_τ_ev, evalAt_of_ordAt_pos W hΔ 0 hpos])
    have hw_τ_ord : ordAt W 0 (τ w) = 0 := by
      rw [hw_eq, map_div₀, ordAt_div W hΔ 0 ha_τ_ne hb_τ_ne, ha_τ_ord, hb_τ_ord, sub_self]
    have hf_eq : f = w * u ^ m := (div_mul_cancel₀ f (zpow_ne_zero m hu0)).symm
    have hτu0 : τ u ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hu0
    have hτw0 : τ w ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hw0
    have hord_f : ordAt W 0 (τ f) = m := by
      rw [hf_eq, map_mul, map_zpow₀, ordAt_mul W hΔ 0 hτw0 (zpow_ne_zero m hτu0),
        hw_τ_ord, zero_add, ordAt_zpow W hΔ 0 hτu0 m, hu0_ord, mul_one]
    refine ⟨hord_f, ?_⟩
    intro hm_ge
    by_cases hm0 : m = 0
    · have hfw : f = w := by rw [hf_eq, hm0, zpow_zero, mul_one]
      rw [hfw, hw_eq, map_div₀,
        evalAt_div W hΔ 0 (Or.inr (le_of_eq ha_τ_ord.symm)) hb_τ_ne hb_τ_ord,
        ha_τ_ev, hb_τ_ev, ← evalAt_some_eq_div W hQ hb_ev hw_eq, ← hw_eq]
    · have hm_pos : 0 < m := by omega
      rw [evalAt_of_ordAt_pos W hΔ 0 (hord_f.symm ▸ hm_pos),
        evalAt_of_ordAt_pos W hΔ Q hm_pos]

/-- Translation compatibility of `ordAt` at EVERY point `R : W.Point`. -/
theorem ordAt_transAut (hΔ : W.Δ ≠ 0) (Q R : W.Point) (f : W.FunctionField) :
    ordAt W R (transAut W hΔ Q f) = ordAt W (R + Q) f := by
  have h1 := (ordAt_and_evalAt_zero_transAut W hΔ R (transAut W hΔ Q f)).1
  have h2 := (ordAt_and_evalAt_zero_transAut W hΔ (R + Q) f).1
  rw [← transAut_add W hΔ R Q f] at h1
  rw [← h1, h2]

/-- Translation compatibility of `evalAt` at EVERY point `R : W.Point`. -/
theorem evalAt_transAut (hΔ : W.Δ ≠ 0) (Q R : W.Point) {f : W.FunctionField}
    (hord : 0 ≤ ordAt W (R + Q) f) :
    evalAt W R (transAut W hΔ Q f) = evalAt W (R + Q) f := by
  have hord' : 0 ≤ ordAt W R (transAut W hΔ Q f) := by
    rwa [ordAt_transAut W hΔ Q R f]
  have h1 := (ordAt_and_evalAt_zero_transAut W hΔ R (transAut W hΔ Q f)).2 hord'
  have h2 := (ordAt_and_evalAt_zero_transAut W hΔ (R + Q) f).2 hord
  rw [← transAut_add W hΔ R Q f] at h1
  rw [← h1, h2]

end TranslationValuationCompat

end EcPairingsMiller

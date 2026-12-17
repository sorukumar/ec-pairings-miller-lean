/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M1.Dedekind
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic

/-!
# Discrete Valuations, Finite Support & Principal Divisors on `W.FunctionField`

Proves that for any field `K` and any affine Weierstrass curve `W` with `W.Δ ≠ 0`:
- `ordCoord` and `ordAt` are discrete valuations at every point `P : W.Point` (including `0 = ∞`);
- `ordAt W P (a / b) = ordCoord W P a - ordCoord W P b` (well-definedness independent of representation);
- `ordAt W · f` has finite support for every `f : W.FunctionField`;
- `principalDivisor W` is a group homomorphism `(W.FunctionField)ˣ →+ (W.Point →₀ ℤ)`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial IsDedekindDomain

section OrdCoord

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordCoord_zero_right (P : W.Point) : ordCoord W P 0 = 0 := by
  simp [ordCoord]

lemma ordCoord_one (P : W.Point) : ordCoord W P 1 = 0 := by
  simp only [ordCoord, one_ne_zero, ↓reduceIte]
  cases P with
  | zero =>
    simp [map_one]
  | some x y h =>
    dsimp only
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, multiplicity_one_right, Nat.cast_zero]

lemma ordCoord_zero_eq {r : W.CoordinateRing} (hr : r ≠ 0) :
    ordCoord W 0 r = -((Algebra.norm K[X] r).natDegree : ℤ) := by
  change ordCoord W .zero r = _
  simp [ordCoord, hr]

lemma ordCoord_some_eq {x y : K} (h : W.Nonsingular x y) {r : W.CoordinateRing} (hr : r ≠ 0) :
    ordCoord W (.some x y h) r = (multiplicity (CoordinateRing.XYIdeal W x (C y)) (Ideal.span {r}) : ℤ) := by
  simp [ordCoord, hr]

lemma ordCoord_some_nonneg {x y : K} (h : W.Nonsingular x y) (r : W.CoordinateRing) :
    0 ≤ ordCoord W (.some x y h) r := by
  by_cases hr : r = 0
  · simp [ordCoord, hr]
  · rw [ordCoord_some_eq W h hr]
    exact Int.natCast_nonneg _

lemma intValuation_eq_exp_neg_ordCoord [IsDedekindDomain W.CoordinateRing]
    {x y : K} (h : W.Nonsingular x y) {r : W.CoordinateRing} (hr : r ≠ 0) :
    (pointHeightOneSpectrum W h).intValuation r =
      WithZero.exp (-(ordCoord W (.some x y h) r)) := by
  rw [ordCoord_some_eq W h hr]
  exact (pointHeightOneSpectrum W h).intValuation_eq_exp_neg_multiplicity hr

lemma ordCoord_mul (hΔ : W.Δ ≠ 0) (P : W.Point) {r s : W.CoordinateRing} (hr : r ≠ 0) (hs : s ≠ 0) :
    ordCoord W P (r * s) = ordCoord W P r + ordCoord W P s := by
  have hrs : r * s ≠ 0 := mul_ne_zero hr hs
  cases P with
  | zero =>
    rw [show (Point.zero : W.Point) = 0 from rfl, ordCoord_zero_eq W hrs, ordCoord_zero_eq W hr,
      ordCoord_zero_eq W hs, map_mul,
      Polynomial.natDegree_mul ((norm_ne_zero_iff W r).mpr hr) ((norm_ne_zero_iff W s).mpr hs),
      Nat.cast_add]
    ring
  | some x y h =>
    have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
    let v := pointHeightOneSpectrum W h
    have hmul : v.intValuation (r * s) = v.intValuation r * v.intValuation s :=
      v.intValuation.map_mul r s
    rw [intValuation_eq_exp_neg_ordCoord W h hrs, intValuation_eq_exp_neg_ordCoord W h hr,
      intValuation_eq_exp_neg_ordCoord W h hs, ← WithZero.exp_add, WithZero.exp_inj] at hmul
    linarith

lemma ordCoord_add_min (hΔ : W.Δ ≠ 0) (P : W.Point) {r s : W.CoordinateRing}
    (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r + s ≠ 0) :
    min (ordCoord W P r) (ordCoord W P s) ≤ ordCoord W P (r + s) := by
  cases P with
  | zero =>
    rw [show (Point.zero : W.Point) = 0 from rfl, ordCoord_zero_eq W hr, ordCoord_zero_eq W hs,
      ordCoord_zero_eq W hrs]
    suffices hdeg : (Algebra.norm K[X] (r + s)).natDegree ≤
        max (Algebra.norm K[X] r).natDegree (Algebra.norm K[X] s).natDegree by
      omega
    rcases CoordinateRing.exists_smul_basis_eq r with ⟨p₁, q₁, rfl⟩
    rcases CoordinateRing.exists_smul_basis_eq s with ⟨p₂, q₂, rfl⟩
    have hsum : (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) +
        (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) =
        (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y := by
      simp only [add_smul]; abel
    have hdeg_le : (Algebra.norm K[X] ((p₁ + p₂) • (1 : W.CoordinateRing) +
        (q₁ + q₂) • CoordinateRing.mk W Y)).degree ≤
        max (Algebra.norm K[X] (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y)).degree
          (Algebra.norm K[X] (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y)).degree := by
      rw [CoordinateRing.degree_norm_smul_basis, CoordinateRing.degree_norm_smul_basis,
        CoordinateRing.degree_norm_smul_basis]
      apply max_le
      · have hp := Polynomial.degree_add_le p₁ p₂
        rcases le_total p₁.degree p₂.degree with hle | hle
        · rw [max_eq_right hle] at hp
          exact (nsmul_le_nsmul_right hp 2).trans ((le_max_left _ _).trans (le_max_right _ _))
        · rw [max_eq_left hle] at hp
          exact (nsmul_le_nsmul_right hp 2).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have hq := Polynomial.degree_add_le q₁ q₂
        rcases le_total q₁.degree q₂.degree with hle | hle
        · rw [max_eq_right hle] at hq
          exact (add_le_add (nsmul_le_nsmul_right hq 2) le_rfl).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        · rw [max_eq_left hle] at hq
          exact (add_le_add (nsmul_le_nsmul_right hq 2) le_rfl).trans
            ((le_max_right _ _).trans (le_max_left _ _))
    rw [hsum]
    have hnr : Algebra.norm K[X] (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) ≠ 0 :=
      (norm_ne_zero_iff W _).mpr hr
    have hns : Algebra.norm K[X] (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) ≠ 0 :=
      (norm_ne_zero_iff W _).mpr hs
    have hnrs : Algebra.norm K[X] ((p₁ + p₂) • (1 : W.CoordinateRing) +
        (q₁ + q₂) • CoordinateRing.mk W Y) ≠ 0 :=
      (norm_ne_zero_iff W _).mpr (hsum ▸ hrs)
    rw [Polynomial.degree_eq_natDegree hnrs, Polynomial.degree_eq_natDegree hnr,
      Polynomial.degree_eq_natDegree hns, le_max_iff] at hdeg_le
    rw [le_max_iff]
    exact_mod_cast hdeg_le
  | some x y h =>
    have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
    let v := pointHeightOneSpectrum W h
    have hadd := v.intValuation.map_add r s
    rw [intValuation_eq_exp_neg_ordCoord W h hrs, intValuation_eq_exp_neg_ordCoord W h hr,
      intValuation_eq_exp_neg_ordCoord W h hs, le_max_iff, WithZero.exp_le_exp,
      WithZero.exp_le_exp, neg_le_neg_iff, neg_le_neg_iff] at hadd
    exact min_le_iff.mpr hadd

end OrdCoord

section OrdAt

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordAt_zero (P : W.Point) : ordAt W P 0 = 0 := by
  simp [ordAt]

/-- `ordAt` is independent of the chosen fraction representation `f = a / b`. -/
lemma ordAt_eq_ordCoord_sub (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    {a b : W.CoordinateRing} (ha : a ≠ 0) (hb : b ≠ 0)
    (hfab : f * algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField a) :
    ordAt W P f = ordCoord W P a - ordCoord W P b := by
  have hf : f ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfab
    exact ha (IsFractionRing.injective W.CoordinateRing W.FunctionField
      (hfab.symm.trans (map_zero _).symm))
  unfold ordAt
  rw [ite_eq_right hf]
  set z := Classical.choose (IsLocalization.surj W.CoordinateRing⁰ f)
  have hz : f * algebraMap W.CoordinateRing W.FunctionField z.2.1 =
      algebraMap W.CoordinateRing W.FunctionField z.1 :=
    Classical.choose_spec (IsLocalization.surj W.CoordinateRing⁰ f)
  have hz2 : z.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp z.2.2
  have hz1 : z.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz
    have hb2 : algebraMap W.CoordinateRing W.FunctionField z.2.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hz2
    exact hf ((mul_eq_zero.mp hz).resolve_right hb2)
  have hcross : a * z.2.1 = z.1 * b := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, map_mul, ← hfab, ← hz]
    ring
  have hord := congrArg (ordCoord W P) hcross
  rw [ordCoord_mul W hΔ P ha hz2, ordCoord_mul W hΔ P hz1 hb] at hord
  linarith

lemma ordAt_div_algebraMap (hΔ : W.Δ ≠ 0) (P : W.Point) {a b : W.CoordinateRing}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ordAt W P (algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b) =
      ordCoord W P a - ordCoord W P b := by
  apply ordAt_eq_ordCoord_sub W hΔ P ha hb
  have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb
  exact div_mul_cancel₀ _ hb'

lemma ordAt_algebraMap (hΔ : W.Δ ≠ 0) (P : W.Point) (r : W.CoordinateRing) :
    ordAt W P (algebraMap W.CoordinateRing W.FunctionField r) = ordCoord W P r := by
  by_cases hr : r = 0
  · simp [hr, ordAt_zero, ordCoord_zero_right]
  · have h := ordAt_eq_ordCoord_sub W hΔ P
      (f := algebraMap W.CoordinateRing W.FunctionField r) hr one_ne_zero (by simp)
    rw [ordCoord_one W P, sub_zero] at h
    exact h

lemma ordAt_one (hΔ : W.Δ ≠ 0) (P : W.Point) : ordAt W P 1 = 0 := by
  have h := ordAt_algebraMap W hΔ P 1
  rw [map_one, ordCoord_one] at h
  exact h

lemma ordAt_mul (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt W P (f * g) = ordAt W P f + ordAt W P g := by
  obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, h₁⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, h₂⟩ := IsLocalization.surj W.CoordinateRing⁰ g
  have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
  have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
  have ha₁0 : a₁ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₁
    exact hf ((mul_eq_zero.mp h₁).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₁0))
  have ha₂0 : a₂ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₂
    exact hg ((mul_eq_zero.mp h₂).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₂0))
  have hprod : (f * g) * algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) =
      algebraMap W.CoordinateRing W.FunctionField (a₁ * a₂) := by
    rw [map_mul, map_mul]
    calc (f * g) * (algebraMap _ _ b₁ * algebraMap _ _ b₂)
        = (f * algebraMap _ _ b₁) * (g * algebraMap _ _ b₂) := by ring
      _ = algebraMap _ _ a₁ * algebraMap _ _ a₂ := by rw [h₁, h₂]
  rw [ordAt_eq_ordCoord_sub W hΔ P (mul_ne_zero ha₁0 ha₂0) (mul_ne_zero hb₁0 hb₂0) hprod,
    ordAt_eq_ordCoord_sub W hΔ P ha₁0 hb₁0 h₁, ordAt_eq_ordCoord_sub W hΔ P ha₂0 hb₂0 h₂,
    ordCoord_mul W hΔ P ha₁0 ha₂0, ordCoord_mul W hΔ P hb₁0 hb₂0]
  ring

lemma ordAt_inv (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField} (hf : f ≠ 0) :
    ordAt W P f⁻¹ = -ordAt W P f := by
  have h := ordAt_mul W hΔ P hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ordAt_one W hΔ P] at h
  linarith

lemma ordAt_div (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt W P (f / g) = ordAt W P f - ordAt W P g := by
  rw [div_eq_mul_inv, ordAt_mul W hΔ P hf (inv_ne_zero hg), ordAt_inv W hΔ P hg, sub_eq_add_neg]

lemma ordAt_pow (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField} (hf : f ≠ 0) (n : ℕ) :
    ordAt W P (f ^ n) = (n : ℤ) * ordAt W P f := by
  induction n with
  | zero => simp [ordAt_one W hΔ P]
  | succ k ih =>
    rw [pow_succ, ordAt_mul W hΔ P (pow_ne_zero k hf) hf, ih, Nat.cast_succ]
    ring

lemma ordAt_add_min (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordAt W P f) (ordAt W P g) ≤ ordAt W P (f + g) := by
  obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, h₁⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, h₂⟩ := IsLocalization.surj W.CoordinateRing⁰ g
  have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
  have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
  have ha₁0 : a₁ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₁
    exact hf ((mul_eq_zero.mp h₁).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₁0))
  have ha₂0 : a₂ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₂
    exact hg ((mul_eq_zero.mp h₂).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₂0))
  have hsum : (f + g) * algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) =
      algebraMap W.CoordinateRing W.FunctionField (a₁ * b₂ + a₂ * b₁) := by
    rw [map_mul, map_add, map_mul, map_mul]
    calc (f + g) * (algebraMap _ _ b₁ * algebraMap _ _ b₂)
        = (f * algebraMap _ _ b₁) * algebraMap _ _ b₂ +
            (g * algebraMap _ _ b₂) * algebraMap _ _ b₁ := by ring
      _ = algebraMap _ _ a₁ * algebraMap _ _ b₂ + algebraMap _ _ a₂ * algebraMap _ _ b₁ := by
            rw [h₁, h₂]
  have hnum0 : a₁ * b₂ + a₂ * b₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsum
    have hden0 : algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
        (mul_ne_zero hb₁0 hb₂0)
    exact hfg ((mul_eq_zero.mp hsum).resolve_right hden0)
  rw [ordAt_eq_ordCoord_sub W hΔ P hnum0 (mul_ne_zero hb₁0 hb₂0) hsum,
    ordAt_eq_ordCoord_sub W hΔ P ha₁0 hb₁0 h₁, ordAt_eq_ordCoord_sub W hΔ P ha₂0 hb₂0 h₂,
    ordCoord_mul W hΔ P hb₁0 hb₂0]
  have hmin := ordCoord_add_min W hΔ P (mul_ne_zero ha₁0 hb₂0) (mul_ne_zero ha₂0 hb₁0) hnum0
  rw [ordCoord_mul W hΔ P ha₁0 hb₂0, ordCoord_mul W hΔ P ha₂0 hb₁0] at hmin
  rcases le_total (ordCoord W P a₁ - ordCoord W P b₁) (ordCoord W P a₂ - ordCoord W P b₂) with hle | hle
  · rw [min_eq_left hle]
    have hle' : ordCoord W P a₁ + ordCoord W P b₂ ≤ ordCoord W P a₂ + ordCoord W P b₁ := by linarith
    rw [min_eq_left hle'] at hmin
    linarith
  · rw [min_eq_right hle]
    have hle' : ordCoord W P a₂ + ordCoord W P b₁ ≤ ordCoord W P a₁ + ordCoord W P b₂ := by linarith
    rw [min_eq_right hle'] at hmin
    linarith

lemma valuation_eq_exp_neg_ordAt (hΔ : W.Δ ≠ 0) [IsDedekindDomain W.CoordinateRing]
    {x y : K} (h : W.Nonsingular x y) {f : W.FunctionField} (hf : f ≠ 0) :
    (pointHeightOneSpectrum W h).valuation W.FunctionField f =
      WithZero.exp (-(ordAt W (.some x y h) f)) := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hf ((mul_eq_zero.mp hab).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0))
  let v := pointHeightOneSpectrum W h
  have hf_eq : f = algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b := by
    have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
    exact eq_div_of_mul_eq hb' hab
  rw [ordAt_eq_ordCoord_sub W hΔ (.some x y h) ha0 hb0 hab, hf_eq, map_div₀,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    intValuation_eq_exp_neg_ordCoord W h ha0, intValuation_eq_exp_neg_ordCoord W h hb0,
    ← WithZero.exp_sub]
  congr 1
  ring

end OrdAt

section FiniteSupportAndDivisors

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordCoord_finite_support (hΔ : W.Δ ≠ 0) (r : W.CoordinateRing) :
    (Function.support fun P => ordCoord W P r).Finite := by
  by_cases hr : r = 0
  · simp [hr, ordCoord_zero_right]
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  have hI0 : (Ideal.span {r} : Ideal W.CoordinateRing) ≠ 0 :=
    Submodule.span_singleton_eq_bot.not.mpr hr
  have hfin_spec : {v : HeightOneSpectrum W.CoordinateRing | v.asIdeal ∣ Ideal.span {r}}.Finite :=
    Ideal.finite_factors hI0
  let toSpec : {P : W.Point // P ≠ 0} → HeightOneSpectrum W.CoordinateRing := fun ⟨P, hP⟩ =>
    match P, hP with
    | .zero, h0 => False.elim (h0 rfl)
    | .some _ _ h, _ => pointHeightOneSpectrum W h
  have htoSpec_inj : Function.Injective toSpec := by
    rintro ⟨_ | ⟨x₁, y₁, h₁⟩, hP₁⟩ ⟨_ | ⟨x₂, y₂, h₂⟩, hP₂⟩ heq
    · exact False.elim (hP₁ rfl)
    · exact False.elim (hP₁ rfl)
    · exact False.elim (hP₂ rfl)
    · have hxy := (pointHeightOneSpectrum_eq_iff W h₁ h₂).mp heq
      rcases hxy with ⟨rfl, rfl⟩
      rfl
  have hfin_aff : {P : {P : W.Point // P ≠ 0} | ordCoord W P.1 r ≠ 0}.Finite := by
    refine (hfin_spec.preimage (Set.injOn_of_injective htoSpec_inj)).subset ?_
    rintro ⟨_ | ⟨x, y, h⟩, hP⟩ hord
    · exact False.elim (hP rfl)
    · change (pointHeightOneSpectrum W h).asIdeal ∣ Ideal.span {r}
      rw [← (pointHeightOneSpectrum W h).intValuation_lt_one_iff_dvd,
        intValuation_eq_exp_neg_ordCoord W h hr, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      have hnn := ordCoord_some_nonneg W h r
      change ordCoord W (.some x y h) r ≠ 0 at hord
      omega
  have hfin_img : (Subtype.val '' {P : {P : W.Point // P ≠ 0} | ordCoord W P.1 r ≠ 0}).Finite :=
    hfin_aff.image Subtype.val
  refine ((Set.finite_singleton (0 : W.Point)).union hfin_img).subset ?_
  intro P hP
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · exact Or.inr ⟨⟨P, hP0⟩, hP, rfl⟩

lemma ordAt_finite_support (hΔ : W.Δ ≠ 0) (f : W.FunctionField) :
    (Function.support fun P => ordAt W P f).Finite := by
  by_cases hf : f = 0
  · simp [hf, ordAt_zero]
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hf ((mul_eq_zero.mp hab).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0))
  refine ((ordCoord_finite_support W hΔ a).union (ordCoord_finite_support W hΔ b)).subset ?_
  intro P hP
  change ordAt W P f ≠ 0 at hP
  rw [ordAt_eq_ordCoord_sub W hΔ P ha0 hb0 hab] at hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  rw [hnot.1, hnot.2, sub_self] at hP
  exact hP rfl

lemma principalDivisor_apply (hΔ : W.Δ ≠ 0) (f : W.FunctionField) (P : W.Point) :
    principalDivisor W f P = ordAt W P f := by
  unfold principalDivisor
  rw [dite_eq_left (ordAt_finite_support W hΔ f), Finsupp.ofSupportFinite_coe]

lemma principalDivisor_one (hΔ : W.Δ ≠ 0) : principalDivisor W 1 = 0 := by
  ext P
  rw [principalDivisor_apply W hΔ 1 P, ordAt_one W hΔ P, Finsupp.zero_apply]

lemma principalDivisor_mul (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    principalDivisor W (f * g) = principalDivisor W f + principalDivisor W g := by
  ext P
  rw [Finsupp.add_apply, principalDivisor_apply W hΔ (f * g) P,
    principalDivisor_apply W hΔ f P, principalDivisor_apply W hΔ g P,
    ordAt_mul W hΔ P hf hg]

lemma principalDivisor_inv (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) :
    principalDivisor W f⁻¹ = -principalDivisor W f := by
  ext P
  rw [Finsupp.neg_apply, principalDivisor_apply W hΔ f⁻¹ P,
    principalDivisor_apply W hΔ f P, ordAt_inv W hΔ P hf]

lemma principalDivisor_div (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    principalDivisor W (f / g) = principalDivisor W f - principalDivisor W g := by
  ext P
  rw [Finsupp.sub_apply, principalDivisor_apply W hΔ (f / g) P,
    principalDivisor_apply W hΔ f P, principalDivisor_apply W hΔ g P,
    ordAt_div W hΔ P hf hg]

lemma divDegree_zero : divDegree (0 : W.Point →₀ ℤ) = 0 := by
  simp [divDegree]

lemma divDegree_add (D₁ D₂ : W.Point →₀ ℤ) :
    divDegree (D₁ + D₂) = divDegree D₁ + divDegree D₂ := by
  simp [divDegree, Finsupp.sum_add_index']

lemma divDegree_neg (D : W.Point →₀ ℤ) :
    divDegree (-D) = -divDegree D := by
  have h := divDegree_add W D (-D)
  rw [add_neg_cancel, divDegree_zero] at h
  linarith

lemma divDegree_sub (D₁ D₂ : W.Point →₀ ℤ) :
    divDegree (D₁ - D₂) = divDegree D₁ - divDegree D₂ := by
  rw [sub_eq_add_neg, divDegree_add, divDegree_neg, sub_eq_add_neg]

lemma divDegree_single (P : W.Point) (n : ℤ) :
    divDegree (Finsupp.single P n) = n := by
  simp [divDegree]

end FiniteSupportAndDivisors

end EcPairingsMiller

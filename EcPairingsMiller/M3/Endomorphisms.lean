/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M3.Translation
import Mathlib.Tactic

/-!
# Formal Group mod `m_0^2` and Multiplication-by-`n` Pullback `[n]^*`

Proves (over `[IsAlgClosed K]`, `W.Δ ≠ 0`, in all characteristics including char 2 and char 3):
- `formalParam_add`: the formal neighborhood `InFormalNbhd` of infinity on `W⁄K(W)` is closed under
  addition, and `t(P₁ + P₂) ≡ t(P₁) + t(P₂) (mod m_0^2)` for `t(x, y) = -x / y`.
- For `(n : K) ≠ 0`:
  - `nsmul_genericPoint_spec`: `n • G` is affine with `ordAt W 0 x_n = -2` and `ordAt W 0 y_n = -3`.
  - `mulEnd W hΔ hchar : W.FunctionField →ₐ[K] W.FunctionField` (`[n]^*`).
  - `ordAt_mulEnd`: `ordAt W R ([n]^* f) = ordAt W (n • R) f` (unramified everywhere).
  - `evalAt_mulEnd`: `evalAt W R ([n]^* f) = evalAt W (n • R) f` when `0 ≤ ordAt W (n • R) f`.
  - `nsmul_surjective_points`: `[n] : W.Point → W.Point` is surjective.
  - `torsion_finite`: `{R : W.Point | n • R = 0}.Finite`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section CubicVietaHelper

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

/-- Exact Vieta relations for the three `X`-coordinates of collinear points `P₁, P₂, -(P₁ + P₂)`. -/
lemma addPolynomial_vieta {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (ℓ x₃ c : F) (hℓ : ℓ = W.slope x₁ x₂ y₁ y₂) (hx₃ : x₃ = W.addX x₁ x₂ ℓ) (hc : c = y₁ - ℓ * x₁) :
    x₁ + x₂ + x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ ∧
    x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(2 * ℓ * c + W.a₁ * c + W.a₃ * ℓ - W.a₄) ∧
    x₁ * x₂ * x₃ = c ^ 2 + W.a₃ * c - W.a₆ := by
  subst hℓ hx₃ hc
  set ℓ := W.slope x₁ x₂ y₁ y₂
  set x₃ := W.addX x₁ x₂ ℓ
  set c := y₁ - ℓ * x₁
  have hpoly : W.addPolynomial x₁ y₁ ℓ = -((X - C x₁) * (X - C x₂) * (X - C x₃)) :=
    WeierstrassCurve.Affine.addPolynomial_slope h₁ h₂ hxy
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at hpoly
  have heq : Cubic.toPoly
      ⟨1, -ℓ ^ 2 - W.a₁ * ℓ + W.a₂,
        2 * x₁ * ℓ ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + (-W.a₁ * y₁ + W.a₄),
        -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆)⟩ =
      X ^ 3 - C (x₁ + x₂ + x₃) * X ^ 2 + C (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * X -
        C (x₁ * x₂ * x₃) := by
    have hneg := neg_inj.mp hpoly
    rw [hneg]
    simp only [map_add, map_mul]
    ring
  have h2 : x₁ + x₂ + x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ := by
    dsimp only [x₃, WeierstrassCurve.Affine.addX]; ring
  have h1 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(2 * ℓ * c + W.a₁ * c + W.a₃ * ℓ - W.a₄) := by
    have hc1 := congrArg (fun p : F[X] => p.coeff 1) heq
    simp only [Cubic.toPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1
    norm_num at hc1
    dsimp only [c]
    linear_combination -hc1
  have h0 : x₁ * x₂ * x₃ = c ^ 2 + W.a₃ * c - W.a₆ := by
    have hc0 := congrArg (fun p : F[X] => p.coeff 0) heq
    simp only [Cubic.toPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0
    norm_num at hc0
    dsimp only [c]
    linear_combination hc0
  exact ⟨h2, h1, h0⟩

end CubicVietaHelper

section FormalGroupAndMulEnd

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- Formal neighborhood of infinity on `W.baseChange W.FunctionField`: `0` or points with `v_0(x) < 0`. -/
def InFormalNbhd (P : (W.baseChange W.FunctionField).Point) : Prop :=
  match P with
  | .zero => True
  | .some x _ _ => x ≠ 0 ∧ ordAt W 0 x < 0

/-- Local formal parameter `t(P) = -x / y` at infinity (with `t(0) = 0`). -/
noncomputable def formalParam (P : (W.baseChange W.FunctionField).Point) : W.FunctionField :=
  match P with
  | .zero => 0
  | .some x y _ => -x / y

/-- Valuation relations for any affine point `(x, y)` in the formal neighborhood `v_0(x) < 0`. -/
private lemma formalNbhd_coords (hΔ : W.Δ ≠ 0) {x y : W.FunctionField}
    (hEq : (W.baseChange W.FunctionField).Equation x y)
    (hx0 : x ≠ 0) (hvx_neg : ordAt W 0 x < 0) :
    y ≠ 0 ∧ 2 * ordAt W 0 y = 3 * ordAt W 0 x ∧
    (1 : ℤ) ≤ ordAt W 0 (-x / y) ∧ ordAt W 0 (-1 / y) = 3 * ordAt W 0 (-x / y) := by
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (ι c) := ordAt_zero_const_ge W hΔ
  have hEq' := (WeierstrassCurve.Affine.equation_iff ..).mp hEq
  change y ^ 2 + ι W.a₁ * x * y + ι W.a₃ * y =
    x ^ 3 + ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆ at hEq'
  set vx := ordAt W 0 x
  have hv_x3 : ordAt W 0 (x ^ 3) = 3 * vx := by rw [ordAt_pow W hΔ 0 hx0 3]; ring
  have h_rhs_rest : ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆ = 0 ∨
      3 * vx < ordAt W 0 (ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆) := by
    have hvx2 : ordAt W 0 (x ^ 2) = 2 * vx := by rw [ordAt_pow W hΔ 0 hx0 2]; ring
    have h2 : ι W.a₂ * x ^ 2 = 0 ∨ 2 * vx ≤ ordAt W 0 (ι W.a₂ * x ^ 2) :=
      (ordAt_zero_ge_of_mul W hΔ (hι W.a₂) (Or.inr (le_of_eq hvx2.symm))).imp id (fun h => by omega)
    have h1 : ι W.a₄ * x = 0 ∨ 2 * vx ≤ ordAt W 0 (ι W.a₄ * x) :=
      (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) (Or.inr le_rfl)).imp id (fun h => by omega)
    have h0 : ι W.a₆ = 0 ∨ 2 * vx ≤ ordAt W 0 (ι W.a₆) :=
      (hι W.a₆).imp id (fun h => by omega)
    exact (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ h2 h1) h0).imp id (fun h => by omega)
  have h_rhs_eq : x ^ 3 + ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆ =
      x ^ 3 + (ι W.a₂ * x ^ 2 + ι W.a₄ * x + ι W.a₆) := by ring
  have h_rhs := ordAt_zero_add_eq_left_or W hΔ (pow_ne_zero 3 hx0) hv_x3 h_rhs_rest
  rw [← h_rhs_eq] at h_rhs
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0] at hEq'; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at hEq'
    exact h_rhs.1 hEq'.symm
  set vy := ordAt W 0 y
  have hvy_lt_vx : vy < vx := by
    by_contra hge; push Not at hge
    have h1 : y ^ 2 = 0 ∨ 2 * vx ≤ ordAt W 0 (y ^ 2) :=
      Or.inr (by rw [ordAt_pow W hΔ 0 hy0 2]; omega)
    have h2 : ι W.a₁ * x * y = 0 ∨ 2 * vx ≤ ordAt W 0 (ι W.a₁ * x * y) := by
      rw [mul_assoc]
      exact (ordAt_zero_ge_of_mul W hΔ (hι W.a₁)
        (Or.inr (by rw [ordAt_mul W hΔ 0 hx0 hy0]; omega : 2 * vx ≤ ordAt W 0 (x * y)))).imp
        id (fun h => by omega)
    have h3 : ι W.a₃ * y = 0 ∨ 2 * vx ≤ ordAt W 0 (ι W.a₃ * y) :=
      (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) (Or.inr (by omega : 2 * vx ≤ ordAt W 0 y))).imp
        id (fun h => by omega)
    have hlhs := ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ h1 h2) h3
    rw [hEq'] at hlhs
    have hge' := hlhs.resolve_left h_rhs.1
    rw [h_rhs.2] at hge'
    omega
  have hv_y2 : ordAt W 0 (y ^ 2) = 2 * vy := by rw [ordAt_pow W hΔ 0 hy0 2]; ring
  have h_lhs_rest : ι W.a₁ * x * y + ι W.a₃ * y = 0 ∨
      2 * vy < ordAt W 0 (ι W.a₁ * x * y + ι W.a₃ * y) := by
    have hxy_v : ordAt W 0 (x * y) = vx + vy := ordAt_mul W hΔ 0 hx0 hy0
    have h1 : ι W.a₁ * x * y = 0 ∨ vx + vy ≤ ordAt W 0 (ι W.a₁ * x * y) := by
      rw [mul_assoc]
      exact (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr (le_of_eq hxy_v.symm))).imp
        id (fun h => by omega)
    have h2 : ι W.a₃ * y = 0 ∨ vx + vy ≤ ordAt W 0 (ι W.a₃ * y) :=
      (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) (Or.inr (by omega : vx + vy ≤ ordAt W 0 y))).imp
        id (fun h => by omega)
    exact (ordAt_zero_ge_of_add W hΔ h1 h2).imp id (fun h => by omega)
  have h_lhs_eq : y ^ 2 + ι W.a₁ * x * y + ι W.a₃ * y = y ^ 2 + (ι W.a₁ * x * y + ι W.a₃ * y) := by ring
  have h_lhs := ordAt_zero_add_eq_left_or W hΔ (pow_ne_zero 2 hy0) hv_y2 h_lhs_rest
  rw [← h_lhs_eq, hEq', h_rhs.2] at h_lhs
  have h23 : 2 * vy = 3 * vx := h_lhs.2.symm
  have hvt : ordAt W 0 (-x / y) = vx - vy := by
    rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr hx0) hy0, ordAt_neg W hΔ 0]
  have hvs : ordAt W 0 (-1 / y) = -vy := by
    rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr one_ne_zero) hy0, ordAt_neg W hΔ 0,
      ordAt_one W hΔ 0, zero_sub]
  exact ⟨hy0, h23, by omega, by omega⟩

/-- For any affine point `(x, y)` in the formal neighborhood `v_0(x) < 0`, `t(P) + t(-P)` has
valuation `≥ 2`. -/
private lemma formalParam_neg_sum (hΔ : W.Δ ≠ 0) {x y : W.FunctionField}
    (hEq : (W.baseChange W.FunctionField).Equation x y)
    (hx0 : x ≠ 0) (hvx : ordAt W 0 x < 0) :
    let y' := (W.baseChange W.FunctionField).negY x y
    y' ≠ 0 ∧ (-x / y + -x / y' = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (-x / y + -x / y')) := by
  intro y'
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (ι c) := ordAt_zero_const_ge W hΔ
  obtain ⟨hy0, h23, _, _⟩ := formalNbhd_coords W hΔ hEq hx0 hvx
  have hsum_y : y + y' = -(ι W.a₁ * x + ι W.a₃) := by
    dsimp only [y']; change y + (-y - ι W.a₁ * x - ι W.a₃) = _; ring
  have h_ax_a3 : ι W.a₁ * x + ι W.a₃ = 0 ∨ ordAt W 0 x ≤ ordAt W 0 (ι W.a₁ * x + ι W.a₃) :=
    ordAt_zero_ge_of_add W hΔ
      ((ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr le_rfl)).imp id (fun h => by omega))
      ((hι W.a₃).imp id (fun h => by omega))
  have hy'_spec : y' ≠ 0 ∧ ordAt W 0 y' = ordAt W 0 y := by
    have hy'_eq : y' = (-y) + (-(ι W.a₁ * x + ι W.a₃)) := by
      dsimp only [y']; change -y - ι W.a₁ * x - ι W.a₃ = _; ring
    rw [hy'_eq]
    have hneg_rest : -(ι W.a₁ * x + ι W.a₃) = 0 ∨
        ordAt W 0 y < ordAt W 0 (-(ι W.a₁ * x + ι W.a₃)) := by
      rcases h_ax_a3 with h0 | hge
      · exact Or.inl (by rw [h0, neg_zero])
      · exact Or.inr (by rw [ordAt_neg W hΔ 0]; omega)
    exact ordAt_zero_add_eq_left_or W hΔ (neg_ne_zero.mpr hy0) (ordAt_neg W hΔ 0 y) hneg_rest
  refine ⟨hy'_spec.1, ?_⟩
  have hcomb : -x / y + -x / y' = x * (ι W.a₁ * x + ι W.a₃) / (y * y') := by
    rw [eq_div_iff (mul_ne_zero hy0 hy'_spec.1)]
    calc (-x / y + -x / y') * (y * y')
        = -x * (y + y') := by field_simp [hy0, hy'_spec.1]; ring
      _ = x * (ι W.a₁ * x + ι W.a₃) := by rw [hsum_y]; ring
  rw [hcomb]
  have hnum : x * (ι W.a₁ * x + ι W.a₃) = 0 ∨
      2 * ordAt W 0 x ≤ ordAt W 0 (x * (ι W.a₁ * x + ι W.a₃)) :=
    (ordAt_zero_ge_of_mul W hΔ (Or.inr le_rfl) h_ax_a3).imp id (fun h => by omega)
  rcases hnum with h0 | hge
  · exact Or.inl (by rw [h0, zero_div])
  · by_cases hn0 : x * (ι W.a₁ * x + ι W.a₃) = 0
    · exact Or.inl (by rw [hn0, zero_div])
    · refine Or.inr ?_
      rw [ordAt_div W hΔ 0 hn0 (mul_ne_zero hy0 hy'_spec.1),
        ordAt_mul W hΔ 0 hy0 hy'_spec.1, hy'_spec.2]
      omega

/-- Line parameters `(lam, nu)` in `(t, s)` coordinates for two non-opposite affine points in `E₁`. -/
private lemma formalParam_line_params (hΔ : W.Δ ≠ 0) {x₁ y₁ x₂ y₂ : W.FunctionField}
    (hns₁ : (W.baseChange W.FunctionField).Nonsingular x₁ y₁)
    (hns₂ : (W.baseChange W.FunctionField).Nonsingular x₂ y₂)
    (hx₁0 : x₁ ≠ 0) (hvx₁ : ordAt W 0 x₁ < 0)
    (hx₂0 : x₂ ≠ 0) (hvx₂ : ordAt W 0 x₂ < 0)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange W.FunctionField).negY x₂ y₂))
    (ℓ c lam nu t₁ s₁ t₂ s₂ : W.FunctionField)
    (hℓ : ℓ = (W.baseChange W.FunctionField).slope x₁ x₂ y₁ y₂)
    (hc : c = y₁ - ℓ * x₁) (hlam : lam = -ℓ / c) (hnu : nu = -1 / c)
    (ht₁ : t₁ = -x₁ / y₁) (hs₁ : s₁ = -1 / y₁) (ht₂ : t₂ = -x₂ / y₂) (hs₂ : s₂ = -1 / y₂) :
    c ≠ 0 ∧ (lam = 0 ∨ (2 : ℤ) ≤ ordAt W 0 lam) ∧ (nu = 0 ∨ (3 : ℤ) ≤ ordAt W 0 nu) ∧
    (s₁ = lam * t₁ + nu) ∧ (s₂ = lam * t₂ + nu) := by
  subst hℓ hc hlam hnu ht₁ hs₁ ht₂ hs₂
  set ℓ := (W.baseChange W.FunctionField).slope x₁ x₂ y₁ y₂
  set c := y₁ - ℓ * x₁
  set lam := -ℓ / c
  set nu := -1 / c
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  have hι : ∀ a : K, ι a = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (ι a) := ordAt_zero_const_ge W hΔ
  obtain ⟨hy₁0, h23₁, hvt₁, hvs₁⟩ := formalNbhd_coords W hΔ hns₁.1 hx₁0 hvx₁
  obtain ⟨hy₂0, h23₂, hvt₂, hvs₂⟩ := formalNbhd_coords W hΔ hns₂.1 hx₂0 hvx₂
  set t₁ := -x₁ / y₁
  set s₁ := -1 / y₁
  set t₂ := -x₂ / y₂
  set s₂ := -1 / y₂
  have ht₁0 : t₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₁0) hy₁0
  have hs₁0 : s₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₁0
  have ht₂0 : t₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₂0) hy₂0
  have hs₂0 : s₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₂0
  have hvs₁_ge3 : (3 : ℤ) ≤ ordAt W 0 s₁ := by omega
  have hvs₂_ge3 : (3 : ℤ) ≤ ordAt W 0 s₂ := by omega
  have hE₁ : s₁ = t₁ ^ 3 + ι W.a₁ * t₁ * s₁ + ι W.a₂ * t₁ ^ 2 * s₁ +
      ι W.a₃ * s₁ ^ 2 + ι W.a₄ * t₁ * s₁ ^ 2 + ι W.a₆ * s₁ ^ 3 := by
    have hEq := (WeierstrassCurve.Affine.equation_iff ..).mp hns₁.1
    change y₁ ^ 2 + ι W.a₁ * x₁ * y₁ + ι W.a₃ * y₁ =
      x₁ ^ 3 + ι W.a₂ * x₁ ^ 2 + ι W.a₄ * x₁ + ι W.a₆ at hEq
    have hx : x₁ = t₁ / s₁ := by dsimp only [t₁, s₁]; field_simp [hy₁0]
    have hy : y₁ = -1 / s₁ := by dsimp only [s₁]; field_simp [hy₁0]
    rw [hx, hy] at hEq; field_simp [hs₁0] at hEq; linear_combination hEq
  have hE₂ : s₂ = t₂ ^ 3 + ι W.a₁ * t₂ * s₂ + ι W.a₂ * t₂ ^ 2 * s₂ +
      ι W.a₃ * s₂ ^ 2 + ι W.a₄ * t₂ * s₂ ^ 2 + ι W.a₆ * s₂ ^ 3 := by
    have hEq := (WeierstrassCurve.Affine.equation_iff ..).mp hns₂.1
    change y₂ ^ 2 + ι W.a₁ * x₂ * y₂ + ι W.a₃ * y₂ =
      x₂ ^ 3 + ι W.a₂ * x₂ ^ 2 + ι W.a₄ * x₂ + ι W.a₆ at hEq
    have hx : x₂ = t₂ / s₂ := by dsimp only [t₂, s₂]; field_simp [hy₂0]
    have hy : y₂ = -1 / s₂ := by dsimp only [s₂]; field_simp [hy₂0]
    rw [hx, hy] at hEq; field_simp [hs₂0] at hEq; linear_combination hEq
  have hc0 : c ≠ 0 := by
    by_cases hx12 : x₁ = x₂
    · have hy12 : y₁ ≠ (W.baseChange W.FunctionField).negY x₂ y₂ := fun h => hxy ⟨hx12, h⟩
      have hy_eq : y₁ = y₂ :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq hns₁.1 hns₂.1 hx12).resolve_right hy12
      have hℓ_tan : ℓ = (3 * x₁ ^ 2 + 2 * ι W.a₂ * x₁ + ι W.a₄ - ι W.a₁ * y₁) /
          (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) := by
        dsimp only [ℓ]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne hx12 hy12]
        congr 1; change y₁ - (-y₁ - ι W.a₁ * x₁ - ι W.a₃) = _; ring
      have hden_ne : 2 * y₁ + ι W.a₁ * x₁ + ι W.a₃ ≠ 0 := by
        intro h0; apply hy12
        rw [← hx12, ← hy_eq]; change y₁ = -y₁ - ι W.a₁ * x₁ - ι W.a₃
        linear_combination h0
      have hEq1 := (WeierstrassCurve.Affine.equation_iff ..).mp hns₁.1
      change y₁ ^ 2 + ι W.a₁ * x₁ * y₁ + ι W.a₃ * y₁ =
        x₁ ^ 3 + ι W.a₂ * x₁ ^ 2 + ι W.a₄ * x₁ + ι W.a₆ at hEq1
      have hℓ_mul : ℓ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) =
          3 * x₁ ^ 2 + 2 * ι W.a₂ * x₁ + ι W.a₄ - ι W.a₁ * y₁ := by
        rw [hℓ_tan, div_mul_cancel₀ _ hden_ne]
      have hc_mul : c * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) =
          -(x₁ ^ 3) + (ι W.a₄ * x₁ + 2 * ι W.a₆ - ι W.a₃ * y₁) := by
        have hc_def : c * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) =
            y₁ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) -
              (ℓ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃)) * x₁ := by dsimp only [c]; ring
        rw [hc_def, hℓ_mul]; linear_combination 2 * hEq1
      have hv_negx3 : ordAt W 0 (-(x₁ ^ 3)) = 3 * ordAt W 0 x₁ := by
        rw [ordAt_neg W hΔ 0, ordAt_pow W hΔ 0 hx₁0 3]; ring
      have hrest_gt : ι W.a₄ * x₁ + 2 * ι W.a₆ - ι W.a₃ * y₁ = 0 ∨
          3 * ordAt W 0 x₁ < ordAt W 0 (ι W.a₄ * x₁ + 2 * ι W.a₆ - ι W.a₃ * y₁) := by
        have ha4 : ι W.a₄ * x₁ = 0 ∨ ordAt W 0 y₁ ≤ ordAt W 0 (ι W.a₄ * x₁) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) (Or.inr le_rfl)).imp id (fun h => by omega)
        have ha6 : (2 : W.FunctionField) * ι W.a₆ = 0 ∨
            ordAt W 0 y₁ ≤ ordAt W 0 (2 * ι W.a₆) := by
          have h2 : (2 : W.FunctionField) * ι W.a₆ = ι (2 * W.a₆) := by rw [map_mul, map_ofNat]
          rw [h2]; exact (hι (2 * W.a₆)).imp id (fun h => by omega)
        have ha3 : ι W.a₃ * y₁ = 0 ∨ ordAt W 0 y₁ ≤ ordAt W 0 (ι W.a₃ * y₁) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) (Or.inr le_rfl)).imp id (fun h => by omega)
        exact (ordAt_zero_ge_of_sub W hΔ (ordAt_zero_ge_of_add W hΔ ha4 ha6) ha3).imp
          id (fun h => by omega)
      have hne := (ordAt_zero_add_eq_left_or W hΔ (neg_ne_zero.mpr (pow_ne_zero 3 hx₁0))
        hv_negx3 hrest_gt).1
      intro hc_zero; rw [hc_zero, zero_mul] at hc_mul; exact hne hc_mul.symm
    · intro hc_zero
      have hℓ_sec : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx12
      have ht12 : t₁ = t₂ := by
        dsimp only [c] at hc_zero; rw [hℓ_sec] at hc_zero
        have hxy_eq : x₁ * y₂ = x₂ * y₁ := by
          have h0 := mul_eq_zero_of_left hc_zero (x₁ - x₂)
          field_simp [sub_ne_zero.mpr hx12] at h0
          linear_combination h0
        dsimp only [t₁, t₂]; field_simp [hy₁0, hy₂0]; linear_combination -hxy_eq
      have hsub : (s₂ - s₁) * (1 - ι W.a₁ * t₁ - ι W.a₂ * t₁ ^ 2 -
          ι W.a₃ * (s₁ + s₂) - ι W.a₄ * t₁ * (s₁ + s₂) - ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) = 0 := by
        rw [← ht12] at hE₂; linear_combination hE₂ - hE₁
      set U := ι W.a₁ * t₁ + ι W.a₂ * t₁ ^ 2 + ι W.a₃ * (s₁ + s₂) +
        ι W.a₄ * t₁ * (s₁ + s₂) + ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)
      have hU_ge1 : U = 0 ∨ (1 : ℤ) ≤ ordAt W 0 U := by
        have hs12 : s₁ + s₂ = 0 ∨ (3 : ℤ) ≤ ordAt W 0 (s₁ + s₂) :=
          ordAt_zero_ge_of_add W hΔ (Or.inr hvs₁_ge3) (Or.inr hvs₂_ge3)
        have hs_sq : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 = 0 ∨ (6 : ℤ) ≤ ordAt W 0 (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) :=
          ordAt_zero_ge_of_add W hΔ
            (ordAt_zero_ge_of_add W hΔ
              (Or.inr (by rw [ordAt_pow W hΔ 0 hs₁0 2]; omega))
              (Or.inr (by rw [ordAt_mul W hΔ 0 hs₁0 hs₂0]; omega)))
            (Or.inr (by rw [ordAt_pow W hΔ 0 hs₂0 2]; omega))
        have h1 : ι W.a₁ * t₁ = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₁ * t₁) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr hvt₁)).imp id (fun h => by omega)
        have h2 : ι W.a₂ * t₁ ^ 2 = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₂ * t₁ ^ 2) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₂)
            (Or.inr (by rw [ordAt_pow W hΔ 0 ht₁0 2]; omega : (2 : ℤ) ≤ ordAt W 0 (t₁ ^ 2)))).imp
            id (fun h => by omega)
        have h3 : ι W.a₃ * (s₁ + s₂) = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₃ * (s₁ + s₂)) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) hs12).imp id (fun h => by omega)
        have h4 : ι W.a₄ * t₁ * (s₁ + s₂) = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₄ * t₁ * (s₁ + s₂)) :=
          (ordAt_zero_ge_of_mul W hΔ
            (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) (Or.inr hvt₁)) hs12).imp id (fun h => by omega)
        have h5 : ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) = 0 ∨
            (1 : ℤ) ≤ ordAt W 0 (ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₆) hs_sq).imp id (fun h => by omega)
        exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ
          (ordAt_zero_ge_of_add W hΔ h1 h2) h3) h4) h5
      have h1U_ne : (1 : W.FunctionField) - U ≠ 0 := by
        rw [sub_eq_add_neg]
        refine (ordAt_zero_add_eq_left_or W hΔ one_ne_zero (ordAt_one W hΔ 0) ?_).1
        rcases hU_ge1 with h0 | hge
        · exact Or.inl (by rw [h0, neg_zero])
        · exact Or.inr (by rw [ordAt_neg W hΔ 0]; omega)
      have hfac_eq : 1 - ι W.a₁ * t₁ - ι W.a₂ * t₁ ^ 2 -
          ι W.a₃ * (s₁ + s₂) - ι W.a₄ * t₁ * (s₁ + s₂) - ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) = 1 - U := by
        dsimp only [U]; ring
      rw [hfac_eq] at hsub
      have hs12_eq : s₁ = s₂ := (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h1U_ne)).symm
      apply hx12
      calc x₁ = t₁ / s₁ := by dsimp only [t₁, s₁]; field_simp [hy₁0]
        _ = t₂ / s₂ := by rw [ht12, hs12_eq]
        _ = x₂ := by dsimp only [t₂, s₂]; field_simp [hy₂0]
  have hs₁_line : s₁ = lam * t₁ + nu := by
    dsimp only [lam, nu, t₁, s₁]
    field_simp [hc0, hy₁0]
    dsimp only [c]; ring
  have hs₂_line : s₂ = lam * t₂ + nu := by
    by_cases hx12 : x₁ = x₂
    · have hy12 : y₁ ≠ (W.baseChange W.FunctionField).negY x₂ y₂ := fun h => hxy ⟨hx12, h⟩
      have hy_eq : y₁ = y₂ :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq hns₁.1 hns₂.1 hx12).resolve_right hy12
      have ht_eq : t₁ = t₂ := by dsimp only [t₁, t₂]; rw [hx12, hy_eq]
      have hs_eq : s₁ = s₂ := by dsimp only [s₁, s₂]; rw [hy_eq]
      rw [← ht_eq, ← hs_eq]; exact hs₁_line
    · have hℓ_sec : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx12
      have hc2_eq : y₂ - ℓ * x₂ = c := by
        dsimp only [c]; rw [hℓ_sec]; field_simp [sub_ne_zero.mpr hx12]; ring
      dsimp only [lam, nu, t₂, s₂]
      have hc2' : c = y₂ - ℓ * x₂ := hc2_eq.symm
      field_simp [hc0, hy₂0]
      linear_combination -hc2'
  have hlam_ge2 : lam = 0 ∨ (2 : ℤ) ≤ ordAt W 0 lam := by
    set N := t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + ι W.a₁ * s₁ + ι W.a₂ * s₁ * (t₁ + t₂) + ι W.a₄ * s₁ ^ 2
    set D := 1 - ι W.a₁ * t₂ - ι W.a₂ * t₂ ^ 2 - ι W.a₃ * (s₁ + s₂) -
      ι W.a₄ * t₂ * (s₁ + s₂) - ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)
    have hD_spec : D ≠ 0 ∧ ordAt W 0 D = 0 := by
      set U := ι W.a₁ * t₂ + ι W.a₂ * t₂ ^ 2 + ι W.a₃ * (s₁ + s₂) +
        ι W.a₄ * t₂ * (s₁ + s₂) + ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)
      have hD_eq : D = 1 + (-U) := by dsimp only [D, U]; ring
      have hU_ge1 : U = 0 ∨ (1 : ℤ) ≤ ordAt W 0 U := by
        have hs12 : s₁ + s₂ = 0 ∨ (3 : ℤ) ≤ ordAt W 0 (s₁ + s₂) :=
          ordAt_zero_ge_of_add W hΔ (Or.inr hvs₁_ge3) (Or.inr hvs₂_ge3)
        have hs_sq : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 = 0 ∨ (6 : ℤ) ≤ ordAt W 0 (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) :=
          ordAt_zero_ge_of_add W hΔ
            (ordAt_zero_ge_of_add W hΔ
              (Or.inr (by rw [ordAt_pow W hΔ 0 hs₁0 2]; omega))
              (Or.inr (by rw [ordAt_mul W hΔ 0 hs₁0 hs₂0]; omega)))
            (Or.inr (by rw [ordAt_pow W hΔ 0 hs₂0 2]; omega))
        have h1 : ι W.a₁ * t₂ = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₁ * t₂) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr hvt₂)).imp id (fun h => by omega)
        have h2 : ι W.a₂ * t₂ ^ 2 = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₂ * t₂ ^ 2) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₂)
            (Or.inr (by rw [ordAt_pow W hΔ 0 ht₂0 2]; omega : (2 : ℤ) ≤ ordAt W 0 (t₂ ^ 2)))).imp
            id (fun h => by omega)
        have h3 : ι W.a₃ * (s₁ + s₂) = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₃ * (s₁ + s₂)) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) hs12).imp id (fun h => by omega)
        have h4 : ι W.a₄ * t₂ * (s₁ + s₂) = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₄ * t₂ * (s₁ + s₂)) :=
          (ordAt_zero_ge_of_mul W hΔ
            (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) (Or.inr hvt₂)) hs12).imp id (fun h => by omega)
        have h5 : ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) = 0 ∨
            (1 : ℤ) ≤ ordAt W 0 (ι W.a₆ * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) :=
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₆) hs_sq).imp id (fun h => by omega)
        exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ
          (ordAt_zero_ge_of_add W hΔ h1 h2) h3) h4) h5
      rw [hD_eq]
      refine ordAt_zero_add_eq_left_or W hΔ one_ne_zero (ordAt_one W hΔ 0) ?_
      rcases hU_ge1 with h0 | hge
      · exact Or.inl (by rw [h0, neg_zero])
      · exact Or.inr (by rw [ordAt_neg W hΔ 0]; omega)
    have hlam_eq : lam = N / D := by
      rw [eq_div_iff hD_spec.1]
      by_cases hx12 : x₁ = x₂
      · have hy12 : y₁ ≠ (W.baseChange W.FunctionField).negY x₂ y₂ := fun h => hxy ⟨hx12, h⟩
        have hy_eq : y₁ = y₂ :=
          (WeierstrassCurve.Affine.Y_eq_of_X_eq hns₁.1 hns₂.1 hx12).resolve_right hy12
        have ht_eq : t₁ = t₂ := by dsimp only [t₁, t₂]; rw [hx12, hy_eq]
        have hs_eq : s₁ = s₂ := by dsimp only [s₁, s₂]; rw [hy_eq]
        have hden_ne : 2 * y₁ + ι W.a₁ * x₁ + ι W.a₃ ≠ 0 := by
          intro h0; apply hy12
          rw [← hx12, ← hy_eq]; change y₁ = -y₁ - ι W.a₁ * x₁ - ι W.a₃
          linear_combination h0
        have hℓ_mul : ℓ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) =
            3 * x₁ ^ 2 + 2 * ι W.a₂ * x₁ + ι W.a₄ - ι W.a₁ * y₁ := by
          have hℓ_tan : ℓ = (3 * x₁ ^ 2 + 2 * ι W.a₂ * x₁ + ι W.a₄ - ι W.a₁ * y₁) /
              (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) := by
            dsimp only [ℓ]
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hx12 hy12]
            congr 1; change y₁ - (-y₁ - ι W.a₁ * x₁ - ι W.a₃) = _; ring
          rw [hℓ_tan, div_mul_cancel₀ _ hden_ne]
        have hEq1 := (WeierstrassCurve.Affine.equation_iff ..).mp hns₁.1
        change y₁ ^ 2 + ι W.a₁ * x₁ * y₁ + ι W.a₃ * y₁ =
          x₁ ^ 3 + ι W.a₂ * x₁ ^ 2 + ι W.a₄ * x₁ + ι W.a₆ at hEq1
        have hc_mul : c * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) =
            -x₁ ^ 3 + ι W.a₄ * x₁ + 2 * ι W.a₆ - ι W.a₃ * y₁ := by
          have hc_def : c * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) =
              y₁ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) -
                (ℓ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃)) * x₁ := by dsimp only [c]; ring
          rw [hc_def, hℓ_mul]; linear_combination 2 * hEq1
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc0 hden_ne) (pow_ne_zero 3 hs₁0))
        have hlam_c : c * lam = -ℓ := by dsimp only [lam]; field_simp [hc0]
        have hlhs : c * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) * s₁ ^ 3 * (lam * D) =
            -(ℓ * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃)) * s₁ ^ 3 * D := by
          linear_combination (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) * s₁ ^ 3 * D * hlam_c
        rw [hlhs, hℓ_mul]
        have hrhs : c * (2 * y₁ + ι W.a₁ * x₁ + ι W.a₃) * s₁ ^ 3 * N =
            (-x₁ ^ 3 + ι W.a₄ * x₁ + 2 * ι W.a₆ - ι W.a₃ * y₁) * s₁ ^ 3 * N := by
          rw [hc_mul]
        rw [hrhs]
        have hxs : x₁ * s₁ = t₁ := by dsimp only [t₁, s₁]; field_simp [hy₁0]
        have hys : y₁ * s₁ = -1 := by dsimp only [s₁]; field_simp [hy₁0]
        have hL_poly : -(3 * x₁ ^ 2 + 2 * ι W.a₂ * x₁ + ι W.a₄ - ι W.a₁ * y₁) * s₁ ^ 3 =
            -(3 * t₁ ^ 2 * s₁ + 2 * ι W.a₂ * t₁ * s₁ ^ 2 + ι W.a₄ * s₁ ^ 3 + ι W.a₁ * s₁ ^ 2) := by
          linear_combination -(3 * s₁ * (x₁ * s₁ + t₁) + 2 * ι W.a₂ * s₁ ^ 2) * hxs +
            ι W.a₁ * s₁ ^ 2 * hys
        have hR_poly : (-x₁ ^ 3 + ι W.a₄ * x₁ + 2 * ι W.a₆ - ι W.a₃ * y₁) * s₁ ^ 3 =
            -t₁ ^ 3 + ι W.a₄ * t₁ * s₁ ^ 2 + 2 * ι W.a₆ * s₁ ^ 3 + ι W.a₃ * s₁ ^ 2 := by
          linear_combination (-(x₁ * s₁) ^ 2 - (x₁ * s₁) * t₁ - t₁ ^ 2 + ι W.a₄ * s₁ ^ 2) * hxs -
            ι W.a₃ * s₁ ^ 2 * hys
        rw [hL_poly, hR_poly]
        dsimp only [N, D]
        rw [← ht_eq, ← hs_eq]
        linear_combination -(3 * t₁ ^ 2 + ι W.a₁ * s₁ + 2 * ι W.a₂ * t₁ * s₁ + ι W.a₄ * s₁ ^ 2) * hE₁
      · have ht_ne : t₂ - t₁ ≠ 0 := by
          intro h0
          have ht12 : t₂ = t₁ := sub_eq_zero.mp h0
          have hdiff : s₂ - s₁ = lam * (t₂ - t₁) := by linear_combination hs₂_line - hs₁_line
          rw [h0, mul_zero] at hdiff
          have hs12 : s₂ = s₁ := sub_eq_zero.mp hdiff
          apply hx12
          calc x₁ = t₁ / s₁ := by dsimp only [t₁, s₁]; field_simp [hy₁0]
            _ = t₂ / s₂ := by rw [ht12, hs12]
            _ = x₂ := by dsimp only [t₂, s₂]; field_simp [hy₂0]
        have hdiff_E : (s₂ - s₁) * D = (t₂ - t₁) * N := by
          dsimp only [N, D]; linear_combination hE₂ - hE₁
        have hlam_diff : s₂ - s₁ = lam * (t₂ - t₁) := by linear_combination hs₂_line - hs₁_line
        rw [hlam_diff] at hdiff_E
        exact mul_left_cancel₀ ht_ne (by linear_combination hdiff_E)
    have hN_ge2 : N = 0 ∨ (2 : ℤ) ≤ ordAt W 0 N := by
      have h1 : t₁ ^ 2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (t₁ ^ 2) :=
        Or.inr (by rw [ordAt_pow W hΔ 0 ht₁0 2]; omega)
      have h2 : t₁ * t₂ = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (t₁ * t₂) :=
        Or.inr (by rw [ordAt_mul W hΔ 0 ht₁0 ht₂0]; omega)
      have h3 : t₂ ^ 2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (t₂ ^ 2) :=
        Or.inr (by rw [ordAt_pow W hΔ 0 ht₂0 2]; omega)
      have h4 : ι W.a₁ * s₁ = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₁ * s₁) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr hvs₁_ge3)).imp id (fun h => by omega)
      have h5 : ι W.a₂ * s₁ * (t₁ + t₂) = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₂ * s₁ * (t₁ + t₂)) :=
        (ordAt_zero_ge_of_mul W hΔ
          (ordAt_zero_ge_of_mul W hΔ (hι W.a₂) (Or.inr hvs₁_ge3))
          (ordAt_zero_ge_of_add W hΔ (Or.inr hvt₁) (Or.inr hvt₂))).imp id (fun h => by omega)
      have h6 : ι W.a₄ * s₁ ^ 2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₄ * s₁ ^ 2) :=
        (ordAt_zero_ge_of_mul W hΔ (hι W.a₄)
          (Or.inr (by rw [ordAt_pow W hΔ 0 hs₁0 2]; omega : (6 : ℤ) ≤ ordAt W 0 (s₁ ^ 2)))).imp
          id (fun h => by omega)
      exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ
        (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ h1 h2) h3) h4) h5) h6
    rw [hlam_eq]
    rcases hN_ge2 with h0 | hge
    · exact Or.inl (by rw [h0, zero_div])
    · by_cases hN0 : N = 0
      · exact Or.inl (by rw [hN0, zero_div])
      · exact Or.inr (by rw [ordAt_div W hΔ 0 hN0 hD_spec.1, hD_spec.2, sub_zero]; exact hge)
  have hnu_ge3 : nu = 0 ∨ (3 : ℤ) ≤ ordAt W 0 nu := by
    have hnu_eq : nu = s₁ - lam * t₁ := by linear_combination -hs₁_line
    rw [hnu_eq]
    exact ordAt_zero_ge_of_sub W hΔ (Or.inr hvs₁_ge3)
      (ordAt_zero_ge_of_mul W hΔ hlam_ge2 (Or.inr hvt₁))
  exact ⟨hc0, hlam_ge2, hnu_ge3, hs₁_line, hs₂_line⟩

/-- **Formal group law mod `m_0^2` (valid in all characteristics):**
`InFormalNbhd` is closed under addition, and `formalParam (P₁ + P₂) ≡ formalParam P₁ + formalParam P₂ (mod m_0^2)`. -/
theorem formalParam_add (hΔ : W.Δ ≠ 0) {P₁ P₂ : (W.baseChange W.FunctionField).Point}
    (h₁ : InFormalNbhd W P₁) (h₂ : InFormalNbhd W P₂) :
    InFormalNbhd W (P₁ + P₂) ∧
    (formalParam W (P₁ + P₂) - (formalParam W P₁ + formalParam W P₂) = 0 ∨
      (2 : ℤ) ≤ ordAt W 0 (formalParam W (P₁ + P₂) - (formalParam W P₁ + formalParam W P₂))) := by
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (ι c) := ordAt_zero_const_ge W hΔ
  cases P₁ with
  | zero =>
    change InFormalNbhd W (0 + P₂) ∧
      (formalParam W (0 + P₂) - (formalParam W 0 + formalParam W P₂) = 0 ∨
        (2 : ℤ) ≤ ordAt W 0 (formalParam W (0 + P₂) - (formalParam W 0 + formalParam W P₂)))
    rw [zero_add]; exact ⟨h₂, Or.inl (by simp [formalParam])⟩
  | some x₁ y₁ hns₁ =>
    cases P₂ with
    | zero =>
      change InFormalNbhd W (Point.some x₁ y₁ hns₁ + 0) ∧
        (formalParam W (Point.some x₁ y₁ hns₁ + 0) -
            (formalParam W (Point.some x₁ y₁ hns₁) + formalParam W 0) = 0 ∨
          (2 : ℤ) ≤ ordAt W 0 (formalParam W (Point.some x₁ y₁ hns₁ + 0) -
            (formalParam W (Point.some x₁ y₁ hns₁) + formalParam W 0)))
      rw [add_zero]; exact ⟨h₁, Or.inl (by simp [formalParam])⟩
    | some x₂ y₂ hns₂ =>
      obtain ⟨hx₁0, hvx₁⟩ := h₁
      obtain ⟨hx₂0, hvx₂⟩ := h₂
      obtain ⟨hy₁0, _, hvt₁, _⟩ := formalNbhd_coords W hΔ hns₁.1 hx₁0 hvx₁
      obtain ⟨hy₂0, _, hvt₂, _⟩ := formalNbhd_coords W hΔ hns₂.1 hx₂0 hvx₂
      by_cases hxy : x₁ = x₂ ∧ y₁ = (W.baseChange W.FunctionField).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        refine ⟨trivial, ?_⟩
        have hns := (formalParam_neg_sum W hΔ hns₂.1 hx₂0 hvx₂).2
        have heq : formalParam W 0 - (formalParam W (.some x₁ y₁ hns₁) + formalParam W (.some x₂ y₂ hns₂)) =
            -(-x₂ / y₂ + -x₂ / (W.baseChange W.FunctionField).negY x₂ y₂) := by
          simp only [formalParam, hxy.1, hxy.2]; ring
        rw [heq]
        rcases hns with h0 | hge
        · exact Or.inl (by rw [h0, neg_zero])
        · exact Or.inr (by rwa [ordAt_neg W hΔ 0])
      · rw [Point.add_some hxy]
        set t₁ := -x₁ / y₁
        set s₁ := -1 / y₁
        set t₂ := -x₂ / y₂
        set s₂ := -1 / y₂
        have hs₁0 : s₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₁0
        have hs₂0 : s₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₂0
        set ℓ := (W.baseChange W.FunctionField).slope x₁ x₂ y₁ y₂
        set x₃ := (W.baseChange W.FunctionField).addX x₁ x₂ ℓ
        set y₃ := (W.baseChange W.FunctionField).addY x₁ x₂ y₁ ℓ
        set c := y₁ - ℓ * x₁
        set lam := -ℓ / c
        set nu := -1 / c
        obtain ⟨hc0, hlam_ge2, hnu_ge3, hs₁_line, hs₂_line⟩ :=
          formalParam_line_params W hΔ hns₁ hns₂ hx₁0 hvx₁ hx₂0 hvx₂ hxy
            ℓ c lam nu t₁ s₁ t₂ s₂ rfl rfl rfl rfl rfl rfl rfl rfl
        have hnu0 : nu ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hc0
        let y₃' := ℓ * x₃ + c
        have hy₃'_neg : y₃ = (W.baseChange W.FunctionField).negY x₃ y₃' := by
          dsimp only [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, y₃', c]
          ring
        obtain ⟨hcoeff_2, hcoeff_1, hcoeff_0⟩ :=
          addPolynomial_vieta (W.baseChange W.FunctionField) hns₁.1 hns₂.1 hxy ℓ x₃ c rfl rfl rfl
        have ha1 : (W.baseChange W.FunctionField).a₁ = ι W.a₁ := rfl
        have ha2 : (W.baseChange W.FunctionField).a₂ = ι W.a₂ := rfl
        have ha3 : (W.baseChange W.FunctionField).a₃ = ι W.a₃ := rfl
        have ha4 : (W.baseChange W.FunctionField).a₄ = ι W.a₄ := rfl
        have ha6 : (W.baseChange W.FunctionField).a₆ = ι W.a₆ := rfl
        rw [ha1, ha2] at hcoeff_2
        rw [ha1, ha3, ha4] at hcoeff_1
        rw [ha3, ha6] at hcoeff_0
        let c3 := 1 + ι W.a₂ * lam + ι W.a₄ * lam ^ 2 + ι W.a₆ * lam ^ 3
        let c2 := ι W.a₁ * lam + ι W.a₂ * nu + ι W.a₃ * lam ^ 2 +
          2 * ι W.a₄ * lam * nu + 3 * ι W.a₆ * lam ^ 2 * nu
        have hℓ_eq : ℓ = lam / nu := by
          dsimp only [lam, nu]; rw [div_div_div_cancel_right₀ hc0, neg_div_neg_eq, div_one]
        have hc_eq : c = -1 / nu := by dsimp only [nu]; field_simp [hc0]
        have hx₁_val : 1 - x₁ * lam = nu / s₁ := by
          have hx : x₁ = t₁ / s₁ := by dsimp only [t₁, s₁]; field_simp [hy₁0]
          rw [hx]; field_simp [hs₁0]; linear_combination hs₁_line
        have hx₂_val : 1 - x₂ * lam = nu / s₂ := by
          have hx : x₂ = t₂ / s₂ := by dsimp only [t₂, s₂]; field_simp [hy₂0]
          rw [hx]; field_simp [hs₂0]; linear_combination hs₂_line
        have hprod_c3 : (1 - x₁ * lam) * (1 - x₂ * lam) * (1 - x₃ * lam) = c3 := by
          have h1 : (1 - x₁ * lam) * (1 - x₂ * lam) * (1 - x₃ * lam) =
              1 - (x₁ + x₂ + x₃) * lam + (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * lam ^ 2 -
                (x₁ * x₂ * x₃) * lam ^ 3 := by ring
          rw [h1, hcoeff_2, hcoeff_1, hcoeff_0, hℓ_eq, hc_eq]
          dsimp only [c3]
          field_simp [hnu0]
          ring
        have hc3_spec : c3 ≠ 0 ∧ ordAt W 0 c3 = 0 := by
          have hrest : ι W.a₂ * lam + ι W.a₄ * lam ^ 2 + ι W.a₆ * lam ^ 3 = 0 ∨
              (2 : ℤ) ≤ ordAt W 0 (ι W.a₂ * lam + ι W.a₄ * lam ^ 2 + ι W.a₆ * lam ^ 3) := by
            have h1 : ι W.a₂ * lam = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₂ * lam) :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₂) hlam_ge2).imp id (fun h => by omega)
            have hlam2 : lam ^ 2 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (lam ^ 2) := by
              rw [sq]; exact ordAt_zero_ge_of_mul W hΔ hlam_ge2 hlam_ge2
            have hlam3 : lam ^ 3 = 0 ∨ (6 : ℤ) ≤ ordAt W 0 (lam ^ 3) := by
              rw [pow_succ]; exact ordAt_zero_ge_of_mul W hΔ hlam2 hlam_ge2
            have h2 : ι W.a₄ * lam ^ 2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₄ * lam ^ 2) :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) hlam2).imp id (fun h => by omega)
            have h3 : ι W.a₆ * lam ^ 3 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₆ * lam ^ 3) :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₆) hlam3).imp id (fun h => by omega)
            exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ h1 h2) h3
          have heq : c3 = 1 + (ι W.a₂ * lam + ι W.a₄ * lam ^ 2 + ι W.a₆ * lam ^ 3) := by
            dsimp only [c3]; ring
          rw [heq]
          exact ordAt_zero_add_eq_left_or W hΔ one_ne_zero (ordAt_one W hΔ 0)
            (hrest.imp id (fun h => by omega))
        have h1_x3_lam : 1 - x₃ * lam ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hprod_c3; exact hc3_spec.1 hprod_c3.symm
        have hy₃'_eq : y₃' = -(1 - x₃ * lam) / nu := by
          dsimp only [y₃']; rw [hℓ_eq, hc_eq]; field_simp [hnu0]; ring
        have hy₃'0 : y₃' ≠ 0 := by
          rw [hy₃'_eq]; exact div_ne_zero (neg_ne_zero.mpr h1_x3_lam) hnu0
        set t₃' := -x₃ / y₃'
        set s₃' := -1 / y₃'
        have hvieta : c3 * (t₁ + t₂ + t₃') = -c2 := by
          have ht₁_eq : t₁ = x₁ * nu / (1 - x₁ * lam) := by
            rw [hx₁_val]; dsimp only [t₁, s₁]; field_simp [hnu0, hs₁0, hy₁0]
          have ht₂_eq : t₂ = x₂ * nu / (1 - x₂ * lam) := by
            rw [hx₂_val]; dsimp only [t₂, s₂]; field_simp [hnu0, hs₂0, hy₂0]
          have ht₃'_eq : t₃' = x₃ * nu / (1 - x₃ * lam) := by
            dsimp only [t₃']; rw [hy₃'_eq]; field_simp [hnu0, h1_x3_lam]
          rw [← hprod_c3, ht₁_eq, ht₂_eq, ht₃'_eq]
          have h1_ne : 1 - x₁ * lam ≠ 0 := by rw [hx₁_val]; exact div_ne_zero hnu0 hs₁0
          have h2_ne : 1 - x₂ * lam ≠ 0 := by rw [hx₂_val]; exact div_ne_zero hnu0 hs₂0
          have hcomb : (1 - x₁ * lam) * (1 - x₂ * lam) * (1 - x₃ * lam) *
              (x₁ * nu / (1 - x₁ * lam) + x₂ * nu / (1 - x₂ * lam) + x₃ * nu / (1 - x₃ * lam)) =
              nu * ((x₁ + x₂ + x₃) - 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * lam +
                3 * (x₁ * x₂ * x₃) * lam ^ 2) := by
            have ht1 : (1 - x₁ * lam) * (1 - x₂ * lam) * (1 - x₃ * lam) * (x₁ * nu / (1 - x₁ * lam)) =
                x₁ * nu * (1 - x₂ * lam) * (1 - x₃ * lam) := by
              calc _ = ((1 - x₁ * lam) * (x₁ * nu / (1 - x₁ * lam))) *
                    ((1 - x₂ * lam) * (1 - x₃ * lam)) := by ring
                _ = x₁ * nu * ((1 - x₂ * lam) * (1 - x₃ * lam)) := by rw [mul_div_cancel₀ _ h1_ne]
                _ = _ := by ring
            have ht2 : (1 - x₁ * lam) * (1 - x₂ * lam) * (1 - x₃ * lam) * (x₂ * nu / (1 - x₂ * lam)) =
                x₂ * nu * (1 - x₁ * lam) * (1 - x₃ * lam) := by
              calc _ = ((1 - x₂ * lam) * (x₂ * nu / (1 - x₂ * lam))) *
                    ((1 - x₁ * lam) * (1 - x₃ * lam)) := by ring
                _ = x₂ * nu * ((1 - x₁ * lam) * (1 - x₃ * lam)) := by rw [mul_div_cancel₀ _ h2_ne]
                _ = _ := by ring
            have ht3 : (1 - x₁ * lam) * (1 - x₂ * lam) * (1 - x₃ * lam) * (x₃ * nu / (1 - x₃ * lam)) =
                x₃ * nu * (1 - x₁ * lam) * (1 - x₂ * lam) := by
              calc _ = ((1 - x₃ * lam) * (x₃ * nu / (1 - x₃ * lam))) *
                    ((1 - x₁ * lam) * (1 - x₂ * lam)) := by ring
                _ = x₃ * nu * ((1 - x₁ * lam) * (1 - x₂ * lam)) := by rw [mul_div_cancel₀ _ h1_x3_lam]
                _ = _ := by ring
            rw [mul_add, mul_add, ht1, ht2, ht3]
            ring
          rw [hcomb, hcoeff_2, hcoeff_1, hcoeff_0, hℓ_eq, hc_eq]
          dsimp only [c2]
          field_simp [hnu0]
          ring
        have hc2_ge2 : c2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 c2 := by
          have hlam2 : lam ^ 2 = 0 ∨ (4 : ℤ) ≤ ordAt W 0 (lam ^ 2) := by
            rw [sq]; exact ordAt_zero_ge_of_mul W hΔ hlam_ge2 hlam_ge2
          have h1 : ι W.a₁ * lam = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₁ * lam) :=
            (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) hlam_ge2).imp id (fun h => by omega)
          have h2 : ι W.a₂ * nu = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₂ * nu) :=
            (ordAt_zero_ge_of_mul W hΔ (hι W.a₂) hnu_ge3).imp id (fun h => by omega)
          have h3 : ι W.a₃ * lam ^ 2 = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (ι W.a₃ * lam ^ 2) :=
            (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) hlam2).imp id (fun h => by omega)
          have h2c : (2 : W.FunctionField) * ι W.a₄ = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (2 * ι W.a₄) := by
            have heq : (2 : W.FunctionField) * ι W.a₄ = ι (2 * W.a₄) := by rw [map_mul, map_ofNat]
            rw [heq]; exact hι (2 * W.a₄)
          have h3c : (3 : W.FunctionField) * ι W.a₆ = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (3 * ι W.a₆) := by
            have heq : (3 : W.FunctionField) * ι W.a₆ = ι (3 * W.a₆) := by rw [map_mul, map_ofNat]
            rw [heq]; exact hι (3 * W.a₆)
          have h4 : 2 * ι W.a₄ * lam * nu = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (2 * ι W.a₄ * lam * nu) :=
            (ordAt_zero_ge_of_mul W hΔ (ordAt_zero_ge_of_mul W hΔ h2c hlam_ge2) hnu_ge3).imp
              id (fun h => by omega)
          have h5 : 3 * ι W.a₆ * lam ^ 2 * nu = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (3 * ι W.a₆ * lam ^ 2 * nu) :=
            (ordAt_zero_ge_of_mul W hΔ (ordAt_zero_ge_of_mul W hΔ h3c hlam2) hnu_ge3).imp
              id (fun h => by omega)
          exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ
            (ordAt_zero_ge_of_add W hΔ h1 h2) h3) h4) h5
        have hsum_ge2 : t₁ + t₂ + t₃' = 0 ∨ (2 : ℤ) ≤ ordAt W 0 (t₁ + t₂ + t₃') := by
          have heq : t₁ + t₂ + t₃' = -c2 / c3 :=
            eq_div_of_mul_eq hc3_spec.1 (by linear_combination hvieta)
          rw [heq]
          rcases hc2_ge2 with h0 | hge
          · exact Or.inl (by rw [h0, neg_zero, zero_div])
          · by_cases hc20 : c2 = 0
            · exact Or.inl (by rw [hc20, neg_zero, zero_div])
            · exact Or.inr (by rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr hc20) hc3_spec.1,
                ordAt_neg W hΔ 0, hc3_spec.2, sub_zero]; exact hge)
        have ht₃'_ge1 : t₃' = 0 ∨ (1 : ℤ) ≤ ordAt W 0 t₃' := by
          have heq : t₃' = (t₁ + t₂ + t₃') - (t₁ + t₂) := by ring
          rw [heq]
          exact ordAt_zero_ge_of_sub W hΔ (hsum_ge2.imp id (fun h => by omega))
            (ordAt_zero_ge_of_add W hΔ (Or.inr hvt₁) (Or.inr hvt₂))
        have hs₃'_line : s₃' = lam * t₃' + nu := by
          dsimp only [s₃', t₃']; rw [hy₃'_eq]; field_simp [hnu0, h1_x3_lam]; ring
        have hs₃'_ge3 : s₃' = 0 ∨ (3 : ℤ) ≤ ordAt W 0 s₃' := by
          rw [hs₃'_line]
          exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_mul W hΔ hlam_ge2 ht₃'_ge1) hnu_ge3
        have hs₃'0 : s₃' ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₃'0
        have hvs₃'_ge3 : (3 : ℤ) ≤ ordAt W 0 s₃' := hs₃'_ge3.resolve_left hs₃'0
        have hEq₃' : (W.baseChange W.FunctionField).Equation x₃ y₃' :=
          (WeierstrassCurve.Affine.equation_neg ..).mp
            (hy₃'_neg ▸ (WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy).1)
        have hE₃' : s₃' = t₃' ^ 3 + ι W.a₁ * t₃' * s₃' + ι W.a₂ * t₃' ^ 2 * s₃' +
            ι W.a₃ * s₃' ^ 2 + ι W.a₄ * t₃' * s₃' ^ 2 + ι W.a₆ * s₃' ^ 3 := by
          have hEq := (WeierstrassCurve.Affine.equation_iff ..).mp hEq₃'
          change y₃' ^ 2 + ι W.a₁ * x₃ * y₃' + ι W.a₃ * y₃' =
            x₃ ^ 3 + ι W.a₂ * x₃ ^ 2 + ι W.a₄ * x₃ + ι W.a₆ at hEq
          have hx : x₃ = t₃' / s₃' := by dsimp only [t₃', s₃']; field_simp [hy₃'0]
          have hy : y₃' = -1 / s₃' := by dsimp only [s₃']; field_simp [hy₃'0]
          rw [hx, hy] at hEq; field_simp [hs₃'0] at hEq; linear_combination hEq
        have ht₃'0 : t₃' ≠ 0 := by
          intro h0
          rw [h0] at hE₃'
          have hfac : s₃' * (1 - (ι W.a₃ * s₃' + ι W.a₆ * s₃' ^ 2)) = 0 := by
            linear_combination hE₃'
          have hU : ι W.a₃ * s₃' + ι W.a₆ * s₃' ^ 2 = 0 ∨
              (3 : ℤ) ≤ ordAt W 0 (ι W.a₃ * s₃' + ι W.a₆ * s₃' ^ 2) :=
            ordAt_zero_ge_of_add W hΔ
              ((ordAt_zero_ge_of_mul W hΔ (hι W.a₃) (Or.inr hvs₃'_ge3)).imp id (fun h => by omega))
              ((ordAt_zero_ge_of_mul W hΔ (hι W.a₆)
                (Or.inr (by rw [ordAt_pow W hΔ 0 hs₃'0 2]; omega : (6 : ℤ) ≤ ordAt W 0 (s₃' ^ 2)))).imp
                id (fun h => by omega))
          have h1U : (1 : W.FunctionField) - (ι W.a₃ * s₃' + ι W.a₆ * s₃' ^ 2) ≠ 0 := by
            rw [sub_eq_add_neg]
            refine (ordAt_zero_add_eq_left_or W hΔ one_ne_zero (ordAt_one W hΔ 0) ?_).1
            rcases hU with h0' | hge
            · exact Or.inl (by rw [h0', neg_zero])
            · exact Or.inr (by rw [ordAt_neg W hΔ 0]; omega)
          exact hs₃'0 ((mul_eq_zero.mp hfac).resolve_right h1U)
        have hvt₃'_ge1 : (1 : ℤ) ≤ ordAt W 0 t₃' := ht₃'_ge1.resolve_left ht₃'0
        have hvs₃'_eq : ordAt W 0 s₃' = 3 * ordAt W 0 t₃' := by
          set V := ι W.a₁ * t₃' + ι W.a₂ * t₃' ^ 2 + ι W.a₃ * s₃' +
            ι W.a₄ * t₃' * s₃' + ι W.a₆ * s₃' ^ 2
          have hfac : s₃' * (1 - V) = t₃' ^ 3 := by dsimp only [V]; linear_combination hE₃'
          have hV_ge1 : V = 0 ∨ (1 : ℤ) ≤ ordAt W 0 V := by
            have h1 : ι W.a₁ * t₃' = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₁ * t₃') :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₁) (Or.inr hvt₃'_ge1)).imp id (fun h => by omega)
            have h2 : ι W.a₂ * t₃' ^ 2 = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₂ * t₃' ^ 2) :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₂)
                (Or.inr (by rw [ordAt_pow W hΔ 0 ht₃'0 2]; omega : (2 : ℤ) ≤ ordAt W 0 (t₃' ^ 2)))).imp
                id (fun h => by omega)
            have h3 : ι W.a₃ * s₃' = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₃ * s₃') :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₃) (Or.inr hvs₃'_ge3)).imp id (fun h => by omega)
            have h4 : ι W.a₄ * t₃' * s₃' = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₄ * t₃' * s₃') :=
              (ordAt_zero_ge_of_mul W hΔ
                (ordAt_zero_ge_of_mul W hΔ (hι W.a₄) (Or.inr hvt₃'_ge1))
                (Or.inr hvs₃'_ge3)).imp id (fun h => by omega)
            have h5 : ι W.a₆ * s₃' ^ 2 = 0 ∨ (1 : ℤ) ≤ ordAt W 0 (ι W.a₆ * s₃' ^ 2) :=
              (ordAt_zero_ge_of_mul W hΔ (hι W.a₆)
                (Or.inr (by rw [ordAt_pow W hΔ 0 hs₃'0 2]; omega : (6 : ℤ) ≤ ordAt W 0 (s₃' ^ 2)))).imp
                id (fun h => by omega)
            exact ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ (ordAt_zero_ge_of_add W hΔ
              (ordAt_zero_ge_of_add W hΔ h1 h2) h3) h4) h5
          have h1V : (1 : W.FunctionField) - V ≠ 0 ∧ ordAt W 0 ((1 : W.FunctionField) - V) = 0 := by
            rw [sub_eq_add_neg]
            refine ordAt_zero_add_eq_left_or W hΔ one_ne_zero (ordAt_one W hΔ 0) ?_
            rcases hV_ge1 with h0' | hge
            · exact Or.inl (by rw [h0', neg_zero])
            · exact Or.inr (by rw [ordAt_neg W hΔ 0]; omega)
          have hord := congrArg (ordAt W 0) hfac
          rw [ordAt_mul W hΔ 0 hs₃'0 h1V.1, h1V.2, add_zero, ordAt_pow W hΔ 0 ht₃'0 3] at hord
          exact_mod_cast hord
        have hx₃_eq : x₃ = t₃' / s₃' := by dsimp only [t₃', s₃']; field_simp [hy₃'0]
        have hx₃0 : x₃ ≠ 0 := by rw [hx₃_eq]; exact div_ne_zero ht₃'0 hs₃'0
        have hvx₃ : ordAt W 0 x₃ < 0 := by
          rw [hx₃_eq, ordAt_div W hΔ 0 ht₃'0 hs₃'0, hvs₃'_eq]; omega
        refine ⟨⟨hx₃0, hvx₃⟩, ?_⟩
        have hneg3 := (formalParam_neg_sum W hΔ hEq₃' hx₃0 hvx₃).2
        have hsplit : formalParam W (.some x₃ y₃ (WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy)) -
            (formalParam W (.some x₁ y₁ hns₁) + formalParam W (.some x₂ y₂ hns₂)) =
            (-x₃ / y₃' + -x₃ / (W.baseChange W.FunctionField).negY x₃ y₃') - (t₁ + t₂ + t₃') := by
          simp only [formalParam, ← hy₃'_neg]
          dsimp only [t₁, t₂, t₃']; ring
        rw [hsplit]
        exact ordAt_zero_ge_of_sub W hΔ hneg3 hsum_ge2

lemma formalParam_nsmul_genericPoint (hΔ : W.Δ ≠ 0) (n : ℕ) :
    InFormalNbhd W (n • genericPoint W hΔ) ∧
    (formalParam W (n • genericPoint W hΔ) - (n : W.FunctionField) * formalParam W (genericPoint W hΔ) = 0 ∨
      (2 : ℤ) ≤ ordAt W 0 (formalParam W (n • genericPoint W hΔ) -
        (n : W.FunctionField) * formalParam W (genericPoint W hΔ))) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact ⟨trivial, Or.inl (by simp [formalParam])⟩
  | succ n ih =>
    have hG : InFormalNbhd W (genericPoint W hΔ) :=
      ⟨xGen_ne_zero W, by rw [ordAt_zero_xGen W hΔ]; norm_num⟩
    rw [succ_nsmul]
    have hadd := formalParam_add W hΔ ih.1 hG
    refine ⟨hadd.1, ?_⟩
    have hsplit : formalParam W (n • genericPoint W hΔ + genericPoint W hΔ) -
        ((n + 1 : ℕ) : W.FunctionField) * formalParam W (genericPoint W hΔ) =
        (formalParam W (n • genericPoint W hΔ + genericPoint W hΔ) -
          (formalParam W (n • genericPoint W hΔ) + formalParam W (genericPoint W hΔ))) +
        (formalParam W (n • genericPoint W hΔ) -
          (n : W.FunctionField) * formalParam W (genericPoint W hΔ)) := by
      push_cast; ring
    rw [hsplit]
    exact ordAt_zero_ge_of_add W hΔ hadd.2 ih.2

/-- When `(n : K) ≠ 0`, `n • G` is an affine point with `v_0(x_n) = -2` and `v_0(y_n) = -3`. -/
lemma nsmul_genericPoint_spec (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    ∃ (x_n y_n : W.FunctionField) (h_n : (W.baseChange W.FunctionField).Nonsingular x_n y_n),
      n • genericPoint W hΔ = Point.some x_n y_n h_n ∧
      x_n ≠ 0 ∧ y_n ≠ 0 ∧ ordAt W 0 x_n = -2 ∧ ordAt W 0 y_n = -3 := by
  have hfn := formalParam_nsmul_genericPoint W hΔ n
  set tG := formalParam W (genericPoint W hΔ)
  have htG0 : tG ≠ 0 := div_ne_zero (neg_ne_zero.mpr (xGen_ne_zero W)) (yGen_ne_zero W)
  have hvtG : ordAt W 0 tG = 1 := by
    dsimp only [tG, formalParam, genericPoint]
    rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr (xGen_ne_zero W)) (yGen_ne_zero W),
      ordAt_neg W hΔ 0, ordAt_zero_xGen W hΔ, ordAt_zero_yGen W hΔ]
    norm_num
  have hn_cast : (n : W.FunctionField) = algebraMap K W.FunctionField (n : K) := by simp
  have hn0 : (n : W.FunctionField) ≠ 0 := by
    rw [hn_cast]; exact (map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hchar
  have hv_ntG : ordAt W 0 ((n : W.FunctionField) * tG) = 1 := by
    rw [ordAt_mul W hΔ 0 hn0 htG0, hn_cast, ordAt_algebraMap_K W hΔ 0 (n : K), hvtG, zero_add]
  have htn_spec : formalParam W (n • genericPoint W hΔ) ≠ 0 ∧
      ordAt W 0 (formalParam W (n • genericPoint W hΔ)) = 1 := by
    have heq : formalParam W (n • genericPoint W hΔ) =
        (n : W.FunctionField) * tG +
          (formalParam W (n • genericPoint W hΔ) - (n : W.FunctionField) * tG) := by ring
    rw [heq]
    exact ordAt_zero_add_eq_left_or W hΔ (mul_ne_zero hn0 htG0) hv_ntG
      (hfn.2.imp id (fun h => by omega))
  cases hpt : n • genericPoint W hΔ with
  | zero =>
    rw [hpt] at htn_spec
    exact absurd rfl htn_spec.1
  | some x_n y_n h_n =>
    rw [hpt] at hfn htn_spec
    obtain ⟨hx_n0, hvx_neg⟩ := hfn.1
    obtain ⟨hy_n0, h23, _, _⟩ := formalNbhd_coords W hΔ h_n.1 hx_n0 hvx_neg
    have hvt_n : ordAt W 0 (-x_n / y_n) = 1 := htn_spec.2
    have hvx_n : ordAt W 0 x_n = -2 := by
      have h1 : ordAt W 0 (-x_n / y_n) = ordAt W 0 x_n - ordAt W 0 y_n := by
        rw [ordAt_div W hΔ 0 (neg_ne_zero.mpr hx_n0) hy_n0, ordAt_neg W hΔ 0]
      omega
    have hvy_n : ordAt W 0 y_n = -3 := by omega
    exact ⟨x_n, y_n, h_n, rfl, hx_n0, hy_n0, hvx_n, hvy_n⟩

lemma mulEnd_xGen_ne_const (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) (c : K) :
    Classical.choose (nsmul_genericPoint_spec W hΔ hchar) ≠ algebraMap K W.FunctionField c := by
  intro hc
  have hv : ordAt W 0 (Classical.choose (nsmul_genericPoint_spec W hΔ hchar)) = -2 :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (nsmul_genericPoint_spec W hΔ hchar)))).2.2.2.1
  rw [hc, ordAt_algebraMap_K W hΔ 0 c] at hv
  omega

/-- Multiplication-by-`n` pullback `[n]^* : W.FunctionField →ₐ[K] W.FunctionField` for `(n : K) ≠ 0`. -/
noncomputable def mulEnd [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    W.FunctionField →ₐ[K] W.FunctionField :=
  let spec := nsmul_genericPoint_spec W hΔ hchar
  let x_n := Classical.choose spec
  let y_n := Classical.choose (Classical.choose_spec spec)
  let h_n := Classical.choose (Classical.choose_spec (Classical.choose_spec spec))
  algHomOfPoint W x_n y_n h_n.1 (mulEnd_xGen_ne_const W hΔ hchar)

lemma pointMapFF_mulEnd_genericPoint [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    pointMapFF W (mulEnd W hΔ hchar) (genericPoint W hΔ) = n • genericPoint W hΔ := by
  set spec := nsmul_genericPoint_spec W hΔ hchar
  set x_n := Classical.choose spec
  set y_n := Classical.choose (Classical.choose_spec spec)
  set h_n := Classical.choose (Classical.choose_spec (Classical.choose_spec spec))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec))
  have h1 : pointMapFF W (mulEnd W hΔ hchar) (genericPoint W hΔ) = Point.some x_n y_n h_n := by
    change Point.some (algHomOfPoint W x_n y_n h_n.1 (mulEnd_xGen_ne_const W hΔ hchar) (xGen W))
      (algHomOfPoint W x_n y_n h_n.1 (mulEnd_xGen_ne_const W hΔ hchar) (yGen W)) _ =
      Point.some x_n y_n h_n
    simp only [algHomOfPoint_xGen, algHomOfPoint_yGen]
  exact h1.trans hspec.1.symm

lemma ordAt_zero_mulEnd_xGen [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    mulEnd W hΔ hchar (xGen W) ≠ 0 ∧ ordAt W 0 (mulEnd W hΔ hchar (xGen W)) = -2 := by
  set spec := nsmul_genericPoint_spec W hΔ hchar
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec))
  change algHomOfPoint W _ _ _ (mulEnd_xGen_ne_const W hΔ hchar) (xGen W) ≠ 0 ∧
    ordAt W 0 (algHomOfPoint W _ _ _ (mulEnd_xGen_ne_const W hΔ hchar) (xGen W)) = -2
  rw [algHomOfPoint_xGen]
  exact ⟨hspec.2.1, hspec.2.2.2.1⟩

lemma ordAt_zero_mulEnd_yGen [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    mulEnd W hΔ hchar (yGen W) ≠ 0 ∧ ordAt W 0 (mulEnd W hΔ hchar (yGen W)) = -3 := by
  set spec := nsmul_genericPoint_spec W hΔ hchar
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec))
  change algHomOfPoint W _ _ _ (mulEnd_xGen_ne_const W hΔ hchar) (yGen W) ≠ 0 ∧
    ordAt W 0 (algHomOfPoint W _ _ _ (mulEnd_xGen_ne_const W hΔ hchar) (yGen W)) = -3
  rw [algHomOfPoint_yGen]
  exact ⟨hspec.2.2.1, hspec.2.2.2.2⟩

/-- For any polynomial `p ∈ K[X]` (`p ≠ 0`) and `u` with `ordAt W 0 u = -2`,
`ordAt W 0 (aeval u p) = -2 * p.natDegree`. -/
lemma ordAt_zero_aeval_of_ord_neg_two (hΔ : W.Δ ≠ 0) {u : W.FunctionField}
    (hu0 : u ≠ 0) (hvu : ordAt W 0 u = -2) {p : K[X]} (hp : p ≠ 0) :
    Polynomial.aeval u p ≠ 0 ∧ ordAt W 0 (Polynomial.aeval u p) = -2 * (p.natDegree : ℤ) := by
  suffices ∀ d : ℕ, ∀ p : K[X], p ≠ 0 → p.natDegree = d →
      Polynomial.aeval u p ≠ 0 ∧ ordAt W 0 (Polynomial.aeval u p) = -2 * (d : ℤ) from
    this _ p hp rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp hnd
    by_cases hd0 : d = 0
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [hpC, h, map_zero])
      rw [hpC, aeval_C, hd0]
      exact ⟨(map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hc0,
        by rw [ordAt_algebraMap_K W hΔ 0]; norm_num⟩
    · set lc := p.leadingCoeff
      have hlc0 : lc ≠ 0 := leadingCoeff_ne_zero.mpr hp
      set q := p - C lc * X ^ d
      have hp_eq : p = C lc * X ^ d + q := by dsimp only [q]; ring
      have hlead_ne : Polynomial.aeval u (C lc * X ^ d) ≠ 0 := by
        rw [map_mul, aeval_C, map_pow, aeval_X]
        exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hlc0)
          (pow_ne_zero d hu0)
      have hlead_v : ordAt W 0 (Polynomial.aeval u (C lc * X ^ d)) = -2 * (d : ℤ) := by
        rw [map_mul, aeval_C, map_pow, aeval_X,
          ordAt_mul W hΔ 0 ((map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hlc0)
            (pow_ne_zero d hu0),
          ordAt_algebraMap_K W hΔ 0 lc, ordAt_pow W hΔ 0 hu0 d, hvu]
        ring
      have hq_gt : Polynomial.aeval u q = 0 ∨ -2 * (d : ℤ) < ordAt W 0 (Polynomial.aeval u q) := by
        by_cases hq0 : q = 0
        · exact Or.inl (by rw [hq0, map_zero])
        · have hq_lt : q.natDegree < d := by
            have hlt : q.degree < p.degree := by
              have hdeg_eq : p.degree = (C lc * X ^ d).degree := by
                rw [degree_eq_natDegree hp, degree_C_mul_X_pow d hlc0, hnd]
              have hlc_eq : p.leadingCoeff = (C lc * X ^ d).leadingCoeff := by
                rw [leadingCoeff_C_mul_X_pow]
              exact degree_sub_lt_left hdeg_eq hp hlc_eq
            rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hp, hnd] at hlt
            exact_mod_cast hlt
          have hq_ih := ih _ hq_lt q hq0 rfl
          exact Or.inr (by rw [hq_ih.2]; omega)
      rw [hp_eq, map_add]
      exact ordAt_zero_add_eq_left_or W hΔ hlead_ne hlead_v hq_gt

/-- `[n]^*` preserves the valuation at `0`: `ordAt W 0 ([n]^* f) = ordAt W 0 f` for all `f`! -/
theorem ordAt_zero_mulEnd [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) (f : W.FunctionField) :
    ordAt W 0 (mulEnd W hΔ hchar f) = ordAt W 0 f := by
  set φ := mulEnd W hΔ hchar
  have hx := ordAt_zero_mulEnd_xGen W hΔ hchar
  have hy := ordAt_zero_mulEnd_yGen W hΔ hchar
  have hcoord : ∀ r : W.CoordinateRing,
      ordAt W 0 (φ (algebraMap W.CoordinateRing W.FunctionField r)) =
        ordAt W 0 (algebraMap W.CoordinateRing W.FunctionField r) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp [map_zero]
    rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
    have hsplit : φ (algebraMap W.CoordinateRing W.FunctionField
        (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)) =
        Polynomial.aeval (φ (xGen W)) p + Polynomial.aeval (φ (xGen W)) q * φ (yGen W) := by
      have hC : ∀ s : K[X], φ (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C s))) =
          Polynomial.aeval (φ (xGen W)) s := by
        intro s
        induction s using Polynomial.induction_on' with
        | add s₁ s₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | monomial k c =>
          have hmon : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (monomial k c))) =
              algebraMap K W.FunctionField c * (xGen W) ^ k := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
              map_mul, map_pow]; rfl
          rw [hmon, map_mul, map_pow, φ.commutes, aeval_monomial]
      simp only [CoordinateRing.smul, mul_one, map_add, map_mul]
      rw [hC p, hC q]
      rfl
    rw [hsplit, ordAt_algebraMap W hΔ, ordCoord_zero_eq W hr0, natDegree_norm_smul_basis]
    by_cases hq0 : q = 0
    · subst hq0
      have hp0 : p ≠ 0 := fun h => hr0 (by simp [h])
      have hp_ord := ordAt_zero_aeval_of_ord_neg_two W hΔ hx.1 hx.2 hp0
      simp only [map_zero, zero_mul, add_zero, true_or, ↓reduceIte]
      change ordAt W 0 (Polynomial.aeval (mulEnd W hΔ hchar (xGen W)) p) = _
      rw [hp_ord.2]
      push_cast; ring
    by_cases hp0 : p = 0
    · subst hp0
      have hq_ord := ordAt_zero_aeval_of_ord_neg_two W hΔ hx.1 hx.2 hq0
      have hcond : ¬ (q = 0 ∨ 2 * q.natDegree + 3 < 2 * (0 : K[X]).natDegree) := by simp [hq0]
      simp only [map_zero, zero_add, hcond, ↓reduceIte]
      change ordAt W 0 (Polynomial.aeval (mulEnd W hΔ hchar (xGen W)) q *
        mulEnd W hΔ hchar (yGen W)) = _
      rw [ordAt_mul W hΔ 0 hq_ord.1 hy.1, hq_ord.2, hy.2]
      push_cast; ring
    have hp_ord := ordAt_zero_aeval_of_ord_neg_two W hΔ hx.1 hx.2 hp0
    have hq_ord := ordAt_zero_aeval_of_ord_neg_two W hΔ hx.1 hx.2 hq0
    have hqy_ne : Polynomial.aeval (φ (xGen W)) q * φ (yGen W) ≠ 0 := mul_ne_zero hq_ord.1 hy.1
    have hqy_v : ordAt W 0 (Polynomial.aeval (φ (xGen W)) q * φ (yGen W)) =
        -(2 * (q.natDegree : ℤ) + 3) := by
      rw [ordAt_mul W hΔ 0 hq_ord.1 hy.1, hq_ord.2, hy.2]; ring
    by_cases hlt : 2 * q.natDegree + 3 < 2 * p.natDegree
    · have hcond : q = 0 ∨ 2 * q.natDegree + 3 < 2 * p.natDegree := Or.inr hlt
      simp only [hcond, ↓reduceIte]
      have hres := ordAt_zero_add_eq_left_or W hΔ hp_ord.1 hp_ord.2
        (Or.inr (by rw [hqy_v]; omega))
      rw [hres.2]; push_cast; ring
    · have hcond : ¬ (q = 0 ∨ 2 * q.natDegree + 3 < 2 * p.natDegree) := by tauto
      simp only [hcond, ↓reduceIte]
      rw [add_comm]
      have hres := ordAt_zero_add_eq_left_or W hΔ hqy_ne hqy_v
        (Or.inr (by rw [hp_ord.2]; omega))
      rw [hres.2]; push_cast; ring
  by_cases hf0 : f = 0
  · subst hf0; simp [map_zero]
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hf0 ((mul_eq_zero.mp hab).resolve_right hb')
  have ha' : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha0
  have hf_eq : f = algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b := eq_div_of_mul_eq hb' hab
  rw [hf_eq, map_div₀,
    ordAt_div W hΔ 0 ((map_ne_zero_iff φ φ.injective).mpr ha') ((map_ne_zero_iff φ φ.injective).mpr hb'),
    ordAt_div W hΔ 0 ha' hb', hcoord a, hcoord b]

variable [IsAlgClosed K] [DecidableEq K]

lemma transAut_comp_mulEnd (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) (R : W.Point) :
    (transHom W hΔ R).comp (mulEnd W hΔ hchar) =
      (mulEnd W hΔ hchar).comp (transHom W hΔ (n • R)) := by
  apply algHom_ext_genericPoint W hΔ
  rw [pointMapFF_comp, pointMapFF_comp,
    pointMapFF_mulEnd_genericPoint, pointMapFF_transHom_genericPoint,
    map_nsmul, pointMapFF_transHom_genericPoint, nsmul_add,
    map_add, pointMapFF_mulEnd_genericPoint, pointMapFF_ptLift, map_nsmul]

lemma transAut_mulEnd_eq (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) (R : W.Point)
    (f : W.FunctionField) :
    transAut W hΔ R (mulEnd W hΔ hchar f) =
      mulEnd W hΔ hchar (transAut W hΔ (n • R) f) :=
  congrArg (fun φ : W.FunctionField →ₐ[K] W.FunctionField => φ f)
    (transAut_comp_mulEnd W hΔ hchar R)

/-- When `n • Q = 0`, `τ_Q^*` fixes `[n]^*(K(W))` pointwise. -/
lemma transAut_mulEnd_of_nsmul_eq_zero (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0)
    {Q : W.Point} (hQ : n • Q = 0) (f : W.FunctionField) :
    transAut W hΔ Q (mulEnd W hΔ hchar f) = mulEnd W hΔ hchar f := by
  rw [transAut_mulEnd_eq, hQ, transAut_zero]

/-- **Unramifiedness of `[n]^*` everywhere** when `(n : K) ≠ 0`:
`ordAt W R ([n]^* f) = ordAt W (n • R) f` for every `R : W.Point` and `f : W.FunctionField`! -/
theorem ordAt_mulEnd (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) (R : W.Point)
    (f : W.FunctionField) :
    ordAt W R (mulEnd W hΔ hchar f) = ordAt W (n • R) f := by
  calc ordAt W R (mulEnd W hΔ hchar f)
      = ordAt W 0 (transAut W hΔ R (mulEnd W hΔ hchar f)) :=
        ((ordAt_and_evalAt_zero_transAut W hΔ R _).1).symm
    _ = ordAt W 0 (mulEnd W hΔ hchar (transAut W hΔ (n • R) f)) := by
        rw [transAut_mulEnd_eq]
    _ = ordAt W 0 (transAut W hΔ (n • R) f) := ordAt_zero_mulEnd W hΔ hchar _
    _ = ordAt W (n • R) f := (ordAt_and_evalAt_zero_transAut W hΔ (n • R) f).1

/-- Evaluation compatibility of `[n]^*` at every point `R : W.Point`. -/
theorem evalAt_mulEnd (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) (R : W.Point)
    {f : W.FunctionField} (hord : 0 ≤ ordAt W (n • R) f) :
    evalAt W R (mulEnd W hΔ hchar f) = evalAt W (n • R) f := by
  have hev0 : ∀ g : W.FunctionField, 0 ≤ ordAt W 0 g →
      evalAt W 0 (mulEnd W hΔ hchar g) = evalAt W 0 g := by
    intro g hg
    by_cases hg0 : g = 0
    · subst hg0; simp [map_zero, evalAt_zero_arg]
    by_cases hpos : 0 < ordAt W 0 g
    · rw [evalAt_of_ordAt_pos W hΔ 0 hpos,
        evalAt_of_ordAt_pos W hΔ 0 (by rw [ordAt_zero_mulEnd W hΔ hchar]; exact hpos)]
    · have h0 : ordAt W 0 g = 0 := by omega
      set c := evalAt W 0 g
      set w := g - algebraMap K W.FunctionField c
      have hw_pos : w = 0 ∨ 0 < ordAt W 0 w := by
        by_cases hw0 : w = 0
        · exact Or.inl hw0
        · refine Or.inr ?_
          have hge : 0 ≤ ordAt W 0 w := by
            have := ordAt_zero_ge_of_sub W hΔ (Or.inr (le_of_eq h0.symm)) (ordAt_zero_const_ge W hΔ c)
            exact this.resolve_left hw0
          by_contra hnot
          have hw_ord0 : ordAt W 0 w = 0 := by omega
          have hev_w : evalAt W 0 w = 0 := by
            dsimp only [w]
            rw [evalAt_sub W hΔ 0 (Or.inr (le_of_eq h0.symm)) (ordAt_zero_const_ge W hΔ c),
              evalAt_algebraMap_K W hΔ 0 c, sub_self]
          exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ 0 hw0 hw_ord0 hev_w
      have hgeq : g = algebraMap K W.FunctionField c + w := by dsimp only [w]; ring
      rw [hgeq, map_add, (mulEnd W hΔ hchar).commutes]
      have hmw : mulEnd W hΔ hchar w = 0 ∨ 0 < ordAt W 0 (mulEnd W hΔ hchar w) := by
        rcases hw_pos with h0' | hp'
        · exact Or.inl (by rw [h0', map_zero])
        · exact Or.inr (by rw [ordAt_zero_mulEnd W hΔ hchar]; exact hp')
      rw [evalAt_add W hΔ 0 (ordAt_zero_const_ge W hΔ c) (hmw.imp id (fun h => by omega)),
        evalAt_algebraMap_K W hΔ 0 c]
      rcases hmw with h0' | hp'
      · rw [h0', evalAt_zero_arg, add_zero]
      · rw [evalAt_of_ordAt_pos W hΔ 0 hp', add_zero]
  have hordR : 0 ≤ ordAt W R (mulEnd W hΔ hchar f) := by rwa [ordAt_mulEnd W hΔ hchar R f]
  have h1 := (ordAt_and_evalAt_zero_transAut W hΔ R (mulEnd W hΔ hchar f)).2 hordR
  have h2 := (ordAt_and_evalAt_zero_transAut W hΔ (n • R) f).2 hord
  rw [← h1, transAut_mulEnd_eq, hev0 _ (by rw [(ordAt_and_evalAt_zero_transAut W hΔ (n • R) f).1]; exact hord), h2]

/-- **Surjectivity of `[n] : W.Point → W.Point`** for `(n : K) ≠ 0` over `[IsAlgClosed K]`. -/
theorem nsmul_surjective_points (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    Function.Surjective (fun R : W.Point => n • R) := by
  intro Q
  cases Q with
  | zero => exact ⟨0, nsmul_zero n⟩
  | some x₀ y₀ h₀ =>
    set f := mulEnd W hΔ hchar (xGen W) - algebraMap K W.FunctionField x₀
    have hf0 : f ≠ 0 := by
      intro h0
      have heq : mulEnd W hΔ hchar (xGen W) = algebraMap K W.FunctionField x₀ := sub_eq_zero.mp h0
      have hv := (ordAt_zero_mulEnd_xGen W hΔ hchar).2
      rw [heq, ordAt_algebraMap_K W hΔ 0 x₀] at hv
      omega
    have hvf0 : ordAt W 0 f = -2 := by
      have hx := ordAt_zero_mulEnd_xGen W hΔ hchar
      have hres := ordAt_zero_add_eq_left_or W hΔ hx.1 hx.2
        (by
          have h := ordAt_zero_const_ge W hΔ (-x₀)
          simp only [map_neg] at h
          exact h.imp id (fun h' => by omega))
      simpa [f, sub_eq_add_neg] using hres.2
    have hex_pos : ∃ R : W.Point, 0 < ordAt W R f := by
      by_contra hnot; push Not at hnot
      have hdeg := divDegree_principalDivisor_eq_zero W hΔ hf0
      have hsum_le : ∑ R ∈ (principalDivisor W f).support, principalDivisor W f R < 0 := by
        have h0mem : (0 : W.Point) ∈ (principalDivisor W f).support := by
          rw [Finsupp.mem_support_iff, principalDivisor_apply W hΔ, hvf0]; norm_num
        calc ∑ R ∈ (principalDivisor W f).support, principalDivisor W f R
            = principalDivisor W f 0 +
                ∑ R ∈ (principalDivisor W f).support.erase 0, principalDivisor W f R :=
              (Finset.add_sum_erase _ _ h0mem).symm
          _ ≤ -2 + 0 := by
              gcongr
              · rw [principalDivisor_apply W hΔ, hvf0]
              · exact Finset.sum_nonpos (fun R _ => by rw [principalDivisor_apply W hΔ]; exact hnot R)
          _ < 0 := by norm_num
      exact ne_of_lt hsum_le hdeg
    obtain ⟨R, hR_pos⟩ := hex_pos
    have hf_eq : f = mulEnd W hΔ hchar (vertFun W (.some x₀ y₀ h₀)) := by
      have hX : vertFun W (.some x₀ y₀ h₀) = xGen W - algebraMap K W.FunctionField x₀ := by
        change algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀) = _
        rw [CoordinateRing.XClass, map_sub, map_sub, map_sub]
        have hC : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C x₀))) =
            algebraMap K W.FunctionField x₀ :=
          (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField x₀).symm
        rw [hC]; rfl
      rw [hX, map_sub, (mulEnd W hΔ hchar).commutes]
    rw [hf_eq, ordAt_mulEnd W hΔ hchar R] at hR_pos
    have hdiv := principalDivisor_vertFun W hΔ (.some x₀ y₀ h₀)
    have hord := congrArg (fun D : W.Point →₀ ℤ => D (n • R)) hdiv
    rw [principalDivisor_apply W hΔ] at hord
    rw [hord] at hR_pos
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply] at hR_pos
    by_cases h1 : Point.some x₀ y₀ h₀ = n • R
    · exact ⟨R, h1.symm⟩
    · by_cases h2 : -(Point.some x₀ y₀ h₀) = n • R
      · refine ⟨-R, ?_⟩
        dsimp only
        rw [smul_neg, ← h2, neg_neg]
      · simp only [h1, h2, ↓reduceIte, zero_add] at hR_pos
        split_ifs at hR_pos <;> omega

/-- Finiteness of `n`-torsion `E[n]` for `(n : K) ≠ 0`. -/
theorem torsion_finite (hΔ : W.Δ ≠ 0) {n : ℕ} (hchar : (n : K) ≠ 0) :
    {R : W.Point | n • R = 0}.Finite := by
  apply ((principalDivisor W (mulEnd W hΔ hchar (xGen W))).support.finite_toSet).subset
  intro R hR
  change n • R = 0 at hR
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, principalDivisor_apply W hΔ,
    ordAt_mulEnd W hΔ hchar R, hR, ordAt_zero_xGen W hΔ]
  norm_num

end FormalGroupAndMulEnd

end EcPairingsMiller

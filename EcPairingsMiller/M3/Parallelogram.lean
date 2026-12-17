/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M3.Endomorphisms
import Mathlib.Tactic

/-!
# Exact Pole Degree Parallelogram Law and `|E[n]| = n^2`

Proves, in ALL characteristics (including char 2 and char 3) for any smooth Weierstrass curve
`W` over `[IsAlgClosed K]` with `W.Δ ≠ 0`:
- Exact Bézout identity `U(r) * Ψ₂Sq(r) + V(r) * Φ₂(r) = W.Δ` over `ℤ[a₁, a₂, a₃, a₄, a₆, r]`.
- Exact doubling formula `x(2P) = Φ₂(x) / Ψ₂Sq(x)` and addition/subtraction formulas for
  `x(A + B) + x(A - B)` and `x(A + B) * x(A - B)`.
- Exact local and global parallelogram law for the pole degree `poleDeg W Q`:
  `poleDeg W (A + B) + poleDeg W (A - B) = 2 * poleDeg W A + 2 * poleDeg W B`.
- Exact pole degree of `m • G`: `poleDeg W (m • G) = 2 * m^2` for all `m ≥ 1` (all chars).
- Exact torsion cardinality: `(torsionFinset W hΔ hchar).card = n ^ 2` when `(n : K) ≠ 0`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section AlgebraicIdentities

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

/-- Universal Bézout identity `U(r) * Ψ₂Sq(r) + V(r) * Φ₂(r) = W.Δ` valid over any `CommRing`. -/
lemma bezout_Delta_eq (r : R) :
    (12 * r ^ 3 - W.b₂ * r ^ 2 - 10 * W.b₄ * r + (W.b₂ * W.b₄ - 27 * W.b₆)) *
        (4 * r ^ 3 + W.b₂ * r ^ 2 + 2 * W.b₄ * r + W.b₆) +
      (-48 * r ^ 2 - 8 * W.b₂ * r + (W.b₂ ^ 2 - 32 * W.b₄)) *
        (r ^ 4 - W.b₄ * r ^ 2 - 2 * W.b₆ * r - W.b₈) = W.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end AlgebraicIdentities

section FieldIdentities

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

/-- Exact doubling coordinate formula `x(2P) = (x^4 - b₄ x^2 - 2 b₆ x - b₈) / (4 x^3 + b₂ x^2 + 2 b₄ x + b₆)`. -/
lemma doubling_xCoord_eq {x y : F} (hEq : W.Equation x y) (hy : y ≠ W.negY x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = (2 * y + W.a₁ * x + W.a₃) ^ 2 ∧
    2 * y + W.a₁ * x + W.a₃ ≠ 0 ∧
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have hEq' := (WeierstrassCurve.Affine.equation_iff ..).mp hEq
  have hden_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0; apply hy; rw [WeierstrassCurve.Affine.negY]; linear_combination h0
  have hden_sq : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * hEq'
  refine ⟨hden_sq, hden_ne, ?_⟩
  have hslope : W.slope x x y y =
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    congr 1; rw [WeierstrassCurve.Affine.negY]; ring
  rw [hden_sq, WeierstrassCurve.Affine.addX, hslope]
  set d := 2 * y + W.a₁ * x + W.a₃
  set n := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  rw [eq_div_iff (pow_ne_zero 2 hden_ne)]
  have h1 : (n / d) ^ 2 * d ^ 2 = n ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
  have h2 : (n / d) * d ^ 2 = n * d := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hden_ne]
  have hLHS : ((n / d) ^ 2 + W.a₁ * (n / d) - W.a₂ - x - x) * d ^ 2 =
      n ^ 2 + W.a₁ * (n * d) - (W.a₂ + 2 * x) * d ^ 2 := by
    linear_combination h1 + W.a₁ * h2
  rw [hLHS]
  simp only [n, d, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * hEq'

/-- Exact sum and product identities for `x(A + B)` and `x(A - B)` when `x₁ ≠ x₂`. -/
lemma add_sub_xCoord_identities {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    let xP := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
    let xM := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))
    (x₁ - x₂) ^ 2 * (xP + xM) =
      2 * (x₁ + x₂) * x₁ * x₂ + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ ∧
    (x₁ - x₂) ^ 2 * (xP * xM) =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ := by
  intro xP xM
  have hEq1 := (WeierstrassCurve.Affine.equation_iff ..).mp h₁
  have hEq2 := (WeierstrassCurve.Affine.equation_iff ..).mp h₂
  have hx0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hsp : W.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
    WeierstrassCurve.Affine.slope_of_X_ne hx
  have hsm : W.slope x₁ x₂ y₁ (W.negY x₂ y₂) = (y₁ + y₂ + W.a₁ * x₂ + W.a₃) / (x₁ - x₂) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.negY]
    congr 1; ring
  have hxP_mul : (x₁ - x₂) ^ 2 * xP =
      (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    dsimp only [xP]; rw [WeierstrassCurve.Affine.addX, hsp]; field_simp [hx0]; ring
  have hxM_mul : (x₁ - x₂) ^ 2 * xM =
      (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 + W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
        (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    dsimp only [xM]; rw [WeierstrassCurve.Affine.addX, hsm]; field_simp [hx0]; ring
  constructor
  · calc (x₁ - x₂) ^ 2 * (xP + xM)
        = (x₁ - x₂) ^ 2 * xP + (x₁ - x₂) ^ 2 * xM := by ring
      _ = _ := by
        rw [hxP_mul, hxM_mul]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        linear_combination 2 * hEq1 + 2 * hEq2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hx0)
    have hlhs : (x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (xP * xM)) =
        ((x₁ - x₂) ^ 2 * xP) * ((x₁ - x₂) ^ 2 * xM) := by ring
    rw [hlhs, hxP_mul, hxM_mul]
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    -- Factor out hEq1 and hEq2 cleanly via the half-sum / half-difference form
    set S := x₁ * x₂ * (x₁ + x₂) + W.a₂ * x₁ * x₂ * 2 + W.a₄ * (x₁ + x₂) + 2 * W.a₆ +
      W.a₁ * W.a₃ * (x₁ + x₂) / 2
    -- Pure polynomial identity modulo hEq1 and hEq2:
    have hP_simp : (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 =
        (x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * W.a₂ * x₁ * x₂ + W.a₄ * (x₁ + x₂) + 2 * W.a₆) -
          (2 * y₁ + W.a₁ * x₁ + W.a₃) * y₂ - (W.a₁ * x₂ + W.a₃) * y₁ := by
      linear_combination hEq1 + hEq2
    have hM_simp : (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
        W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 =
        (x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * W.a₂ * x₁ * x₂ + W.a₄ * (x₁ + x₂) + 2 * W.a₆ +
          W.a₁ ^ 2 * x₁ * x₂ + W.a₁ * W.a₃ * (x₁ + x₂) + W.a₃ ^ 2) +
          (2 * y₁ + W.a₁ * x₁ + W.a₃) * y₂ + (W.a₁ * x₂ + W.a₃) * y₁ := by
      linear_combination hEq1 + hEq2
    rw [hP_simp, hM_simp]
    -- Wait: check (2*y₁ + a₁*x₁ + a₃)*y₂ + (a₁*x₂ + a₃)*y₁ = (2*y₁ + a₁*x₁ + a₃)*(2*y₂ + a₁*x₂ + a₃)/2 - ...
    -- Even better: directly reduce y₁^2 and y₂^2 using hEq1, hEq2!
    linear_combination
      -(4 * y₂ ^ 2 + 4 * W.a₁ * x₂ * y₂ + 4 * W.a₃ * y₂ + W.a₁ ^ 2 * x₂ ^ 2 +
        2 * W.a₁ * W.a₃ * x₂ + W.a₃ ^ 2) * hEq1
      -(4 * x₁ ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * x₁ ^ 2 + (2 * W.a₁ * W.a₃ + 4 * W.a₄) * x₁ +
        (W.a₃ ^ 2 + 4 * W.a₆)) * hEq2

end FieldIdentities

section PoleDegreeAndParallelogram

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- Global pole degree `∑_P max(0, -ord_P(f))` of a rational function `f ∈ W.FunctionField`. -/
noncomputable def poleDegFun (f : W.FunctionField) : ℤ :=
  ∑ P ∈ (principalDivisor W f).support, max (0 : ℤ) (-ordAt W P f)

/-- `X`-coordinate of a point on `W.baseChange W.FunctionField` (or `0` for `.zero`). -/
noncomputable def xCoord (A : (W.baseChange W.FunctionField).Point) : W.FunctionField :=
  match A with
  | .zero => 0
  | .some x _ _ => x

/-- Pole degree of the `X`-coordinate of a point on `W.baseChange W.FunctionField`. -/
noncomputable def poleDeg (A : (W.baseChange W.FunctionField).Point) : ℤ :=
  poleDegFun W (xCoord W A)

lemma poleDegFun_eq_sum_of_subset (hΔ : W.Δ ≠ 0) {f : W.FunctionField} {S : Finset W.Point}
    (hsub : (principalDivisor W f).support ⊆ S) :
    poleDegFun W f = ∑ P ∈ S, max (0 : ℤ) (-ordAt W P f) := by
  unfold poleDegFun
  refine Finset.sum_subset hsub ?_
  intro P _ hnot
  have h0 : ordAt W P f = 0 := by
    rw [← principalDivisor_apply W hΔ f P]
    exact Finsupp.notMem_support_iff.mp hnot
  simp [h0]

lemma ordAt_ge_of_add (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField} {m : ℤ}
    (hf : f = 0 ∨ m ≤ ordAt W P f) (hg : g = 0 ∨ m ≤ ordAt W P g) :
    f + g = 0 ∨ m ≤ ordAt W P (f + g) := by
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  refine Or.inr ?_
  by_cases hf0 : f = 0
  · subst hf0; rw [zero_add] at hfg ⊢; exact hg.resolve_left hfg
  by_cases hg0 : g = 0
  · subst hg0; rw [add_zero] at hfg ⊢; exact hf.resolve_left hfg
  exact (le_min (hf.resolve_left hf0) (hg.resolve_left hg0)).trans
    (ordAt_add_min W hΔ P hf0 hg0 hfg)

lemma ordAt_ge_of_sub (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField} {m : ℤ}
    (hf : f = 0 ∨ m ≤ ordAt W P f) (hg : g = 0 ∨ m ≤ ordAt W P g) :
    f - g = 0 ∨ m ≤ ordAt W P (f - g) := by
  rw [sub_eq_add_neg]
  apply ordAt_ge_of_add W hΔ P hf
  rcases hg with rfl | hg
  · exact Or.inl neg_zero
  · exact Or.inr (by rwa [ordAt_neg W hΔ P])

lemma ordAt_ge_of_mul (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField} {m₁ m₂ : ℤ}
    (hf : f = 0 ∨ m₁ ≤ ordAt W P f) (hg : g = 0 ∨ m₂ ≤ ordAt W P g) :
    f * g = 0 ∨ m₁ + m₂ ≤ ordAt W P (f * g) := by
  by_cases hfg : f * g = 0
  · exact Or.inl hfg
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg
  rw [ordAt_mul W hΔ P hf0 hg0]
  exact Or.inr (add_le_add (hf.resolve_left hf0) (hg.resolve_left hg0))

lemma ordAt_const_ge (hΔ : W.Δ ≠ 0) (P : W.Point) (c : K) :
    algebraMap K W.FunctionField c = 0 ∨ (0 : ℤ) ≤ ordAt W P (algebraMap K W.FunctionField c) := by
  rw [ordAt_algebraMap_K W hΔ P c]
  exact Or.inr le_rfl

lemma ordAt_add_eq_left_or (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField} {m : ℤ}
    (hf : f ≠ 0) (hfm : ordAt W P f = m) (hg : g = 0 ∨ m < ordAt W P g) :
    f + g ≠ 0 ∧ ordAt W P (f + g) = m := by
  rcases hg with rfl | hgt
  · simpa [hfm] using hf
  by_cases hg0 : g = 0
  · subst hg0; simpa [hfm] using hf
  have hlt : ordAt W P f < ordAt W P g := hfm.symm ▸ hgt
  have hne : f + g ≠ 0 := by
    intro h0
    have hge : g = -f := eq_neg_of_add_eq_zero_right h0
    rw [hge, ordAt_neg W hΔ P] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hne, (ordAt_add_eq_left_of_lt W hΔ P hf hg0 hlt).2.trans hfm⟩

/-- Elementary non-archimedean identity `max 0 (-v(u)) + max 0 (-v(w)) = max 0 (-v(u+w)) (-v(uw))`. -/
lemma max_neg_ordAt_add_eq (hΔ : W.Δ ≠ 0) (P : W.Point) (u w : W.FunctionField) :
    max (0 : ℤ) (-ordAt W P u) + max (0 : ℤ) (-ordAt W P w) =
      max (max (0 : ℤ) (-ordAt W P (u + w))) (-ordAt W P (u * w)) := by
  by_cases hu : u = 0
  · subst hu; simp [ordAt_zero]
  by_cases hw : w = 0
  · subst hw; simp [ordAt_zero]
  have hmul : ordAt W P (u * w) = ordAt W P u + ordAt W P w := ordAt_mul W hΔ P hu hw
  rw [hmul]
  by_cases huw : u + w = 0
  · have hweq : w = -u := eq_neg_of_add_eq_zero_right huw
    rw [huw, ordAt_zero, hweq, ordAt_neg W hΔ P]
    omega
  have hmin : min (ordAt W P u) (ordAt W P w) ≤ ordAt W P (u + w) :=
    ordAt_add_min W hΔ P hu hw huw
  by_cases hvu : ordAt W P u < 0
  · by_cases hvw : ordAt W P w < 0
    · omega
    · have hlt : ordAt W P u < ordAt W P w := by omega
      have hadd := (ordAt_add_eq_left_of_lt W hΔ P hu hw hlt).2
      omega
  · by_cases hvw : ordAt W P w < 0
    · have hlt : ordAt W P w < ordAt W P u := by omega
      have hadd := (ordAt_add_eq_right_of_lt W hΔ P hu hw hlt).2
      omega
    · omega

/-- Helper: `max(0, -v(N / D)) = max(-v(D), -v(N)) + v(D)` when `D ≠ 0`. -/
lemma max_neg_ordAt_div (hΔ : W.Δ ≠ 0) (P : W.Point) {N D : W.FunctionField} (hD : D ≠ 0) :
    max (0 : ℤ) (-ordAt W P (N / D)) =
      max (-ordAt W P D) (if N = 0 then -ordAt W P D else -ordAt W P N) + ordAt W P D := by
  by_cases hN : N = 0
  · subst hN; simp [ordAt_zero]
  · simp only [hN, ↓reduceIte]
    rw [ordAt_div W hΔ P hN hD]
    omega

/-- Local parallelogram law at every point `P : W.Point` for `A, B` on `W⁄K(W)` with `x(A) ≠ x(B)`. -/
lemma local_parallelogram (hΔ : W.Δ ≠ 0) (P : W.Point)
    {x₁ y₁ x₂ y₂ : W.FunctionField}
    (h₁ : (W.baseChange W.FunctionField).Equation x₁ y₁)
    (h₂ : (W.baseChange W.FunctionField).Equation x₂ y₂)
    (hx : x₁ ≠ x₂) :
    let xP := (W.baseChange W.FunctionField).addX x₁ x₂
      ((W.baseChange W.FunctionField).slope x₁ x₂ y₁ y₂)
    let xM := (W.baseChange W.FunctionField).addX x₁ x₂
      ((W.baseChange W.FunctionField).slope x₁ x₂ y₁ ((W.baseChange W.FunctionField).negY x₂ y₂))
    max (0 : ℤ) (-ordAt W P xP) + max (0 : ℤ) (-ordAt W P xM) =
      2 * max (0 : ℤ) (-ordAt W P x₁) + 2 * max (0 : ℤ) (-ordAt W P x₂) +
        ordAt W P ((x₁ - x₂) ^ 2) := by
  intro xP xM
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι c) := ordAt_const_ge W hΔ P
  obtain ⟨hsum_id, hprod_id⟩ :=
    add_sub_xCoord_identities (W.baseChange W.FunctionField) h₁ h₂ hx
  have hb2 : (W.baseChange W.FunctionField).b₂ = ι W.b₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]; rfl
  have hb4 : (W.baseChange W.FunctionField).b₄ = ι W.b₄ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]; rfl
  have hb6 : (W.baseChange W.FunctionField).b₆ = ι W.b₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]; rfl
  have hb8 : (W.baseChange W.FunctionField).b₈ = ι W.b₈ := by
    simp only [WeierstrassCurve.b₈, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  rw [hb2, hb4, hb6] at hsum_id
  rw [hb4, hb6, hb8] at hprod_id
  set D := (x₁ - x₂) ^ 2
  set W1 := 2 * (x₁ + x₂) * x₁ * x₂ + ι W.b₂ * x₁ * x₂ + ι W.b₄ * (x₁ + x₂) + ι W.b₆
  set W2 := x₁ ^ 2 * x₂ ^ 2 - ι W.b₄ * x₁ * x₂ - ι W.b₆ * (x₁ + x₂) - ι W.b₈
  have hD0 : D ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  have hsum_eq : xP + xM = W1 / D := eq_div_of_mul_eq hD0 (by linear_combination hsum_id)
  have hprod_eq : xP * xM = W2 / D := eq_div_of_mul_eq hD0 (by linear_combination hprod_id)
  rw [max_neg_ordAt_add_eq W hΔ P xP xM, hsum_eq, hprod_eq]
  set hA := max (0 : ℤ) (-ordAt W P x₁)
  set hB := max (0 : ℤ) (-ordAt W P x₂)
  have hx1_ge : x₁ = 0 ∨ -hA ≤ ordAt W P x₁ := Or.inr (by dsimp only [hA]; omega)
  have hx2_ge : x₂ = 0 ∨ -hB ≤ ordAt W P x₂ := Or.inr (by dsimp only [hB]; omega)
  have hx12_add : x₁ + x₂ = 0 ∨ -(hA + hB) ≤ ordAt W P (x₁ + x₂) :=
    ordAt_ge_of_add W hΔ P
      (hx1_ge.imp id (fun h => by dsimp only [hA, hB] at *; omega))
      (hx2_ge.imp id (fun h => by dsimp only [hA, hB] at *; omega))
  have hx12_mul : x₁ * x₂ = 0 ∨ -(hA + hB) ≤ ordAt W P (x₁ * x₂) :=
    (ordAt_ge_of_mul W hΔ P hx1_ge hx2_ge).imp id (fun h => by omega)
  -- Upper bounds: D, W1, W2 all have ordAt ≥ -(2*hA + 2*hB)
  have hD_ge : D = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P D := by
    have hsub : x₁ - x₂ = 0 ∨ -(hA + hB) ≤ ordAt W P (x₁ - x₂) :=
      ordAt_ge_of_sub W hΔ P
        (hx1_ge.imp id (fun h => by dsimp only [hA, hB] at *; omega))
        (hx2_ge.imp id (fun h => by dsimp only [hA, hB] at *; omega))
    dsimp only [D]; rw [sq]
    exact (ordAt_ge_of_mul W hΔ P hsub hsub).imp id (fun h => by omega)
  have hW1_ge : W1 = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P W1 := by
    have h2 : (2 : W.FunctionField) = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 : W.FunctionField) := by
      have heq : (2 : W.FunctionField) = ι 2 := by rw [map_ofNat]
      rw [heq]; exact hι 2
    have ht1 : 2 * (x₁ + x₂) * x₁ * x₂ = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (2 * (x₁ + x₂) * x₁ * x₂) := by
      have heq : 2 * (x₁ + x₂) * x₁ * x₂ = 2 * ((x₁ + x₂) * (x₁ * x₂)) := by ring
      rw [heq]
      exact (ordAt_ge_of_mul W hΔ P h2 (ordAt_ge_of_mul W hΔ P hx12_add hx12_mul)).imp
        id (fun h => by omega)
    have ht2 : ι W.b₂ * x₁ * x₂ = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (ι W.b₂ * x₁ * x₂) := by
      rw [mul_assoc]
      exact (ordAt_ge_of_mul W hΔ P (hι W.b₂) hx12_mul).imp id (fun h => by dsimp only [hA, hB] at *; omega)
    have ht3 : ι W.b₄ * (x₁ + x₂) = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (ι W.b₄ * (x₁ + x₂)) :=
      (ordAt_ge_of_mul W hΔ P (hι W.b₄) hx12_add).imp id (fun h => by dsimp only [hA, hB] at *; omega)
    have ht4 : ι W.b₆ = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (ι W.b₆) :=
      (hι W.b₆).imp id (fun h => by dsimp only [hA, hB] at *; omega)
    exact ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P ht1 ht2) ht3) ht4
  have hW2_ge : W2 = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P W2 := by
    have ht1 : x₁ ^ 2 * x₂ ^ 2 = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (x₁ ^ 2 * x₂ ^ 2) := by
      have heq : x₁ ^ 2 * x₂ ^ 2 = (x₁ * x₂) * (x₁ * x₂) := by ring
      rw [heq]
      exact (ordAt_ge_of_mul W hΔ P hx12_mul hx12_mul).imp id (fun h => by omega)
    have ht2 : ι W.b₄ * x₁ * x₂ = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (ι W.b₄ * x₁ * x₂) := by
      rw [mul_assoc]
      exact (ordAt_ge_of_mul W hΔ P (hι W.b₄) hx12_mul).imp id (fun h => by dsimp only [hA, hB] at *; omega)
    have ht3 : ι W.b₆ * (x₁ + x₂) = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (ι W.b₆ * (x₁ + x₂)) :=
      (ordAt_ge_of_mul W hΔ P (hι W.b₆) hx12_add).imp id (fun h => by dsimp only [hA, hB] at *; omega)
    have ht4 : ι W.b₈ = 0 ∨ -(2 * hA + 2 * hB) ≤ ordAt W P (ι W.b₈) :=
      (hι W.b₈).imp id (fun h => by dsimp only [hA, hB] at *; omega)
    exact ordAt_ge_of_sub W hΔ P (ordAt_ge_of_sub W hΔ P (ordAt_ge_of_sub W hΔ P ht1 ht2) ht3) ht4
  -- Upper bound on LHS:
  have hle : max (max (0 : ℤ) (-ordAt W P (W1 / D))) (-ordAt W P (W2 / D)) ≤
      2 * hA + 2 * hB + ordAt W P D := by
    have hD_le : -ordAt W P D ≤ 2 * hA + 2 * hB := by
      have := hD_ge.resolve_left hD0; omega
    have h1_le : -ordAt W P (W1 / D) ≤ 2 * hA + 2 * hB + ordAt W P D := by
      by_cases h0 : W1 = 0
      · rw [h0, zero_div, ordAt_zero]; omega
      · rw [ordAt_div W hΔ P h0 hD0]
        have := hW1_ge.resolve_left h0; omega
    have h2_le : -ordAt W P (W2 / D) ≤ 2 * hA + 2 * hB + ordAt W P D := by
      by_cases h0 : W2 = 0
      · rw [h0, zero_div, ordAt_zero]; omega
      · rw [ordAt_div W hΔ P h0 hD0]
        have := hW2_ge.resolve_left h0; omega
    omega
  -- Lower bound on LHS: at least one of D, W1, W2 attains exact valuation -(2*hA + 2*hB)!
  have hge : 2 * hA + 2 * hB + ordAt W P D ≤
      max (max (0 : ℤ) (-ordAt W P (W1 / D))) (-ordAt W P (W2 / D)) := by
    by_cases hv1 : ordAt W P x₁ < 0
    · have hx10 : x₁ ≠ 0 := by intro h0; rw [h0, ordAt_zero] at hv1; omega
      by_cases hv2 : ordAt W P x₂ < 0
      · -- Case 1: v(x₁) < 0 and v(x₂) < 0: W2 is strictly dominated by x₁^2 * x₂^2!
        have hx20 : x₂ ≠ 0 := by intro h0; rw [h0, ordAt_zero] at hv2; omega
        have hlead_ne : x₁ ^ 2 * x₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx10) (pow_ne_zero 2 hx20)
        have hlead_v : ordAt W P (x₁ ^ 2 * x₂ ^ 2) = 2 * ordAt W P x₁ + 2 * ordAt W P x₂ := by
          rw [ordAt_mul W hΔ P (pow_ne_zero 2 hx10) (pow_ne_zero 2 hx20),
            ordAt_pow W hΔ P hx10 2, ordAt_pow W hΔ P hx20 2]; ring
        have hrest_gt : -(ι W.b₄ * x₁ * x₂ + ι W.b₆ * (x₁ + x₂) + ι W.b₈) = 0 ∨
            2 * ordAt W P x₁ + 2 * ordAt W P x₂ <
              ordAt W P (-(ι W.b₄ * x₁ * x₂ + ι W.b₆ * (x₁ + x₂) + ι W.b₈)) := by
          have ht2 : ι W.b₄ * x₁ * x₂ = 0 ∨ ordAt W P x₁ + ordAt W P x₂ ≤ ordAt W P (ι W.b₄ * x₁ * x₂) := by
            rw [mul_assoc]
            exact (ordAt_ge_of_mul W hΔ P (hι W.b₄)
              (Or.inr (le_of_eq (ordAt_mul W hΔ P hx10 hx20).symm))).imp id (fun h => by omega)
          have ht3 : ι W.b₆ * (x₁ + x₂) = 0 ∨ ordAt W P x₁ + ordAt W P x₂ ≤ ordAt W P (ι W.b₆ * (x₁ + x₂)) :=
            (ordAt_ge_of_mul W hΔ P (hι W.b₆)
              (ordAt_ge_of_add W hΔ P
                (Or.inr (by omega : ordAt W P x₁ + ordAt W P x₂ ≤ ordAt W P x₁))
                (Or.inr (by omega : ordAt W P x₁ + ordAt W P x₂ ≤ ordAt W P x₂)))).imp id (fun h => by omega)
          have ht4 : ι W.b₈ = 0 ∨ ordAt W P x₁ + ordAt W P x₂ ≤ ordAt W P (ι W.b₈) :=
            (hι W.b₈).imp id (fun h => by omega)
          rcases ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P ht2 ht3) ht4 with h0 | hge'
          · exact Or.inl (by rw [h0, neg_zero])
          · exact Or.inr (by rw [ordAt_neg W hΔ P]; omega)
        have hW2_eq : W2 = x₁ ^ 2 * x₂ ^ 2 + (-(ι W.b₄ * x₁ * x₂ + ι W.b₆ * (x₁ + x₂) + ι W.b₈)) := by
          dsimp only [W2]; ring
        have hW2_spec := ordAt_add_eq_left_or W hΔ P hlead_ne hlead_v hrest_gt
        rw [← hW2_eq] at hW2_spec
        have hdiv_v : ordAt W P (W2 / D) = ordAt W P W2 - ordAt W P D :=
          ordAt_div W hΔ P hW2_spec.1 hD0
        rw [hdiv_v, hW2_spec.2]
        dsimp only [hA, hB]; omega
      · -- Case 2: v(x₁) < 0 and v(x₂) ≥ 0: D = (x₁ - x₂)^2 has valuation 2 * v(x₁)
        have hneg2 : -x₂ = 0 ∨ ordAt W P x₁ < ordAt W P (-x₂) := by
          by_cases hx20 : x₂ = 0
          · exact Or.inl (by rw [hx20, neg_zero])
          · exact Or.inr (by rw [ordAt_neg W hΔ P]; omega)
        have hsub := ordAt_add_eq_left_or W hΔ P hx10 rfl hneg2
        rw [← sub_eq_add_neg] at hsub
        have hDv : ordAt W P D = 2 * ordAt W P x₁ := by
          dsimp only [D]; rw [ordAt_pow W hΔ P hsub.1 2, hsub.2]; ring
        dsimp only [hA, hB]; omega
    · by_cases hv2 : ordAt W P x₂ < 0
      · -- Case 3: v(x₁) ≥ 0 and v(x₂) < 0: D = (x₁ - x₂)^2 has valuation 2 * v(x₂)
        have hx20 : x₂ ≠ 0 := by intro h0; rw [h0, ordAt_zero] at hv2; omega
        have hx1_gt : x₁ = 0 ∨ ordAt W P x₂ < ordAt W P x₁ := by
          by_cases hx10 : x₁ = 0
          · exact Or.inl hx10
          · exact Or.inr (by omega)
        have hsub := ordAt_add_eq_left_or W hΔ P (neg_ne_zero.mpr hx20) (ordAt_neg W hΔ P x₂) hx1_gt
        have hcomm : -x₂ + x₁ = x₁ - x₂ := by ring
        rw [hcomm] at hsub
        have hDv : ordAt W P D = 2 * ordAt W P x₂ := by
          dsimp only [D]; rw [ordAt_pow W hΔ P hsub.1 2, hsub.2]; ring
        dsimp only [hA, hB]; omega
      · -- Case 4: v(x₁) ≥ 0 and v(x₂) ≥ 0: hA = hB = 0; show at least one of D, W1, W2 has v = 0!
        have hhA : hA = 0 := by dsimp only [hA]; omega
        have hhB : hB = 0 := by dsimp only [hB]; omega
        rw [hhA, hhB]
        by_contra hlt; push Not at hlt
        -- Then ordAt W P D > 0, and also W1 = 0 ∨ ordAt W P W1 > 0, and W2 = 0 ∨ ordAt W P W2 > 0!
        have hDv_pos : 0 < ordAt W P D := by omega
        have hW1_pos : W1 = 0 ∨ 0 < ordAt W P W1 := by
          by_cases h0 : W1 = 0
          · exact Or.inl h0
          · refine Or.inr ?_
            have h1 : -ordAt W P (W1 / D) < ordAt W P D := by omega
            rw [ordAt_div W hΔ P h0 hD0] at h1
            omega
        have hW2_pos : W2 = 0 ∨ 0 < ordAt W P W2 := by
          by_cases h0 : W2 = 0
          · exact Or.inl h0
          · refine Or.inr ?_
            have h2 : -ordAt W P (W2 / D) < ordAt W P D := by omega
            rw [ordAt_div W hΔ P h0 hD0] at h2
            omega
        -- Evaluate D, W1, W2 at P: all three vanish!
        have hx1_ge0 : x₁ = 0 ∨ (0 : ℤ) ≤ ordAt W P x₁ := Or.inr (by omega)
        have hx2_ge0 : x₂ = 0 ∨ (0 : ℤ) ≤ ordAt W P x₂ := Or.inr (by omega)
        set r₁ := evalAt W P x₁
        set r₂ := evalAt W P x₂
        have hev_D0 : evalAt W P D = 0 := evalAt_of_ordAt_pos W hΔ P hDv_pos
        have hev_D : evalAt W P D = (r₁ - r₂) ^ 2 := by
          dsimp only [D]
          rw [evalAt_pow W hΔ P (ordAt_ge_of_sub W hΔ P hx1_ge0 hx2_ge0) 2,
            evalAt_sub W hΔ P hx1_ge0 hx2_ge0]
        have hr12 : r₁ = r₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp (hev_D.symm.trans hev_D0))
        have hev_W1_0 : evalAt W P W1 = 0 := by
          rcases hW1_pos with h0 | hpos
          · rw [h0, evalAt_zero_arg]
          · exact evalAt_of_ordAt_pos W hΔ P hpos
        have hev_W2_0 : evalAt W P W2 = 0 := by
          rcases hW2_pos with h0 | hpos
          · rw [h0, evalAt_zero_arg]
          · exact evalAt_of_ordAt_pos W hΔ P hpos
        -- Compute evalAt W P W1 = 4*r₁^3 + b₂*r₁^2 + 2*b₄*r₁ + b₆ and evalAt W P W2 = r₁^4 - ...
        have hadd_ge : x₁ + x₂ = 0 ∨ (0 : ℤ) ≤ ordAt W P (x₁ + x₂) :=
          ordAt_ge_of_add W hΔ P hx1_ge0 hx2_ge0
        have hmul_ge : x₁ * x₂ = 0 ∨ (0 : ℤ) ≤ ordAt W P (x₁ * x₂) :=
          (ordAt_ge_of_mul W hΔ P hx1_ge0 hx2_ge0).imp id (fun h => by omega)
        have h2_ge : (2 : W.FunctionField) = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 : W.FunctionField) := by
          have h2e : (2 : W.FunctionField) = ι 2 := by rw [map_ofNat]
          rw [h2e]; exact hι 2
        have hev_2 : evalAt W P (2 : W.FunctionField) = 2 := by
          have h2e : (2 : W.FunctionField) = ι 2 := by rw [map_ofNat]
          rw [h2e, evalAt_algebraMap_K W hΔ P 2]
        have hev_W1 : evalAt W P W1 = 4 * r₁ ^ 3 + W.b₂ * r₁ ^ 2 + 2 * W.b₄ * r₁ + W.b₆ := by
          dsimp only [W1]
          have ha1 : 2 * (x₁ + x₂) * x₁ = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * (x₁ + x₂) * x₁) :=
            (ordAt_ge_of_mul W hΔ P (ordAt_ge_of_mul W hΔ P h2_ge hadd_ge) hx1_ge0).imp id (fun h => by omega)
          have ha : 2 * (x₁ + x₂) * x₁ * x₂ = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * (x₁ + x₂) * x₁ * x₂) :=
            (ordAt_ge_of_mul W hΔ P ha1 hx2_ge0).imp id (fun h => by omega)
          have hb : ι W.b₂ * x₁ * x₂ = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι W.b₂ * x₁ * x₂) :=
            (ordAt_ge_of_mul W hΔ P (ordAt_ge_of_mul W hΔ P (hι W.b₂) hx1_ge0) hx2_ge0).imp id (fun h => by omega)
          have hc : ι W.b₄ * (x₁ + x₂) = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι W.b₄ * (x₁ + x₂)) :=
            (ordAt_ge_of_mul W hΔ P (hι W.b₄) hadd_ge).imp id (fun h => by omega)
          rw [evalAt_add W hΔ P (ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P ha hb) hc) (hι W.b₆),
            evalAt_add W hΔ P (ordAt_ge_of_add W hΔ P ha hb) hc,
            evalAt_add W hΔ P ha hb,
            evalAt_mul W hΔ P ha1 hx2_ge0,
            evalAt_mul W hΔ P ((ordAt_ge_of_mul W hΔ P h2_ge hadd_ge).imp id (fun h => by omega)) hx1_ge0,
            evalAt_mul W hΔ P h2_ge hadd_ge,
            evalAt_mul W hΔ P ((ordAt_ge_of_mul W hΔ P (hι W.b₂) hx1_ge0).imp id (fun h => by omega)) hx2_ge0,
            evalAt_mul W hΔ P (hι W.b₂) hx1_ge0,
            evalAt_mul W hΔ P (hι W.b₄) hadd_ge,
            evalAt_add W hΔ P hx1_ge0 hx2_ge0,
            hev_2, evalAt_algebraMap_K W hΔ P, evalAt_algebraMap_K W hΔ P, evalAt_algebraMap_K W hΔ P]
          change 2 * (r₁ + r₂) * r₁ * r₂ + W.b₂ * r₁ * r₂ + W.b₄ * (r₁ + r₂) + W.b₆ = _
          rw [hr12]; ring
        have hev_W2 : evalAt W P W2 = r₁ ^ 4 - W.b₄ * r₁ ^ 2 - 2 * W.b₆ * r₁ - W.b₈ := by
          dsimp only [W2]
          have ha1 : x₁ ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x₁ ^ 2) := by
            rw [sq]; exact (ordAt_ge_of_mul W hΔ P hx1_ge0 hx1_ge0).imp id (fun h => by omega)
          have ha2 : x₂ ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x₂ ^ 2) := by
            rw [sq]; exact (ordAt_ge_of_mul W hΔ P hx2_ge0 hx2_ge0).imp id (fun h => by omega)
          have ha : x₁ ^ 2 * x₂ ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x₁ ^ 2 * x₂ ^ 2) :=
            (ordAt_ge_of_mul W hΔ P ha1 ha2).imp id (fun h => by omega)
          have hb : ι W.b₄ * x₁ * x₂ = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι W.b₄ * x₁ * x₂) :=
            (ordAt_ge_of_mul W hΔ P (ordAt_ge_of_mul W hΔ P (hι W.b₄) hx1_ge0) hx2_ge0).imp id (fun h => by omega)
          have hc : ι W.b₆ * (x₁ + x₂) = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι W.b₆ * (x₁ + x₂)) :=
            (ordAt_ge_of_mul W hΔ P (hι W.b₆) hadd_ge).imp id (fun h => by omega)
          rw [evalAt_sub W hΔ P (ordAt_ge_of_sub W hΔ P (ordAt_ge_of_sub W hΔ P ha hb) hc) (hι W.b₈),
            evalAt_sub W hΔ P (ordAt_ge_of_sub W hΔ P ha hb) hc,
            evalAt_sub W hΔ P ha hb,
            evalAt_mul W hΔ P ha1 ha2,
            evalAt_pow W hΔ P hx1_ge0 2, evalAt_pow W hΔ P hx2_ge0 2,
            evalAt_mul W hΔ P ((ordAt_ge_of_mul W hΔ P (hι W.b₄) hx1_ge0).imp id (fun h => by omega)) hx2_ge0,
            evalAt_mul W hΔ P (hι W.b₄) hx1_ge0,
            evalAt_mul W hΔ P (hι W.b₆) hadd_ge,
            evalAt_add W hΔ P hx1_ge0 hx2_ge0,
            evalAt_algebraMap_K W hΔ P, evalAt_algebraMap_K W hΔ P, evalAt_algebraMap_K W hΔ P]
          change r₁ ^ 2 * r₂ ^ 2 - W.b₄ * r₁ * r₂ - W.b₆ * (r₁ + r₂) - W.b₈ = _
          rw [hr12]; ring
        have hbez := bezout_Delta_eq W r₁
        rw [← hev_W1, hev_W1_0, ← hev_W2, hev_W2_0, mul_zero, mul_zero, add_zero] at hbez
        exact hΔ hbez.symm
  omega

/-- **Global Parallelogram Law** for `poleDeg` on `(W.baseChange W.FunctionField).Point`
over `[IsAlgClosed K]`! -/
theorem poleDeg_parallelogram [IsAlgClosed K] (hΔ : W.Δ ≠ 0)
    {A B : (W.baseChange W.FunctionField).Point}
    (hA : A ≠ 0) (hB : B ≠ 0) (hx : xCoord W A ≠ xCoord W B) :
    poleDeg W (A + B) + poleDeg W (A - B) = 2 * poleDeg W A + 2 * poleDeg W B := by
  cases A with
  | zero => exact absurd rfl hA
  | some x₁ y₁ h₁ =>
    cases B with
    | zero => exact absurd rfl hB
    | some x₂ y₂ h₂ =>
      change x₁ ≠ x₂ at hx
      have hxyP : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange W.FunctionField).negY x₂ y₂) := fun h => hx h.1
      have hxyM : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange W.FunctionField).negY x₂
          ((W.baseChange W.FunctionField).negY x₂ y₂)) := fun h => hx h.1
      have hxP_eq : xCoord W (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
          (W.baseChange W.FunctionField).addX x₁ x₂
            ((W.baseChange W.FunctionField).slope x₁ x₂ y₁ y₂) := by
        rw [Point.add_some hxyP]; rfl
      have hxM_eq : xCoord W (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) =
          (W.baseChange W.FunctionField).addX x₁ x₂
            ((W.baseChange W.FunctionField).slope x₁ x₂ y₁
              ((W.baseChange W.FunctionField).negY x₂ y₂)) := by
        rw [sub_eq_add_neg, Point.neg_some, Point.add_some hxyM]; rfl
      set xP := (W.baseChange W.FunctionField).addX x₁ x₂
        ((W.baseChange W.FunctionField).slope x₁ x₂ y₁ y₂)
      set xM := (W.baseChange W.FunctionField).addX x₁ x₂
        ((W.baseChange W.FunctionField).slope x₁ x₂ y₁
          ((W.baseChange W.FunctionField).negY x₂ y₂))
      set D := (x₁ - x₂) ^ 2
      have hD0 : D ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
      let S : Finset W.Point :=
        (principalDivisor W xP).support ∪ (principalDivisor W xM).support ∪
        (principalDivisor W x₁).support ∪ (principalDivisor W x₂).support ∪
        (principalDivisor W D).support
      have hsumD : ∑ P ∈ S, ordAt W P D = 0 := by
        have hdeg := divDegree_principalDivisor_eq_zero W hΔ hD0
        have hsub : (principalDivisor W D).support ⊆ S := by
          intro P hP; exact Finset.mem_union_right _ hP
        have h1 : ∑ P ∈ S, principalDivisor W D P =
            ∑ P ∈ (principalDivisor W D).support, principalDivisor W D P := by
          refine (Finset.sum_subset hsub ?_).symm
          intro P _ hnot; exact Finsupp.notMem_support_iff.mp hnot
        have h2 : ∑ P ∈ S, ordAt W P D = ∑ P ∈ S, principalDivisor W D P :=
          Finset.sum_congr rfl (fun P _ => (principalDivisor_apply W hΔ D P).symm)
        rw [h2, h1]; exact hdeg
      have hsubP : (principalDivisor W xP).support ⊆ S := by
        intro P hP
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ hP)))
      have hsubM : (principalDivisor W xM).support ⊆ S := by
        intro P hP
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ hP)))
      have hsub1 : (principalDivisor W x₁).support ⊆ S := by
        intro P hP
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hP))
      have hsub2 : (principalDivisor W x₂).support ⊆ S := by
        intro P hP
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hP)
      unfold poleDeg
      rw [hxP_eq, hxM_eq]
      change poleDegFun W xP + poleDegFun W xM = 2 * poleDegFun W x₁ + 2 * poleDegFun W x₂
      rw [poleDegFun_eq_sum_of_subset W hΔ hsubP, poleDegFun_eq_sum_of_subset W hΔ hsubM,
        poleDegFun_eq_sum_of_subset W hΔ hsub1, poleDegFun_eq_sum_of_subset W hΔ hsub2,
        ← Finset.sum_add_distrib]
      have hloc : ∑ P ∈ S, (max (0 : ℤ) (-ordAt W P xP) + max (0 : ℤ) (-ordAt W P xM)) =
          ∑ P ∈ S, (2 * max (0 : ℤ) (-ordAt W P x₁) + 2 * max (0 : ℤ) (-ordAt W P x₂) +
            ordAt W P D) :=
        Finset.sum_congr rfl (fun P _ => local_parallelogram W hΔ P h₁.1 h₂.1 hx)
      rw [hloc, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsumD, add_zero]

lemma poleDeg_genericPoint (hΔ : W.Δ ≠ 0) :
    poleDeg W (genericPoint W hΔ) = 2 := by
  have hx_aff : ∀ (x y : K) (h : W.Nonsingular x y), 0 ≤ ordAt W (.some x y h) (xGen W) := by
    intro x y h
    rw [xGen, ordAt_algebraMap W hΔ]
    exact ordCoord_some_nonneg W h _
  have hsub : (principalDivisor W (xGen W)).support ⊆
      insert 0 (principalDivisor W (xGen W)).support := Finset.subset_insert _ _
  change poleDegFun W (xGen W) = 2
  rw [poleDegFun_eq_sum_of_subset W hΔ hsub]
  have h0 : (0 : W.Point) ∈ insert 0 (principalDivisor W (xGen W)).support :=
    Finset.mem_insert_self _ _
  rw [← Finset.add_sum_erase _ _ h0, ordAt_zero_xGen W hΔ]
  have hrest : ∑ P ∈ (insert 0 (principalDivisor W (xGen W)).support).erase 0,
      max (0 : ℤ) (-ordAt W P (xGen W)) = 0 := by
    apply Finset.sum_eq_zero
    intro P hP
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
    cases P with
    | zero => exact absurd rfl hP0
    | some x y h =>
      have := hx_aff x y h
      omega
  rw [hrest]; norm_num

/-- `2 • G ≠ 0` in ALL characteristics (including char 2, since `W.Δ ≠ 0`). -/
lemma two_smul_genericPoint_ne_zero (hΔ : W.Δ ≠ 0) :
    (2 : ℕ) • genericPoint W hΔ ≠ 0 := by
  rw [two_nsmul]
  intro h0
  have hneg : genericPoint W hΔ = -(genericPoint W hΔ) := eq_neg_of_add_eq_zero_left h0
  rw [genericPoint, Point.neg_some, Point.some.injEq] at hneg
  have hy : 2 * yGen W + algebraMap K W.FunctionField W.a₁ * xGen W +
      algebraMap K W.FunctionField W.a₃ = 0 := by
    have h2 := hneg.2
    change yGen W = -yGen W - algebraMap K W.FunctionField W.a₁ * xGen W -
      algebraMap K W.FunctionField W.a₃ at h2
    linear_combination h2
  -- Rewrite in W.CoordinateRing: (a₁*X + a₃) • 1 + 2 • mk W Y = 0
  have hcoord : (C W.a₁ * X + C W.a₃) • (1 : W.CoordinateRing) +
      (C (2 : K)) • CoordinateRing.mk W Y = 0 := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_zero]
    have hC : ∀ c : K, algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C c))) =
        algebraMap K W.FunctionField c := fun c =>
      (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField c).symm
    simp only [CoordinateRing.smul, mul_one, map_add, map_mul, hC, map_ofNat]
    change (algebraMap K W.FunctionField W.a₁ * xGen W + algebraMap K W.FunctionField W.a₃) +
      2 * yGen W = 0
    linear_combination hy
  obtain ⟨hX0, h20⟩ := CoordinateRing.smul_basis_eq_zero hcoord
  have h2K : (2 : K) = 0 := by
    have := congrArg (fun p : K[X] => p.coeff 0) h20
    simpa using this
  have ha1 : W.a₁ = 0 := by
    have := congrArg (fun p : K[X] => p.coeff 1) hX0
    simpa using this
  have ha3 : W.a₃ = 0 := by
    have := congrArg (fun p : K[X] => p.coeff 0) hX0
    simpa using this
  apply hΔ
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha3]
  have hfac : -(0 ^ 2 + 4 * W.a₂) ^ 2 *
        (0 ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - 0 * 0 * W.a₄ + W.a₂ * 0 ^ 2 - W.a₄ ^ 2) -
      8 * (2 * W.a₄ + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * W.a₆) ^ 2 +
      9 * (0 ^ 2 + 4 * W.a₂) * (2 * W.a₄ + 0 * 0) * (0 ^ 2 + 4 * W.a₆) =
      2 * (-32 * W.a₂ ^ 3 * W.a₆ + 8 * W.a₂ ^ 2 * W.a₄ ^ 2 - 32 * W.a₄ ^ 3 -
        216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) := by ring
  rw [hfac, h2K, zero_mul]

/-- Exact pole degree `poleDeg W (2 • G) = 8`, valid in ALL characteristics! -/
lemma poleDeg_two_smul_genericPoint [IsAlgClosed K] (hΔ : W.Δ ≠ 0) :
    poleDeg W ((2 : ℕ) • genericPoint W hΔ) = 8 := by
  set ι : K →+* W.FunctionField := algebraMap K W.FunctionField
  set x := xGen W
  set y := yGen W
  have hy_ne : y ≠ (W.baseChange W.FunctionField).negY x y := by
    intro hy
    apply two_smul_genericPoint_ne_zero W hΔ
    rw [two_nsmul, genericPoint]
    exact Point.add_of_Y_eq rfl hy
  have hxy : ¬(x = x ∧ y = (W.baseChange W.FunctionField).negY x y) := fun h => hy_ne h.2
  have hx2_eq : xCoord W ((2 : ℕ) • genericPoint W hΔ) =
      (x ^ 4 - ι W.b₄ * x ^ 2 - 2 * ι W.b₆ * x - ι W.b₈) /
        (4 * x ^ 3 + ι W.b₂ * x ^ 2 + 2 * ι W.b₄ * x + ι W.b₆) := by
    rw [two_nsmul, genericPoint, Point.add_some hxy]
    change (W.baseChange W.FunctionField).addX x x
      ((W.baseChange W.FunctionField).slope x x y y) = _
    have hd := (doubling_xCoord_eq (W.baseChange W.FunctionField) (equation_xGen_yGen W) hy_ne).2.2
    have hb2 : (W.baseChange W.FunctionField).b₂ = ι W.b₂ := by
      simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]; rfl
    have hb4 : (W.baseChange W.FunctionField).b₄ = ι W.b₄ := by
      simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]; rfl
    have hb6 : (W.baseChange W.FunctionField).b₆ = ι W.b₆ := by
      simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]; rfl
    have hb8 : (W.baseChange W.FunctionField).b₈ = ι W.b₈ := by
      simp only [WeierstrassCurve.b₈, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [hb2, hb4, hb6, hb8] at hd
    exact hd
  set N := x ^ 4 - ι W.b₄ * x ^ 2 - 2 * ι W.b₆ * x - ι W.b₈
  set D := 4 * x ^ 3 + ι W.b₂ * x ^ 2 + 2 * ι W.b₄ * x + ι W.b₆
  have hD0 : D ≠ 0 := by
    have hd := doubling_xCoord_eq (W.baseChange W.FunctionField) (equation_xGen_yGen W) hy_ne
    have hb2 : (W.baseChange W.FunctionField).b₂ = ι W.b₂ := by
      simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]; rfl
    have hb4 : (W.baseChange W.FunctionField).b₄ = ι W.b₄ := by
      simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]; rfl
    have hb6 : (W.baseChange W.FunctionField).b₆ = ι W.b₆ := by
      simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]; rfl
    have hD_sq : D = (2 * y + ι W.a₁ * x + ι W.a₃) ^ 2 := by
      dsimp only [D]; rw [← hb2, ← hb4, ← hb6]; exact hd.1
    rw [hD_sq]; exact pow_ne_zero 2 hd.2.1
  -- Compute local contribution max(0, -ordAt W P (N / D)) = (if P = 0 then 8 else 0) + ordAt W P D!
  have hloc : ∀ P : W.Point, max (0 : ℤ) (-ordAt W P (N / D)) =
      (if P = 0 then (8 : ℤ) else 0) + ordAt W P D := by
    intro P
    cases P with
    | zero =>
      have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (ι c) := ordAt_const_ge W hΔ 0
      change max (0 : ℤ) (-ordAt W 0 (N / D)) = (if (0 : W.Point) = 0 then (8 : ℤ) else 0) + ordAt W 0 D
      simp only [↓reduceIte]
      have hx0 : x ≠ 0 := xGen_ne_zero W
      have hvx : ordAt W 0 x = -2 := ordAt_zero_xGen W hΔ
      have hN_spec : N ≠ 0 ∧ ordAt W 0 N = -8 := by
        have hvx4 : ordAt W 0 (x ^ 4) = -8 := by rw [ordAt_pow W hΔ 0 hx0 4, hvx]; norm_num
        have hrest : -(ι W.b₄ * x ^ 2 + 2 * ι W.b₆ * x + ι W.b₈) = 0 ∨
            (-8 : ℤ) < ordAt W 0 (-(ι W.b₄ * x ^ 2 + 2 * ι W.b₆ * x + ι W.b₈)) := by
          have ht1 : ι W.b₄ * x ^ 2 = 0 ∨ (-4 : ℤ) ≤ ordAt W 0 (ι W.b₄ * x ^ 2) :=
            (ordAt_ge_of_mul W hΔ 0 (hι W.b₄)
              (Or.inr (by rw [ordAt_pow W hΔ 0 hx0 2, hvx]; norm_num : (-4 : ℤ) ≤ ordAt W 0 (x ^ 2)))).imp
              id (fun h => by omega)
          have h2c : (2 : W.FunctionField) * ι W.b₆ = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (2 * ι W.b₆) := by
            have heq : (2 : W.FunctionField) * ι W.b₆ = ι (2 * W.b₆) := by rw [map_mul, map_ofNat]
            rw [heq]; exact hι (2 * W.b₆)
          have ht2 : 2 * ι W.b₆ * x = 0 ∨ (-4 : ℤ) ≤ ordAt W 0 (2 * ι W.b₆ * x) :=
            (ordAt_ge_of_mul W hΔ 0 h2c (Or.inr (by rw [hvx]; norm_num : (-4 : ℤ) ≤ ordAt W 0 x))).imp
              id (fun h => by omega)
          have ht3 : ι W.b₈ = 0 ∨ (-4 : ℤ) ≤ ordAt W 0 (ι W.b₈) :=
            (hι W.b₈).imp id (fun h => by omega)
          rcases ordAt_ge_of_add W hΔ 0 (ordAt_ge_of_add W hΔ 0 ht1 ht2) ht3 with h0 | hge
          · exact Or.inl (by rw [h0, neg_zero])
          · exact Or.inr (by rw [ordAt_neg W hΔ 0]; omega)
        have hNeq : N = x ^ 4 + (-(ι W.b₄ * x ^ 2 + 2 * ι W.b₆ * x + ι W.b₈)) := by dsimp only [N]; ring
        have hres := ordAt_add_eq_left_or W hΔ 0 (pow_ne_zero 4 hx0) hvx4 hrest
        rwa [← hNeq] at hres
      have hD_ge6 : (-6 : ℤ) ≤ ordAt W 0 D := by
        have h4c : (4 : W.FunctionField) = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (4 : W.FunctionField) := by
          have heq : (4 : W.FunctionField) = ι 4 := by rw [map_ofNat]
          rw [heq]; exact hι 4
        have h2c : (2 : W.FunctionField) * ι W.b₄ = 0 ∨ (0 : ℤ) ≤ ordAt W 0 (2 * ι W.b₄) := by
          have heq : (2 : W.FunctionField) * ι W.b₄ = ι (2 * W.b₄) := by rw [map_mul, map_ofNat]
          rw [heq]; exact hι (2 * W.b₄)
        have ht1 : 4 * x ^ 3 = 0 ∨ (-6 : ℤ) ≤ ordAt W 0 (4 * x ^ 3) :=
          (ordAt_ge_of_mul W hΔ 0 h4c
            (Or.inr (by rw [ordAt_pow W hΔ 0 hx0 3, hvx]; norm_num : (-6 : ℤ) ≤ ordAt W 0 (x ^ 3)))).imp
            id (fun h => by omega)
        have ht2 : ι W.b₂ * x ^ 2 = 0 ∨ (-6 : ℤ) ≤ ordAt W 0 (ι W.b₂ * x ^ 2) :=
          (ordAt_ge_of_mul W hΔ 0 (hι W.b₂)
            (Or.inr (by rw [ordAt_pow W hΔ 0 hx0 2, hvx]; norm_num : (-6 : ℤ) ≤ ordAt W 0 (x ^ 2)))).imp
            id (fun h => by omega)
        have ht3 : 2 * ι W.b₄ * x = 0 ∨ (-6 : ℤ) ≤ ordAt W 0 (2 * ι W.b₄ * x) :=
          (ordAt_ge_of_mul W hΔ 0 h2c (Or.inr (by rw [hvx]; norm_num : (-6 : ℤ) ≤ ordAt W 0 x))).imp
            id (fun h => by omega)
        have ht4 : ι W.b₆ = 0 ∨ (-6 : ℤ) ≤ ordAt W 0 (ι W.b₆) :=
          (hι W.b₆).imp id (fun h => by omega)
        exact (ordAt_ge_of_add W hΔ 0 (ordAt_ge_of_add W hΔ 0
          (ordAt_ge_of_add W hΔ 0 ht1 ht2) ht3) ht4).resolve_left hD0
      rw [ordAt_div W hΔ 0 hN_spec.1 hD0, hN_spec.2]
      omega
    | some x₀ y₀ h₀ =>
      simp only [Point.some_ne_zero, ↓reduceIte, zero_add]
      set P : W.Point := .some x₀ y₀ h₀
      have hι : ∀ c : K, ι c = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι c) := ordAt_const_ge W hΔ P
      have hx_ge : x = 0 ∨ (0 : ℤ) ≤ ordAt W P x := by
        refine Or.inr ?_
        dsimp only [x]; rw [xGen, ordAt_algebraMap W hΔ]
        exact ordCoord_some_nonneg W h₀ _
      have hx_ev : evalAt W P x = x₀ := by
        dsimp only [x]; rw [xGen, evalAt_some_algebraMap W h₀, evalCoord_mk_C_X]
      have hD_ge0 : (0 : ℤ) ≤ ordAt W P D := by
        have h4c : (4 : W.FunctionField) = 0 ∨ (0 : ℤ) ≤ ordAt W P (4 : W.FunctionField) := by
          have heq : (4 : W.FunctionField) = ι 4 := by rw [map_ofNat]
          rw [heq]; exact hι 4
        have h2c : (2 : W.FunctionField) * ι W.b₄ = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * ι W.b₄) := by
          have heq : (2 : W.FunctionField) * ι W.b₄ = ι (2 * W.b₄) := by rw [map_mul, map_ofNat]
          rw [heq]; exact hι (2 * W.b₄)
        have hx2 : x ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 2) := by
          rw [sq]; exact (ordAt_ge_of_mul W hΔ P hx_ge hx_ge).imp id (fun h => by omega)
        have hx3 : x ^ 3 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 3) := by
          rw [pow_succ]; exact (ordAt_ge_of_mul W hΔ P hx2 hx_ge).imp id (fun h => by omega)
        exact (ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P
          ((ordAt_ge_of_mul W hΔ P h4c hx3).imp id (fun h => by omega))
          ((ordAt_ge_of_mul W hΔ P (hι W.b₂) hx2).imp id (fun h => by omega)))
          ((ordAt_ge_of_mul W hΔ P h2c hx_ge).imp id (fun h => by omega))) (hι W.b₆)).resolve_left hD0
      have hN_ge0 : N = 0 ∨ (0 : ℤ) ≤ ordAt W P N := by
        have h2c : (2 : W.FunctionField) * ι W.b₆ = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * ι W.b₆) := by
          have heq : (2 : W.FunctionField) * ι W.b₆ = ι (2 * W.b₆) := by rw [map_mul, map_ofNat]
          rw [heq]; exact hι (2 * W.b₆)
        have hx2 : x ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 2) := by
          rw [sq]; exact (ordAt_ge_of_mul W hΔ P hx_ge hx_ge).imp id (fun h => by omega)
        have hx4 : x ^ 4 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 4) := by
          have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
          rw [this]; exact (ordAt_ge_of_mul W hΔ P hx2 hx2).imp id (fun h => by omega)
        exact ordAt_ge_of_sub W hΔ P (ordAt_ge_of_sub W hΔ P (ordAt_ge_of_sub W hΔ P hx4
          ((ordAt_ge_of_mul W hΔ P (hι W.b₄) hx2).imp id (fun h => by omega)))
          ((ordAt_ge_of_mul W hΔ P h2c hx_ge).imp id (fun h => by omega))) (hι W.b₈)
      -- By bezout_Delta_eq, D and N cannot both vanish at P!
      have hnot_both : ordAt W P D = 0 ∨ (N ≠ 0 ∧ ordAt W P N = 0) := by
        by_contra hboth
        push Not at hboth
        have hD_pos : 0 < ordAt W P D := by omega
        have hN_ev0 : evalAt W P N = 0 := by
          by_cases hN0 : N = 0
          · rw [hN0, evalAt_zero_arg]
          · exact evalAt_of_ordAt_pos W hΔ P (by have := hN_ge0.resolve_left hN0; have := hboth.2 hN0; omega)
        have hD_ev0 : evalAt W P D = 0 := evalAt_of_ordAt_pos W hΔ P hD_pos
        have hD_ev : evalAt W P D = 4 * x₀ ^ 3 + W.b₂ * x₀ ^ 2 + 2 * W.b₄ * x₀ + W.b₆ := by
          dsimp only [D]
          have h4c : (4 : W.FunctionField) = 0 ∨ (0 : ℤ) ≤ ordAt W P (4 : W.FunctionField) := by
            have heq : (4 : W.FunctionField) = ι 4 := by rw [map_ofNat]
            rw [heq]; exact hι 4
          have h2c : (2 : W.FunctionField) * ι W.b₄ = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * ι W.b₄) := by
            have heq : (2 : W.FunctionField) * ι W.b₄ = ι (2 * W.b₄) := by rw [map_mul, map_ofNat]
            rw [heq]; exact hι (2 * W.b₄)
          have hx2 : x ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 2) := by
            rw [sq]; exact (ordAt_ge_of_mul W hΔ P hx_ge hx_ge).imp id (fun h => by omega)
          have hx3 : x ^ 3 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 3) := by
            rw [pow_succ]; exact (ordAt_ge_of_mul W hΔ P hx2 hx_ge).imp id (fun h => by omega)
          have ht1 : 4 * x ^ 3 = 0 ∨ (0 : ℤ) ≤ ordAt W P (4 * x ^ 3) :=
            (ordAt_ge_of_mul W hΔ P h4c hx3).imp id (fun h => by omega)
          have ht2 : ι W.b₂ * x ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι W.b₂ * x ^ 2) :=
            (ordAt_ge_of_mul W hΔ P (hι W.b₂) hx2).imp id (fun h => by omega)
          have ht3 : 2 * ι W.b₄ * x = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * ι W.b₄ * x) :=
            (ordAt_ge_of_mul W hΔ P h2c hx_ge).imp id (fun h => by omega)
          have hev4 : evalAt W P (4 : W.FunctionField) = 4 := by
            have heq : (4 : W.FunctionField) = ι 4 := by rw [map_ofNat]
            rw [heq, evalAt_algebraMap_K W hΔ P 4]
          have hev2b4 : evalAt W P (2 * ι W.b₄) = 2 * W.b₄ := by
            have heq : (2 : W.FunctionField) * ι W.b₄ = ι (2 * W.b₄) := by rw [map_mul, map_ofNat]
            rw [heq, evalAt_algebraMap_K W hΔ P]
          rw [evalAt_add W hΔ P (ordAt_ge_of_add W hΔ P (ordAt_ge_of_add W hΔ P ht1 ht2) ht3) (hι W.b₆),
            evalAt_add W hΔ P (ordAt_ge_of_add W hΔ P ht1 ht2) ht3,
            evalAt_add W hΔ P ht1 ht2,
            evalAt_mul W hΔ P h4c hx3, evalAt_pow W hΔ P hx_ge 3,
            evalAt_mul W hΔ P (hι W.b₂) hx2, evalAt_pow W hΔ P hx_ge 2,
            evalAt_mul W hΔ P h2c hx_ge,
            hev4, hev2b4, evalAt_algebraMap_K W hΔ P, evalAt_algebraMap_K W hΔ P, hx_ev]
        have hN_ev : evalAt W P N = x₀ ^ 4 - W.b₄ * x₀ ^ 2 - 2 * W.b₆ * x₀ - W.b₈ := by
          dsimp only [N]
          have h2c : (2 : W.FunctionField) * ι W.b₆ = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * ι W.b₆) := by
            have heq : (2 : W.FunctionField) * ι W.b₆ = ι (2 * W.b₆) := by rw [map_mul, map_ofNat]
            rw [heq]; exact hι (2 * W.b₆)
          have hx2 : x ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 2) := by
            rw [sq]; exact (ordAt_ge_of_mul W hΔ P hx_ge hx_ge).imp id (fun h => by omega)
          have hx4 : x ^ 4 = 0 ∨ (0 : ℤ) ≤ ordAt W P (x ^ 4) := by
            have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
            rw [this]; exact (ordAt_ge_of_mul W hΔ P hx2 hx2).imp id (fun h => by omega)
          have ht2 : ι W.b₄ * x ^ 2 = 0 ∨ (0 : ℤ) ≤ ordAt W P (ι W.b₄ * x ^ 2) :=
            (ordAt_ge_of_mul W hΔ P (hι W.b₄) hx2).imp id (fun h => by omega)
          have ht3 : 2 * ι W.b₆ * x = 0 ∨ (0 : ℤ) ≤ ordAt W P (2 * ι W.b₆ * x) :=
            (ordAt_ge_of_mul W hΔ P h2c hx_ge).imp id (fun h => by omega)
          have hev2b6 : evalAt W P (2 * ι W.b₆) = 2 * W.b₆ := by
            have heq : (2 : W.FunctionField) * ι W.b₆ = ι (2 * W.b₆) := by rw [map_mul, map_ofNat]
            rw [heq, evalAt_algebraMap_K W hΔ P]
          rw [evalAt_sub W hΔ P (ordAt_ge_of_sub W hΔ P (ordAt_ge_of_sub W hΔ P hx4 ht2) ht3) (hι W.b₈),
            evalAt_sub W hΔ P (ordAt_ge_of_sub W hΔ P hx4 ht2) ht3,
            evalAt_sub W hΔ P hx4 ht2,
            evalAt_pow W hΔ P hx_ge 4,
            evalAt_mul W hΔ P (hι W.b₄) hx2, evalAt_pow W hΔ P hx_ge 2,
            evalAt_mul W hΔ P h2c hx_ge,
            hev2b6, evalAt_algebraMap_K W hΔ P, evalAt_algebraMap_K W hΔ P, hx_ev]
        have hbez := bezout_Delta_eq W x₀
        rw [← hD_ev, hD_ev0, ← hN_ev, hN_ev0, mul_zero, mul_zero, add_zero] at hbez
        exact hΔ hbez.symm
      rcases hnot_both with hD_z | ⟨hN0, hN_z⟩
      · rw [hD_z]
        by_cases hN0 : N = 0
        · rw [hN0, zero_div, ordAt_zero]; norm_num
        · rw [ordAt_div W hΔ P hN0 hD0, hD_z, sub_zero]
          have := hN_ge0.resolve_left hN0; omega
      · rw [ordAt_div W hΔ P hN0 hD0, hN_z, zero_sub, neg_neg]
        omega
  -- Sum over S = insert 0 ((div (N/D)).support ∪ (div D).support)
  let S : Finset W.Point := insert 0 ((principalDivisor W (N / D)).support ∪ (principalDivisor W D).support)
  have hsubND : (principalDivisor W (N / D)).support ⊆ S := by
    intro P hP; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hP)
  have hsubD : (principalDivisor W D).support ⊆ S := by
    intro P hP; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hP)
  have hsumD : ∑ P ∈ S, ordAt W P D = 0 := by
    have hdeg := divDegree_principalDivisor_eq_zero W hΔ hD0
    have h1 : ∑ P ∈ S, principalDivisor W D P =
        ∑ P ∈ (principalDivisor W D).support, principalDivisor W D P := by
      refine (Finset.sum_subset hsubD ?_).symm
      intro P _ hnot; exact Finsupp.notMem_support_iff.mp hnot
    have h2 : ∑ P ∈ S, ordAt W P D = ∑ P ∈ S, principalDivisor W D P :=
      Finset.sum_congr rfl (fun P _ => (principalDivisor_apply W hΔ D P).symm)
    rw [h2, h1]; exact hdeg
  unfold poleDeg
  rw [hx2_eq, poleDegFun_eq_sum_of_subset W hΔ hsubND]
  calc ∑ P ∈ S, max (0 : ℤ) (-ordAt W P (N / D))
      = ∑ P ∈ S, ((if P = 0 then (8 : ℤ) else 0) + ordAt W P D) :=
        Finset.sum_congr rfl (fun P _ => hloc P)
    _ = (∑ P ∈ S, if P = 0 then (8 : ℤ) else 0) + ∑ P ∈ S, ordAt W P D :=
        Finset.sum_add_distrib
    _ = 8 + 0 := by
        rw [hsumD, Finset.sum_ite_eq' S (0 : W.Point) (fun _ => (8 : ℤ))]
        simp [S]
    _ = 8 := by norm_num

/-- **Exact pole degree of `m • G`** for ALL `m ≥ 1` in ALL characteristics:
`m • G ≠ 0` and `poleDeg W (m • G) = 2 * m^2`. -/
theorem poleDeg_nsmul_genericPoint [IsAlgClosed K] (hΔ : W.Δ ≠ 0) :
    ∀ m : ℕ, 1 ≤ m →
      m • genericPoint W hΔ ≠ 0 ∧ poleDeg W (m • genericPoint W hΔ) = 2 * (m : ℤ) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      rw [one_nsmul]
      exact ⟨Point.some_ne_zero _, by rw [poleDeg_genericPoint W hΔ]; norm_num⟩
    by_cases hm2 : m = 2
    · subst hm2
      exact ⟨two_smul_genericPoint_ne_zero W hΔ,
        by rw [poleDeg_two_smul_genericPoint W hΔ]; norm_num⟩
    have hm3 : 3 ≤ m := by omega
    obtain ⟨hm_sub1_ne, hm_sub1_deg⟩ := ih (m - 1) (by omega) (by omega)
    obtain ⟨hm_sub2_ne, hm_sub2_deg⟩ := ih (m - 2) (by omega) (by omega)
    have hG_ne : genericPoint W hΔ ≠ 0 := Point.some_ne_zero _
    have hx_ne : xCoord W ((m - 1) • genericPoint W hΔ) ≠ xCoord W (genericPoint W hΔ) := by
      intro heq
      have hdeg_eq : poleDeg W ((m - 1) • genericPoint W hΔ) = poleDeg W (genericPoint W hΔ) := by
        unfold poleDeg; rw [heq]
      rw [hm_sub1_deg, poleDeg_genericPoint W hΔ] at hdeg_eq
      have hcast : (2 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by omega
      nlinarith
    have hm_ne : m • genericPoint W hΔ ≠ 0 := by
      intro h0
      have hsub_eq : (m - 1) • genericPoint W hΔ = -(genericPoint W hΔ) := by
        have hadd : (m - 1) • genericPoint W hΔ + genericPoint W hΔ = 0 := by
          rw [← succ_nsmul, show m - 1 + 1 = m by omega]; exact h0
        exact eq_neg_of_add_eq_zero_left hadd
      apply hx_ne
      rw [hsub_eq, genericPoint, Point.neg_some]
      rfl
    have hpar := poleDeg_parallelogram W hΔ hm_sub1_ne hG_ne hx_ne
    have hadd_eq : (m - 1) • genericPoint W hΔ + genericPoint W hΔ = m • genericPoint W hΔ := by
      rw [← succ_nsmul, show m - 1 + 1 = m by omega]
    have hsub_eq : (m - 1) • genericPoint W hΔ - genericPoint W hΔ = (m - 2) • genericPoint W hΔ := by
      apply add_right_cancel (b := genericPoint W hΔ)
      rw [sub_add_cancel, ← succ_nsmul, show m - 2 + 1 = m - 1 by omega]
    rw [hadd_eq, hsub_eq, hm_sub2_deg, hm_sub1_deg, poleDeg_genericPoint W hΔ] at hpar
    refine ⟨hm_ne, ?_⟩
    have hcast1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hcast2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hcast1, hcast2] at hpar
    linarith

/-- The finite set `E[n]` of `n`-torsion points on `W` when `(n : K) ≠ 0`. -/
noncomputable def torsionFinset [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hchar : (n : K) ≠ 0) : Finset W.Point :=
  (torsion_finite W hΔ hchar).toFinset

lemma mem_torsionFinset [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hchar : (n : K) ≠ 0) (P : W.Point) :
    P ∈ torsionFinset W hΔ hchar ↔ n • P = 0 := by
  simp [torsionFinset]

/-- **Exact torsion cardinality:** `|E[n]| = n ^ 2` when `[IsAlgClosed K]`, `W.Δ ≠ 0`, `1 ≤ n`,
and `(n : K) ≠ 0` (valid in all characteristics!). -/
theorem card_torsion_eq_sq [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hchar : (n : K) ≠ 0) :
    (torsionFinset W hΔ hchar).card = n ^ 2 := by
  set x_n := mulEnd W hΔ hchar (xGen W)
  have hx_n_eq : xCoord W (n • genericPoint W hΔ) = x_n := by
    have hpt := pointMapFF_mulEnd_genericPoint W hΔ hchar
    rw [← hpt, genericPoint, pointMapFF_some]; rfl
  have hdeg_sq : poleDegFun W x_n = 2 * (n : ℤ) ^ 2 := by
    rw [← hx_n_eq]
    exact (poleDeg_nsmul_genericPoint W hΔ n hn).2
  -- Compute poleDegFun W x_n directly via ordAt_mulEnd: poles are precisely E[n], each of order -2!
  have hsub : (principalDivisor W x_n).support ⊆
      (principalDivisor W x_n).support ∪ torsionFinset W hΔ hchar := Finset.subset_union_left
  have hterm : ∀ P : W.Point, max (0 : ℤ) (-ordAt W P x_n) =
      if P ∈ torsionFinset W hΔ hchar then 2 else 0 := by
    intro P
    dsimp only [x_n]
    rw [ordAt_mulEnd W hΔ hchar P (xGen W)]
    by_cases hP : P ∈ torsionFinset W hΔ hchar
    · have hP0 : n • P = 0 := (mem_torsionFinset W hΔ hchar P).mp hP
      simp only [hP, hP0, ↓reduceIte, ordAt_zero_xGen W hΔ]; norm_num
    · have hP0 : n • P ≠ 0 := fun h => hP ((mem_torsionFinset W hΔ hchar P).mpr h)
      simp only [hP, ↓reduceIte]
      cases hR : n • P with
      | zero => exact absurd hR hP0
      | some xR yR hRns =>
        have hge : 0 ≤ ordAt W (.some xR yR hRns) (xGen W) := by
          rw [xGen, ordAt_algebraMap W hΔ]; exact ordCoord_some_nonneg W hRns _
        omega
  have hdeg_card : poleDegFun W x_n = 2 * ((torsionFinset W hΔ hchar).card : ℤ) := by
    rw [poleDegFun_eq_sum_of_subset W hΔ hsub]
    calc ∑ P ∈ (principalDivisor W x_n).support ∪ torsionFinset W hΔ hchar,
            max (0 : ℤ) (-ordAt W P x_n)
        = ∑ P ∈ (principalDivisor W x_n).support ∪ torsionFinset W hΔ hchar,
            if P ∈ torsionFinset W hΔ hchar then (2 : ℤ) else 0 :=
          Finset.sum_congr rfl (fun P _ => hterm P)
      _ = ∑ P ∈ torsionFinset W hΔ hchar, (2 : ℤ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext P
          simp
      _ = 2 * ((torsionFinset W hΔ hchar).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have heq : (2 : ℤ) * ((torsionFinset W hΔ hchar).card : ℤ) = 2 * (n : ℤ) ^ 2 := by
    rw [← hdeg_card, hdeg_sq]
  have heq' : ((torsionFinset W hΔ hchar).card : ℤ) = (n : ℤ) ^ 2 := by omega
  exact_mod_cast heq'

end PoleDegreeAndParallelogram

end EcPairingsMiller

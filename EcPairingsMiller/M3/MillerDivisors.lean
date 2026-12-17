/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.LineDivisors
public import EcPairingsMiller.M1.PrincipalDivisors
public import EcPairingsMiller.M2.EvalAt
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Canonical Miller Functions: Leading Coefficients at Infinity, Divisors, and Additive Law

Proves Theorem 4 of `Challenge.lean`:
- Leading coefficient at infinity `lcInfFF` on `W.FunctionField` is multiplicative and equals `1`
  on `vertFun`, `lineFun`, `chordTangentFun`, and `millerFun`.
- Exact principal divisor formula for `millerFun W n P` for all `n ≥ 1`.
- Exact additive composition law
  `millerFun W (a + b) P = millerFun W a P * millerFun W b P * chordTangentFun W (a • P) (b • P)`
  over an arbitrary field `K` by pulling back from `AlgebraicClosure K`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section LeadingCoeffInfFF

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- Leading coefficient at infinity on `W.FunctionField`, extending `lcInf` multiplicatively to
nonzero rational functions. -/
noncomputable def lcInfFF (f : W.FunctionField) : K :=
  if f = 0 then 0
  else
    let z := Classical.choose (IsLocalization.surj W.CoordinateRing⁰ f)
    lcInf W z.1 / lcInf W z.2.1

lemma lcInfFF_zero : lcInfFF W 0 = 0 := by
  simp [lcInfFF]

lemma lcInfFF_eq_div {f : W.FunctionField} {a b : W.CoordinateRing}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hfab : f * algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField a) :
    lcInfFF W f = lcInf W a / lcInf W b := by
  have ha' : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha
  have hf : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfab; exact ha' hfab.symm
  unfold lcInfFF
  simp only [hf, ↓reduceIte]
  set z := Classical.choose (IsLocalization.surj W.CoordinateRing⁰ f)
  have hz : f * algebraMap W.CoordinateRing W.FunctionField z.2.1 =
      algebraMap W.CoordinateRing W.FunctionField z.1 :=
    Classical.choose_spec (IsLocalization.surj W.CoordinateRing⁰ f)
  have hz2 : z.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp z.2.2
  have hcross : z.1 * b = a * z.2.1 := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, map_mul, ← hz, ← hfab]
    ring
  have hlc : lcInf W z.1 * lcInf W b = lcInf W a * lcInf W z.2.1 := by
    rw [← lcInf_mul, ← lcInf_mul, hcross]
  have hlcb : lcInf W b ≠ 0 := mt (lcInf_eq_zero_iff W b).mp hb
  have hlcz2 : lcInf W z.2.1 ≠ 0 := mt (lcInf_eq_zero_iff W z.2.1).mp hz2
  rw [div_eq_div_iff hlcz2 hlcb]
  exact hlc

lemma lcInfFF_algebraMap (r : W.CoordinateRing) :
    lcInfFF W (algebraMap W.CoordinateRing W.FunctionField r) = lcInf W r := by
  by_cases hr : r = 0
  · subst hr; simp [lcInfFF_zero, lcInf_zero]
  · rw [lcInfFF_eq_div W hr one_ne_zero (by simp), lcInf_one, div_one]

lemma lcInfFF_algebraMap_K (c : K) :
    lcInfFF W (algebraMap K W.FunctionField c) = c := by
  rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField,
    lcInfFF_algebraMap, lcInf_algebraMap_K]

lemma lcInfFF_one : lcInfFF W 1 = 1 := by
  have h := lcInfFF_algebraMap W 1
  simpa [lcInf_one] using h

lemma lcInfFF_mul {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    lcInfFF W (f * g) = lcInfFF W f * lcInfFF W g := by
  obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, h₁⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, h₂⟩ := IsLocalization.surj W.CoordinateRing⁰ g
  have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
  have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
  have hb₁' : algebraMap W.CoordinateRing W.FunctionField b₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₁0
  have hb₂' : algebraMap W.CoordinateRing W.FunctionField b₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₂0
  have ha₁0 : a₁ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₁
    exact hf ((mul_eq_zero.mp h₁).resolve_right hb₁')
  have ha₂0 : a₂ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₂
    exact hg ((mul_eq_zero.mp h₂).resolve_right hb₂')
  have hprod : (f * g) * algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) =
      algebraMap W.CoordinateRing W.FunctionField (a₁ * a₂) := by
    rw [map_mul, map_mul]
    calc (f * g) * (algebraMap W.CoordinateRing W.FunctionField b₁ *
            algebraMap W.CoordinateRing W.FunctionField b₂)
        = (f * algebraMap W.CoordinateRing W.FunctionField b₁) *
            (g * algebraMap W.CoordinateRing W.FunctionField b₂) := by ring
      _ = algebraMap W.CoordinateRing W.FunctionField a₁ *
            algebraMap W.CoordinateRing W.FunctionField a₂ := by rw [h₁, h₂]
  rw [lcInfFF_eq_div W (mul_ne_zero ha₁0 ha₂0) (mul_ne_zero hb₁0 hb₂0) hprod,
    lcInfFF_eq_div W ha₁0 hb₁0 h₁, lcInfFF_eq_div W ha₂0 hb₂0 h₂,
    lcInf_mul, lcInf_mul, div_mul_div_comm]

lemma lcInfFF_inv {f : W.FunctionField} (hf : f ≠ 0) :
    lcInfFF W f⁻¹ = (lcInfFF W f)⁻¹ := by
  have h1 : lcInfFF W (f * f⁻¹) = 1 := by rw [mul_inv_cancel₀ hf, lcInfFF_one]
  rw [lcInfFF_mul W hf (inv_ne_zero hf)] at h1
  exact inv_eq_of_mul_eq_one_right h1 |>.symm

lemma lcInfFF_div {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    lcInfFF W (f / g) = lcInfFF W f / lcInfFF W g := by
  rw [div_eq_mul_inv, lcInfFF_mul W hf (inv_ne_zero hg), lcInfFF_inv W hg, div_eq_mul_inv]

lemma lcInf_YClass_linePolynomial (x y ℓ : K) :
    lcInf W (CoordinateRing.YClass W (linePolynomial x y ℓ)) = 1 := by
  have hY : CoordinateRing.YClass W (linePolynomial x y ℓ) =
      (-linePolynomial x y ℓ) • (1 : W.CoordinateRing) + (1 : K[X]) • CoordinateRing.mk W Y := by
    rw [CoordinateRing.YClass, CoordinateRing.smul, mul_one, one_smul, map_sub, map_neg, map_neg]
    ring
  have hdeg : (linePolynomial x y ℓ).natDegree ≤ 1 := by
    unfold linePolynomial
    calc (C ℓ * (X - C x) + C y).natDegree
        ≤ max (C ℓ * (X - C x)).natDegree (C y).natDegree := natDegree_add_le _ _
      _ ≤ max ((C ℓ).natDegree + (X - C x).natDegree) 0 := by
          gcongr
          · exact natDegree_mul_le
          · simp
      _ ≤ 1 := by simp
  rw [hY, lcInf_smul_basis]
  have hcond : ¬ ((1 : K[X]) = 0 ∨ 2 * (1 : K[X]).natDegree + 3 < 2 * (-linePolynomial x y ℓ).natDegree) := by
    rw [natDegree_neg, natDegree_one]
    push Not
    refine ⟨one_ne_zero, ?_⟩
    omega
  simp only [hcond, ↓reduceIte, leadingCoeff_one]

lemma lcInfFF_vertFun (P : W.Point) : lcInfFF W (vertFun W P) = 1 := by
  cases P with
  | zero => exact lcInfFF_one W
  | some x y h =>
    change lcInfFF W (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)) = 1
    rw [lcInfFF_algebraMap, lcInf_XClass]

lemma lcInfFF_lineFun [DecidableEq K] (P Q : W.Point) : lcInfFF W (lineFun W P Q) = 1 := by
  cases P with
  | zero => exact lcInfFF_one W
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact lcInfFF_one W
    | some x₂ y₂ h₂ =>
      simp only [lineFun]
      split_ifs
      · rw [lcInfFF_algebraMap, lcInf_XClass]
      · rw [lcInfFF_algebraMap, lcInf_YClass_linePolynomial]

lemma lcInfFF_chordTangentFun [DecidableEq K] (P Q : W.Point) :
    lcInfFF W (chordTangentFun W P Q) = 1 := by
  cases P with
  | zero => exact lcInfFF_one W
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact lcInfFF_one W
    | some x₂ y₂ h₂ =>
      change lcInfFF W (lineFun W _ _ / vertFun W _) = 1
      rw [lcInfFF_div W (lineFun_ne_zero W _ _) (vertFun_ne_zero W _),
        lcInfFF_lineFun, lcInfFF_vertFun, div_one]

end LeadingCoeffInfFF

section MillerDivisors

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

lemma millerFun_zero (P : W.Point) : millerFun W 0 P = 1 := rfl

lemma millerFun_one (P : W.Point) : millerFun W 1 P = 1 := by
  simp [millerFun, chordTangentFun]

lemma millerFun_succ (n : ℕ) (P : W.Point) :
    millerFun W (n + 1) P = millerFun W n P * chordTangentFun W (n • P) P := rfl

lemma millerFun_ne_zero (n : ℕ) (P : W.Point) : millerFun W n P ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (chordTangentFun_ne_zero W _ _)

lemma lcInfFF_millerFun (n : ℕ) (P : W.Point) : lcInfFF W (millerFun W n P) = 1 := by
  induction n with
  | zero => exact lcInfFF_one W
  | succ n ih =>
    rw [millerFun_succ, lcInfFF_mul W (millerFun_ne_zero W n P) (chordTangentFun_ne_zero W _ _),
      ih, lcInfFF_chordTangentFun, one_mul]

lemma millerFun_zero_point (n : ℕ) : millerFun W n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [millerFun_succ, ih, nsmul_zero]
    simp [chordTangentFun]

theorem principalDivisor_millerFun (hΔ : W.Δ ≠ 0) (P : W.Point) :
    ∀ n : ℕ, 1 ≤ n →
      principalDivisor W (millerFun W n P) =
        Finsupp.single P (n : ℤ) - Finsupp.single (n • P) 1 - Finsupp.single 0 ((n : ℤ) - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [millerFun_one, principalDivisor_one W hΔ]
      simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      rw [millerFun_succ,
        principalDivisor_mul W hΔ (millerFun_ne_zero W n P) (chordTangentFun_ne_zero W (n • P) P),
        ih hn1, principalDivisor_chordTangentFun W hΔ (n • P) P]
      have hsucc : (n + 1) • P = n • P + P := add_nsmul P n 1
      rw [hsucc]
      ext Q
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Nat.cast_add,
        Nat.cast_one]
      split_ifs <;> ring

theorem principalDivisor_millerFun_of_nsmul_eq_zero (hΔ : W.Δ ≠ 0) (P : W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hP : n • P = 0) :
    principalDivisor W (millerFun W n P) = Finsupp.single P (n : ℤ) - Finsupp.single 0 (n : ℤ) := by
  rw [principalDivisor_millerFun W hΔ P n hn, hP]
  ext Q
  simp only [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs <;> ring

end MillerDivisors

section FieldMapCompatibility

variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve.Affine K) (f : K →+* L)

/-- Group homomorphism on nonsingular points induced by any field homomorphism `f : K →+* L`. -/
noncomputable def pointMap [DecidableEq K] [DecidableEq L] : W.Point →+ (W.map f).Point where
  toFun P := match P with
    | .zero => 0
    | .some x y h => .some (f x) (f y) ((W.map_nonsingular f.injective x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · have h1 : f x₁ = f x₂ := congrArg f hxy.1
      have h2 : f y₁ = (W.map f).negY (f x₂) (f y₂) := by
        rw [hxy.2, W.map_negY]
      exact (Point.add_of_Y_eq hxy.1 hxy.2).symm ▸ (Point.add_of_Y_eq h1 h2).symm
    · have hxy' : ¬ (f x₁ = f x₂ ∧ f y₁ = (W.map f).negY (f x₂) (f y₂)) := by
        rintro ⟨hx, hy⟩
        rw [W.map_negY] at hy
        exact hxy ⟨f.injective hx, f.injective hy⟩
      change (match Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ with
        | .zero => 0
        | .some x y h => .some (f x) (f y) ((W.map_nonsingular f.injective x y).mpr h)) =
        Point.some (f x₁) (f y₁) _ + Point.some (f x₂) (f y₂) _
      rw [Point.add_some hxy, Point.add_some hxy']
      simp only [W.map_addX, W.map_addY, W.map_slope]

lemma pointMap_zero [DecidableEq K] [DecidableEq L] : pointMap W f 0 = 0 := rfl

lemma pointMap_some [DecidableEq K] [DecidableEq L] {x y : K} (h : W.Nonsingular x y) :
    pointMap W f (.some x y h) = .some (f x) (f y) ((W.map_nonsingular f.injective x y).mpr h) := rfl

lemma pointMap_injective [DecidableEq K] [DecidableEq L] : Function.Injective (pointMap W f) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · cases h
  · cases h
  · simp only [pointMap_some, Point.some.injEq] at h
    have hx := f.injective h.1
    have hy := f.injective h.2
    subst hx hy
    rfl

/-- Field homomorphism `W.FunctionField →+* (W.map f).FunctionField` induced by `f : K →+* L`. -/
noncomputable def functionFieldMap : W.FunctionField →+* (W.map f).FunctionField :=
  IsFractionRing.lift (g := (algebraMap (W.map f).CoordinateRing (W.map f).FunctionField).comp
    (CoordinateRing.map W f))
    ((IsFractionRing.injective (W.map f).CoordinateRing (W.map f).FunctionField).comp
      (CoordinateRing.map_injective f.injective))

lemma functionFieldMap_algebraMap (r : W.CoordinateRing) :
    functionFieldMap W f (algebraMap W.CoordinateRing W.FunctionField r) =
      algebraMap (W.map f).CoordinateRing (W.map f).FunctionField (CoordinateRing.map W f r) :=
  IsFractionRing.lift_algebraMap _ r

lemma functionFieldMap_injective : Function.Injective (functionFieldMap W f) :=
  (functionFieldMap W f).injective

lemma map_XClass (x : K) :
    CoordinateRing.map W f (CoordinateRing.XClass W x) =
      CoordinateRing.XClass (W.map f) (f x) := by
  rw [CoordinateRing.XClass, CoordinateRing.XClass, CoordinateRing.map_mk]
  simp

lemma map_YClass (p : K[X]) :
    CoordinateRing.map W f (CoordinateRing.YClass W p) =
      CoordinateRing.YClass (W.map f) (p.map f) := by
  rw [CoordinateRing.YClass, CoordinateRing.YClass, CoordinateRing.map_mk]
  simp

lemma functionFieldMap_vertFun [DecidableEq K] [DecidableEq L] (P : W.Point) :
    functionFieldMap W f (vertFun W P) = vertFun (W.map f) (pointMap W f P) := by
  cases P with
  | zero => exact map_one _
  | some x y h =>
    simp only [vertFun, pointMap_some, functionFieldMap_algebraMap, map_XClass]

lemma functionFieldMap_lineFun [DecidableEq K] [DecidableEq L] (P Q : W.Point) :
    functionFieldMap W f (lineFun W P Q) =
      lineFun (W.map f) (pointMap W f P) (pointMap W f Q) := by
  cases P with
  | zero => exact map_one _
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact map_one _
    | some x₂ y₂ h₂ =>
      simp only [lineFun, pointMap_some]
      have hiff : (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) ↔
          (f x₁ = f x₂ ∧ f y₁ = (W.map f).negY (f x₂) (f y₂)) := by
        constructor
        · rintro ⟨hx, hy⟩; exact ⟨congrArg f hx, by rw [hy, W.map_negY]⟩
        · rintro ⟨hx, hy⟩; rw [W.map_negY] at hy; exact ⟨f.injective hx, f.injective hy⟩
      split_ifs with h1 h2 h2
      · rw [functionFieldMap_algebraMap, map_XClass]
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · rw [functionFieldMap_algebraMap, map_YClass, W.map_slope, map_linePolynomial]

lemma functionFieldMap_chordTangentFun [DecidableEq K] [DecidableEq L] (P Q : W.Point) :
    functionFieldMap W f (chordTangentFun W P Q) =
      chordTangentFun (W.map f) (pointMap W f P) (pointMap W f Q) := by
  cases P with
  | zero => exact map_one _
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact map_one _
    | some x₂ y₂ h₂ =>
      change functionFieldMap W f (lineFun W _ _ / vertFun W _) =
        lineFun (W.map f) _ _ / vertFun (W.map f) _
      rw [map_div₀, functionFieldMap_lineFun, functionFieldMap_vertFun, ← map_add]

lemma functionFieldMap_millerFun [DecidableEq K] [DecidableEq L] (n : ℕ) (P : W.Point) :
    functionFieldMap W f (millerFun W n P) = millerFun (W.map f) n (pointMap W f P) := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [millerFun_succ, millerFun_succ, map_mul, ih, functionFieldMap_chordTangentFun,
      map_nsmul]

end FieldMapCompatibility

section MillerAdditiveLaw

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private lemma millerFun_add_eq_of_isAlgClosed [IsAlgClosed K] (hΔ : W.Δ ≠ 0) (P : W.Point)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    millerFun W (a + b) P =
      millerFun W a P * millerFun W b P * chordTangentFun W (a • P) (b • P) := by
  set lhs := millerFun W (a + b) P
  set rhs := millerFun W a P * millerFun W b P * chordTangentFun W (a • P) (b • P)
  have hlhs : lhs ≠ 0 := millerFun_ne_zero W (a + b) P
  have hrhs : rhs ≠ 0 :=
    mul_ne_zero (mul_ne_zero (millerFun_ne_zero W a P) (millerFun_ne_zero W b P))
      (chordTangentFun_ne_zero W (a • P) (b • P))
  have hdiv_lhs : principalDivisor W lhs =
      Finsupp.single P ((a + b : ℕ) : ℤ) - Finsupp.single ((a + b) • P) 1 -
        Finsupp.single 0 (((a + b : ℕ) : ℤ) - 1) :=
    principalDivisor_millerFun W hΔ P (a + b) (by omega)
  have hdiv_rhs : principalDivisor W rhs = principalDivisor W lhs := by
    rw [hdiv_lhs]
    dsimp only [rhs]
    rw [principalDivisor_mul W hΔ (mul_ne_zero (millerFun_ne_zero W a P) (millerFun_ne_zero W b P))
        (chordTangentFun_ne_zero W (a • P) (b • P)),
      principalDivisor_mul W hΔ (millerFun_ne_zero W a P) (millerFun_ne_zero W b P),
      principalDivisor_millerFun W hΔ P a ha,
      principalDivisor_millerFun W hΔ P b hb,
      principalDivisor_chordTangentFun W hΔ (a • P) (b • P),
      add_nsmul]
    ext Q
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, Nat.cast_add]
    split_ifs <;> ring
  have hdiv_ratio : principalDivisor W (lhs / rhs) = 0 := by
    rw [principalDivisor_div W hΔ hlhs hrhs, hdiv_rhs, sub_self]
  obtain ⟨c, hc0, hceq⟩ := eq_const_of_principalDivisor_eq_zero W hΔ (div_ne_zero hlhs hrhs) hdiv_ratio
  have hlc : lcInfFF W (lhs / rhs) = 1 := by
    rw [lcInfFF_div W hlhs hrhs, lcInfFF_millerFun]
    dsimp only [rhs]
    rw [lcInfFF_mul W (mul_ne_zero (millerFun_ne_zero W a P) (millerFun_ne_zero W b P))
        (chordTangentFun_ne_zero W (a • P) (b • P)),
      lcInfFF_mul W (millerFun_ne_zero W a P) (millerFun_ne_zero W b P),
      lcInfFF_millerFun, lcInfFF_millerFun, lcInfFF_chordTangentFun]
    norm_num
  have hc1 : c = 1 := by
    rw [hceq, lcInfFF_algebraMap_K] at hlc
    exact hlc
  rw [hc1, map_one] at hceq
  exact (div_eq_one_iff_eq hrhs).mp hceq

/-- **Additive composition law for canonical Miller functions** over an arbitrary field `K`. -/
theorem millerFun_add_eq (hΔ : W.Δ ≠ 0) (P : W.Point) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    millerFun W (a + b) P =
      millerFun W a P * millerFun W b P * chordTangentFun W (a • P) (b • P) := by
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  let W_L := W.map f
  have hΔ_L : W_L.Δ ≠ 0 := by
    change (W.map f).Δ ≠ 0
    rw [W.map_Δ]
    exact (map_ne_zero_iff f f.injective).mpr hΔ
  apply functionFieldMap_injective W f
  rw [map_mul, map_mul,
    functionFieldMap_millerFun, functionFieldMap_millerFun, functionFieldMap_millerFun,
    functionFieldMap_chordTangentFun, map_nsmul, map_nsmul]
  exact millerFun_add_eq_of_isAlgClosed W_L hΔ_L (pointMap W f P) ha hb

end MillerAdditiveLaw

end EcPairingsMiller

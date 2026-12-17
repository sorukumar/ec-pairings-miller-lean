/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M1.Valuations
import Mathlib.Tactic

/-!
# Evaluation at All Points (Affine & Infinity) and `evalDiv`

Establishes the complete valuation-ring homomorphism API for `lcInf`, `evalAt`, and `evalDiv`
on a smooth affine Weierstrass curve `W` (`W.Δ ≠ 0`) over any field `K`:
- Multiplicativity and leading-norm sign identity for `lcInf`;
- Well-definedness, nonvanishing, additivity, multiplicativity, and inversion for `evalAt W P`
  uniformly at every point `P : W.Point` (including `0 = ∞`);
- Basic functorial properties of `evalDiv`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial IsDedekindDomain

section OrdAtExtras

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma ordCoord_algebraMap_K (hΔ : W.Δ ≠ 0) (P : W.Point) {c : K} (hc : c ≠ 0) :
    ordCoord W P (algebraMap K W.CoordinateRing c) = 0 := by
  have hunit : IsUnit (algebraMap K W.CoordinateRing c) := (Ne.isUnit hc).map _
  obtain ⟨u, hu⟩ := hunit
  let uinv : W.CoordinateRing := ((u⁻¹ : W.CoordinateRingˣ) : W.CoordinateRing)
  have h1 : ordCoord W P (u : W.CoordinateRing) + ordCoord W P uinv = 0 := by
    rw [← ordCoord_mul W hΔ P u.ne_zero u⁻¹.ne_zero, Units.mul_inv, ordCoord_one]
  cases P with
  | zero =>
    have hnorm : Algebra.norm K[X] (algebraMap K W.CoordinateRing c) = C (c ^ 2) := by
      have hrep : algebraMap K W.CoordinateRing c =
          (C c) • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y := by
        rw [zero_smul, add_zero, Algebra.smul_def, mul_one, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing]
      rw [hrep, CoordinateRing.norm_smul_basis]
      simp [map_pow]
    have hne : algebraMap K W.CoordinateRing c ≠ 0 := by
      rw [← hu]; exact u.ne_zero
    rw [show (Point.zero : W.Point) = 0 from rfl, ordCoord_zero_eq W hne, hnorm, natDegree_C]
    simp
  | some x y h =>
    have hge1 := ordCoord_some_nonneg W h (u : W.CoordinateRing)
    have hge2 := ordCoord_some_nonneg W h uinv
    rw [← hu]
    omega

lemma ordAt_algebraMap_K (hΔ : W.Δ ≠ 0) (P : W.Point) (c : K) :
    ordAt W P (algebraMap K W.FunctionField c) = 0 := by
  by_cases hc : c = 0
  · simp [hc, ordAt_zero]
  · rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField,
      ordAt_algebraMap W hΔ P, ordCoord_algebraMap_K W hΔ P hc]

lemma ordAt_neg_one (hΔ : W.Δ ≠ 0) (P : W.Point) : ordAt W P (-1 : W.FunctionField) = 0 := by
  have h := ordAt_algebraMap_K W hΔ P (-1 : K)
  simpa using h

lemma ordAt_neg (hΔ : W.Δ ≠ 0) (P : W.Point) (f : W.FunctionField) :
    ordAt W P (-f) = ordAt W P f := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [show -f = (-1 : W.FunctionField) * f by ring,
      ordAt_mul W hΔ P (neg_ne_zero.mpr one_ne_zero) hf, ordAt_neg_one W hΔ P, zero_add]

lemma ordAt_zpow (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField} (hf : f ≠ 0) (n : ℤ) :
    ordAt W P (f ^ n) = n * ordAt W P f := by
  cases n with
  | ofNat k =>
    simpa using ordAt_pow W hΔ P hf k
  | negSucc k =>
    rw [zpow_negSucc, ordAt_inv W hΔ P (pow_ne_zero _ hf), ordAt_pow W hΔ P hf (k + 1),
      Int.negSucc_eq]
    push_cast
    ring

lemma ordAt_sub_min (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f - g ≠ 0) :
    min (ordAt W P f) (ordAt W P g) ≤ ordAt W P (f - g) := by
  rw [sub_eq_add_neg] at hfg ⊢
  have h := ordAt_add_min W hΔ P hf (neg_ne_zero.mpr hg) hfg
  rwa [ordAt_neg W hΔ P g] at h

lemma ordAt_add_eq_left_of_lt (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlt : ordAt W P f < ordAt W P g) :
    f + g ≠ 0 ∧ ordAt W P (f + g) = ordAt W P f := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have hgf : g = -f := eq_neg_of_add_eq_zero_right h0
    rw [hgf, ordAt_neg W hΔ P f] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hfg, le_antisymm ?_ ?_⟩
  · have h1 := ordAt_add_min W hΔ P hfg (neg_ne_zero.mpr hg) (by simpa using hf)
    rw [add_neg_cancel_right, ordAt_neg W hΔ P g] at h1
    by_contra hgt
    push Not at hgt
    have : ordAt W P f < min (ordAt W P (f + g)) (ordAt W P g) := lt_min hgt hlt
    omega
  · have h2 := ordAt_add_min W hΔ P hf hg hfg
    rwa [min_eq_left hlt.le] at h2

lemma ordAt_add_eq_right_of_lt (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlt : ordAt W P g < ordAt W P f) :
    f + g ≠ 0 ∧ ordAt W P (f + g) = ordAt W P g := by
  rw [add_comm]
  exact ordAt_add_eq_left_of_lt W hΔ P hg hf hlt

lemma ordAt_sub_eq_left_of_lt (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlt : ordAt W P f < ordAt W P g) :
    f - g ≠ 0 ∧ ordAt W P (f - g) = ordAt W P f := by
  rw [sub_eq_add_neg]
  exact ordAt_add_eq_left_of_lt W hΔ P hf (neg_ne_zero.mpr hg) (by rwa [ordAt_neg W hΔ P g])

lemma ordAt_sub_eq_right_of_lt (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlt : ordAt W P g < ordAt W P f) :
    f - g ≠ 0 ∧ ordAt W P (f - g) = ordAt W P g := by
  rw [sub_eq_add_neg]
  have ⟨h1, h2⟩ := ordAt_add_eq_right_of_lt W hΔ P hf (neg_ne_zero.mpr hg)
    (by rwa [ordAt_neg W hΔ P g])
  exact ⟨h1, by rwa [ordAt_neg W hΔ P g] at h2⟩

end OrdAtExtras

section LcInf

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

private lemma basis_repr_smul_basis_zero (p q : K[X]) :
    (CoordinateRing.basis W).repr (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) 0 = p := by
  rw [map_add, Finsupp.add_apply, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    ← CoordinateRing.basis_zero, ← CoordinateRing.basis_one,
    Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  simp

private lemma basis_repr_smul_basis_one (p q : K[X]) :
    (CoordinateRing.basis W).repr (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) 1 = q := by
  rw [map_add, Finsupp.add_apply, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    ← CoordinateRing.basis_zero, ← CoordinateRing.basis_one,
    Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  simp

lemma smul_basis_mul_smul_basis (p₁ q₁ p₂ q₂ : K[X]) :
    (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) *
      (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) =
      (p₁ * p₂ + q₁ * q₂ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) • (1 : W.CoordinateRing) +
        (p₁ * q₂ + q₁ * p₂ - q₁ * q₂ * (C W.a₁ * X + C W.a₃)) • CoordinateRing.mk W Y := by
  have h1 : (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) *
      (p₂ • (1 : W.CoordinateRing)) =
      (p₁ * p₂) • (1 : W.CoordinateRing) + (q₁ * p₂) • CoordinateRing.mk W Y := by
    rw [CoordinateRing.smul p₂ 1, mul_one, CoordinateRing.smul_basis_mul_C]
  have h2 : (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) *
      (q₂ • CoordinateRing.mk W Y) =
      (q₁ * q₂ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) • (1 : W.CoordinateRing) +
        (p₁ * q₂ - q₁ * q₂ * (C W.a₁ * X + C W.a₃)) • CoordinateRing.mk W Y := by
    rw [CoordinateRing.smul q₂ (CoordinateRing.mk W Y),
      show (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) *
          (CoordinateRing.mk W (C q₂) * CoordinateRing.mk W Y) =
        ((p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) *
          CoordinateRing.mk W (C q₂)) * CoordinateRing.mk W Y by ring,
      CoordinateRing.smul_basis_mul_C, CoordinateRing.smul_basis_mul_Y]
  rw [mul_add, h1, h2]
  simp only [add_smul, sub_smul]
  abel

lemma lcInf_smul_basis (p q : K[X]) :
    lcInf W (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      if q = 0 ∨ 2 * q.natDegree + 3 < 2 * p.natDegree then p.leadingCoeff else q.leadingCoeff := by
  simp only [lcInf, basis_repr_smul_basis_zero, basis_repr_smul_basis_one]

lemma natDegree_norm_smul_basis (p q : K[X]) :
    (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)).natDegree =
      if q = 0 ∨ 2 * q.natDegree + 3 < 2 * p.natDegree then 2 * p.natDegree else 2 * q.natDegree + 3 := by
  by_cases hq : q = 0
  · subst hq
    rw [CoordinateRing.norm_smul_basis]
    simp [natDegree_pow]
  · by_cases hp : p = 0
    · subst hp
      have hcond : ¬ (q = 0 ∨ 2 * q.natDegree + 3 < 2 * (0 : K[X]).natDegree) := by
        simp [hq]
      simp only [hcond, ↓reduceIte]
      have hne : Algebra.norm K[X] ((0 : K[X]) • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) ≠ 0 :=
        (norm_ne_zero_iff W _).mpr fun h => hq (CoordinateRing.smul_basis_eq_zero h).2
      have hdeg := CoordinateRing.degree_norm_smul_basis (W' := W) (0 : K[X]) q
      rw [Polynomial.degree_eq_natDegree hne, degree_zero, Polynomial.degree_eq_natDegree hq] at hdeg
      simp only [nsmul_eq_mul] at hdeg
      have hbot : (2 : ℕ) * (⊥ : WithBot ℕ) = ⊥ := rfl
      rw [hbot, max_bot_left] at hdeg
      exact_mod_cast hdeg
    · have hne : Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) ≠ 0 :=
        (norm_ne_zero_iff W _).mpr fun h => hp (CoordinateRing.smul_basis_eq_zero h).1
      have hdeg := CoordinateRing.degree_norm_smul_basis (W' := W) p q
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp,
        Polynomial.degree_eq_natDegree hq] at hdeg
      have hcast : (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)).natDegree =
          max (2 * p.natDegree) (2 * q.natDegree + 3) := by
        have h1 : (2 : ℕ) • (p.natDegree : WithBot ℕ) = ((2 * p.natDegree : ℕ) : WithBot ℕ) := by
          rw [two_nsmul, two_mul]; push_cast; rfl
        have h2 : (2 : ℕ) • (q.natDegree : WithBot ℕ) + 3 = ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) := by
          rw [two_nsmul, two_mul]; push_cast; rfl
        rw [h1, h2] at hdeg
        exact WithBot.coe_injective (hdeg.trans (WithBot.coe_max _ _).symm)
      rw [hcast]
      split_ifs with hcond
      · rcases hcond with rfl | hlt
        · exact (hq rfl).elim
        · exact max_eq_left hlt.le
      · push Not at hcond
        exact max_eq_right hcond.2

lemma lcInf_zero : lcInf W 0 = 0 := by
  have h : (0 : W.CoordinateRing) = (0 : K[X]) • 1 + (0 : K[X]) • CoordinateRing.mk W Y := by simp
  rw [h, lcInf_smul_basis]
  simp

lemma lcInf_one : lcInf W 1 = 1 := by
  have h : (1 : W.CoordinateRing) = (1 : K[X]) • 1 + (0 : K[X]) • CoordinateRing.mk W Y := by simp
  rw [h, lcInf_smul_basis]
  simp

lemma lcInf_mk_C (p : K[X]) : lcInf W (CoordinateRing.mk W (C p)) = p.leadingCoeff := by
  have h : CoordinateRing.mk W (C p) = p • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y := by
    rw [zero_smul, add_zero, CoordinateRing.smul, mul_one]
  rw [h, lcInf_smul_basis]
  simp

lemma lcInf_algebraMap_K (c : K) : lcInf W (algebraMap K W.CoordinateRing c) = c := by
  have h : algebraMap K W.CoordinateRing c = CoordinateRing.mk W (C (C c)) := rfl
  rw [h, lcInf_mk_C, leadingCoeff_C]

lemma lcInf_XClass (x : K) : lcInf W (CoordinateRing.XClass W x) = 1 := by
  have h : CoordinateRing.XClass W x = CoordinateRing.mk W (C (X - C x)) := by
    simp [CoordinateRing.XClass]
  rw [h, lcInf_mk_C, (monic_X_sub_C x).leadingCoeff]

lemma lcInf_neg (r : W.CoordinateRing) : lcInf W (-r) = -lcInf W r := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  have hneg : -(p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      (-p) • (1 : W.CoordinateRing) + (-q) • CoordinateRing.mk W Y := by
    simp only [neg_smul]; abel
  rw [hneg, lcInf_smul_basis, lcInf_smul_basis]
  simp only [neg_eq_zero, natDegree_neg, leadingCoeff_neg]
  split_ifs <;> rfl

lemma lcInf_eq_zero_iff (r : W.CoordinateRing) : lcInf W r = 0 ↔ r = 0 := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  rw [lcInf_smul_basis]
  constructor
  · intro h
    split_ifs at h with hcond
    · have hp0 : p = 0 := leadingCoeff_eq_zero.mp h
      rcases hcond with rfl | hlt
      · simp [hp0]
      · simp [hp0] at hlt
    · push Not at hcond
      exact (hcond.1 (leadingCoeff_eq_zero.mp h)).elim
  · intro hr
    obtain ⟨rfl, rfl⟩ := CoordinateRing.smul_basis_eq_zero hr
    simp

private lemma cubic_monic :
    (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]).Monic := by
  have hlt : (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]).degree < (X ^ 3 : K[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 2 W.a₂).trans_lt (by decide)
      · exact (degree_C_mul_X_le W.a₄).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  rw [show X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ =
      X ^ 3 + (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) by ring]
  exact (monic_X_pow 3).add_of_left hlt

private lemma natDegree_cubic :
    (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]).natDegree = 3 := by
  have hlt : (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : K[X]).degree < (X ^ 3 : K[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 2 W.a₂).trans_lt (by decide)
      · exact (degree_C_mul_X_le W.a₄).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  rw [show X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ =
      X ^ 3 + (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) by ring,
    natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

private lemma natDegree_linear_le :
    (C W.a₁ * X + C W.a₃ : K[X]).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

private lemma leadingCoeff_add_of_natDegree_lt {u v : K[X]}
    (hlt : v = 0 ∨ v.natDegree < u.natDegree) :
    (u + v).natDegree = u.natDegree ∧ (u + v).leadingCoeff = u.leadingCoeff := by
  rcases hlt with rfl | hlt
  · simp
  · refine ⟨natDegree_add_eq_left_of_natDegree_lt hlt, ?_⟩
    rw [add_comm]
    exact leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)

private lemma natDegree_add_lt_of_lt {u v : K[X]} {n : ℕ}
    (hu : u = 0 ∨ u.natDegree < n) (hv : v = 0 ∨ v.natDegree < n) :
    u + v = 0 ∨ (u + v).natDegree < n := by
  by_cases h : u + v = 0
  · exact Or.inl h
  · right
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact (h (by simp)).elim
      · simpa using hv
    · rcases hv with rfl | hv
      · simpa using hu
      · exact (natDegree_add_le u v).trans_lt (max_lt hu hv)

private lemma natDegree_sub_lt_of_lt {u v : K[X]} {n : ℕ}
    (hu : u = 0 ∨ u.natDegree < n) (hv : v = 0 ∨ v.natDegree < n) :
    u - v = 0 ∨ (u - v).natDegree < n := by
  rw [sub_eq_add_neg]
  refine natDegree_add_lt_of_lt hu ?_
  rcases hv with rfl | hv
  · left; simp
  · right; simpa using hv

private lemma natDegree_mul_le_of_pos {u v : K[X]} {a b : ℕ}
    (hu : u = 0 ∨ u.natDegree ≤ a) (hv : v = 0 ∨ v.natDegree ≤ b) :
    u * v = 0 ∨ (u * v).natDegree ≤ a + b := by
  rcases hu with rfl | hu
  · left; simp
  · rcases hv with rfl | hv
    · left; simp
    · right; exact (natDegree_mul_le).trans (Nat.add_le_add hu hv)

lemma lcInf_mul (r s : W.CoordinateRing) : lcInf W (r * s) = lcInf W r * lcInf W s := by
  by_cases hr : r = 0
  · simp [hr, lcInf_zero]
  by_cases hs : s = 0
  · simp [hs, lcInf_zero]
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p₁, q₁, rfl⟩
  rcases CoordinateRing.exists_smul_basis_eq s with ⟨p₂, q₂, rfl⟩
  rw [smul_basis_mul_smul_basis, lcInf_smul_basis, lcInf_smul_basis, lcInf_smul_basis]
  set cub : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  set lin : K[X] := C W.a₁ * X + C W.a₃
  have hcub_monic : cub.Monic := cubic_monic W
  have hcub_ne : cub ≠ 0 := hcub_monic.ne_zero
  have hcub_deg : cub.natDegree = 3 := natDegree_cubic W
  have hlin_deg : lin.natDegree ≤ 1 := natDegree_linear_le W
  set P := p₁ * p₂ + q₁ * q₂ * cub
  set Q := p₁ * q₂ + q₁ * p₂ - q₁ * q₂ * lin
  by_cases h1 : q₁ = 0 ∨ 2 * q₁.natDegree + 3 < 2 * p₁.natDegree <;>
    by_cases h2 : q₂ = 0 ∨ 2 * q₂.natDegree + 3 < 2 * p₂.natDegree
  · -- Case 1: both p-dominated
    simp only [h1, h2, ↓reduceIte]
    have hp₁ : p₁ ≠ 0 := by
      intro h0; rcases h1 with rfl | hlt
      · exact hr (by simp [h0])
      · simp [h0] at hlt
    have hp₂ : p₂ ≠ 0 := by
      intro h0; rcases h2 with rfl | hlt
      · exact hs (by simp [h0])
      · simp [h0] at hlt
    have hP_lt : q₁ * q₂ * cub = 0 ∨ (q₁ * q₂ * cub).natDegree < (p₁ * p₂).natDegree := by
      rcases h1 with rfl | h1
      · left; simp
      · rcases h2 with rfl | h2
        · left; simp
        · right
          rw [natDegree_mul hp₁ hp₂]
          refine (natDegree_mul_le).trans_lt ?_
          rw [hcub_deg]
          have := natDegree_mul_le (p := q₁) (q := q₂)
          omega
    have ⟨hPdeg, hPlc⟩ := leadingCoeff_add_of_natDegree_lt hP_lt
    rw [natDegree_mul hp₁ hp₂] at hPdeg
    rw [leadingCoeff_mul] at hPlc
    have hQ_bound : Q = 0 ∨ 2 * Q.natDegree + 3 < 2 * P.natDegree := by
      have hQ1 : p₁ * q₂ = 0 ∨ (p₁ * q₂).natDegree + 2 ≤ p₁.natDegree + p₂.natDegree := by
        rcases h2 with rfl | h2
        · left; simp
        · right; have := natDegree_mul_le (p := p₁) (q := q₂); omega
      have hQ2 : q₁ * p₂ = 0 ∨ (q₁ * p₂).natDegree + 2 ≤ p₁.natDegree + p₂.natDegree := by
        rcases h1 with rfl | h1
        · left; simp
        · right; have := natDegree_mul_le (p := q₁) (q := p₂); omega
      have hQ3 : q₁ * q₂ * lin = 0 ∨ (q₁ * q₂ * lin).natDegree + 2 ≤ p₁.natDegree + p₂.natDegree := by
        rcases h1 with rfl | h1
        · left; simp
        · rcases h2 with rfl | h2
          · left; simp
          · right
            have h12 := natDegree_mul_le (p := q₁) (q := q₂)
            have h123 := natDegree_mul_le (p := q₁ * q₂) (q := lin)
            omega
      by_cases hQ0 : Q = 0
      · exact Or.inl hQ0
      · right
        rw [hPdeg]
        have hlt1 : p₁ * q₂ = 0 ∨ (p₁ * q₂).natDegree < p₁.natDegree + p₂.natDegree - 1 := by
          rcases hQ1 with h | h; · exact Or.inl h
          · right; omega
        have hlt2 : q₁ * p₂ = 0 ∨ (q₁ * p₂).natDegree < p₁.natDegree + p₂.natDegree - 1 := by
          rcases hQ2 with h | h; · exact Or.inl h
          · right; omega
        have hlt3 : q₁ * q₂ * lin = 0 ∨ (q₁ * q₂ * lin).natDegree < p₁.natDegree + p₂.natDegree - 1 := by
          rcases hQ3 with h | h; · exact Or.inl h
          · right; omega
        have hQlt : Q = 0 ∨ Q.natDegree < p₁.natDegree + p₂.natDegree - 1 :=
          natDegree_sub_lt_of_lt (natDegree_add_lt_of_lt hlt1 hlt2) hlt3
        rcases hQlt with h | h
        · exact (hQ0 h).elim
        · have hpos : 2 ≤ p₁.natDegree + p₂.natDegree := by
            rcases hQ1 with h1' | h1'
            · rcases hQ2 with h2' | h2'
              · rcases hQ3 with h3' | h3'
                · exfalso; apply hQ0; dsimp only [Q]; rw [h1', h2', h3']; simp
                · omega
              · omega
            · omega
          omega
    simp only [hQ_bound, ↓reduceIte]; exact hPlc
  · -- Case 2: r is p-dominated, s is q-dominated
    simp only [h1, h2, ↓reduceIte]
    push Not at h2
    have hq₂ : q₂ ≠ 0 := h2.1
    have hp₁ : p₁ ≠ 0 := by
      intro h0; rcases h1 with rfl | hlt
      · exact hr (by simp [h0])
      · simp [h0] at hlt
    have hQ_rest : q₁ * p₂ - q₁ * q₂ * lin = 0 ∨
        (q₁ * p₂ - q₁ * q₂ * lin).natDegree < (p₁ * q₂).natDegree := by
      rw [natDegree_mul hp₁ hq₂]
      have ha : q₁ * p₂ = 0 ∨ (q₁ * p₂).natDegree < p₁.natDegree + q₂.natDegree := by
        rcases h1 with rfl | h1
        · left; simp
        · right; exact (natDegree_mul_le).trans_lt (by omega)
      have hb : q₁ * q₂ * lin = 0 ∨ (q₁ * q₂ * lin).natDegree < p₁.natDegree + q₂.natDegree := by
        rcases h1 with rfl | h1
        · left; simp
        · right
          have h12 := natDegree_mul_le (p := q₁) (q := q₂)
          have h123 := natDegree_mul_le (p := q₁ * q₂) (q := lin)
          omega
      exact natDegree_sub_lt_of_lt ha hb
    have hQ_eq : Q = p₁ * q₂ + (q₁ * p₂ - q₁ * q₂ * lin) := by dsimp only [Q]; ring
    have ⟨hQdeg, hQlc⟩ := leadingCoeff_add_of_natDegree_lt hQ_rest
    rw [← hQ_eq] at hQdeg hQlc
    rw [natDegree_mul hp₁ hq₂] at hQdeg
    rw [leadingCoeff_mul] at hQlc
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hQlc
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp₁) (leadingCoeff_ne_zero.mpr hq₂) hQlc.symm
    have hP_lt : ¬ (Q = 0 ∨ 2 * Q.natDegree + 3 < 2 * P.natDegree) := by
      push Not
      refine ⟨hQ_ne, ?_⟩
      rw [hQdeg]
      have hP1 : (p₁ * p₂).natDegree ≤ p₁.natDegree + p₂.natDegree := natDegree_mul_le
      have hP2 : q₁ * q₂ * cub = 0 ∨ 2 * (q₁ * q₂ * cub).natDegree ≤ 2 * (p₁.natDegree + q₂.natDegree) + 3 := by
        rcases h1 with rfl | h1
        · left; simp
        · right
          have h12 := natDegree_mul_le (p := q₁) (q := q₂)
          have h123 := natDegree_mul_le (p := q₁ * q₂) (q := cub)
          omega
      have hPa : (p₁ * p₂).natDegree ≤ p₁.natDegree + q₂.natDegree + 1 := by omega
      have hPb : (q₁ * q₂ * cub).natDegree ≤ p₁.natDegree + q₂.natDegree + 1 := by
        rcases hP2 with h0 | hle
        · rw [h0, natDegree_zero]; omega
        · omega
      have hPdeg : P.natDegree ≤ p₁.natDegree + q₂.natDegree + 1 :=
        (natDegree_add_le _ _).trans (max_le hPa hPb)
      omega
    simp only [hP_lt, ↓reduceIte, hQlc]
  · -- Case 3: r is q-dominated, s is p-dominated
    simp only [h1, h2, ↓reduceIte]
    push Not at h1
    have hq₁ : q₁ ≠ 0 := h1.1
    have hp₂ : p₂ ≠ 0 := by
      intro h0; rcases h2 with rfl | hlt
      · exact hs (by simp [h0])
      · simp [h0] at hlt
    have hQ_rest : p₁ * q₂ - q₁ * q₂ * lin = 0 ∨
        (p₁ * q₂ - q₁ * q₂ * lin).natDegree < (q₁ * p₂).natDegree := by
      rw [natDegree_mul hq₁ hp₂]
      have ha : p₁ * q₂ = 0 ∨ (p₁ * q₂).natDegree < q₁.natDegree + p₂.natDegree := by
        rcases h2 with rfl | h2
        · left; simp
        · right; exact (natDegree_mul_le).trans_lt (by omega)
      have hb : q₁ * q₂ * lin = 0 ∨ (q₁ * q₂ * lin).natDegree < q₁.natDegree + p₂.natDegree := by
        rcases h2 with rfl | h2
        · left; simp
        · right
          have h12 := natDegree_mul_le (p := q₁) (q := q₂)
          have h123 := natDegree_mul_le (p := q₁ * q₂) (q := lin)
          omega
      exact natDegree_sub_lt_of_lt ha hb
    have hQ_eq : Q = q₁ * p₂ + (p₁ * q₂ - q₁ * q₂ * lin) := by dsimp only [Q]; ring
    have ⟨hQdeg, hQlc⟩ := leadingCoeff_add_of_natDegree_lt hQ_rest
    rw [← hQ_eq] at hQdeg hQlc
    rw [natDegree_mul hq₁ hp₂] at hQdeg
    rw [leadingCoeff_mul] at hQlc
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hQlc
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq₁) (leadingCoeff_ne_zero.mpr hp₂) hQlc.symm
    have hP_lt : ¬ (Q = 0 ∨ 2 * Q.natDegree + 3 < 2 * P.natDegree) := by
      push Not
      refine ⟨hQ_ne, ?_⟩
      rw [hQdeg]
      have hP1 : (p₁ * p₂).natDegree ≤ p₁.natDegree + p₂.natDegree := natDegree_mul_le
      have hP2 : q₁ * q₂ * cub = 0 ∨ 2 * (q₁ * q₂ * cub).natDegree ≤ 2 * (q₁.natDegree + p₂.natDegree) + 3 := by
        rcases h2 with rfl | h2
        · left; simp
        · right
          have h12 := natDegree_mul_le (p := q₁) (q := q₂)
          have h123 := natDegree_mul_le (p := q₁ * q₂) (q := cub)
          omega
      have hPa : (p₁ * p₂).natDegree ≤ q₁.natDegree + p₂.natDegree + 1 := by omega
      have hPb : (q₁ * q₂ * cub).natDegree ≤ q₁.natDegree + p₂.natDegree + 1 := by
        rcases hP2 with h0 | hle
        · rw [h0, natDegree_zero]; omega
        · omega
      have hPdeg : P.natDegree ≤ q₁.natDegree + p₂.natDegree + 1 :=
        (natDegree_add_le _ _).trans (max_le hPa hPb)
      omega
    simp only [hP_lt, ↓reduceIte, hQlc]
  · -- Case 4: both q-dominated
    simp only [h1, h2, ↓reduceIte]
    push Not at h1 h2
    have hq₁ : q₁ ≠ 0 := h1.1
    have hq₂ : q₂ ≠ 0 := h2.1
    have hmain_deg : (q₁ * q₂ * cub).natDegree = q₁.natDegree + q₂.natDegree + 3 := by
      rw [natDegree_mul (mul_ne_zero hq₁ hq₂) hcub_ne, natDegree_mul hq₁ hq₂, hcub_deg]
    have hmain_lc : (q₁ * q₂ * cub).leadingCoeff = q₁.leadingCoeff * q₂.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, hcub_monic.leadingCoeff, mul_one]
    have hP_lt : p₁ * p₂ = 0 ∨ (p₁ * p₂).natDegree < (q₁ * q₂ * cub).natDegree := by
      right
      rw [hmain_deg]
      have := natDegree_mul_le (p := p₁) (q := p₂)
      omega
    have hP_eq : P = q₁ * q₂ * cub + p₁ * p₂ := by dsimp only [P]; ring
    have ⟨hPdeg, hPlc⟩ := leadingCoeff_add_of_natDegree_lt hP_lt
    rw [← hP_eq] at hPdeg hPlc
    rw [hmain_deg] at hPdeg
    rw [hmain_lc] at hPlc
    have hQ_bound : Q = 0 ∨ 2 * Q.natDegree + 3 < 2 * P.natDegree := by
      right
      rw [hPdeg]
      have h1' : (p₁ * q₂).natDegree ≤ q₁.natDegree + q₂.natDegree + 1 := by
        have := natDegree_mul_le (p := p₁) (q := q₂); omega
      have h2' : (q₁ * p₂).natDegree ≤ q₁.natDegree + q₂.natDegree + 1 := by
        have := natDegree_mul_le (p := q₁) (q := p₂); omega
      have h3' : (q₁ * q₂ * lin).natDegree ≤ q₁.natDegree + q₂.natDegree + 1 := by
        have := natDegree_mul_le (p := q₁) (q := q₂)
        have := natDegree_mul_le (p := q₁ * q₂) (q := lin)
        omega
      have hQdeg : Q.natDegree ≤ q₁.natDegree + q₂.natDegree + 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1' h2')) h3')
      omega
    simp only [hQ_bound, ↓reduceIte, hPlc]

lemma leadingCoeff_norm_eq (r : W.CoordinateRing) :
    (Algebra.norm K[X] r).leadingCoeff =
      (-1 : K) ^ (Algebra.norm K[X] r).natDegree * (lcInf W r) ^ 2 := by
  by_cases hr : r = 0
  · subst hr
    have h0 : Algebra.norm K[X] (0 : W.CoordinateRing) = 0 := by
      simpa using CoordinateRing.norm_smul_basis (W' := W) (0 : K[X]) 0
    simp [h0, lcInf_zero]
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  rw [natDegree_norm_smul_basis, lcInf_smul_basis, CoordinateRing.norm_smul_basis]
  set cub : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  set lin : K[X] := C W.a₁ * X + C W.a₃
  have hcub_monic : cub.Monic := cubic_monic W
  have hcub_deg : cub.natDegree = 3 := natDegree_cubic W
  have hlin_deg : lin.natDegree ≤ 1 := natDegree_linear_le W
  split_ifs with hcond
  · have hp : p ≠ 0 := by
      intro h0; rcases hcond with rfl | hlt
      · exact hr (by simp [h0])
      · simp [h0] at hlt
    have hrest_lt : -(p * q * lin + q ^ 2 * cub) = 0 ∨
        (-(p * q * lin + q ^ 2 * cub)).natDegree < (p ^ 2).natDegree := by
      rw [neg_eq_zero, natDegree_neg, natDegree_pow]
      rcases hcond with rfl | hlt
      · left; simp
      · right
        have ha : (p * q * lin).natDegree < 2 * p.natDegree := by
          have := natDegree_mul_le (p := p) (q := q)
          have := natDegree_mul_le (p := p * q) (q := lin)
          omega
        have hb : (q ^ 2 * cub).natDegree < 2 * p.natDegree := by
          have := natDegree_mul_le (p := q ^ 2) (q := cub)
          have := natDegree_pow_le (p := q) (n := 2)
          omega
        exact (natDegree_add_le _ _).trans_lt (max_lt ha hb)
    have hsplit : p ^ 2 - p * q * lin - q ^ 2 * cub = p ^ 2 + -(p * q * lin + q ^ 2 * cub) := by ring
    rw [hsplit, (leadingCoeff_add_of_natDegree_lt hrest_lt).2,
      leadingCoeff_pow, Even.neg_one_pow (even_two_mul _), one_mul]
  · push Not at hcond
    have hq : q ≠ 0 := hcond.1
    have hmain_deg : (-(q ^ 2 * cub)).natDegree = 2 * q.natDegree + 3 := by
      rw [natDegree_neg, natDegree_mul (pow_ne_zero 2 hq) hcub_monic.ne_zero, natDegree_pow, hcub_deg]
    have hrest_lt : p ^ 2 - p * q * lin = 0 ∨
        (p ^ 2 - p * q * lin).natDegree < (-(q ^ 2 * cub)).natDegree := by
      right
      rw [hmain_deg]
      have ha : (p ^ 2).natDegree < 2 * q.natDegree + 3 := by
        have := natDegree_pow_le (p := p) (n := 2); omega
      have hb : (p * q * lin).natDegree < 2 * q.natDegree + 3 := by
        have := natDegree_mul_le (p := p) (q := q)
        have := natDegree_mul_le (p := p * q) (q := lin)
        omega
      exact (natDegree_sub_le _ _).trans_lt (max_lt ha hb)
    have hsplit : p ^ 2 - p * q * lin - q ^ 2 * cub = -(q ^ 2 * cub) + (p ^ 2 - p * q * lin) := by ring
    rw [hsplit, (leadingCoeff_add_of_natDegree_lt hrest_lt).2,
      leadingCoeff_neg, leadingCoeff_mul, leadingCoeff_pow, hcub_monic.leadingCoeff, mul_one]
    have hodd : Odd (2 * q.natDegree + 3) := ⟨q.natDegree + 1, by omega⟩
    rw [hodd.neg_one_pow]
    ring

lemma lcInf_add_of_norm_lt {r s : W.CoordinateRing} (hr : r ≠ 0)
    (hlt : s = 0 ∨ (Algebra.norm K[X] s).natDegree < (Algebra.norm K[X] r).natDegree) :
    r + s ≠ 0 ∧ (Algebra.norm K[X] (r + s)).natDegree = (Algebra.norm K[X] r).natDegree ∧
      lcInf W (r + s) = lcInf W r := by
  rcases hlt with rfl | hlt
  · simp [hr]
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p₁, q₁, rfl⟩
  rcases CoordinateRing.exists_smul_basis_eq s with ⟨p₂, q₂, rfl⟩
  have hsum : (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) +
      (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) =
      (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y := by
    simp only [add_smul]; abel
  rw [hsum, natDegree_norm_smul_basis, natDegree_norm_smul_basis,
    lcInf_smul_basis, lcInf_smul_basis]
  rw [natDegree_norm_smul_basis, natDegree_norm_smul_basis] at hlt
  by_cases h1 : q₁ = 0 ∨ 2 * q₁.natDegree + 3 < 2 * p₁.natDegree <;>
    by_cases h2 : q₂ = 0 ∨ 2 * q₂.natDegree + 3 < 2 * p₂.natDegree <;>
    simp only [h1, h2, ↓reduceIte] at hlt ⊢
  · -- r is p-dominated, s is p-dominated
    have hp₁ : p₁ ≠ 0 := by
      intro h0; rcases h1 with rfl | hlt'
      · exact hr (by simp [h0])
      · simp [h0] at hlt'
    have ⟨hpdeg, hplc⟩ := leadingCoeff_add_of_natDegree_lt (u := p₁) (v := p₂) (Or.inr (by omega))
    have hq_bound : q₁ + q₂ = 0 ∨ 2 * (q₁ + q₂).natDegree + 3 < 2 * (p₁ + p₂).natDegree := by
      rw [hpdeg]
      have hq1 : q₁ = 0 ∨ 2 * q₁.natDegree + 3 < 2 * p₁.natDegree := h1
      have hq2 : q₂ = 0 ∨ 2 * q₂.natDegree + 3 < 2 * p₁.natDegree := by
        rcases h2 with rfl | h2'; · exact Or.inl rfl
        · right; omega
      by_cases hq0 : q₁ + q₂ = 0
      · exact Or.inl hq0
      · right
        rcases hq1 with rfl | hq1
        · rcases hq2 with rfl | hq2
          · exact (hq0 (by simp)).elim
          · simpa using hq2
        · rcases hq2 with rfl | hq2
          · simpa using hq1
          · have := natDegree_add_le q₁ q₂; omega
    have hne : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y ≠ 0 := by
      intro h0
      have hp0 := (CoordinateRing.smul_basis_eq_zero h0).1
      rw [hp0, leadingCoeff_zero] at hplc
      exact (leadingCoeff_ne_zero.mpr hp₁) hplc.symm
    exact ⟨hne, by simp only [hq_bound, ↓reduceIte]; rw [hpdeg], by simp only [hq_bound, ↓reduceIte]; exact hplc⟩
  · -- r is p-dominated, s is q-dominated
    push Not at h2
    have hp₁ : p₁ ≠ 0 := by
      intro h0; rcases h1 with rfl | hlt'
      · exact hr (by simp [h0])
      · simp [h0] at hlt'
    have ⟨hpdeg, hplc⟩ := leadingCoeff_add_of_natDegree_lt (u := p₁) (v := p₂) (Or.inr (by omega))
    have hq_bound : q₁ + q₂ = 0 ∨ 2 * (q₁ + q₂).natDegree + 3 < 2 * (p₁ + p₂).natDegree := by
      rw [hpdeg]
      by_cases hq0 : q₁ + q₂ = 0
      · exact Or.inl hq0
      · right
        rcases h1 with rfl | h1'
        · simpa using hlt
        · have := natDegree_add_le q₁ q₂; omega
    have hne : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y ≠ 0 := by
      intro h0
      have hp0 := (CoordinateRing.smul_basis_eq_zero h0).1
      rw [hp0, leadingCoeff_zero] at hplc
      exact leadingCoeff_ne_zero.mpr hp₁ hplc.symm
    exact ⟨hne, by simp only [hq_bound, ↓reduceIte]; rw [hpdeg], by simp only [hq_bound, ↓reduceIte]; exact hplc⟩
  · -- r is q-dominated, s is p-dominated
    push Not at h1
    have hq₁ : q₁ ≠ 0 := h1.1
    have hq_lt : q₂ = 0 ∨ q₂.natDegree < q₁.natDegree := by
      rcases h2 with rfl | h2'; · exact Or.inl rfl
      · right; omega
    have ⟨hqdeg, hqlc⟩ := leadingCoeff_add_of_natDegree_lt (u := q₁) (v := q₂) hq_lt
    have hq12_ne : q₁ + q₂ ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hqlc
      exact leadingCoeff_ne_zero.mpr hq₁ hqlc.symm
    have hcond : ¬ (q₁ + q₂ = 0 ∨ 2 * (q₁ + q₂).natDegree + 3 < 2 * (p₁ + p₂).natDegree) := by
      push Not
      refine ⟨hq12_ne, ?_⟩
      rw [hqdeg]
      have := natDegree_add_le p₁ p₂
      omega
    have hne : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y ≠ 0 :=
      fun h0 => hq12_ne (CoordinateRing.smul_basis_eq_zero h0).2
    exact ⟨hne, by simp only [hcond, ↓reduceIte]; rw [hqdeg], by simp only [hcond, ↓reduceIte]; exact hqlc⟩
  · -- r is q-dominated, s is q-dominated
    push Not at h1 h2
    have hq₁ : q₁ ≠ 0 := h1.1
    have ⟨hqdeg, hqlc⟩ := leadingCoeff_add_of_natDegree_lt (u := q₁) (v := q₂) (Or.inr (by omega))
    have hq12_ne : q₁ + q₂ ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hqlc
      exact leadingCoeff_ne_zero.mpr hq₁ hqlc.symm
    have hcond : ¬ (q₁ + q₂ = 0 ∨ 2 * (q₁ + q₂).natDegree + 3 < 2 * (p₁ + p₂).natDegree) := by
      push Not
      refine ⟨hq12_ne, ?_⟩
      rw [hqdeg]
      have := natDegree_add_le p₁ p₂
      omega
    have hne : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y ≠ 0 :=
      fun h0 => hq12_ne (CoordinateRing.smul_basis_eq_zero h0).2
    exact ⟨hne, by simp only [hcond, ↓reduceIte]; rw [hqdeg], by simp only [hcond, ↓reduceIte]; exact hqlc⟩

lemma lcInf_add_of_norm_eq {r s : W.CoordinateRing} (hr : r ≠ 0) (hs : s ≠ 0)
    (heq : (Algebra.norm K[X] r).natDegree = (Algebra.norm K[X] s).natDegree) :
    (lcInf W r + lcInf W s ≠ 0 →
      r + s ≠ 0 ∧ (Algebra.norm K[X] (r + s)).natDegree = (Algebra.norm K[X] r).natDegree ∧
        lcInf W (r + s) = lcInf W r + lcInf W s) ∧
    (lcInf W r + lcInf W s = 0 →
      r + s = 0 ∨ (Algebra.norm K[X] (r + s)).natDegree < (Algebra.norm K[X] r).natDegree) := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p₁, q₁, rfl⟩
  rcases CoordinateRing.exists_smul_basis_eq s with ⟨p₂, q₂, rfl⟩
  have hsum : (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) +
      (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) =
      (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y := by
    simp only [add_smul]; abel
  rw [hsum, natDegree_norm_smul_basis, natDegree_norm_smul_basis,
    lcInf_smul_basis, lcInf_smul_basis, lcInf_smul_basis]
  rw [natDegree_norm_smul_basis, natDegree_norm_smul_basis] at heq
  by_cases h1 : q₁ = 0 ∨ 2 * q₁.natDegree + 3 < 2 * p₁.natDegree <;>
    by_cases h2 : q₂ = 0 ∨ 2 * q₂.natDegree + 3 < 2 * p₂.natDegree <;>
    simp only [h1, h2, ↓reduceIte] at heq ⊢
  · -- both p-dominated, p₁.natDegree = p₂.natDegree
    have hpdeg_eq : p₁.natDegree = p₂.natDegree := by omega
    have hcoeff : (p₁ + p₂).coeff p₁.natDegree = p₁.leadingCoeff + p₂.leadingCoeff := by
      rw [coeff_add, ← leadingCoeff, hpdeg_eq, ← leadingCoeff]
    have hp_le : (p₁ + p₂).natDegree ≤ p₁.natDegree :=
      (natDegree_add_le p₁ p₂).trans (by omega)
    constructor
    · intro hlc_ne
      have hp12_deg : (p₁ + p₂).natDegree = p₁.natDegree := by
        apply le_antisymm hp_le
        exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact hlc_ne)
      have hp12_lc : (p₁ + p₂).leadingCoeff = p₁.leadingCoeff + p₂.leadingCoeff := by
        rw [leadingCoeff, hp12_deg, hcoeff]
      have hq_bound : q₁ + q₂ = 0 ∨ 2 * (q₁ + q₂).natDegree + 3 < 2 * (p₁ + p₂).natDegree := by
        rw [hp12_deg]
        by_cases hq0 : q₁ + q₂ = 0
        · exact Or.inl hq0
        · right
          rcases h1 with rfl | h1'
          · rcases h2 with rfl | h2'
            · exact (hq0 (by simp)).elim
            · rw [zero_add]; omega
          · rcases h2 with rfl | h2'
            · rw [add_zero]; omega
            · have := natDegree_add_le q₁ q₂; omega
      have hne : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y ≠ 0 := by
        intro h0
        have hp0 := (CoordinateRing.smul_basis_eq_zero h0).1
        rw [hp0, leadingCoeff_zero] at hp12_lc
        exact hlc_ne hp12_lc.symm
      exact ⟨hne, by simp only [hq_bound, ↓reduceIte]; rw [hp12_deg],
        by simp only [hq_bound, ↓reduceIte]; exact hp12_lc⟩
    · intro hlc_eq
      by_cases h0 : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y = 0
      · exact Or.inl h0
      · right
        have hp_lt : p₁ + p₂ = 0 ∨ (p₁ + p₂).natDegree < p₁.natDegree := by
          by_cases hp12 : p₁ + p₂ = 0
          · exact Or.inl hp12
          · right
            refine lt_of_le_of_ne hp_le ?_
            intro heqd
            have := leadingCoeff_ne_zero.mpr hp12
            rw [leadingCoeff, heqd, hcoeff] at this
            exact this hlc_eq
        split_ifs with hq_cond
        · rcases hp_lt with hp0 | hp_lt
          · rw [hp0, natDegree_zero]
            rcases hq_cond with hq0 | hlt
            · exfalso; exact h0 (by simp [hp0, hq0])
            · simp [hp0] at hlt
          · omega
        · push Not at hq_cond
          rcases h1 with rfl | h1'
          · rcases h2 with rfl | h2'
            · exact (hq_cond.1 (by simp)).elim
            · rw [zero_add]; omega
          · rcases h2 with rfl | h2'
            · rw [add_zero]; omega
            · have := natDegree_add_le q₁ q₂; omega
  · omega
  · omega
  · -- both q-dominated, q₁.natDegree = q₂.natDegree
    push Not at h1 h2
    have hqdeg_eq : q₁.natDegree = q₂.natDegree := by omega
    have hcoeff : (q₁ + q₂).coeff q₁.natDegree = q₁.leadingCoeff + q₂.leadingCoeff := by
      rw [coeff_add, ← leadingCoeff, hqdeg_eq, ← leadingCoeff]
    have hq_le : (q₁ + q₂).natDegree ≤ q₁.natDegree :=
      (natDegree_add_le q₁ q₂).trans (by omega)
    constructor
    · intro hlc_ne
      have hq12_deg : (q₁ + q₂).natDegree = q₁.natDegree := by
        apply le_antisymm hq_le
        exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact hlc_ne)
      have hq12_lc : (q₁ + q₂).leadingCoeff = q₁.leadingCoeff + q₂.leadingCoeff := by
        rw [leadingCoeff, hq12_deg, hcoeff]
      have hq12_ne : q₁ + q₂ ≠ 0 := by
        intro h0; rw [h0, leadingCoeff_zero] at hq12_lc; exact hlc_ne hq12_lc.symm
      have hcond : ¬ (q₁ + q₂ = 0 ∨ 2 * (q₁ + q₂).natDegree + 3 < 2 * (p₁ + p₂).natDegree) := by
        push Not
        refine ⟨hq12_ne, ?_⟩
        rw [hq12_deg]
        have := natDegree_add_le p₁ p₂; omega
      have hne : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y ≠ 0 :=
        fun h0 => hq12_ne (CoordinateRing.smul_basis_eq_zero h0).2
      exact ⟨hne, by simp only [hcond, ↓reduceIte]; rw [hq12_deg],
        by simp only [hcond, ↓reduceIte]; exact hq12_lc⟩
    · intro hlc_eq
      by_cases h0 : (p₁ + p₂) • (1 : W.CoordinateRing) + (q₁ + q₂) • CoordinateRing.mk W Y = 0
      · exact Or.inl h0
      · right
        have hq_lt : q₁ + q₂ = 0 ∨ (q₁ + q₂).natDegree < q₁.natDegree := by
          by_cases hq12 : q₁ + q₂ = 0
          · exact Or.inl hq12
          · right
            refine lt_of_le_of_ne hq_le ?_
            intro heqd
            have := leadingCoeff_ne_zero.mpr hq12
            rw [leadingCoeff, heqd, hcoeff] at this
            exact this hlc_eq
        split_ifs with hcond
        · have := natDegree_add_le p₁ p₂; omega
        · rcases hq_lt with hq0 | hq_lt
          · push Not at hcond; exact (hcond.1 hq0).elim
          · omega

end LcInf

section EvalAtZero

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma evalAt_zero_arg_zero : evalAt W 0 0 = 0 := by
  change evalAt W .zero 0 = 0
  simp [evalAt]

lemma evalAt_zero_eq_div {f : W.FunctionField} {a b : W.CoordinateRing}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hfab : f * algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField a)
    (hord : ordAt W 0 f = 0) :
    evalAt W 0 f = lcInf W a / lcInf W b := by
  have ha' : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha
  have hf : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfab; exact ha' hfab.symm
  change (if f ≠ 0 ∧ ordAt W 0 f = 0 then
    let z := Classical.choose (IsLocalization.surj W.CoordinateRing⁰ f)
    lcInf W z.1 / lcInf W z.2.1 else 0) = lcInf W a / lcInf W b
  simp only [ne_eq, hf, not_false_eq_true, hord, and_self, ↓reduceIte]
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

lemma evalAt_zero_of_ordAt_pos {f : W.FunctionField} (hord : 0 < ordAt W 0 f) :
    evalAt W 0 f = 0 := by
  change (if f ≠ 0 ∧ ordAt W 0 f = 0 then _ else 0) = 0
  have hne : ¬ (f ≠ 0 ∧ ordAt W 0 f = 0) := by omega
  simp only [hne, ↓reduceIte]

lemma evalAt_zero_ne_zero {f : W.FunctionField} (hf : f ≠ 0)
    (hord : ordAt W 0 f = 0) :
    evalAt W 0 f ≠ 0 := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hf ((mul_eq_zero.mp hab).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0))
  rw [evalAt_zero_eq_div W ha0 hb0 hab hord]
  exact div_ne_zero (mt (lcInf_eq_zero_iff W a).mp ha0) (mt (lcInf_eq_zero_iff W b).mp hb0)

lemma evalAt_zero_one (hΔ : W.Δ ≠ 0) : evalAt W 0 1 = 1 := by
  rw [evalAt_zero_eq_div W (a := 1) (b := 1) one_ne_zero one_ne_zero (by simp)
    (ordAt_one W hΔ 0), lcInf_one, div_one]

lemma evalAt_zero_algebraMap_K (hΔ : W.Δ ≠ 0) (c : K) :
    evalAt W 0 (algebraMap K W.FunctionField c) = c := by
  by_cases hc : c = 0
  · simp [hc, evalAt_zero_arg_zero]
  · have ha : algebraMap K W.CoordinateRing c ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hc
    have hab : algebraMap K W.FunctionField c * algebraMap W.CoordinateRing W.FunctionField 1 =
        algebraMap W.CoordinateRing W.FunctionField (algebraMap K W.CoordinateRing c) := by
      rw [map_one, mul_one, ← IsScalarTower.algebraMap_apply]
    rw [evalAt_zero_eq_div W ha one_ne_zero hab (ordAt_algebraMap_K W hΔ 0 c),
      lcInf_algebraMap_K, lcInf_one, div_one]

lemma evalAt_zero_mul (hΔ : W.Δ ≠ 0) {f g : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W 0 f) (hg : g = 0 ∨ 0 ≤ ordAt W 0 g) :
    evalAt W 0 (f * g) = evalAt W 0 f * evalAt W 0 g := by
  rcases hf with rfl | hf_ge
  · simp [evalAt_zero_arg_zero]
  rcases hg with rfl | hg_ge
  · simp [evalAt_zero_arg_zero]
  by_cases hf0 : f = 0
  · simp [hf0, evalAt_zero_arg_zero]
  by_cases hg0 : g = 0
  · simp [hg0, evalAt_zero_arg_zero]
  rcases eq_or_lt_of_le hf_ge with hf_eq | hf_pos
  · rcases eq_or_lt_of_le hg_ge with hg_eq | hg_pos
    · obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, h₁⟩ := IsLocalization.surj W.CoordinateRing⁰ f
      obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, h₂⟩ := IsLocalization.surj W.CoordinateRing⁰ g
      have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
      have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
      have ha₁0 : a₁ ≠ 0 := by
        intro h0; rw [h0, map_zero] at h₁
        exact hf0 ((mul_eq_zero.mp h₁).resolve_right
          ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₁0))
      have ha₂0 : a₂ ≠ 0 := by
        intro h0; rw [h0, map_zero] at h₂
        exact hg0 ((mul_eq_zero.mp h₂).resolve_right
          ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₂0))
      have hprod : (f * g) * algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) =
          algebraMap W.CoordinateRing W.FunctionField (a₁ * a₂) := by
        rw [map_mul, map_mul]
        calc (f * g) * (algebraMap _ _ b₁ * algebraMap _ _ b₂)
            = (f * algebraMap _ _ b₁) * (g * algebraMap _ _ b₂) := by ring
          _ = algebraMap _ _ a₁ * algebraMap _ _ a₂ := by rw [h₁, h₂]
      have hord_fg : ordAt W 0 (f * g) = 0 := by
        rw [ordAt_mul W hΔ 0 hf0 hg0, ← hf_eq, ← hg_eq, add_zero]
      rw [evalAt_zero_eq_div W (mul_ne_zero ha₁0 ha₂0) (mul_ne_zero hb₁0 hb₂0) hprod hord_fg,
        evalAt_zero_eq_div W ha₁0 hb₁0 h₁ hf_eq.symm,
        evalAt_zero_eq_div W ha₂0 hb₂0 h₂ hg_eq.symm,
        lcInf_mul, lcInf_mul, mul_div_mul_comm]
    · have hfg_pos : 0 < ordAt W 0 (f * g) := by
        rw [ordAt_mul W hΔ 0 hf0 hg0]; omega
      rw [evalAt_zero_of_ordAt_pos W hfg_pos, evalAt_zero_of_ordAt_pos W hg_pos, mul_zero]
  · have hfg_pos : 0 < ordAt W 0 (f * g) := by
      rw [ordAt_mul W hΔ 0 hf0 hg0]; omega
    rw [evalAt_zero_of_ordAt_pos W hfg_pos, evalAt_zero_of_ordAt_pos W hf_pos, zero_mul]

lemma evalAt_zero_add (hΔ : W.Δ ≠ 0) {f g : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W 0 f) (hg : g = 0 ∨ 0 ≤ ordAt W 0 g) :
    evalAt W 0 (f + g) = evalAt W 0 f + evalAt W 0 g := by
  by_cases hf0 : f = 0
  · simp [hf0, evalAt_zero_arg_zero]
  by_cases hg0 : g = 0
  · simp [hg0, evalAt_zero_arg_zero]
  have hf_ge : 0 ≤ ordAt W 0 f := hf.resolve_left hf0
  have hg_ge : 0 ≤ ordAt W 0 g := hg.resolve_left hg0
  obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, h₁⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, h₂⟩ := IsLocalization.surj W.CoordinateRing⁰ g
  have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
  have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
  have ha₁0 : a₁ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₁
    exact hf0 ((mul_eq_zero.mp h₁).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₁0))
  have ha₂0 : a₂ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h₂
    exact hg0 ((mul_eq_zero.mp h₂).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₂0))
  have hsum : (f + g) * algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) =
      algebraMap W.CoordinateRing W.FunctionField (a₁ * b₂ + a₂ * b₁) := by
    rw [map_mul, map_add, map_mul, map_mul]
    calc (f + g) * (algebraMap _ _ b₁ * algebraMap _ _ b₂)
        = (f * algebraMap _ _ b₁) * algebraMap _ _ b₂ +
            (g * algebraMap _ _ b₂) * algebraMap _ _ b₁ := by ring
      _ = algebraMap _ _ a₁ * algebraMap _ _ b₂ + algebraMap _ _ a₂ * algebraMap _ _ b₁ := by
            rw [h₁, h₂]
  have hord_f : ordAt W 0 f = -((Algebra.norm K[X] a₁).natDegree : ℤ) +
      ((Algebra.norm K[X] b₁).natDegree : ℤ) := by
    rw [ordAt_eq_ordCoord_sub W hΔ 0 ha₁0 hb₁0 h₁, ordCoord_zero_eq W ha₁0,
      ordCoord_zero_eq W hb₁0]; ring
  have hord_g : ordAt W 0 g = -((Algebra.norm K[X] a₂).natDegree : ℤ) +
      ((Algebra.norm K[X] b₂).natDegree : ℤ) := by
    rw [ordAt_eq_ordCoord_sub W hΔ 0 ha₂0 hb₂0 h₂, ordCoord_zero_eq W ha₂0,
      ordCoord_zero_eq W hb₂0]; ring
  set r₁ := a₁ * b₂
  set r₂ := a₂ * b₁
  set d := b₁ * b₂
  have hr₁ : r₁ ≠ 0 := mul_ne_zero ha₁0 hb₂0
  have hr₂ : r₂ ≠ 0 := mul_ne_zero ha₂0 hb₁0
  have hd : d ≠ 0 := mul_ne_zero hb₁0 hb₂0
  have hdeg_r₁ : (Algebra.norm K[X] r₁).natDegree =
      (Algebra.norm K[X] a₁).natDegree + (Algebra.norm K[X] b₂).natDegree := by
    rw [map_mul, natDegree_mul ((norm_ne_zero_iff W a₁).mpr ha₁0) ((norm_ne_zero_iff W b₂).mpr hb₂0)]
  have hdeg_r₂ : (Algebra.norm K[X] r₂).natDegree =
      (Algebra.norm K[X] a₂).natDegree + (Algebra.norm K[X] b₁).natDegree := by
    rw [map_mul, natDegree_mul ((norm_ne_zero_iff W a₂).mpr ha₂0) ((norm_ne_zero_iff W b₁).mpr hb₁0)]
  have hdeg_d : (Algebra.norm K[X] d).natDegree =
      (Algebra.norm K[X] b₁).natDegree + (Algebra.norm K[X] b₂).natDegree := by
    rw [map_mul, natDegree_mul ((norm_ne_zero_iff W b₁).mpr hb₁0) ((norm_ne_zero_iff W b₂).mpr hb₂0)]
  rcases eq_or_lt_of_le hf_ge with hf_eq | hf_pos
  · rcases eq_or_lt_of_le hg_ge with hg_eq | hg_pos
    · -- Both have ord 0 at ∞
      have heq_deg : (Algebra.norm K[X] r₁).natDegree = (Algebra.norm K[X] r₂).natDegree := by omega
      have hdeg_r₁d : (Algebra.norm K[X] r₁).natDegree = (Algebra.norm K[X] d).natDegree := by omega
      have hlcf := evalAt_zero_eq_div W ha₁0 hb₁0 h₁ hf_eq.symm
      have hlcg := evalAt_zero_eq_div W ha₂0 hb₂0 h₂ hg_eq.symm
      have hsum_lc : evalAt W 0 f + evalAt W 0 g = (lcInf W r₁ + lcInf W r₂) / lcInf W d := by
        rw [hlcf, hlcg, lcInf_mul, lcInf_mul, lcInf_mul]
        have hb₁_lc : lcInf W b₁ ≠ 0 := mt (lcInf_eq_zero_iff W b₁).mp hb₁0
        have hb₂_lc : lcInf W b₂ ≠ 0 := mt (lcInf_eq_zero_iff W b₂).mp hb₂0
        field_simp
      rw [hsum_lc]
      have hadd := lcInf_add_of_norm_eq W hr₁ hr₂ heq_deg
      by_cases hlc0 : lcInf W r₁ + lcInf W r₂ = 0
      · rw [hlc0, zero_div]
        rcases hadd.2 hlc0 with hsum0 | hsum_lt
        · have hfg0 : f + g = 0 := by
            rw [hsum0, map_zero] at hsum
            exact (mul_eq_zero.mp hsum).resolve_right
              ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hd)
          rw [hfg0, evalAt_zero_arg_zero]
        · by_cases hfg0 : f + g = 0
          · rw [hfg0, evalAt_zero_arg_zero]
          · have hr12 : r₁ + r₂ ≠ 0 := by
              intro h0; rw [h0, map_zero] at hsum
              exact hfg0 ((mul_eq_zero.mp hsum).resolve_right
                ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hd))
            have hpos : 0 < ordAt W 0 (f + g) := by
              rw [ordAt_eq_ordCoord_sub W hΔ 0 hr12 hd hsum, ordCoord_zero_eq W hr12,
                ordCoord_zero_eq W hd]
              omega
            exact evalAt_zero_of_ordAt_pos W hpos
      · obtain ⟨hr12, hdeg12, hlc12⟩ := hadd.1 hlc0
        have hord_fg : ordAt W 0 (f + g) = 0 := by
          rw [ordAt_eq_ordCoord_sub W hΔ 0 hr12 hd hsum, ordCoord_zero_eq W hr12,
            ordCoord_zero_eq W hd]
          omega
        rw [evalAt_zero_eq_div W hr12 hd hsum hord_fg, hlc12]
    · -- ord f = 0, ord g > 0
      have hlt_deg : (Algebra.norm K[X] r₂).natDegree < (Algebra.norm K[X] r₁).natDegree := by omega
      obtain ⟨hr12, hdeg12, hlc12⟩ := lcInf_add_of_norm_lt W hr₁ (Or.inr hlt_deg)
      have hord_fg : ordAt W 0 (f + g) = 0 := by
        rw [ordAt_eq_ordCoord_sub W hΔ 0 hr12 hd hsum, ordCoord_zero_eq W hr12,
          ordCoord_zero_eq W hd]
        omega
      rw [evalAt_zero_eq_div W hr12 hd hsum hord_fg, hlc12,
        evalAt_zero_eq_div W ha₁0 hb₁0 h₁ hf_eq.symm,
        evalAt_zero_of_ordAt_pos W hg_pos, add_zero, lcInf_mul, lcInf_mul]
      have hb₂_lc : lcInf W b₂ ≠ 0 := mt (lcInf_eq_zero_iff W b₂).mp hb₂0
      exact mul_div_mul_right _ _ hb₂_lc
  · rcases eq_or_lt_of_le hg_ge with hg_eq | hg_pos
    · -- ord f > 0, ord g = 0
      have hlt_deg : (Algebra.norm K[X] r₁).natDegree < (Algebra.norm K[X] r₂).natDegree := by omega
      obtain ⟨hr21, hdeg21, hlc21⟩ := lcInf_add_of_norm_lt W hr₂ (Or.inr hlt_deg)
      rw [add_comm r₂ r₁] at hr21 hdeg21 hlc21
      have hord_fg : ordAt W 0 (f + g) = 0 := by
        rw [ordAt_eq_ordCoord_sub W hΔ 0 hr21 hd hsum, ordCoord_zero_eq W hr21,
          ordCoord_zero_eq W hd]
        omega
      rw [evalAt_zero_eq_div W hr21 hd hsum hord_fg, hlc21,
        evalAt_zero_of_ordAt_pos W hf_pos, zero_add,
        evalAt_zero_eq_div W ha₂0 hb₂0 h₂ hg_eq.symm, lcInf_mul, lcInf_mul]
      have hb₁_lc : lcInf W b₁ ≠ 0 := mt (lcInf_eq_zero_iff W b₁).mp hb₁0
      rw [mul_comm (lcInf W b₁) (lcInf W b₂)]
      exact mul_div_mul_right _ _ hb₁_lc
    · -- Both ord > 0
      rw [evalAt_zero_of_ordAt_pos W hf_pos, evalAt_zero_of_ordAt_pos W hg_pos, add_zero]
      by_cases hfg0 : f + g = 0
      · rw [hfg0, evalAt_zero_arg_zero]
      · have hmin := ordAt_add_min W hΔ 0 hf0 hg0 hfg0
        exact evalAt_zero_of_ordAt_pos W (lt_of_lt_of_le (lt_min hf_pos hg_pos) hmin)

end EvalAtZero

section EvalAtSome

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma exists_evalCoord_ne_zero_of_ordAt_nonneg (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    {f : W.FunctionField} (hf : f = 0 ∨ 0 ≤ ordAt W (.some x y h) f) :
    ∃ a b : W.CoordinateRing, evalCoord W x y h.1 b ≠ 0 ∧
      f = algebraMap W.CoordinateRing W.FunctionField a /
        algebraMap W.CoordinateRing W.FunctionField b := by
  by_cases hf0 : f = 0
  · refine ⟨0, 1, ?_, ?_⟩
    · simp
    · simp [hf0]
  have hge : 0 ≤ ordAt W (.some x y h) f := hf.resolve_left hf0
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  let v := pointHeightOneSpectrum W h
  have hval : v.valuation W.FunctionField f ≤ 1 := by
    rw [valuation_eq_exp_neg_ordAt W hΔ h hf0, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  have hmem : f ∈ v.valuationSubringAtPrime W.FunctionField := by
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    exact hval
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ :=
    IsLocalization.surj v.asIdeal.primeCompl (⟨f, hmem⟩ : v.valuationSubringAtPrime W.FunctionField)
  have hb_notMem : b ∉ CoordinateRing.XYIdeal W x (C y) := hb
  have hb_eval : evalCoord W x y h.1 b ≠ 0 := by
    rwa [ne_eq, evalCoord_eq_zero_iff]
  have hb0 : b ≠ 0 := fun h0 => hb_eval (by simp [h0])
  have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have hEq : f * algebraMap W.CoordinateRing W.FunctionField b =
      algebraMap W.CoordinateRing W.FunctionField a := by
    have hval_eq := congr_arg Subtype.val hab
    simpa [IsScalarTower.algebraMap_apply W.CoordinateRing (v.valuationSubringAtPrime W.FunctionField)
      W.FunctionField] using hval_eq
  exact ⟨a, b, hb_eval, eq_div_of_mul_eq hb' hEq⟩

lemma evalAt_some_eq_div {x y : K} (h : W.Nonsingular x y) {f : W.FunctionField}
    {a b : W.CoordinateRing} (hb : evalCoord W x y h.1 b ≠ 0)
    (hfab : f = algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b) :
    evalAt W (.some x y h) f = evalCoord W x y h.1 a / evalCoord W x y h.1 b := by
  have hex : ∃ a' b' : W.CoordinateRing, evalCoord W x y h.1 b' ≠ 0 ∧
      f = algebraMap W.CoordinateRing W.FunctionField a' /
        algebraMap W.CoordinateRing W.FunctionField b' := ⟨a, b, hb, hfab⟩
  simp only [evalAt, hex, ↓reduceDIte]
  set a' := Classical.choose hex
  set b' := Classical.choose (Classical.choose_spec hex)
  have hspec : evalCoord W x y h.1 b' ≠ 0 ∧
      f = algebraMap W.CoordinateRing W.FunctionField a' /
        algebraMap W.CoordinateRing W.FunctionField b' :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hb0 : b ≠ 0 := fun h0 => hb (by simp [h0])
  have hb'0 : b' ≠ 0 := fun h0 => hspec.1 (by simp [h0])
  have hbm : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have hb'm : algebraMap W.CoordinateRing W.FunctionField b' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb'0
  have hcross : a' * b = a * b' := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, map_mul]
    have hdiv : algebraMap W.CoordinateRing W.FunctionField a' /
        algebraMap W.CoordinateRing W.FunctionField b' =
        algebraMap W.CoordinateRing W.FunctionField a /
        algebraMap W.CoordinateRing W.FunctionField b := by
      rw [← hspec.2, ← hfab]
    exact (div_eq_div_iff hb'm hbm).mp hdiv
  rw [div_eq_div_iff hspec.1 hb, ← map_mul, ← map_mul, hcross]

lemma evalAt_some_algebraMap {x y : K} (h : W.Nonsingular x y) (r : W.CoordinateRing) :
    evalAt W (.some x y h) (algebraMap W.CoordinateRing W.FunctionField r) =
      evalCoord W x y h.1 r := by
  rw [evalAt_some_eq_div W h (a := r) (b := 1) (by simp) (by simp), map_one, div_one]

lemma ordCoord_some_pos_iff_evalCoord_eq_zero (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    {r : W.CoordinateRing} (hr : r ≠ 0) :
    0 < ordCoord W (.some x y h) r ↔ evalCoord W x y h.1 r = 0 := by
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  let v := pointHeightOneSpectrum W h
  rw [evalCoord_eq_zero_iff, ← pointHeightOneSpectrum_asIdeal W h,
    ← v.intValuation_lt_one_iff_mem r, intValuation_eq_exp_neg_ordCoord W h hr,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

lemma ordCoord_some_eq_zero_iff_evalCoord_ne_zero (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    {r : W.CoordinateRing} (hr : r ≠ 0) :
    ordCoord W (.some x y h) r = 0 ↔ evalCoord W x y h.1 r ≠ 0 := by
  have hge := ordCoord_some_nonneg W h r
  have hpos := ordCoord_some_pos_iff_evalCoord_eq_zero W hΔ h hr
  constructor
  · intro heq h0; have := hpos.mpr h0; omega
  · intro hne; by_contra hne0; exact hne (hpos.mp (by omega))

lemma evalAt_some_of_ordAt_pos (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    {f : W.FunctionField} (hord : 0 < ordAt W (.some x y h) f) :
    evalAt W (.some x y h) f = 0 := by
  obtain ⟨a, b, hb_eval, hfab⟩ :=
    exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h (Or.inr hord.le)
  rw [evalAt_some_eq_div W h hb_eval hfab]
  have hb0 : b ≠ 0 := fun h0 => hb_eval (by simp [h0])
  by_cases ha0 : a = 0
  · simp [ha0]
  have hb_ord : ordCoord W (.some x y h) b = 0 :=
    (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h hb0).mpr hb_eval
  have hord_a : 0 < ordCoord W (.some x y h) a := by
    have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
    have hmul : f * algebraMap W.CoordinateRing W.FunctionField b =
        algebraMap W.CoordinateRing W.FunctionField a := by
      rw [hfab, div_mul_cancel₀ _ hb']
    rw [ordAt_eq_ordCoord_sub W hΔ (.some x y h) ha0 hb0 hmul, hb_ord, sub_zero] at hord
    exact hord
  rw [(ordCoord_some_pos_iff_evalCoord_eq_zero W hΔ h ha0).mp hord_a, zero_div]

lemma evalAt_some_ne_zero (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    {f : W.FunctionField} (hf : f ≠ 0) (hord : ordAt W (.some x y h) f = 0) :
    evalAt W (.some x y h) f ≠ 0 := by
  obtain ⟨a, b, hb_eval, hfab⟩ :=
    exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h (Or.inr hord.ge)
  rw [evalAt_some_eq_div W h hb_eval hfab]
  have hb0 : b ≠ 0 := fun h0 => hb_eval (by simp [h0])
  have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hfab; exact hf hfab
  have hb_ord : ordCoord W (.some x y h) b = 0 :=
    (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h hb0).mpr hb_eval
  have ha_ord : ordCoord W (.some x y h) a = 0 := by
    have hmul : f * algebraMap W.CoordinateRing W.FunctionField b =
        algebraMap W.CoordinateRing W.FunctionField a := by
      rw [hfab, div_mul_cancel₀ _ hb']
    rw [ordAt_eq_ordCoord_sub W hΔ (.some x y h) ha0 hb0 hmul, hb_ord, sub_zero] at hord
    exact hord
  have ha_eval : evalCoord W x y h.1 a ≠ 0 :=
    (ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h ha0).mp ha_ord
  exact div_ne_zero ha_eval hb_eval

end EvalAtSome

section EvalAtUnified

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma evalAt_zero_arg (P : W.Point) : evalAt W P 0 = 0 := by
  cases P with
  | zero => exact evalAt_zero_arg_zero W
  | some x y h =>
    rw [evalAt_some_eq_div W h (a := 0) (b := 1) (by simp) (by simp), map_zero, zero_div]

lemma evalAt_one (hΔ : W.Δ ≠ 0) (P : W.Point) : evalAt W P 1 = 1 := by
  cases P with
  | zero => exact evalAt_zero_one W hΔ
  | some x y h =>
    rw [evalAt_some_eq_div W h (a := 1) (b := 1) (by simp) (by simp), map_one, div_one]

lemma evalAt_algebraMap_K (hΔ : W.Δ ≠ 0) (P : W.Point) (c : K) :
    evalAt W P (algebraMap K W.FunctionField c) = c := by
  cases P with
  | zero => exact evalAt_zero_algebraMap_K W hΔ c
  | some x y h =>
    rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField,
      evalAt_some_algebraMap W h, evalCoord_algebraMap_K]

lemma evalAt_of_ordAt_pos (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hord : 0 < ordAt W P f) :
    evalAt W P f = 0 := by
  cases P with
  | zero => exact evalAt_zero_of_ordAt_pos W hord
  | some x y h => exact evalAt_some_of_ordAt_pos W hΔ h hord

lemma evalAt_ne_zero_of_ordAt_eq_zero (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hf : f ≠ 0) (hord : ordAt W P f = 0) :
    evalAt W P f ≠ 0 := by
  cases P with
  | zero => exact evalAt_zero_ne_zero W hf hord
  | some x y h => exact evalAt_some_ne_zero W hΔ h hf hord

lemma evalAt_mul (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W P f) (hg : g = 0 ∨ 0 ≤ ordAt W P g) :
    evalAt W P (f * g) = evalAt W P f * evalAt W P g := by
  cases P with
  | zero => exact evalAt_zero_mul W hΔ hf hg
  | some x y h =>
    obtain ⟨a₁, b₁, hb₁, hf_eq⟩ := exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h hf
    obtain ⟨a₂, b₂, hb₂, hg_eq⟩ := exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h hg
    have hfg_eq : f * g = algebraMap W.CoordinateRing W.FunctionField (a₁ * a₂) /
        algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) := by
      rw [hf_eq, hg_eq, map_mul, map_mul, div_mul_div_comm]
    rw [evalAt_some_eq_div W h (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂) hfg_eq,
      evalAt_some_eq_div W h hb₁ hf_eq, evalAt_some_eq_div W h hb₂ hg_eq,
      map_mul, map_mul, div_mul_div_comm]

lemma evalAt_add (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W P f) (hg : g = 0 ∨ 0 ≤ ordAt W P g) :
    evalAt W P (f + g) = evalAt W P f + evalAt W P g := by
  cases P with
  | zero => exact evalAt_zero_add W hΔ hf hg
  | some x y h =>
    obtain ⟨a₁, b₁, hb₁, hf_eq⟩ := exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h hf
    obtain ⟨a₂, b₂, hb₂, hg_eq⟩ := exists_evalCoord_ne_zero_of_ordAt_nonneg W hΔ h hg
    have hb₁0 : b₁ ≠ 0 := fun h0 => hb₁ (by simp [h0])
    have hb₂0 : b₂ ≠ 0 := fun h0 => hb₂ (by simp [h0])
    have hb₁m : algebraMap W.CoordinateRing W.FunctionField b₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₁0
    have hb₂m : algebraMap W.CoordinateRing W.FunctionField b₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb₂0
    have hfg_eq : f + g = algebraMap W.CoordinateRing W.FunctionField (a₁ * b₂ + a₂ * b₁) /
        algebraMap W.CoordinateRing W.FunctionField (b₁ * b₂) := by
      rw [hf_eq, hg_eq, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁m hb₂m]
      ring
    rw [evalAt_some_eq_div W h (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂) hfg_eq,
      evalAt_some_eq_div W h hb₁ hf_eq, evalAt_some_eq_div W h hb₂ hg_eq,
      map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb₁ hb₂]
    ring

lemma evalAt_neg_one (hΔ : W.Δ ≠ 0) (P : W.Point) : evalAt W P (-1 : W.FunctionField) = -1 := by
  have h := evalAt_algebraMap_K W hΔ P (-1 : K)
  simpa using h

lemma evalAt_neg (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W P f) :
    evalAt W P (-f) = -evalAt W P f := by
  rw [show -f = (-1 : W.FunctionField) * f by ring,
    evalAt_mul W hΔ P (Or.inr (by rw [ordAt_neg_one W hΔ P])) hf,
    evalAt_neg_one W hΔ P, neg_one_mul]

lemma evalAt_sub (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W P f) (hg : g = 0 ∨ 0 ≤ ordAt W P g) :
    evalAt W P (f - g) = evalAt W P f - evalAt W P g := by
  rw [sub_eq_add_neg, evalAt_add W hΔ P hf (by
    rcases hg with rfl | hge; · exact Or.inl (by simp)
    · right; rwa [ordAt_neg W hΔ P g]), evalAt_neg W hΔ P hg, sub_eq_add_neg]

lemma evalAt_inv (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hf : f ≠ 0) (hord : ordAt W P f = 0) :
    evalAt W P f⁻¹ = (evalAt W P f)⁻¹ := by
  have hinv_ord : ordAt W P f⁻¹ = 0 := by rw [ordAt_inv W hΔ P hf, hord, neg_zero]
  have hmul : evalAt W P f * evalAt W P f⁻¹ = 1 := by
    rw [← evalAt_mul W hΔ P (Or.inr hord.ge) (Or.inr hinv_ord.ge),
      mul_inv_cancel₀ hf, evalAt_one W hΔ P]
  exact (inv_eq_of_mul_eq_one_right hmul).symm

lemma evalAt_div (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W P f) (hg : g ≠ 0) (hordg : ordAt W P g = 0) :
    evalAt W P (f / g) = evalAt W P f / evalAt W P g := by
  rw [div_eq_mul_inv, evalAt_mul W hΔ P hf (Or.inr (by rw [ordAt_inv W hΔ P hg, hordg, neg_zero])),
    evalAt_inv W hΔ P hg hordg, div_eq_mul_inv]

lemma evalAt_pow (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hf : f = 0 ∨ 0 ≤ ordAt W P f) (n : ℕ) :
    evalAt W P (f ^ n) = (evalAt W P f) ^ n := by
  induction n with
  | zero => simp [evalAt_one W hΔ P]
  | succ k ih =>
    have hfk : f ^ k = 0 ∨ 0 ≤ ordAt W P (f ^ k) := by
      rcases hf with rfl | hge
      · cases k with
        | zero => right; simp [ordAt_one W hΔ P]
        | succ m => left; simp
      · by_cases hf0 : f = 0
        · cases k with
          | zero => right; simp [ordAt_one W hΔ P]
          | succ m => left; simp [hf0]
        · right; rw [ordAt_pow W hΔ P hf0]; positivity
    rw [pow_succ, evalAt_mul W hΔ P hfk hf, ih, pow_succ]

lemma evalAt_zpow (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hf : f ≠ 0) (hord : ordAt W P f = 0) (n : ℤ) :
    evalAt W P (f ^ n) = (evalAt W P f) ^ n := by
  cases n with
  | ofNat k =>
    simpa using evalAt_pow W hΔ P (Or.inr hord.ge) k
  | negSucc k =>
    have hord_pow : ordAt W P (f ^ (k + 1)) = 0 := by
      rw [ordAt_pow W hΔ P hf, hord, mul_zero]
    rw [zpow_negSucc, evalAt_inv W hΔ P (pow_ne_zero _ hf) hord_pow,
      evalAt_pow W hΔ P (Or.inr hord.ge), zpow_negSucc]

end EvalAtUnified

section EvalDiv

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma evalDiv_zero (f : W.FunctionField) : evalDiv W f 0 = 1 := by
  simp [evalDiv]

lemma evalDiv_single (f : W.FunctionField) (P : W.Point) (n : ℤ) :
    evalDiv W f (Finsupp.single P n) = (evalAt W P f) ^ n := by
  simp [evalDiv]

lemma evalDiv_eq_prod_of_subset (f : W.FunctionField) {D : W.Point →₀ ℤ} {S : Finset W.Point}
    (hS : D.support ⊆ S) :
    evalDiv W f D = ∏ P ∈ S, (evalAt W P f) ^ (D P) := by
  unfold evalDiv Finsupp.prod
  exact Finset.prod_subset hS fun P _ hP => by
    dsimp only
    rw [Finsupp.notMem_support_iff.mp hP, zpow_zero]

lemma evalDiv_ne_zero (f : W.FunctionField) (D : W.Point →₀ ℤ)
    (h : ∀ P ∈ D.support, evalAt W P f ≠ 0) :
    evalDiv W f D ≠ 0 := by
  unfold evalDiv Finsupp.prod
  exact Finset.prod_ne_zero_iff.mpr fun P hP => zpow_ne_zero (D P) (h P hP)

lemma evalDiv_add (f : W.FunctionField) (D₁ D₂ : W.Point →₀ ℤ)
    (h1 : ∀ P ∈ D₁.support, evalAt W P f ≠ 0) (h2 : ∀ P ∈ D₂.support, evalAt W P f ≠ 0) :
    evalDiv W f (D₁ + D₂) = evalDiv W f D₁ * evalDiv W f D₂ := by
  let S := D₁.support ∪ D₂.support
  have hS12 : (D₁ + D₂).support ⊆ S := Finsupp.support_add
  rw [evalDiv_eq_prod_of_subset W f hS12,
    evalDiv_eq_prod_of_subset W f Finset.subset_union_left,
    evalDiv_eq_prod_of_subset W f Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP => ?_
  have hne : evalAt W P f ≠ 0 := by
    rcases Finset.mem_union.mp hP with hP1 | hP2
    · exact h1 P hP1
    · exact h2 P hP2
  rw [Finsupp.add_apply, zpow_add₀ hne]

lemma evalDiv_neg (f : W.FunctionField) (D : W.Point →₀ ℤ) :
    evalDiv W f (-D) = (evalDiv W f D)⁻¹ := by
  unfold evalDiv Finsupp.prod
  rw [Finsupp.support_neg, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  dsimp only
  rw [Finsupp.neg_apply, zpow_neg]

lemma evalDiv_sub (f : W.FunctionField) (D₁ D₂ : W.Point →₀ ℤ)
    (h1 : ∀ P ∈ D₁.support, evalAt W P f ≠ 0) (h2 : ∀ P ∈ D₂.support, evalAt W P f ≠ 0) :
    evalDiv W f (D₁ - D₂) = evalDiv W f D₁ / evalDiv W f D₂ := by
  rw [sub_eq_add_neg, evalDiv_add W f D₁ (-D₂) h1 (by simpa using h2), evalDiv_neg, div_eq_mul_inv]

lemma evalDiv_mul (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (D : W.Point →₀ ℤ)
    (hf : ∀ P ∈ D.support, f = 0 ∨ 0 ≤ ordAt W P f)
    (hg : ∀ P ∈ D.support, g = 0 ∨ 0 ≤ ordAt W P g) :
    evalDiv W (f * g) D = evalDiv W f D * evalDiv W g D := by
  unfold evalDiv Finsupp.prod
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP => ?_
  dsimp only
  rw [evalAt_mul W hΔ P (hf P hP) (hg P hP), mul_zpow]

end EvalDiv

end EcPairingsMiller

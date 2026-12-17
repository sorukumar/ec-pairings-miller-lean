/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M2.NormReciprocity
import Mathlib.Tactic

/-!
# Milestone M2: Weil Reciprocity on Smooth Elliptic Curves

Proves Theorem 3 of `Challenge.lean` with exact verbatim signature:
3. `weil_reciprocity`

Strategy:
1. From `tameProd_coord_XClass`, factor any nonzero polynomial `p ∈ K[X]` over `[IsAlgClosed K]`
   to obtain `tameProd W (algebraMap r) (algebraMap (mk W (C p))) = 1`, and hence
   `tameProd W f u = 1` for every `f ∈ K(W)ˣ` and every rational function `u ∈ K(X)ˣ`.
2. For any two nonzero elements `r₁ = p₁ + q₁ Y` and `r₂ = p₂ + q₂ Y` of `W.CoordinateRing`
   with `q₁ ≠ 0, q₂ ≠ 0`, normalize to `f₁ = Y + p₁/q₁` and `f₂ = Y + p₂/q₂`; their difference
   `h = f₁ - f₂` lies in `K(X)`, so the Steinberg subtraction identity `tameProd_sub_reduction`
   gives `tameProd W f₁ f₂ = tameProd W f₁ h * tameProd W h f₂ = 1 * 1 = 1`.
3. Deduce `tameProd W f g = 1` for all `f, g ∈ K(W)ˣ` by bimultiplicativity, and specialize to
   disjoint supports via `tameProd_eq_evalDiv_div` to conclude `weil_reciprocity`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section TameProdTrivial

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K)

lemma tameProd_coord_mk_C (hΔ : W.Δ ≠ 0) (r : W.CoordinateRing) (hr : r ≠ 0)
    (p : K[X]) (hp : p ≠ 0) :
    tameProd W (algebraMap W.CoordinateRing W.FunctionField r)
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) = 1 := by
  suffices ∀ n : ℕ, ∀ p : K[X], p ≠ 0 → p.natDegree = n →
      tameProd W (algebraMap W.CoordinateRing W.FunctionField r)
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) = 1 from
    this _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hnd
    have hrm : algebraMap W.CoordinateRing W.FunctionField r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr
    by_cases hn0 : n = 0
    · let c : K := p.coeff 0
      have hpC : p = C c := eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : c ≠ 0 := fun h0 => hp (by rw [hpC, h0, map_zero])
      have hmk : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) =
          algebraMap K W.FunctionField c := by
        rw [hpC]
        exact (IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField c).symm
      rw [hmk]
      exact tameProd_const_right W hΔ hrm hc0
    · have hdeg_ne : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        intro h0
        have : p.natDegree = 0 := by exact_mod_cast h0
        omega
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hdeg_ne
      obtain ⟨q, hq_eq⟩ := dvd_iff_isRoot.mpr hx₀
      have hq_ne : q ≠ 0 := fun h0 => hp (by rw [hq_eq, h0, mul_zero])
      have hq_lt : q.natDegree < n := by
        rw [← hnd, hq_eq, natDegree_mul (monic_X_sub_C x₀).ne_zero hq_ne, natDegree_X_sub_C]
        omega
      have hmk : CoordinateRing.mk W (C p) =
          CoordinateRing.XClass W x₀ * CoordinateRing.mk W (C q) := by
        rw [hq_eq, map_mul, map_mul]
        rfl
      have hXm : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
          (CoordinateRing.XClass_ne_zero (W' := W) x₀)
      have hqm : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
          ((mk_C_ne_zero_iff W q).mpr hq_ne)
      rw [hmk, map_mul, tameProd_mul_right W hΔ hrm hXm hqm,
        tameProd_coord_XClass W hΔ r hr x₀, ih _ hq_lt q hq_ne rfl, mul_one]

lemma tameProd_right_mk_C (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    {p : K[X]} (hp : p ≠ 0) :
    tameProd W f (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) = 1 := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hf ((mul_eq_zero.mp hab).resolve_right hb')
  have ha' : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha0
  have hp' : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      ((mk_C_ne_zero_iff W p).mpr hp)
  have hf_eq : f = algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b := eq_div_of_mul_eq hb' hab
  rw [hf_eq, tameProd_div_left W hΔ ha' hb' hp',
    tameProd_coord_mk_C W hΔ a ha0 p hp, tameProd_coord_mk_C W hΔ b hb0 p hp, div_one]

lemma tameProd_left_mk_C (hΔ : W.Δ ≠ 0) {p : K[X]} (hp : p ≠ 0)
    {g : W.FunctionField} (hg : g ≠ 0) :
    tameProd W (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p))) g = 1 := by
  rw [tameProd_skew W hΔ g, tameProd_right_mk_C W hΔ hg hp, inv_one]

lemma tameProd_right_ratX (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    tameProd W f
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q))) = 1 := by
  have hp' : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      ((mk_C_ne_zero_iff W p).mpr hp)
  have hq' : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      ((mk_C_ne_zero_iff W q).mpr hq)
  rw [tameProd_div_right W hΔ hf hp' hq', tameProd_right_mk_C W hΔ hf hp,
    tameProd_right_mk_C W hΔ hf hq, div_one]

lemma tameProd_left_ratX (hΔ : W.Δ ≠ 0) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    {g : W.FunctionField} (hg : g ≠ 0) :
    tameProd W
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C p)) /
        algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q))) g = 1 := by
  rw [tameProd_skew W hΔ g, tameProd_right_ratX W hΔ hg hp hq, inv_one]

lemma tameProd_coord_coord (hΔ : W.Δ ≠ 0) {r₁ r₂ : W.CoordinateRing}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    tameProd W (algebraMap W.CoordinateRing W.FunctionField r₁)
      (algebraMap W.CoordinateRing W.FunctionField r₂) = 1 := by
  rcases CoordinateRing.exists_smul_basis_eq r₁ with ⟨p₁, q₁, rfl⟩
  rcases CoordinateRing.exists_smul_basis_eq r₂ with ⟨p₂, q₂, rfl⟩
  have hr₁m : algebraMap W.CoordinateRing W.FunctionField
      (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr₁
  have hr₂m : algebraMap W.CoordinateRing W.FunctionField
      (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr₂
  by_cases hq₁ : q₁ = 0
  · have hp₁ : p₁ ≠ 0 := fun h0 => hr₁ (by simp [h0, hq₁])
    have h1 : p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y =
        CoordinateRing.mk W (C p₁) := by
      rw [hq₁, zero_smul, add_zero, CoordinateRing.smul, mul_one]
    rw [h1]
    exact tameProd_left_mk_C W hΔ hp₁ hr₂m
  by_cases hq₂ : q₂ = 0
  · have hp₂ : p₂ ≠ 0 := fun h0 => hr₂ (by simp [h0, hq₂])
    have h2 : p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y =
        CoordinateRing.mk W (C p₂) := by
      rw [hq₂, zero_smul, add_zero, CoordinateRing.smul, mul_one]
    rw [h2]
    exact tameProd_right_mk_C W hΔ hr₁m hp₂
  -- Both q₁ ≠ 0 and q₂ ≠ 0: normalize to f₁ = Y + p₁/q₁ and f₂ = Y + p₂/q₂
  set u₁ := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q₁))
  set u₂ := algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q₂))
  have hu₁ : u₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      ((mk_C_ne_zero_iff W q₁).mpr hq₁)
  have hu₂ : u₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      ((mk_C_ne_zero_iff W q₂).mpr hq₂)
  set f₁ := algebraMap W.CoordinateRing W.FunctionField
      (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) / u₁
  set f₂ := algebraMap W.CoordinateRing W.FunctionField
      (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) / u₂
  have hf₁ : f₁ ≠ 0 := div_ne_zero hr₁m hu₁
  have hf₂ : f₂ ≠ 0 := div_ne_zero hr₂m hu₂
  have hred : tameProd W
      (algebraMap W.CoordinateRing W.FunctionField
        (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y))
      (algebraMap W.CoordinateRing W.FunctionField
        (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y)) = tameProd W f₁ f₂ := by
    have hmul1 : algebraMap W.CoordinateRing W.FunctionField
        (p₁ • (1 : W.CoordinateRing) + q₁ • CoordinateRing.mk W Y) = u₁ * f₁ := by
      dsimp only [f₁]; exact (mul_div_cancel₀ _ hu₁).symm
    have hmul2 : algebraMap W.CoordinateRing W.FunctionField
        (p₂ • (1 : W.CoordinateRing) + q₂ • CoordinateRing.mk W Y) = u₂ * f₂ := by
      dsimp only [f₂]; exact (mul_div_cancel₀ _ hu₂).symm
    rw [hmul1, hmul2,
      tameProd_mul_left W hΔ hu₁ hf₁ (mul_ne_zero hu₂ hf₂),
      tameProd_left_mk_C W hΔ hq₁ (mul_ne_zero hu₂ hf₂), one_mul,
      tameProd_mul_right W hΔ hf₁ hu₂ hf₂,
      tameProd_right_mk_C W hΔ hf₁ hq₂, one_mul]
  rw [hred]
  -- Compute f₁ - f₂ = (p₁ * q₂ - p₂ * q₁) / (q₁ * q₂) ∈ K(X)
  have hdiff : f₁ - f₂ =
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (p₁ * q₂ - p₂ * q₁))) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (q₁ * q₂))) := by
    have hu₁' : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q₁)) ≠ 0 := hu₁
    have hu₂' : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C q₂)) ≠ 0 := hu₂
    dsimp only [f₁, f₂, u₁, u₂]
    simp only [CoordinateRing.smul, mul_one, map_add, map_sub, map_mul]
    field_simp [hu₁', hu₂']
    ring
  by_cases hnum : p₁ * q₂ - p₂ * q₁ = 0
  · rw [hnum, map_zero, map_zero, map_zero, zero_div] at hdiff
    rw [sub_eq_zero.mp hdiff]
    exact tameProd_self W hΔ hf₂
  · set h := algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.mk W (C (p₁ * q₂ - p₂ * q₁))) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (q₁ * q₂)))
    have hh : h ≠ 0 := div_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
        ((mk_C_ne_zero_iff W _).mpr hnum))
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
        ((mk_C_ne_zero_iff W _).mpr (mul_ne_zero hq₁ hq₂)))
    rw [tameProd_sub_reduction W hΔ hf₁ hf₂ hh hdiff,
      tameProd_right_ratX W hΔ hf₁ hnum (mul_ne_zero hq₁ hq₂),
      tameProd_left_ratX W hΔ hnum (mul_ne_zero hq₁ hq₂) hf₂, mul_one]

/-- **Product formula for the tame symbol:** `∏_{P ∈ W.Point} [f, g]_P = 1` for all nonzero
`f, g : W.FunctionField` over an algebraically closed field. -/
theorem tameProd_eq_one (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    tameProd W f g = 1 := by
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
  have ha₁' : algebraMap W.CoordinateRing W.FunctionField a₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha₁0
  have ha₂' : algebraMap W.CoordinateRing W.FunctionField a₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha₂0
  have hf_eq : f = algebraMap W.CoordinateRing W.FunctionField a₁ /
      algebraMap W.CoordinateRing W.FunctionField b₁ := eq_div_of_mul_eq hb₁' h₁
  have hg_eq : g = algebraMap W.CoordinateRing W.FunctionField a₂ /
      algebraMap W.CoordinateRing W.FunctionField b₂ := eq_div_of_mul_eq hb₂' h₂
  rw [hf_eq, hg_eq,
    tameProd_div_left W hΔ ha₁' hb₁' (div_ne_zero ha₂' hb₂'),
    tameProd_div_right W hΔ ha₁' ha₂' hb₂',
    tameProd_div_right W hΔ hb₁' ha₂' hb₂',
    tameProd_coord_coord W hΔ ha₁0 ha₂0,
    tameProd_coord_coord W hΔ ha₁0 hb₂0,
    tameProd_coord_coord W hΔ hb₁0 ha₂0,
    tameProd_coord_coord W hΔ hb₁0 hb₂0]
  norm_num

end TameProdTrivial

/-- **Theorem 3 (M2).** Genuine Weil Reciprocity `f(div g) = g(div f)` including infinity. -/
theorem weil_reciprocity {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0)
    (f g : W.FunctionField) (hf : f ≠ 0) (hg : g ≠ 0) (hdisj : Disjoint (principalDivisor W f).support (principalDivisor W g).support) :
    evalDiv W f (principalDivisor W g) = evalDiv W g (principalDivisor W f) := by
  have hprod : tameProd W f g = 1 := tameProd_eq_one W hΔ hf hg
  rw [tameProd_eq_evalDiv_div W hΔ hf hg hdisj] at hprod
  have hden : evalDiv W g (principalDivisor W f) ≠ 0 := by
    apply evalDiv_ne_zero
    intro P hPf
    have hPg : P ∉ (principalDivisor W g).support := Finset.disjoint_left.mp hdisj hPf
    have hordg : ordAt W P g = 0 := by
      rw [← principalDivisor_apply W hΔ g P]
      exact Finsupp.notMem_support_iff.mp hPg
    exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ P hg hordg
  exact (div_eq_one_iff_eq hden).mp hprod

end EcPairingsMiller

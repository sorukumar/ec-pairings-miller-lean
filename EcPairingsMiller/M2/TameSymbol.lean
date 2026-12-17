/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M2.EvalAt
public import EcPairingsMiller.M1.PrincipalDivisors
import Mathlib.Tactic

/-!
# Local Tame Symbol and Global Tame Product on Smooth Elliptic Curves

Defines the local tame symbol `[f, g]_P = (-1)^{v_P(f) v_P(g)} (f^{v_P(g)} / g^{v_P(f)})(P)`
at every point `P : W.Point` (including `0 = ∞`), and its global finite product `tameProd W f g`.

Proves:
- Bimultiplicativity, skew-symmetry, nonvanishing, constant law, diagonal law, and Steinberg
  relation `[f, 1 - f]_P = 1` at every point `P`;
- Over `[IsAlgClosed K]`, `tameProd` vanishes on constants and the diagonal, and satisfies the
  Steinberg subtraction identity `tameProd W f g = tameProd W f (f - g) * tameProd W (f - g) g`;
- For disjoint principal divisors, `tameProd W f g = evalDiv W f (div g) / evalDiv W g (div f)`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical nonZeroDivisors
open WeierstrassCurve.Affine

section SignHelpers

variable {K : Type*} [Field K]

lemma neg_one_zpow_sq (n : ℤ) : ((-1 : K) ^ n) * ((-1 : K) ^ n) = 1 := by
  rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul]
  norm_num

lemma neg_one_zpow_inv (n : ℤ) : ((-1 : K) ^ n)⁻¹ = (-1 : K) ^ n :=
  inv_eq_of_mul_eq_one_right (neg_one_zpow_sq n)

lemma neg_one_zpow_neg (n : ℤ) : (-1 : K) ^ (-n) = (-1 : K) ^ n := by
  rw [zpow_neg, neg_one_zpow_inv]

lemma neg_one_zpow_even {n : ℤ} (hn : Even n) : (-1 : K) ^ n = 1 := by
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul, zpow_mul]
  norm_num

lemma neg_one_zpow_mul_self_sub_self (n : ℤ) : (-1 : K) ^ (n * n - n) = 1 := by
  apply neg_one_zpow_even
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k * k - k, by ring⟩
  · exact ⟨2 * k * k + k, by ring⟩

lemma neg_one_zpow_mul_self_add_self (n : ℤ) : (-1 : K) ^ (n * n + n) = 1 := by
  apply neg_one_zpow_even
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k * k + k, by ring⟩
  · exact ⟨2 * k * k + 3 * k + 1, by ring⟩

end SignHelpers

section LocalTameSymbol

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- The local tame symbol `[f, g]_P = (-1)^{v_P(f) v_P(g)} (f^{v_P(g)} / g^{v_P(f)})(P)` at any
point `P : W.Point` (including `0 = ∞`). Returns `1` if `f = 0` or `g = 0`. -/
noncomputable def tameSymbol (P : W.Point) (f g : W.FunctionField) : K :=
  if f = 0 ∨ g = 0 then 1
  else (-1 : K) ^ (ordAt W P f * ordAt W P g) *
    evalAt W P (f ^ ordAt W P g / g ^ ordAt W P f)

lemma tameSymbol_eq (P : W.Point) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    tameSymbol W P f g =
      (-1 : K) ^ (ordAt W P f * ordAt W P g) *
        evalAt W P (f ^ ordAt W P g / g ^ ordAt W P f) := by
  unfold tameSymbol
  have hcond : ¬ (f = 0 ∨ g = 0) := by tauto
  simp only [hcond, ↓reduceIte]

lemma ordAt_tameRatio_eq_zero (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt W P (f ^ ordAt W P g / g ^ ordAt W P f) = 0 := by
  rw [ordAt_div W hΔ P (zpow_ne_zero _ hf) (zpow_ne_zero _ hg),
    ordAt_zpow W hΔ P hf, ordAt_zpow W hΔ P hg]
  ring

lemma tameSymbol_ne_zero (hΔ : W.Δ ≠ 0) (P : W.Point) (f g : W.FunctionField) :
    tameSymbol W P f g ≠ 0 := by
  by_cases hfg : f = 0 ∨ g = 0
  · simp [tameSymbol, hfg]
  push Not at hfg
  rw [tameSymbol_eq W P hfg.1 hfg.2]
  refine mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ P
    (div_ne_zero (zpow_ne_zero _ hfg.1) (zpow_ne_zero _ hfg.2))
    (ordAt_tameRatio_eq_zero W hΔ P hfg.1 hfg.2)

lemma tameSymbol_of_ordAt_left_zero (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hordf : ordAt W P f = 0) :
    tameSymbol W P f g = (evalAt W P f) ^ ordAt W P g := by
  rw [tameSymbol_eq W P hf hg, hordf, zero_mul, zpow_zero, one_mul, zpow_zero, div_one,
    evalAt_zpow W hΔ P hf hordf]

lemma tameSymbol_of_ordAt_right_zero (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hordg : ordAt W P g = 0) :
    tameSymbol W P f g = (evalAt W P g) ^ (-ordAt W P f) := by
  rw [tameSymbol_eq W P hf hg, hordg, mul_zero, zpow_zero, one_mul, zpow_zero, one_div,
    ← zpow_neg, evalAt_zpow W hΔ P hg hordg]

lemma tameSymbol_eq_one_of_ordAt_zero (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hordf : ordAt W P f = 0) (hordg : ordAt W P g = 0) :
    tameSymbol W P f g = 1 := by
  by_cases hfg : f = 0 ∨ g = 0
  · simp [tameSymbol, hfg]
  push Not at hfg
  rw [tameSymbol_of_ordAt_left_zero W hΔ P hfg.1 hfg.2 hordf, hordg, zpow_zero]

lemma tameSymbol_skew (hΔ : W.Δ ≠ 0) (P : W.Point) (f g : W.FunctionField) :
    tameSymbol W P g f = (tameSymbol W P f g)⁻¹ := by
  by_cases hfg : f = 0 ∨ g = 0
  · have hgf : g = 0 ∨ f = 0 := hfg.symm
    simp [tameSymbol, hfg, hgf]
  push Not at hfg
  rw [tameSymbol_eq W P hfg.2 hfg.1, tameSymbol_eq W P hfg.1 hfg.2, mul_inv,
    mul_comm (ordAt W P g) (ordAt W P f), neg_one_zpow_inv,
    ← evalAt_inv W hΔ P (div_ne_zero (zpow_ne_zero _ hfg.1) (zpow_ne_zero _ hfg.2))
      (ordAt_tameRatio_eq_zero W hΔ P hfg.1 hfg.2),
    inv_div]

lemma tameSymbol_mul_left (hΔ : W.Δ ≠ 0) (P : W.Point) {f₁ f₂ g : W.FunctionField}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0) :
    tameSymbol W P (f₁ * f₂) g = tameSymbol W P f₁ g * tameSymbol W P f₂ g := by
  rw [tameSymbol_eq W P (mul_ne_zero hf₁ hf₂) hg,
    tameSymbol_eq W P hf₁ hg, tameSymbol_eq W P hf₂ hg,
    ordAt_mul W hΔ P hf₁ hf₂, add_mul, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  have hrat : (f₁ * f₂) ^ ordAt W P g / g ^ (ordAt W P f₁ + ordAt W P f₂) =
      (f₁ ^ ordAt W P g / g ^ ordAt W P f₁) * (f₂ ^ ordAt W P g / g ^ ordAt W P f₂) := by
    rw [mul_zpow, zpow_add₀ hg, div_mul_div_comm]
  rw [hrat, evalAt_mul W hΔ P
    (Or.inr (ordAt_tameRatio_eq_zero W hΔ P hf₁ hg).ge)
    (Or.inr (ordAt_tameRatio_eq_zero W hΔ P hf₂ hg).ge)]
  ring

lemma tameSymbol_mul_right (hΔ : W.Δ ≠ 0) (P : W.Point) {f g₁ g₂ : W.FunctionField}
    (hf : f ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    tameSymbol W P f (g₁ * g₂) = tameSymbol W P f g₁ * tameSymbol W P f g₂ := by
  rw [tameSymbol_skew W hΔ P (g₁ * g₂) f, tameSymbol_mul_left W hΔ P hg₁ hg₂ hf, mul_inv,
    ← tameSymbol_skew W hΔ P g₁ f, ← tameSymbol_skew W hΔ P g₂ f]

lemma tameSymbol_one_left (hΔ : W.Δ ≠ 0) (P : W.Point) (g : W.FunctionField) :
    tameSymbol W P 1 g = 1 := by
  by_cases hg : g = 0
  · simp [tameSymbol, hg]
  rw [tameSymbol_of_ordAt_left_zero W hΔ P one_ne_zero hg (ordAt_one W hΔ P),
    evalAt_one W hΔ P, one_zpow]

lemma tameSymbol_one_right (hΔ : W.Δ ≠ 0) (P : W.Point) (f : W.FunctionField) :
    tameSymbol W P f 1 = 1 := by
  rw [tameSymbol_skew W hΔ P 1 f, tameSymbol_one_left W hΔ P f, inv_one]

lemma tameSymbol_inv_left (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    tameSymbol W P f⁻¹ g = (tameSymbol W P f g)⁻¹ := by
  have h := tameSymbol_mul_left W hΔ P hf (inv_ne_zero hf) hg
  rw [mul_inv_cancel₀ hf, tameSymbol_one_left W hΔ P g] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

lemma tameSymbol_inv_right (hΔ : W.Δ ≠ 0) (P : W.Point) {f g : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    tameSymbol W P f g⁻¹ = (tameSymbol W P f g)⁻¹ := by
  have h := tameSymbol_mul_right W hΔ P hf hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, tameSymbol_one_right W hΔ P f] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

lemma tameSymbol_div_left (hΔ : W.Δ ≠ 0) (P : W.Point) {f₁ f₂ g : W.FunctionField}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0) :
    tameSymbol W P (f₁ / f₂) g = tameSymbol W P f₁ g / tameSymbol W P f₂ g := by
  rw [div_eq_mul_inv, tameSymbol_mul_left W hΔ P hf₁ (inv_ne_zero hf₂) hg,
    tameSymbol_inv_left W hΔ P hf₂ hg, div_eq_mul_inv]

lemma tameSymbol_div_right (hΔ : W.Δ ≠ 0) (P : W.Point) {f g₁ g₂ : W.FunctionField}
    (hf : f ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    tameSymbol W P f (g₁ / g₂) = tameSymbol W P f g₁ / tameSymbol W P f g₂ := by
  rw [div_eq_mul_inv, tameSymbol_mul_right W hΔ P hf hg₁ (inv_ne_zero hg₂),
    tameSymbol_inv_right W hΔ P hf hg₂, div_eq_mul_inv]

lemma tameSymbol_const_left (hΔ : W.Δ ≠ 0) (P : W.Point) {c : K} (hc : c ≠ 0)
    {g : W.FunctionField} (hg : g ≠ 0) :
    tameSymbol W P (algebraMap K W.FunctionField c) g = c ^ ordAt W P g := by
  have hc' : algebraMap K W.FunctionField c ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hc
  rw [tameSymbol_of_ordAt_left_zero W hΔ P hc' hg (ordAt_algebraMap_K W hΔ P c),
    evalAt_algebraMap_K W hΔ P c]

lemma tameSymbol_const_right (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField} (hf : f ≠ 0)
    {c : K} (hc : c ≠ 0) :
    tameSymbol W P f (algebraMap K W.FunctionField c) = c ^ (-ordAt W P f) := by
  have hc' : algebraMap K W.FunctionField c ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hc
  rw [tameSymbol_of_ordAt_right_zero W hΔ P hf hc' (ordAt_algebraMap_K W hΔ P c),
    evalAt_algebraMap_K W hΔ P c]

lemma tameSymbol_neg_self (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField} (hf : f ≠ 0) :
    tameSymbol W P f (-f) = 1 := by
  rw [tameSymbol_eq W P hf (neg_ne_zero.mpr hf), ordAt_neg W hΔ P f]
  set n := ordAt W P f
  have hrat : f ^ n / (-f) ^ n = algebraMap K W.FunctionField ((-1 : K) ^ (-n)) := by
    rw [show -f = f * (-1 : W.FunctionField) by ring, mul_zpow,
      div_mul_eq_div_div, div_self (zpow_ne_zero n hf), one_div, ← zpow_neg]
    simp
  rw [hrat, evalAt_algebraMap_K W hΔ P, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    ← sub_eq_add_neg, neg_one_zpow_mul_self_sub_self]

lemma tameSymbol_self (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField} (hf : f ≠ 0) :
    tameSymbol W P f f = (-1 : K) ^ ordAt W P f := by
  have hmul := tameSymbol_mul_right W hΔ P hf
    (g₁ := algebraMap K W.FunctionField (-1 : K)) (g₂ := -f) (by simp) (neg_ne_zero.mpr hf)
  rw [show algebraMap K W.FunctionField (-1 : K) * (-f) = f by simp,
    tameSymbol_const_right W hΔ P hf (neg_ne_zero.mpr one_ne_zero),
    tameSymbol_neg_self W hΔ P hf, mul_one, neg_one_zpow_neg] at hmul
  exact hmul

lemma tameSymbol_steinberg (hΔ : W.Δ ≠ 0) (P : W.Point) {f : W.FunctionField}
    (hf : f ≠ 0) (hf1 : f ≠ 1) :
    tameSymbol W P f (1 - f) = 1 := by
  have h1f : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.symm
  rcases lt_trichotomy (ordAt W P f) 0 with hlt | heq | hgt
  · -- Case 1: ord_P(f) < 0
    have hlt' : ordAt W P f < ordAt W P (1 : W.FunctionField) := by
      rwa [ordAt_one W hΔ P]
    have hord1f : ordAt W P (1 - f) = ordAt W P f :=
      (ordAt_sub_eq_right_of_lt W hΔ P one_ne_zero hf hlt').2
    rw [tameSymbol_eq W P hf h1f, hord1f]
    set n := ordAt W P f
    have hrat : f ^ n / (1 - f) ^ n = (f / (1 - f)) ^ n := (div_zpow f (1 - f) n).symm
    have hinv_pos : 0 < ordAt W P f⁻¹ := by rw [ordAt_inv W hΔ P hf]; omega
    have hden_eq : f⁻¹ - 1 ≠ 0 ∧ ordAt W P (f⁻¹ - 1) = 0 := by
      have h := ordAt_sub_eq_right_of_lt W hΔ P (inv_ne_zero hf) one_ne_zero
        (by rw [ordAt_one W hΔ P]; exact hinv_pos)
      exact ⟨h.1, by rw [h.2, ordAt_one W hΔ P]⟩
    have hfrac : f / (1 - f) = (f⁻¹ - 1)⁻¹ := by
      have h1 : f⁻¹ - 1 = (1 - f) / f := by field_simp [hf]
      rw [h1, inv_div]
    have hord_frac : ordAt W P (f / (1 - f)) = 0 := by
      rw [ordAt_div W hΔ P hf h1f, hord1f, sub_self]
    have heval_den : evalAt W P (f⁻¹ - 1) = -1 := by
      rw [evalAt_sub W hΔ P (Or.inr hinv_pos.le) (Or.inr (by rw [ordAt_one W hΔ P])),
        evalAt_of_ordAt_pos W hΔ P hinv_pos, evalAt_one W hΔ P, zero_sub]
    have heval_frac : evalAt W P (f / (1 - f)) = -1 := by
      rw [hfrac, evalAt_inv W hΔ P hden_eq.1 hden_eq.2, heval_den]
      norm_num
    rw [hrat, evalAt_zpow W hΔ P (div_ne_zero hf h1f) hord_frac, heval_frac,
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), neg_one_zpow_mul_self_add_self]
  · -- Case 2: ord_P(f) = 0
    have hord1f_ge : 0 ≤ ordAt W P (1 - f) := by
      have hmin := ordAt_sub_min W hΔ P one_ne_zero hf h1f
      rw [ordAt_one W hΔ P, heq, min_self] at hmin
      exact hmin
    rcases eq_or_lt_of_le hord1f_ge with h1f_eq | h1f_pos
    · exact tameSymbol_eq_one_of_ordAt_zero W hΔ P heq h1f_eq.symm
    · rw [tameSymbol_of_ordAt_left_zero W hΔ P hf h1f heq]
      have heval0 : evalAt W P (1 - f) = 0 := evalAt_of_ordAt_pos W hΔ P h1f_pos
      rw [evalAt_sub W hΔ P (Or.inr (by rw [ordAt_one W hΔ P])) (Or.inr heq.ge),
        evalAt_one W hΔ P, sub_eq_zero] at heval0
      rw [← heval0, one_zpow]
  · -- Case 3: ord_P(f) > 0
    have hlt' : ordAt W P (1 : W.FunctionField) < ordAt W P f := by
      rwa [ordAt_one W hΔ P]
    have hord1f : ordAt W P (1 - f) = 0 := by
      rw [(ordAt_sub_eq_left_of_lt W hΔ P one_ne_zero hf hlt').2, ordAt_one W hΔ P]
    rw [tameSymbol_of_ordAt_right_zero W hΔ P hf h1f hord1f,
      evalAt_sub W hΔ P (Or.inr (by rw [ordAt_one W hΔ P])) (Or.inr hgt.le),
      evalAt_one W hΔ P, evalAt_of_ordAt_pos W hΔ P hgt, sub_zero, one_zpow]

end LocalTameSymbol

section GlobalTameProd

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- The global product of all local tame symbols `∏_{P ∈ W.Point} [f, g]_P`. -/
noncomputable def tameProd (f g : W.FunctionField) : K :=
  ∏ P ∈ (principalDivisor W f).support ∪ (principalDivisor W g).support, tameSymbol W P f g

lemma tameProd_eq_prod_of_subset (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} {S : Finset W.Point}
    (hS : (principalDivisor W f).support ∪ (principalDivisor W g).support ⊆ S) :
    tameProd W f g = ∏ P ∈ S, tameSymbol W P f g := by
  unfold tameProd
  refine Finset.prod_subset hS fun P _ hP => ?_
  have hPf : P ∉ (principalDivisor W f).support := fun h => hP (Finset.mem_union_left _ h)
  have hPg : P ∉ (principalDivisor W g).support := fun h => hP (Finset.mem_union_right _ h)
  have hordf : ordAt W P f = 0 := by
    rw [← principalDivisor_apply W hΔ f P]
    exact Finsupp.notMem_support_iff.mp hPf
  have hordg : ordAt W P g = 0 := by
    rw [← principalDivisor_apply W hΔ g P]
    exact Finsupp.notMem_support_iff.mp hPg
  exact tameSymbol_eq_one_of_ordAt_zero W hΔ P hordf hordg

lemma tameProd_ne_zero (hΔ : W.Δ ≠ 0) (f g : W.FunctionField) : tameProd W f g ≠ 0 := by
  unfold tameProd
  exact Finset.prod_ne_zero_iff.mpr fun P _ => tameSymbol_ne_zero W hΔ P f g

lemma tameProd_skew (hΔ : W.Δ ≠ 0) (f g : W.FunctionField) :
    tameProd W g f = (tameProd W f g)⁻¹ := by
  let S := (principalDivisor W f).support ∪ (principalDivisor W g).support
  rw [tameProd_eq_prod_of_subset W hΔ (S := S) (by rw [Finset.union_comm]),
    tameProd_eq_prod_of_subset W hΔ (S := S) Finset.Subset.rfl, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun P _ => tameSymbol_skew W hΔ P f g

lemma tameProd_mul_left (hΔ : W.Δ ≠ 0) {f₁ f₂ g : W.FunctionField}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0) :
    tameProd W (f₁ * f₂) g = tameProd W f₁ g * tameProd W f₂ g := by
  let S := (principalDivisor W f₁).support ∪ (principalDivisor W f₂).support ∪
    (principalDivisor W g).support
  have hS12 : (principalDivisor W (f₁ * f₂)).support ∪ (principalDivisor W g).support ⊆ S := by
    rw [principalDivisor_mul W hΔ hf₁ hf₂]
    exact Finset.union_subset (Finsupp.support_add.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hS1 : (principalDivisor W f₁).support ∪ (principalDivisor W g).support ⊆ S :=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hS2 : (principalDivisor W f₂).support ∪ (principalDivisor W g).support ⊆ S :=
    Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  rw [tameProd_eq_prod_of_subset W hΔ hS12, tameProd_eq_prod_of_subset W hΔ hS1,
    tameProd_eq_prod_of_subset W hΔ hS2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun P _ => tameSymbol_mul_left W hΔ P hf₁ hf₂ hg

lemma tameProd_mul_right (hΔ : W.Δ ≠ 0) {f g₁ g₂ : W.FunctionField}
    (hf : f ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    tameProd W f (g₁ * g₂) = tameProd W f g₁ * tameProd W f g₂ := by
  rw [tameProd_skew W hΔ (g₁ * g₂) f, tameProd_mul_left W hΔ hg₁ hg₂ hf, mul_inv,
    ← tameProd_skew W hΔ g₁ f, ← tameProd_skew W hΔ g₂ f]

lemma tameProd_one_left (hΔ : W.Δ ≠ 0) (g : W.FunctionField) : tameProd W 1 g = 1 := by
  unfold tameProd
  exact Finset.prod_eq_one fun P _ => tameSymbol_one_left W hΔ P g

lemma tameProd_one_right (hΔ : W.Δ ≠ 0) (f : W.FunctionField) : tameProd W f 1 = 1 := by
  unfold tameProd
  exact Finset.prod_eq_one fun P _ => tameSymbol_one_right W hΔ P f

lemma tameProd_inv_left (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    tameProd W f⁻¹ g = (tameProd W f g)⁻¹ := by
  have h := tameProd_mul_left W hΔ hf (inv_ne_zero hf) hg
  rw [mul_inv_cancel₀ hf, tameProd_one_left W hΔ g] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

lemma tameProd_inv_right (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    tameProd W f g⁻¹ = (tameProd W f g)⁻¹ := by
  have h := tameProd_mul_right W hΔ hf hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, tameProd_one_right W hΔ f] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

lemma tameProd_div_left (hΔ : W.Δ ≠ 0) {f₁ f₂ g : W.FunctionField}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg : g ≠ 0) :
    tameProd W (f₁ / f₂) g = tameProd W f₁ g / tameProd W f₂ g := by
  rw [div_eq_mul_inv, tameProd_mul_left W hΔ hf₁ (inv_ne_zero hf₂) hg,
    tameProd_inv_left W hΔ hf₂ hg, div_eq_mul_inv]

lemma tameProd_div_right (hΔ : W.Δ ≠ 0) {f g₁ g₂ : W.FunctionField}
    (hf : f ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    tameProd W f (g₁ / g₂) = tameProd W f g₁ / tameProd W f g₂ := by
  rw [div_eq_mul_inv, tameProd_mul_right W hΔ hf hg₁ (inv_ne_zero hg₂),
    tameProd_inv_right W hΔ hf hg₂, div_eq_mul_inv]

lemma tameProd_neg_self (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) :
    tameProd W f (-f) = 1 := by
  unfold tameProd
  exact Finset.prod_eq_one fun P _ => tameSymbol_neg_self W hΔ P hf

lemma tameProd_steinberg (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) (hf1 : f ≠ 1) :
    tameProd W f (1 - f) = 1 := by
  unfold tameProd
  exact Finset.prod_eq_one fun P _ => tameSymbol_steinberg W hΔ P hf hf1

lemma tameProd_eq_evalDiv_div (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdisj : Disjoint (principalDivisor W f).support (principalDivisor W g).support) :
    tameProd W f g =
      evalDiv W f (principalDivisor W g) / evalDiv W g (principalDivisor W f) := by
  unfold tameProd
  rw [Finset.prod_union hdisj, div_eq_mul_inv]
  have h1 : ∏ P ∈ (principalDivisor W f).support, tameSymbol W P f g =
      (evalDiv W g (principalDivisor W f))⁻¹ := by
    unfold evalDiv Finsupp.prod
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun P hPf => ?_
    have hPg : P ∉ (principalDivisor W g).support := Finset.disjoint_left.mp hdisj hPf
    have hordg : ordAt W P g = 0 := by
      rw [← principalDivisor_apply W hΔ g P]
      exact Finsupp.notMem_support_iff.mp hPg
    rw [tameSymbol_of_ordAt_right_zero W hΔ P hf hg hordg, ← principalDivisor_apply W hΔ f P,
      zpow_neg]
  have h2 : ∏ P ∈ (principalDivisor W g).support, tameSymbol W P f g =
      evalDiv W f (principalDivisor W g) := by
    unfold evalDiv Finsupp.prod
    refine Finset.prod_congr rfl fun P hPg => ?_
    have hPf : P ∉ (principalDivisor W f).support := Finset.disjoint_right.mp hdisj hPg
    have hordf : ordAt W P f = 0 := by
      rw [← principalDivisor_apply W hΔ f P]
      exact Finsupp.notMem_support_iff.mp hPf
    rw [tameSymbol_of_ordAt_left_zero W hΔ P hf hg hordf, ← principalDivisor_apply W hΔ g P]
  rw [h1, h2, mul_comm]

private lemma prod_zpow_eq_zpow_sum {α : Type*} (s : Finset α) {c : K} (hc : c ≠ 0) (e : α → ℤ) :
    ∏ a ∈ s, c ^ (e a) = c ^ (∑ a ∈ s, e a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

section AlgClosedTameProd

variable [IsAlgClosed K]

lemma tameProd_const_left (hΔ : W.Δ ≠ 0) {c : K} (hc : c ≠ 0)
    {g : W.FunctionField} (hg : g ≠ 0) :
    tameProd W (algebraMap K W.FunctionField c) g = 1 := by
  have hc_div : principalDivisor W (algebraMap K W.FunctionField c) = 0 := by
    ext P
    rw [principalDivisor_apply W hΔ, ordAt_algebraMap_K W hΔ P c, Finsupp.zero_apply]
  unfold tameProd
  rw [hc_div, Finsupp.support_zero, Finset.empty_union]
  have hcongr : ∏ P ∈ (principalDivisor W g).support,
      tameSymbol W P (algebraMap K W.FunctionField c) g =
      ∏ P ∈ (principalDivisor W g).support, c ^ (principalDivisor W g P) := by
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [tameSymbol_const_left W hΔ P hc hg, principalDivisor_apply W hΔ g P]
  rw [hcongr, prod_zpow_eq_zpow_sum _ hc]
  have hdeg : ∑ P ∈ (principalDivisor W g).support, principalDivisor W g P = 0 :=
    divDegree_principalDivisor_eq_zero W hΔ hg
  rw [hdeg, zpow_zero]

lemma tameProd_const_right (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    {c : K} (hc : c ≠ 0) :
    tameProd W f (algebraMap K W.FunctionField c) = 1 := by
  rw [tameProd_skew W hΔ (algebraMap K W.FunctionField c) f,
    tameProd_const_left W hΔ hc hf, inv_one]

lemma tameProd_neg_one_left (hΔ : W.Δ ≠ 0) {g : W.FunctionField} (hg : g ≠ 0) :
    tameProd W (-1 : W.FunctionField) g = 1 := by
  have h := tameProd_const_left W hΔ (neg_ne_zero.mpr one_ne_zero) hg
  simpa using h

lemma tameProd_neg_one_right (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) :
    tameProd W f (-1 : W.FunctionField) = 1 := by
  have h := tameProd_const_right W hΔ hf (neg_ne_zero.mpr one_ne_zero)
  simpa using h

lemma tameProd_neg_left (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    tameProd W (-f) g = tameProd W f g := by
  rw [show -f = (-1 : W.FunctionField) * f by ring,
    tameProd_mul_left W hΔ (neg_ne_zero.mpr one_ne_zero) hf hg,
    tameProd_neg_one_left W hΔ hg, one_mul]

lemma tameProd_neg_right (hΔ : W.Δ ≠ 0) {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    tameProd W f (-g) = tameProd W f g := by
  rw [show -g = (-1 : W.FunctionField) * g by ring,
    tameProd_mul_right W hΔ hf (neg_ne_zero.mpr one_ne_zero) hg,
    tameProd_neg_one_right W hΔ hf, one_mul]

lemma tameProd_self (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) :
    tameProd W f f = 1 := by
  rw [← tameProd_neg_right W hΔ hf hf, tameProd_neg_self W hΔ hf]

/-- Key Steinberg subtraction identity: if `f - g = h` with `f, g, h ≠ 0`, then
`tameProd W f g = tameProd W f h * tameProd W h g`. -/
lemma tameProd_sub_reduction (hΔ : W.Δ ≠ 0) {f g h : W.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hsub : f - g = h) :
    tameProd W f g = tameProd W f h * tameProd W h g := by
  have h1 : 1 - f / h = -g / h := by
    field_simp [hh]
    linear_combination -hsub
  have hfh_ne_one : f / h ≠ 1 := by
    intro heq
    have h0 : 1 - f / h = 0 := by rw [heq, sub_self]
    rw [h1] at h0
    exact div_ne_zero (neg_ne_zero.mpr hg) hh h0
  have hst := tameProd_steinberg W hΔ (div_ne_zero hf hh) hfh_ne_one
  rw [h1, tameProd_div_left W hΔ hf hh (div_ne_zero (neg_ne_zero.mpr hg) hh),
    tameProd_div_right W hΔ hf (neg_ne_zero.mpr hg) hh,
    tameProd_div_right W hΔ hh (neg_ne_zero.mpr hg) hh,
    tameProd_neg_right W hΔ hf hg, tameProd_neg_right W hΔ hh hg,
    tameProd_self W hΔ hh, div_one] at hst
  have hfh0 : tameProd W f h ≠ 0 := tameProd_ne_zero W hΔ f h
  have hhg0 : tameProd W h g ≠ 0 := tameProd_ne_zero W hΔ h g
  rw [div_eq_iff hhg0, one_mul, div_eq_iff hfh0] at hst
  rw [hst, mul_comm]

end AlgClosedTameProd

end GlobalTameProd

end EcPairingsMiller

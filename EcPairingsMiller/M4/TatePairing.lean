/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.LineDivisors
public import EcPairingsMiller.M2.TameSymbol
public import EcPairingsMiller.M2_WeilReciprocity
public import EcPairingsMiller.M3.MillerDivisors
public import EcPairingsMiller.M3.WeilBasic
public import EcPairingsMiller.M4.FieldMapEval
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Reduced Tate–Lichtenbaum Pairing Over Finite Fields

Proves Theorem 8 of `Challenge.lean` (`tate_pairing_well_defined_and_bilinear`):
- Shift-independence via Weil Reciprocity lifted to `AlgebraicClosure K` and Fermat's theorem
  `a ^ (q - 1) = 1` on `Kˣ`.
- Bilinearity in both arguments, `n`-th root of unity property, and triviality on `n • R`.
- Exact unshifted formula `tatePairing W n q P Q = (evalAt W Q (millerFun W n P)) ^ ((q - 1) / n)`
  for `Q ≠ 0, Q ≠ P` via `tameProd_eq_one` at infinity (`tameSymbol` at `0` equals `(-1)^n`,
  which is an `n`-th power in `Kˣ` in every characteristic).
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section FiniteShiftHelpers

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

omit [DecidableEq K] in
lemma finite_point_of_fintype : Finite W.Point := by
  refine Finite.of_injective
    (fun P : W.Point => match P with | 0 => none | .some x y _ => some (x, y)) ?_
  rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h <;> simp_all

omit [DecidableEq K] in
lemma exists_point_notMem_of_card_lt {s : Finset W.Point} (hs : s.card < Nat.card W.Point) :
    ∃ P : W.Point, P ∉ s := by
  have : Finite W.Point := finite_point_of_fintype W
  let _ : Fintype W.Point := Fintype.ofFinite W.Point
  rw [Nat.card_eq_fintype_card] at hs
  by_contra hall
  push Not at hall
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, Finset.card_univ] at hs
  exact lt_irrefl _ hs

lemma exists_tate_shift (hcard : 8 < Nat.card W.Point) (P Q : W.Point) :
    ∃ S : W.Point, S ≠ 0 ∧ S ≠ P ∧ Q + S ≠ 0 ∧ Q + S ≠ P := by
  let bad : Finset W.Point := {0, P, -Q, P - Q}
  have hbad : bad.card < Nat.card W.Point := by
    have hle : bad.card ≤ 4 := by
      calc bad.card ≤ ({P, -Q, P - Q} : Finset W.Point).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({-Q, P - Q} : Finset W.Point).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({P - Q} : Finset W.Point).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    omega
  obtain ⟨S, hS⟩ := exists_point_notMem_of_card_lt W hbad
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  refine ⟨S, hS.1, hS.2.1, ?_, ?_⟩
  · intro h0
    apply hS.2.2.1
    calc S = -Q + (Q + S) := by abel
      _ = -Q := by rw [h0, add_zero]
  · intro hP
    apply hS.2.2.2
    calc S = (Q + S) - Q := by abel
      _ = P - Q := by rw [hP]

omit [Fintype K] in
lemma finset_card_le_eight (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : W.Point) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} : Finset W.Point).card ≤ 8 := by
  calc ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} : Finset W.Point).card
      ≤ ({a₂, a₃, a₄, a₅, a₆, a₇, a₈} : Finset W.Point).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({a₃, a₄, a₅, a₆, a₇, a₈} : Finset W.Point).card + 2 := by
        have := Finset.card_insert_le a₂ {a₃, a₄, a₅, a₆, a₇, a₈}; omega
    _ ≤ ({a₄, a₅, a₆, a₇, a₈} : Finset W.Point).card + 3 := by
        have := Finset.card_insert_le a₃ {a₄, a₅, a₆, a₇, a₈}; omega
    _ ≤ ({a₅, a₆, a₇, a₈} : Finset W.Point).card + 4 := by
        have := Finset.card_insert_le a₄ {a₅, a₆, a₇, a₈}; omega
    _ ≤ ({a₆, a₇, a₈} : Finset W.Point).card + 5 := by
        have := Finset.card_insert_le a₅ {a₆, a₇, a₈}; omega
    _ ≤ ({a₇, a₈} : Finset W.Point).card + 6 := by
        have := Finset.card_insert_le a₆ {a₇, a₈}; omega
    _ ≤ ({a₈} : Finset W.Point).card + 7 := by
        have := Finset.card_insert_le a₇ {a₈}; omega
    _ = 8 := by simp

end FiniteShiftHelpers

section MillerPointAddLaw

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private lemma millerFun_add_point_eq_of_isAlgClosed [IsAlgClosed K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {P₁ P₂ : W.Point} (hP₁ : n • P₁ = 0) (hP₂ : n • P₂ = 0) :
    millerFun W n (P₁ + P₂) * (chordTangentFun W P₁ P₂) ^ n =
      millerFun W n P₁ * millerFun W n P₂ := by
  have hP₁₂ : n • (P₁ + P₂) = 0 := by rw [smul_add, hP₁, hP₂, add_zero]
  set lhs := millerFun W n (P₁ + P₂) * (chordTangentFun W P₁ P₂) ^ n
  set rhs := millerFun W n P₁ * millerFun W n P₂
  have hlhs : lhs ≠ 0 :=
    mul_ne_zero (millerFun_ne_zero W n (P₁ + P₂)) (pow_ne_zero n (chordTangentFun_ne_zero W P₁ P₂))
  have hrhs : rhs ≠ 0 :=
    mul_ne_zero (millerFun_ne_zero W n P₁) (millerFun_ne_zero W n P₂)
  have hdiv_pow : principalDivisor W ((chordTangentFun W P₁ P₂) ^ n) =
      (n : ℤ) • principalDivisor W (chordTangentFun W P₁ P₂) := by
    ext R
    rw [principalDivisor_apply W hΔ, ordAt_pow W hΔ R (chordTangentFun_ne_zero W P₁ P₂) n,
      Finsupp.smul_apply, principalDivisor_apply W hΔ, smul_eq_mul]
  have hdiv_eq : principalDivisor W lhs = principalDivisor W rhs := by
    dsimp only [lhs, rhs]
    rw [principalDivisor_mul W hΔ (millerFun_ne_zero W n (P₁ + P₂))
        (pow_ne_zero n (chordTangentFun_ne_zero W P₁ P₂)),
      principalDivisor_mul W hΔ (millerFun_ne_zero W n P₁) (millerFun_ne_zero W n P₂),
      hdiv_pow,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ (P₁ + P₂) hn hP₁₂,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P₁ hn hP₁,
      principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P₂ hn hP₂,
      principalDivisor_chordTangentFun W hΔ P₁ P₂]
    ext R
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hdiv0 : principalDivisor W (lhs / rhs) = 0 := by
    rw [principalDivisor_div W hΔ hlhs hrhs, hdiv_eq, sub_self]
  obtain ⟨c, _, hceq⟩ := eq_const_of_principalDivisor_eq_zero W hΔ (div_ne_zero hlhs hrhs) hdiv0
  have hlc_pow : ∀ (g : W.FunctionField) (_ : g ≠ 0) (k : ℕ),
      lcInfFF W (g ^ k) = (lcInfFF W g) ^ k := by
    intro g hg k
    induction k with
    | zero => simp [lcInfFF_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, lcInfFF_mul W (pow_ne_zero k hg) hg, ih]
  have hlc : lcInfFF W (lhs / rhs) = 1 := by
    rw [lcInfFF_div W hlhs hrhs]
    dsimp only [lhs, rhs]
    rw [lcInfFF_mul W (millerFun_ne_zero W n (P₁ + P₂))
        (pow_ne_zero n (chordTangentFun_ne_zero W P₁ P₂)),
      lcInfFF_mul W (millerFun_ne_zero W n P₁) (millerFun_ne_zero W n P₂),
      hlc_pow _ (chordTangentFun_ne_zero W P₁ P₂) n,
      lcInfFF_millerFun, lcInfFF_millerFun, lcInfFF_millerFun, lcInfFF_chordTangentFun]
    simp
  have hc1 : c = 1 := by rw [hceq, lcInfFF_algebraMap_K] at hlc; exact hlc
  rw [hc1, map_one] at hceq
  exact (div_eq_one_iff_eq hrhs).mp hceq

/-- Exact multiplicative relation for canonical Miller functions under adding `n`-torsion points. -/
theorem millerFun_add_point_eq (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n) {P₁ P₂ : W.Point}
    (hP₁ : n • P₁ = 0) (hP₂ : n • P₂ = 0) :
    millerFun W n (P₁ + P₂) * (chordTangentFun W P₁ P₂) ^ n =
      millerFun W n P₁ * millerFun W n P₂ := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let W_L := W.map ι
  have hΔ_L : W_L.Δ ≠ 0 := by
    change (W.map ι).Δ ≠ 0
    rw [W.map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  apply functionFieldMap_injective W ι
  rw [map_mul, map_mul, map_pow,
    functionFieldMap_millerFun, functionFieldMap_millerFun, functionFieldMap_millerFun,
    functionFieldMap_chordTangentFun, map_add]
  exact millerFun_add_point_eq_of_isAlgClosed W_L hΔ_L hn
    (by rw [← map_nsmul, hP₁, map_zero]) (by rw [← map_nsmul, hP₂, map_zero])

end MillerPointAddLaw

section TateShiftAndUnshifted

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private lemma mapDomain_sub {α β : Type*} (f : α → β) (D₁ D₂ : α →₀ ℤ) :
    (D₁ - D₂).mapDomain f = D₁.mapDomain f - D₂.mapDomain f := by
  have hneg : (-D₂).mapDomain f = -(D₂.mapDomain f) :=
    eq_neg_of_add_eq_zero_left (by rw [← Finsupp.mapDomain_add, neg_add_cancel, Finsupp.mapDomain_zero])
  rw [sub_eq_add_neg, sub_eq_add_neg, Finsupp.mapDomain_add, hneg]

private lemma ordAt_millerFun_eq_zero_of_ne (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P R : W.Point} (hP : n • P = 0) (hR0 : R ≠ 0) (hRP : R ≠ P) :
    ordAt W R (millerFun W n P) = 0 := by
  rw [← principalDivisor_apply W hΔ (millerFun W n P) R,
    principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P hn hP]
  simp [hRP.symm, hR0.symm]

private lemma evalAt_millerFun_ne_zero_of_ne (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P R : W.Point} (hP : n • P = 0) (hR0 : R ≠ 0) (hRP : R ≠ P) :
    evalAt W R (millerFun W n P) ≠ 0 :=
  evalAt_ne_zero_of_ordAt_eq_zero W hΔ R (millerFun_ne_zero W n P)
    (ordAt_millerFun_eq_zero_of_ne W hΔ hn hP hR0 hRP)

/-- Changing the shift point `S` in `evalDiv W (millerFun W n P) ([Q + S] - [S])` modifies the
value by an exact `n`-th power in `Kˣ`. -/
lemma evalDiv_millerFun_shift_eq_mul_pow (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q S₁ S₂ : W.Point} (hP : n • P = 0)
    (hS₁0 : S₁ ≠ 0) (hS₁P : S₁ ≠ P) (hQS₁0 : Q + S₁ ≠ 0) (hQS₁P : Q + S₁ ≠ P)
    (hS₂0 : S₂ ≠ 0) (hS₂P : S₂ ≠ P) (hQS₂0 : Q + S₂ ≠ 0) (hQS₂P : Q + S₂ ≠ P) :
    ∃ u : K, u ≠ 0 ∧
      evalDiv W (millerFun W n P) (Finsupp.single (Q + S₁) (1 : ℤ) - Finsupp.single S₁ 1) =
        evalDiv W (millerFun W n P) (Finsupp.single (Q + S₂) (1 : ℤ) - Finsupp.single S₂ 1) *
          u ^ n := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let W_L := W.map ι
  have hΔ_L : W_L.Δ ≠ 0 := by
    change (W.map ι).Δ ≠ 0
    rw [W.map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  let f := millerFun W n P
  let h := chordTangentFun W Q S₂ / chordTangentFun W Q S₁
  have hf : f ≠ 0 := millerFun_ne_zero W n P
  have hh : h ≠ 0 := div_ne_zero (chordTangentFun_ne_zero W Q S₂) (chordTangentFun_ne_zero W Q S₁)
  let f_L := functionFieldMap W ι f
  let h_L := functionFieldMap W ι h
  have hf_L : f_L ≠ 0 := (map_ne_zero_iff _ (functionFieldMap_injective W ι)).mpr hf
  have hh_L : h_L ≠ 0 := (map_ne_zero_iff _ (functionFieldMap_injective W ι)).mpr hh
  let pm := pointMap W ι
  have hpm_inj : Function.Injective pm := pointMap_injective W ι
  have hf_L_eq : f_L = millerFun W_L n (pm P) := functionFieldMap_millerFun W ι n P
  have hh_L_eq : h_L = chordTangentFun W_L (pm Q) (pm S₂) / chordTangentFun W_L (pm Q) (pm S₁) := by
    simp only [h_L, h, map_div₀, functionFieldMap_chordTangentFun]
    rfl
  have hP_L : n • pm P = 0 := by rw [← map_nsmul, hP, map_zero]
  have hdiv_fL : principalDivisor W_L f_L =
      Finsupp.single (pm P) (n : ℤ) - Finsupp.single 0 (n : ℤ) := by
    rw [hf_L_eq]
    exact principalDivisor_millerFun_of_nsmul_eq_zero W_L hΔ_L (pm P) hn hP_L
  let D₁ : W.Point →₀ ℤ := Finsupp.single (Q + S₁) (1 : ℤ) - Finsupp.single S₁ 1
  let D₂ : W.Point →₀ ℤ := Finsupp.single (Q + S₂) (1 : ℤ) - Finsupp.single S₂ 1
  have hdiv_hL : principalDivisor W_L h_L = (D₁ - D₂).mapDomain pm := by
    rw [hh_L_eq, principalDivisor_div W_L hΔ_L (chordTangentFun_ne_zero W_L _ _)
        (chordTangentFun_ne_zero W_L _ _),
      principalDivisor_chordTangentFun W_L hΔ_L (pm Q) (pm S₂),
      principalDivisor_chordTangentFun W_L hΔ_L (pm Q) (pm S₁)]
    have hmap : (D₁ - D₂).mapDomain pm =
        (Finsupp.single (pm (Q + S₁)) (1 : ℤ) - Finsupp.single (pm S₁) 1) -
        (Finsupp.single (pm (Q + S₂)) (1 : ℤ) - Finsupp.single (pm S₂) 1) := by
      simp only [D₁, D₂, mapDomain_sub, Finsupp.mapDomain_single]
    rw [hmap, map_add, map_add]
    ext R
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hsupp_fL : (principalDivisor W_L f_L).support ⊆ ({pm P, 0} : Finset W_L.Point) := by
    rw [hdiv_fL]
    intro R hR
    have hmem := Finsupp.support_sub hR
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finsupp.support_single_subset h2)
  have hsupp_hL : (principalDivisor W_L h_L).support ⊆
      ({pm (Q + S₁), pm S₁, pm (Q + S₂), pm S₂} : Finset W_L.Point) := by
    rw [hdiv_hL]
    intro R hR
    have h1 := Finsupp.mapDomain_support hR
    rw [Finset.mem_image] at h1
    obtain ⟨X, hX, rfl⟩ := h1
    have hX' : X ∈ ({Q + S₁, S₁, Q + S₂, S₂} : Finset W.Point) := by
      have hsub := Finsupp.support_sub hX
      rcases Finset.mem_union.mp hsub with hA | hB
      · rcases Finset.mem_union.mp (Finsupp.support_sub hA) with h1 | h2
        · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
        · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
      · rcases Finset.mem_union.mp (Finsupp.support_sub hB) with h1 | h2
        · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
        · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX' ⊢
    rcases hX' with rfl | rfl | rfl | rfl <;> tauto
  have hdisj : Disjoint (principalDivisor W_L f_L).support (principalDivisor W_L h_L).support := by
    refine Finset.disjoint_left.mpr fun R hRf hRh => ?_
    have h1 := hsupp_fL hRf
    have h2 := hsupp_hL hRh
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl
    · rcases h2 with he | he | he | he
      · exact hQS₁P (hpm_inj he).symm
      · exact hS₁P (hpm_inj he).symm
      · exact hQS₂P (hpm_inj he).symm
      · exact hS₂P (hpm_inj he).symm
    · rcases h2 with he | he | he | he
      · exact hQS₁0 (hpm_inj (he.symm.trans (map_zero pm).symm))
      · exact hS₁0 (hpm_inj (he.symm.trans (map_zero pm).symm))
      · exact hQS₂0 (hpm_inj (he.symm.trans (map_zero pm).symm))
      · exact hS₂0 (hpm_inj (he.symm.trans (map_zero pm).symm))
  have hwr := weil_reciprocity W_L hΔ_L f_L h_L hf_L hh_L hdisj
  -- Compute LHS via `evalDiv_functionFieldMap`
  have hne_D₁ : ∀ R ∈ D₁.support, evalAt W R f ≠ 0 := by
    intro R hR
    rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      exact evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQS₁0 hQS₁P
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
      exact evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hS₁0 hS₁P
  have hne_D₂ : ∀ R ∈ D₂.support, evalAt W R f ≠ 0 := by
    intro R hR
    rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      exact evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQS₂0 hQS₂P
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
      exact evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hS₂0 hS₂P
  have hLHS : evalDiv W_L f_L (principalDivisor W_L h_L) =
      ι (evalDiv W f D₁ / evalDiv W f D₂) := by
    rw [hdiv_hL, evalDiv_functionFieldMap W ι hΔ f (D₁ - D₂),
      evalDiv_sub W f D₁ D₂ hne_D₁ hne_D₂]
  -- Compute RHS
  have hord_h_P : ordAt W P h = 0 := by
    have hnot : pm P ∉ (principalDivisor W_L h_L).support := by
      intro hmem
      have h2 := hsupp_hL hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with he | he | he | he
      · exact hQS₁P (hpm_inj he).symm
      · exact hS₁P (hpm_inj he).symm
      · exact hQS₂P (hpm_inj he).symm
      · exact hS₂P (hpm_inj he).symm
    rw [← ordAt_functionFieldMap W ι hΔ P h, ← principalDivisor_apply W_L hΔ_L h_L (pm P)]
    exact Finsupp.notMem_support_iff.mp hnot
  have hord_h_0 : ordAt W 0 h = 0 := by
    have hnot : (0 : W_L.Point) ∉ (principalDivisor W_L h_L).support := by
      intro hmem
      have h2 := hsupp_hL hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with he | he | he | he
      · exact hQS₁0 (hpm_inj (he.symm.trans (map_zero pm).symm))
      · exact hS₁0 (hpm_inj (he.symm.trans (map_zero pm).symm))
      · exact hQS₂0 (hpm_inj (he.symm.trans (map_zero pm).symm))
      · exact hS₂0 (hpm_inj (he.symm.trans (map_zero pm).symm))
    rw [← ordAt_functionFieldMap W ι hΔ 0 h, pointMap_zero,
      ← principalDivisor_apply W_L hΔ_L h_L 0]
    exact Finsupp.notMem_support_iff.mp hnot
  have hhP_ne : evalAt W P h ≠ 0 := evalAt_ne_zero_of_ordAt_eq_zero W hΔ P hh hord_h_P
  have hh0_ne : evalAt W 0 h ≠ 0 := evalAt_ne_zero_of_ordAt_eq_zero W hΔ 0 hh hord_h_0
  have hRHS : evalDiv W_L h_L (principalDivisor W_L f_L) =
      ι ((evalAt W P h / evalAt W 0 h) ^ n) := by
    have hdiv_nsmul : principalDivisor W_L f_L =
        (n • (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1)).mapDomain pm := by
      rw [hdiv_fL, Finsupp.mapDomain_smul, mapDomain_sub, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, pointMap_zero, smul_sub, Finsupp.smul_single,
        Finsupp.smul_single, nsmul_eq_mul, mul_one]
    rw [hdiv_nsmul, evalDiv_functionFieldMap W ι hΔ h]
    have hne_P0 : ∀ R ∈ (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1).support,
        evalAt W R h ≠ 0 := by
      intro R hR
      rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact hhP_ne
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hh0_ne
    rw [evalDiv_nsmul W h _ hne_P0 n, evalDiv_single_sub_single W h hhP_ne hh0_ne]
  rw [hLHS, hRHS] at hwr
  have heq : evalDiv W f D₁ / evalDiv W f D₂ = (evalAt W P h / evalAt W 0 h) ^ n :=
    ι.injective hwr
  have hD₂_ne : evalDiv W f D₂ ≠ 0 := evalDiv_ne_zero W f D₂ hne_D₂
  refine ⟨evalAt W P h / evalAt W 0 h, div_ne_zero hhP_ne hh0_ne, ?_⟩
  exact (div_eq_iff hD₂_ne).mp heq |>.trans (mul_comm _ _)

/-- Exact relation between the shifted divisor evaluation and the unshifted evaluation
`evalAt W Q (millerFun W n P)`, proved via `tameProd_eq_one` and the infinity tame symbol `(-1)^n`. -/
lemma evalDiv_millerFun_eq_evalAt_mul_pow (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {P Q S : W.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (hQ0 : Q ≠ 0) (hQP : Q ≠ P)
    (hS0 : S ≠ 0) (hSP : S ≠ P) (hQS0 : Q + S ≠ 0) (hQSP : Q + S ≠ P) :
    ∃ u : K, u ≠ 0 ∧
      evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) =
        evalAt W Q (millerFun W n P) * u ^ n := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let W_L := W.map ι
  have hΔ_L : W_L.Δ ≠ 0 := by
    change (W.map ι).Δ ≠ 0
    rw [W.map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  let f := millerFun W n P
  let g := chordTangentFun W Q S
  have hf : f ≠ 0 := millerFun_ne_zero W n P
  have hg : g ≠ 0 := chordTangentFun_ne_zero W Q S
  let f_L := functionFieldMap W ι f
  let g_L := functionFieldMap W ι g
  have hf_L : f_L ≠ 0 := (map_ne_zero_iff _ (functionFieldMap_injective W ι)).mpr hf
  have hg_L : g_L ≠ 0 := (map_ne_zero_iff _ (functionFieldMap_injective W ι)).mpr hg
  let pm := pointMap W ι
  have hpm_inj : Function.Injective pm := pointMap_injective W ι
  have hP_L : n • pm P = 0 := by rw [← map_nsmul, hP, map_zero]
  have hf_L_eq : f_L = millerFun W_L n (pm P) := functionFieldMap_millerFun W ι n P
  have hg_L_eq : g_L = chordTangentFun W_L (pm Q) (pm S) :=
    functionFieldMap_chordTangentFun W ι Q S
  have hdiv_fL : principalDivisor W_L f_L =
      Finsupp.single (pm P) (n : ℤ) - Finsupp.single 0 (n : ℤ) := by
    rw [hf_L_eq]
    exact principalDivisor_millerFun_of_nsmul_eq_zero W_L hΔ_L (pm P) hn hP_L
  have hdiv_gL : principalDivisor W_L g_L =
      Finsupp.single (pm Q) (1 : ℤ) + Finsupp.single (pm S) 1 -
        Finsupp.single (pm (Q + S)) 1 - Finsupp.single 0 1 := by
    rw [hg_L_eq, map_add]
    exact principalDivisor_chordTangentFun W_L hΔ_L (pm Q) (pm S)
  let A : Finset W_L.Point := {pm Q, pm S, pm (Q + S)}
  have h0_notMem_A : (0 : W_L.Point) ∉ A := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hQ0 (hpm_inj (h.symm.trans (map_zero pm).symm))
    · intro h; exact hS0 (hpm_inj (h.symm.trans (map_zero pm).symm))
    · intro h; exact hQS0 (hpm_inj (h.symm.trans (map_zero pm).symm))
  have hP_notMem_A : pm P ∉ A := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hQP (hpm_inj h).symm
    · intro h; exact hSP (hpm_inj h).symm
    · intro h; exact hQSP (hpm_inj h).symm
  have hP_ne_0 : pm P ≠ 0 := fun h => hP0 (hpm_inj (h.trans (map_zero pm).symm))
  let U : Finset W_L.Point := insert (pm P) (insert 0 A)
  have hsupp_sub : (principalDivisor W_L f_L).support ∪ (principalDivisor W_L g_L).support ⊆ U := by
    refine Finset.union_subset ?_ ?_
    · intro R hR
      rw [hdiv_fL] at hR
      rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
        exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · intro R hR
      rw [hdiv_gL] at hR
      rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
      · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h3 | h4
        · rcases Finset.mem_union.mp (Finsupp.support_add h3) with h5 | h6
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h5)]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [A]))
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h6)]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [A]))
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h4)]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [A]))
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htp : tameProd W_L f_L g_L = 1 := tameProd_eq_one W_L hΔ_L hf_L hg_L
  rw [tameProd_eq_prod_of_subset W_L hΔ_L hsupp_sub] at htp
  have hP_notMem_0A : pm P ∉ insert (0 : W_L.Point) A := by
    simp [Finset.mem_insert, hP_ne_0, hP_notMem_A]
  rw [Finset.prod_insert hP_notMem_0A, Finset.prod_insert h0_notMem_A] at htp
  -- Piece 1: tameSymbol at pm P
  have hord_f_P : ordAt W_L (pm P) f_L = (n : ℤ) := by
    rw [← principalDivisor_apply W_L hΔ_L f_L (pm P), hdiv_fL]
    simp [hP_ne_0]
  have hord_g_P : ordAt W_L (pm P) g_L = 0 := by
    rw [← principalDivisor_apply W_L hΔ_L g_L (pm P), hdiv_gL]
    have h1 : pm Q ≠ pm P := fun h => hQP (hpm_inj h)
    have h2 : pm S ≠ pm P := fun h => hSP (hpm_inj h)
    have h3 : pm Q + pm S ≠ pm P := by rw [← map_add]; exact fun h => hQSP (hpm_inj h)
    simp [h1, h2, h3, hP_ne_0]
  have hts_P : tameSymbol W_L (pm P) f_L g_L = ι (((evalAt W P g)⁻¹) ^ n) := by
    rw [tameSymbol_of_ordAt_right_zero W_L hΔ_L (pm P) hf_L hg_L hord_g_P, hord_f_P,
      evalAt_functionFieldMap W ι hΔ P g, zpow_neg, zpow_natCast, ← inv_pow, map_pow, map_inv₀]
  -- Piece 2: tameSymbol at 0 (infinity)
  have hord_f_0 : ordAt W_L 0 f_L = -(n : ℤ) := by
    rw [← principalDivisor_apply W_L hΔ_L f_L 0, hdiv_fL]
    simp [hP_ne_0.symm]
  have hord_g_0 : ordAt W_L 0 g_L = -1 := by
    rw [← principalDivisor_apply W_L hΔ_L g_L 0, hdiv_gL]
    have h1 : pm Q ≠ 0 := fun h => hQ0 (hpm_inj (h.trans (map_zero pm).symm))
    have h2 : pm S ≠ 0 := fun h => hS0 (hpm_inj (h.trans (map_zero pm).symm))
    have h3 : pm Q + pm S ≠ 0 := by
      rw [← map_add]; exact fun h => hQS0 (hpm_inj (h.trans (map_zero pm).symm))
    simp [h1.symm, h2.symm, h3.symm]
  have hlc_zpow : ∀ (x : W_L.FunctionField) (_ : x ≠ 0) (k : ℤ),
      lcInfFF W_L (x ^ k) = (lcInfFF W_L x) ^ k := by
    intro x hx k
    have hpow_nat : ∀ m : ℕ, lcInfFF W_L (x ^ m) = (lcInfFF W_L x) ^ m := by
      intro m
      induction m with
      | zero => simp [lcInfFF_one]
      | succ m ih => rw [pow_succ, pow_succ, lcInfFF_mul W_L (pow_ne_zero m hx) hx, ih]
    cases k with
    | ofNat m => simpa using hpow_nat m
    | negSucc m =>
      rw [zpow_negSucc, zpow_negSucc, lcInfFF_inv W_L (pow_ne_zero (m + 1) hx), hpow_nat]
  have hts_0 : tameSymbol W_L 0 f_L g_L = ι ((-1 : K) ^ n) := by
    rw [tameSymbol_eq W_L 0 hf_L hg_L, hord_f_0, hord_g_0]
    have hrat_ne : f_L ^ (-1 : ℤ) / g_L ^ (-(n : ℤ)) ≠ 0 :=
      div_ne_zero (zpow_ne_zero _ hf_L) (zpow_ne_zero _ hg_L)
    have hrat_ord : ordAt W_L 0 (f_L ^ (-1 : ℤ) / g_L ^ (-(n : ℤ))) = 0 := by
      rw [ordAt_div W_L hΔ_L 0 (zpow_ne_zero _ hf_L) (zpow_ne_zero _ hg_L),
        ordAt_zpow W_L hΔ_L 0 hf_L, ordAt_zpow W_L hΔ_L 0 hg_L, hord_f_0, hord_g_0]
      ring
    have heval_rat : evalAt W_L 0 (f_L ^ (-1 : ℤ) / g_L ^ (-(n : ℤ))) = 1 := by
      rw [evalAt_zero_eq_lcInfFF W_L hrat_ne hrat_ord,
        lcInfFF_div W_L (zpow_ne_zero _ hf_L) (zpow_ne_zero _ hg_L),
        hlc_zpow f_L hf_L (-1), hlc_zpow g_L hg_L (-(n : ℤ)),
        hf_L_eq, hg_L_eq, lcInfFF_millerFun, lcInfFF_chordTangentFun]
      simp
    rw [heval_rat, mul_one, mul_neg_one, neg_neg, zpow_natCast, map_pow, map_neg, map_one]
  -- Piece 3: product over A = {pm Q, pm S, pm (Q + S)}
  let E_L : W_L.Point →₀ ℤ :=
    Finsupp.single (pm Q) (1 : ℤ) + Finsupp.single (pm S) 1 - Finsupp.single (pm (Q + S)) 1
  have hprod_A : ∏ R ∈ A, tameSymbol W_L R f_L g_L =
      ι (evalAt W Q f / evalDiv W f (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1)) := by
    have hcongr : ∏ R ∈ A, tameSymbol W_L R f_L g_L =
        ∏ R ∈ A, (evalAt W_L R f_L) ^ (E_L R) := by
      refine Finset.prod_congr rfl fun R hR => ?_
      have hR0 : R ≠ 0 := fun h => h0_notMem_A (h ▸ hR)
      have hRP : R ≠ pm P := fun h => hP_notMem_A (h ▸ hR)
      have hord_f_R : ordAt W_L R f_L = 0 := by
        rw [← principalDivisor_apply W_L hΔ_L f_L R, hdiv_fL]
        simp [hRP.symm, hR0.symm]
      rw [tameSymbol_of_ordAt_left_zero W_L hΔ_L R hf_L hg_L hord_f_R,
        ← principalDivisor_apply W_L hΔ_L g_L R, hdiv_gL]
      congr 1
      simp only [E_L, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, hR0.symm,
        ↓reduceIte, sub_zero]
    rw [hcongr]
    have hsupp_E : E_L.support ⊆ A := by
      intro R hR
      rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
      · rcases Finset.mem_union.mp (Finsupp.support_add h1) with h3 | h4
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h3)]; simp [A]
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h4)]; simp [A]
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; simp [A]
    rw [← evalDiv_eq_prod_of_subset W_L f_L hsupp_E]
    let E : W.Point →₀ ℤ :=
      Finsupp.single Q (1 : ℤ) - (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1)
    have hE_map : E_L = E.mapDomain pm := by
      simp only [E_L, E, mapDomain_sub, Finsupp.mapDomain_single]
      ext R
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs <;> ring
    rw [hE_map, evalDiv_functionFieldMap W ι hΔ f E]
    congr 1
    have hQ_ne : evalAt W Q f ≠ 0 := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQ0 hQP
    have hS_ne : evalAt W S f ≠ 0 := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hS0 hSP
    have hQS_ne : evalAt W (Q + S) f ≠ 0 := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQS0 hQSP
    have hne1 : ∀ R ∈ (Finsupp.single Q (1 : ℤ)).support, evalAt W R f ≠ 0 := by
      intro R hR
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hR)]; exact hQ_ne
    have hne2 : ∀ R ∈ (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1).support,
        evalAt W R f ≠ 0 := by
      intro R hR
      rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact hQS_ne
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hS_ne
    rw [evalDiv_sub W f _ _ hne1 hne2, evalDiv_single, zpow_one]
  rw [hts_P, hts_0, hprod_A, ← map_mul, ← map_mul, ← map_one ι] at htp
  have heq := ι.injective htp
  have hgP_ne : evalAt W P g ≠ 0 := by
    have hord_g_P' : ordAt W P g = 0 := by
      rw [← ordAt_functionFieldMap W ι hΔ P g]
      exact hord_g_P
    exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ P hg hord_g_P'
  have hS_ne : evalAt W S f ≠ 0 := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hS0 hSP
  have hQS_ne : evalAt W (Q + S) f ≠ 0 := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQS0 hQSP
  have hD_ne : evalDiv W f (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) ≠ 0 := by
    rw [evalDiv_single_sub_single W f hQS_ne hS_ne]
    exact div_ne_zero hQS_ne hS_ne
  refine ⟨(-1 : K) * (evalAt W P g)⁻¹, mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (inv_ne_zero hgP_ne), ?_⟩
  rw [mul_pow]
  field_simp [hD_ne] at heq ⊢
  linear_combination -heq

end TateShiftAndUnshifted

section TatePairingMain

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

omit [DecidableEq K] in
private lemma pow_n_mul_div_eq_one {n : ℕ} (hdvd : n ∣ Fintype.card K - 1) {u : K} (hu : u ≠ 0) :
    (u ^ n) ^ ((Fintype.card K - 1) / n) = 1 := by
  rw [← pow_mul, Nat.mul_div_cancel' hdvd]
  exact FiniteField.pow_card_sub_one_eq_one u hu

omit [DecidableEq K] in
private lemma pow_div_mul_n_eq_one {n : ℕ} (hdvd : n ∣ Fintype.card K - 1) {u : K} (hu : u ≠ 0) :
    (u ^ ((Fintype.card K - 1) / n)) ^ n = 1 := by
  rw [← pow_mul, mul_comm, Nat.mul_div_cancel' hdvd]
  exact FiniteField.pow_card_sub_one_eq_one u hu

theorem tatePairing_eq_of_shift (hΔ : W.Δ ≠ 0) (_hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P Q S : W.Point} (hP : n • P = 0)
    (hS0 : S ≠ 0) (hSP : S ≠ P) (hQS0 : Q + S ≠ 0) (hQSP : Q + S ≠ P) :
    tatePairing W n (Fintype.card K) P Q =
      (evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1)) ^
        ((Fintype.card K - 1) / n) := by
  have hex : 1 ≤ n ∧ n • P = 0 ∧ ∃ S' : W.Point, S' ≠ 0 ∧ S' ≠ P ∧ Q + S' ≠ 0 ∧ Q + S' ≠ P :=
    ⟨hn, hP, ⟨S, hS0, hSP, hQS0, hQSP⟩⟩
  unfold tatePairing
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  set S₀ := Classical.choose hex.2.2
  have hS₀ : S₀ ≠ 0 ∧ S₀ ≠ P ∧ Q + S₀ ≠ 0 ∧ Q + S₀ ≠ P := Classical.choose_spec hex.2.2
  obtain ⟨u, hu, heq⟩ := evalDiv_millerFun_shift_eq_mul_pow W hΔ hn hP
    hS₀.1 hS₀.2.1 hS₀.2.2.1 hS₀.2.2.2 hS0 hSP hQS0 hQSP
  rw [heq, mul_pow, pow_n_mul_div_eq_one hdvd hu, mul_one]

theorem tatePairing_pow_eq_one (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P Q : W.Point} (hP : n • P = 0) :
    (tatePairing W n (Fintype.card K) P Q) ^ n = 1 := by
  obtain ⟨S, hS0, hSP, hQS0, hQSP⟩ := exists_tate_shift W hcard P Q
  rw [tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP hQS0 hQSP]
  have hQS_ne : evalAt W (Q + S) (millerFun W n P) ≠ 0 :=
    evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQS0 hQSP
  have hS_ne : evalAt W S (millerFun W n P) ≠ 0 :=
    evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hS0 hSP
  have hD_ne : evalDiv W (millerFun W n P)
      (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) ≠ 0 := by
    rw [evalDiv_single_sub_single W _ hQS_ne hS_ne]
    exact div_ne_zero hQS_ne hS_ne
  exact pow_div_mul_n_eq_one hdvd hD_ne

theorem tatePairing_zero_right (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P : W.Point} (hP : n • P = 0) :
    tatePairing W n (Fintype.card K) P 0 = 1 := by
  obtain ⟨S, hS0, hSP, h0S0, h0SP⟩ := exists_tate_shift W hcard P 0
  rw [tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP h0S0 h0SP, zero_add, sub_self,
    evalDiv_zero, one_pow]

theorem tatePairing_add_right (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P Q₁ Q₂ : W.Point} (hP : n • P = 0) :
    tatePairing W n (Fintype.card K) P (Q₁ + Q₂) =
      tatePairing W n (Fintype.card K) P Q₁ * tatePairing W n (Fintype.card K) P Q₂ := by
  let bad : Finset W.Point := {0, P, -Q₁, P - Q₁, -(Q₁ + Q₂), P - (Q₁ + Q₂), 0, 0}
  have hbad : bad.card < Nat.card W.Point :=
    lt_of_le_of_lt (finset_card_le_eight W _ _ _ _ _ _ _ _) hcard
  obtain ⟨S, hS⟩ := exists_point_notMem_of_card_lt W hbad
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  have hS0 : S ≠ 0 := hS.1
  have hSP : S ≠ P := hS.2.1
  have hQ1S0 : Q₁ + S ≠ 0 := fun h0 => hS.2.2.1 (by calc S = -Q₁ + (Q₁ + S) := by abel
    _ = -Q₁ := by rw [h0, add_zero])
  have hQ1SP : Q₁ + S ≠ P := fun h0 => hS.2.2.2.1 (by calc S = (Q₁ + S) - Q₁ := by abel
    _ = P - Q₁ := by rw [h0])
  have hQ12S0 : (Q₁ + Q₂) + S ≠ 0 := fun h0 => hS.2.2.2.2.1 (by
    calc S = -(Q₁ + Q₂) + ((Q₁ + Q₂) + S) := by abel
      _ = -(Q₁ + Q₂) := by rw [h0, add_zero])
  have hQ12SP : (Q₁ + Q₂) + S ≠ P := fun h0 => hS.2.2.2.2.2.1 (by
    calc S = ((Q₁ + Q₂) + S) - (Q₁ + Q₂) := by abel
      _ = P - (Q₁ + Q₂) := by rw [h0])
  have hQ2_Q1S : Q₂ + (Q₁ + S) = (Q₁ + Q₂) + S := by abel
  rw [tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP hQ12S0 hQ12SP,
    tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP hQ1S0 hQ1SP,
    tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hQ1S0 hQ1SP
      (by rw [hQ2_Q1S]; exact hQ12S0) (by rw [hQ2_Q1S]; exact hQ12SP),
    hQ2_Q1S, ← mul_pow]
  congr 1
  have hS_ne := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hS0 hSP
  have hQ1S_ne := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQ1S0 hQ1SP
  have hQ12S_ne := evalAt_millerFun_ne_zero_of_ne W hΔ hn hP hQ12S0 hQ12SP
  rw [evalDiv_single_sub_single W _ hQ12S_ne hS_ne,
    evalDiv_single_sub_single W _ hQ1S_ne hS_ne,
    evalDiv_single_sub_single W _ hQ12S_ne hQ1S_ne]
  field_simp [hS_ne, hQ1S_ne]

theorem tatePairing_nsmul_right (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P R : W.Point} (hP : n • P = 0) :
    tatePairing W n (Fintype.card K) P (n • R) = 1 := by
  have hpow : ∀ k : ℕ, tatePairing W n (Fintype.card K) P (k • R) =
      (tatePairing W n (Fintype.card K) P R) ^ k := by
    intro k
    induction k with
    | zero => rw [zero_smul, pow_zero]; exact tatePairing_zero_right W hΔ hcard hn hdvd hP
    | succ k ih =>
      rw [succ_nsmul, tatePairing_add_right W hΔ hcard hn hdvd hP, ih, pow_succ]
  rw [hpow n]
  exact tatePairing_pow_eq_one W hΔ hcard hn hdvd hP

theorem tatePairing_add_left (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P₁ P₂ Q : W.Point} (hP₁ : n • P₁ = 0) (hP₂ : n • P₂ = 0) :
    tatePairing W n (Fintype.card K) (P₁ + P₂) Q =
      tatePairing W n (Fintype.card K) P₁ Q * tatePairing W n (Fintype.card K) P₂ Q := by
  have hP₁₂ : n • (P₁ + P₂) = 0 := by rw [smul_add, hP₁, hP₂, add_zero]
  let bad : Finset W.Point := {0, P₁, P₂, P₁ + P₂, -Q, P₁ - Q, P₂ - Q, P₁ + P₂ - Q}
  have hbad : bad.card < Nat.card W.Point :=
    lt_of_le_of_lt (finset_card_le_eight W _ _ _ _ _ _ _ _) hcard
  obtain ⟨S, hS⟩ := exists_point_notMem_of_card_lt W hbad
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hS
  have hS0 : S ≠ 0 := hS.1
  have hSP₁ : S ≠ P₁ := hS.2.1
  have hSP₂ : S ≠ P₂ := hS.2.2.1
  have hSP₁₂ : S ≠ P₁ + P₂ := hS.2.2.2.1
  have hQS0 : Q + S ≠ 0 := fun h0 => hS.2.2.2.2.1 (by calc S = -Q + (Q + S) := by abel
    _ = -Q := by rw [h0, add_zero])
  have hQSP₁ : Q + S ≠ P₁ := fun h0 => hS.2.2.2.2.2.1 (by calc S = (Q + S) - Q := by abel
    _ = P₁ - Q := by rw [h0])
  have hQSP₂ : Q + S ≠ P₂ := fun h0 => hS.2.2.2.2.2.2.1 (by calc S = (Q + S) - Q := by abel
    _ = P₂ - Q := by rw [h0])
  have hQSP₁₂ : Q + S ≠ P₁ + P₂ := fun h0 => hS.2.2.2.2.2.2.2 (by calc S = (Q + S) - Q := by abel
    _ = P₁ + P₂ - Q := by rw [h0])
  rw [tatePairing_eq_of_shift W hΔ hcard hn hdvd hP₁₂ hS0 hSP₁₂ hQS0 hQSP₁₂,
    tatePairing_eq_of_shift W hΔ hcard hn hdvd hP₁ hS0 hSP₁ hQS0 hQSP₁,
    tatePairing_eq_of_shift W hΔ hcard hn hdvd hP₂ hS0 hSP₂ hQS0 hQSP₂]
  let D : W.Point →₀ ℤ := Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1
  have hD_supp : ∀ R ∈ D.support, R = Q + S ∨ R = S := by
    intro R hR
    rcases Finset.mem_union.mp (Finsupp.support_sub hR) with h1 | h2
    · left; exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    · right; exact Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
  have hord_f1 : ∀ R ∈ D.support, ordAt W R (millerFun W n P₁) = 0 := by
    intro R hR
    rcases hD_supp R hR with rfl | rfl
    · exact ordAt_millerFun_eq_zero_of_ne W hΔ hn hP₁ hQS0 hQSP₁
    · exact ordAt_millerFun_eq_zero_of_ne W hΔ hn hP₁ hS0 hSP₁
  have hord_f2 : ∀ R ∈ D.support, ordAt W R (millerFun W n P₂) = 0 := by
    intro R hR
    rcases hD_supp R hR with rfl | rfl
    · exact ordAt_millerFun_eq_zero_of_ne W hΔ hn hP₂ hQS0 hQSP₂
    · exact ordAt_millerFun_eq_zero_of_ne W hΔ hn hP₂ hS0 hSP₂
  have hord_f12 : ∀ R ∈ D.support, ordAt W R (millerFun W n (P₁ + P₂)) = 0 := by
    intro R hR
    rcases hD_supp R hR with rfl | rfl
    · exact ordAt_millerFun_eq_zero_of_ne W hΔ hn hP₁₂ hQS0 hQSP₁₂
    · exact ordAt_millerFun_eq_zero_of_ne W hΔ hn hP₁₂ hS0 hSP₁₂
  have hord_ct : ∀ R ∈ D.support, ordAt W R (chordTangentFun W P₁ P₂) = 0 := by
    intro R hR
    rw [← principalDivisor_apply W hΔ (chordTangentFun W P₁ P₂) R,
      principalDivisor_chordTangentFun W hΔ P₁ P₂]
    rcases hD_supp R hR with rfl | rfl
    · simp [hQSP₁.symm, hQSP₂.symm, hQSP₁₂.symm, hQS0.symm]
    · simp [hSP₁.symm, hSP₂.symm, hSP₁₂.symm, hS0.symm]
  have hord_ct_pow : ∀ R ∈ D.support, ordAt W R ((chordTangentFun W P₁ P₂) ^ n) = 0 := by
    intro R hR
    rw [ordAt_pow W hΔ R (chordTangentFun_ne_zero W P₁ P₂) n, hord_ct R hR, mul_zero]
  have hrel := congr_arg (fun g => evalDiv W g D) (millerFun_add_point_eq W hΔ hn hP₁ hP₂)
  rw [evalDiv_mul W hΔ D (fun R hR => Or.inr (hord_f12 R hR).ge)
      (fun R hR => Or.inr (hord_ct_pow R hR).ge),
    evalDiv_pow W hΔ D (chordTangentFun_ne_zero W P₁ P₂) hord_ct n,
    evalDiv_mul W hΔ D (fun R hR => Or.inr (hord_f1 R hR).ge)
      (fun R hR => Or.inr (hord_f2 R hR).ge)] at hrel
  have hct_ne : evalDiv W (chordTangentFun W P₁ P₂) D ≠ 0 :=
    evalDiv_ne_zero W _ D fun R hR =>
      evalAt_ne_zero_of_ordAt_eq_zero W hΔ R (chordTangentFun_ne_zero W P₁ P₂) (hord_ct R hR)
  have hpow_rel := congr_arg (fun x => x ^ ((Fintype.card K - 1) / n)) hrel
  rw [mul_pow, mul_pow, pow_n_mul_div_eq_one hdvd hct_ne, mul_one] at hpow_rel
  exact hpow_rel

theorem tatePairing_eq_unshifted (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point)
    {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1)
    {P Q : W.Point} (hP : n • P = 0) (hQ0 : Q ≠ 0) (hQP : Q ≠ P) :
    tatePairing W n (Fintype.card K) P Q =
      (evalAt W Q (millerFun W n P)) ^ ((Fintype.card K - 1) / n) := by
  by_cases hP0 : P = 0
  · subst hP0
    obtain ⟨S, hS0, hSP, hQS0, hQSP⟩ := exists_tate_shift W hcard 0 Q
    rw [tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP hQS0 hQSP,
      millerFun_zero_point, evalAt_one W hΔ Q]
    have h1 : evalDiv W 1 (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) = 1 := by
      rw [evalDiv_single_sub_single W 1 (by rw [evalAt_one W hΔ]; exact one_ne_zero)
        (by rw [evalAt_one W hΔ]; exact one_ne_zero),
        evalAt_one W hΔ, evalAt_one W hΔ, div_one]
    rw [h1]
  · obtain ⟨S, hS0, hSP, hQS0, hQSP⟩ := exists_tate_shift W hcard P Q
    rw [tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP hQS0 hQSP]
    obtain ⟨u, hu, heq⟩ := evalDiv_millerFun_eq_evalAt_mul_pow W hΔ hn hP hP0 hQ0 hQP
      hS0 hSP hQS0 hQSP
    rw [heq, mul_pow, pow_n_mul_div_eq_one hdvd hu, mul_one]

theorem tate_pairing_well_defined_and_bilinear_proof
    (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point) (n : ℕ) (hn : 1 ≤ n)
    (hdvd : n ∣ Fintype.card K - 1) :
    let q := Fintype.card K
    (∀ P Q S : W.Point, n • P = 0 → S ≠ 0 → S ≠ P → Q + S ≠ 0 → Q + S ≠ P →
      tatePairing W n q P Q = (evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1)) ^ ((q - 1) / n)) ∧
    (∀ P R : W.Point, n • P = 0 → tatePairing W n q P (n • R) = 1) ∧
    (∀ P₁ P₂ Q : W.Point, n • P₁ = 0 → n • P₂ = 0 → tatePairing W n q (P₁ + P₂) Q = tatePairing W n q P₁ Q * tatePairing W n q P₂ Q) ∧
    (∀ P Q₁ Q₂ : W.Point, n • P = 0 → tatePairing W n q P (Q₁ + Q₂) = tatePairing W n q P Q₁ * tatePairing W n q P Q₂) ∧
    (∀ P Q : W.Point, n • P = 0 → (tatePairing W n q P Q) ^ n = 1) ∧
    (∀ P Q : W.Point, n • P = 0 → Q ≠ 0 → Q ≠ P → tatePairing W n q P Q = (evalAt W Q (millerFun W n P)) ^ ((q - 1) / n)) :=
  ⟨fun _ _ _ hP hS0 hSP hQS0 hQSP => tatePairing_eq_of_shift W hΔ hcard hn hdvd hP hS0 hSP hQS0 hQSP,
    fun _ _ hP => tatePairing_nsmul_right W hΔ hcard hn hdvd hP,
    fun _ _ _ hP₁ hP₂ => tatePairing_add_left W hΔ hcard hn hdvd hP₁ hP₂,
    fun _ _ _ hP => tatePairing_add_right W hΔ hcard hn hdvd hP,
    fun _ _ hP => tatePairing_pow_eq_one W hΔ hcard hn hdvd hP,
    fun _ _ hP hQ0 hQP => tatePairing_eq_unshifted W hΔ hcard hn hdvd hP hQ0 hQP⟩

end TatePairingMain

end EcPairingsMiller

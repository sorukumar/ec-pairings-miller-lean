/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.Dedekind
public import EcPairingsMiller.M1.LineDivisors
public import EcPairingsMiller.M2.EvalAt
public import EcPairingsMiller.M3.MillerDivisors
import Mathlib.Tactic

/-!
# Executable Binary Miller Loop = Abstract Divisor Function Evaluation

Proves Theorem 7 of `Challenge.lean` (`executable_miller_loop_eq_divisor_function`):
- `vertEvalExec`, `lineEvalExec`, and `chordTangentEvalExec` match `evalAt` on `vertFun`,
  `lineFun`, and `chordTangentFun` at every affine point `Q ≠ 0` avoiding the denominator poles.
- `(millerLoopAux W P Q n).2 = n • P` for all `n : ℕ`.
- By strong induction on `n` and Theorem 4 (`millerFun_add_eq`),
  `millerLoopExec W n P Q = evalAt W Q (millerFun W n P)`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section ExecStepLemmas

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

lemma vertEvalExec_eq_evalAt (hΔ : W.Δ ≠ 0) (R : W.Point) {Q : W.Point} (hQ0 : Q ≠ 0) :
    vertEvalExec W R Q = evalAt W Q (vertFun W R) := by
  cases Q with
  | zero => exact (hQ0 rfl).elim
  | some xQ yQ hQ =>
    cases R with
    | zero =>
      simp only [vertEvalExec, vertFun]
      exact (evalAt_one W hΔ (.some xQ yQ hQ)).symm
    | some xR yR hR =>
      simp only [vertEvalExec, vertFun]
      rw [evalAt_some_algebraMap W hQ, evalCoord_XClass W hQ.1 xR]

lemma lineEvalExec_eq_evalAt [DecidableEq K] (hΔ : W.Δ ≠ 0) (P₁ P₂ : W.Point)
    {Q : W.Point} (hQ0 : Q ≠ 0) :
    lineEvalExec W P₁ P₂ Q = evalAt W Q (lineFun W P₁ P₂) := by
  cases Q with
  | zero => exact (hQ0 rfl).elim
  | some xQ yQ hQ =>
    cases P₁ with
    | zero =>
      simp only [lineEvalExec, lineFun]
      exact (evalAt_one W hΔ (.some xQ yQ hQ)).symm
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero =>
        simp only [lineEvalExec, lineFun]
        exact (evalAt_one W hΔ (.some xQ yQ hQ)).symm
      | some x₂ y₂ h₂ =>
        simp only [lineEvalExec, lineFun]
        split_ifs
        · rw [evalAt_some_algebraMap W hQ, evalCoord_XClass W hQ.1 x₁]
        · rw [evalAt_some_algebraMap W hQ, evalCoord_YClass W hQ.1]
          simp [linePolynomial]

lemma ordAt_lineFun_nonneg_of_ne_zero [DecidableEq K] (hΔ : W.Δ ≠ 0) (P₁ P₂ : W.Point)
    {Q : W.Point} (hQ0 : Q ≠ 0) :
    0 ≤ ordAt W Q (lineFun W P₁ P₂) := by
  cases Q with
  | zero => exact (hQ0 rfl).elim
  | some xQ yQ hQ =>
    cases P₁ with
    | zero => simp [lineFun, ordAt_one W hΔ]
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => simp [lineFun, ordAt_one W hΔ]
      | some x₂ y₂ h₂ =>
        simp only [lineFun]
        split_ifs
        · rw [ordAt_algebraMap W hΔ]; exact ordCoord_some_nonneg W hQ _
        · rw [ordAt_algebraMap W hΔ]; exact ordCoord_some_nonneg W hQ _

lemma ordAt_vertFun_eq_zero (hΔ : W.Δ ≠ 0) (R : W.Point) {Q : W.Point}
    (hQ0 : Q ≠ 0) (hQR : Q ≠ R) (hQnegR : Q ≠ -R) :
    ordAt W Q (vertFun W R) = 0 := by
  rw [← principalDivisor_apply W hΔ (vertFun W R) Q, principalDivisor_vertFun W hΔ R]
  simp [hQR.symm, hQnegR.symm, hQ0.symm]

lemma chordTangentEvalExec_eq_evalAt [DecidableEq K] (hΔ : W.Δ ≠ 0) (P₁ P₂ : W.Point)
    {Q : W.Point} (hQ0 : Q ≠ 0) (hQsum : Q ≠ P₁ + P₂) (hQneg : Q ≠ -(P₁ + P₂)) :
    chordTangentEvalExec W P₁ P₂ Q = evalAt W Q (chordTangentFun W P₁ P₂) := by
  cases P₁ with
  | zero =>
    simp only [chordTangentEvalExec, chordTangentFun]
    exact (evalAt_one W hΔ Q).symm
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      simp only [chordTangentEvalExec, chordTangentFun]
      exact (evalAt_one W hΔ Q).symm
    | some x₂ y₂ h₂ =>
      change lineEvalExec W (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) Q /
          vertEvalExec W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) Q =
        evalAt W Q (lineFun W (.some x₁ y₁ h₁) (.some x₂ y₂ h₂) /
          vertFun W (.some x₁ y₁ h₁ + .some x₂ y₂ h₂))
      rw [evalAt_div W hΔ Q (Or.inr (ordAt_lineFun_nonneg_of_ne_zero W hΔ _ _ hQ0))
          (vertFun_ne_zero W _) (ordAt_vertFun_eq_zero W hΔ _ hQ0 hQsum hQneg),
        lineEvalExec_eq_evalAt W hΔ _ _ hQ0,
        vertEvalExec_eq_evalAt W hΔ _ hQ0]

lemma ordAt_chordTangentFun_nonneg [DecidableEq K] (hΔ : W.Δ ≠ 0) (P₁ P₂ : W.Point)
    {Q : W.Point} (hQ0 : Q ≠ 0) (hQsum : Q ≠ P₁ + P₂) :
    0 ≤ ordAt W Q (chordTangentFun W P₁ P₂) := by
  rw [← principalDivisor_apply W hΔ (chordTangentFun W P₁ P₂) Q,
    principalDivisor_chordTangentFun W hΔ P₁ P₂]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
    hQsum.symm, hQ0.symm, ↓reduceIte]
  split_ifs <;> omega

lemma ordAt_millerFun_nonneg [DecidableEq K] (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (P : W.Point) {Q : W.Point} (hQ0 : Q ≠ 0) (hQnP : Q ≠ n • P) :
    0 ≤ ordAt W Q (millerFun W n P) := by
  rw [← principalDivisor_apply W hΔ (millerFun W n P) Q,
    principalDivisor_millerFun W hΔ P n hn]
  simp only [Finsupp.sub_apply, Finsupp.single_apply, hQnP.symm, hQ0.symm, ↓reduceIte]
  split_ifs <;> omega

end ExecStepLemmas

section MillerLoopProof

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

lemma millerLoopAux_snd_eq_nsmul (P Q : W.Point) (n : ℕ) :
    (millerLoopAux W P Q n).2 = n • P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [millerLoopAux]
    | 1 => simp [millerLoopAux]
    | m + 2 =>
      have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by omega)
      have hT : (millerLoopAux W P Q ((m + 2) / 2)).2 = ((m + 2) / 2) • P := ih _ hlt
      rw [millerLoopAux]
      dsimp only
      split_ifs with hmod
      · dsimp only
        rw [hT, ← add_nsmul]
        congr 1
        omega
      · dsimp only
        rw [hT, ← add_nsmul, ← succ_nsmul]
        congr 1
        omega

theorem executable_miller_loop_eq_divisor_function_proof (hΔ : W.Δ ≠ 0) (n : ℕ) (hn : 1 ≤ n)
    (P Q : W.Point) (hQ0 : Q ≠ 0)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ n → Q ≠ k • P ∧ Q ≠ -(k • P)) :
    (millerLoopAux W P Q n).2 = n • P ∧ millerLoopExec W n P Q = evalAt W Q (millerFun W n P) := by
  refine ⟨millerLoopAux_snd_eq_nsmul W P Q n, ?_⟩
  unfold millerLoopExec
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [millerLoopAux, millerFun_one, evalAt_one W hΔ Q]
    | m + 2 =>
      set half := (m + 2) / 2
      have hhalf_ge : 1 ≤ half := by omega
      have hhalf_lt : half < m + 2 := Nat.div_lt_self (by omega) (by omega)
      have hhalf_le : half ≤ m + 2 := le_of_lt hhalf_lt
      have hih : (millerLoopAux W P Q half).1 = evalAt W Q (millerFun W half P) :=
        ih half hhalf_lt hhalf_ge (fun k hk1 hkh => havoid k hk1 (le_trans hkh hhalf_le))
      have hT : (millerLoopAux W P Q half).2 = half • P := millerLoopAux_snd_eq_nsmul W P Q half
      have h2half_le : 2 * half ≤ m + 2 := by omega
      have h2half_ge : 1 ≤ 2 * half := by omega
      have h2half_av := havoid (2 * half) h2half_ge h2half_le
      have hhalf_av := havoid half hhalf_ge hhalf_le
      have hT_add : half • P + half • P = (2 * half) • P := by
        rw [← add_nsmul, two_mul]
      have hct1 : chordTangentEvalExec W (half • P) (half • P) Q =
          evalAt W Q (chordTangentFun W (half • P) (half • P)) :=
        chordTangentEvalExec_eq_evalAt W hΔ (half • P) (half • P) hQ0
          (by rw [hT_add]; exact h2half_av.1) (by rw [hT_add]; exact h2half_av.2)
      have hf2_eq :
          (millerLoopAux W P Q half).1 * (millerLoopAux W P Q half).1 *
            chordTangentEvalExec W (half • P) (half • P) Q =
          evalAt W Q (millerFun W (2 * half) P) := by
        rw [hih, hct1]
        have hord_m : 0 ≤ ordAt W Q (millerFun W half P) :=
          ordAt_millerFun_nonneg W hΔ hhalf_ge P hQ0 hhalf_av.1
        have hord_ct : 0 ≤ ordAt W Q (chordTangentFun W (half • P) (half • P)) :=
          ordAt_chordTangentFun_nonneg W hΔ (half • P) (half • P) hQ0
            (by rw [hT_add]; exact h2half_av.1)
        have hord_sq : 0 ≤ ordAt W Q (millerFun W half P * millerFun W half P) := by
          rw [ordAt_mul W hΔ Q (millerFun_ne_zero W half P) (millerFun_ne_zero W half P)]
          omega
        rw [← evalAt_mul W hΔ Q (Or.inr hord_m) (Or.inr hord_m),
          ← evalAt_mul W hΔ Q (Or.inr hord_sq) (Or.inr hord_ct),
          ← millerFun_add_eq W hΔ P hhalf_ge hhalf_ge, ← two_mul]
      rw [millerLoopAux]
      dsimp only
      split_ifs with hmod
      · have h2eq : 2 * half = m + 2 := by omega
        rw [hT, hf2_eq, h2eq]
      · have h2eq : 2 * half + 1 = m + 2 := by omega
        have hm2_av := havoid (m + 2) (by omega) le_rfl
        have hT2_add : (2 * half) • P + P = (m + 2) • P := by
          rw [← succ_nsmul, h2eq]
        have hct2 : chordTangentEvalExec W ((2 * half) • P) P Q =
            evalAt W Q (chordTangentFun W ((2 * half) • P) P) :=
          chordTangentEvalExec_eq_evalAt W hΔ ((2 * half) • P) P hQ0
            (by rw [hT2_add]; exact hm2_av.1) (by rw [hT2_add]; exact hm2_av.2)
        have hord_2m : 0 ≤ ordAt W Q (millerFun W (2 * half) P) :=
          ordAt_millerFun_nonneg W hΔ h2half_ge P hQ0 h2half_av.1
        have hord_ct2 : 0 ≤ ordAt W Q (chordTangentFun W ((2 * half) • P) P) :=
          ordAt_chordTangentFun_nonneg W hΔ ((2 * half) • P) P hQ0
            (by rw [hT2_add]; exact hm2_av.1)
        rw [hT, hf2_eq, hT_add, hct2,
          ← evalAt_mul W hΔ Q (Or.inr hord_2m) (Or.inr hord_ct2),
          ← millerFun_succ, h2eq]

end MillerLoopProof

end EcPairingsMiller

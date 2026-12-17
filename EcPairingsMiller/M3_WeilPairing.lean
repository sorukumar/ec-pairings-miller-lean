/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M3.MillerDivisors
public import EcPairingsMiller.M3.WeilBasic
public import EcPairingsMiller.M3.NonDegeneracy

/-!
# Milestone M3: Canonical Miller Functions & Weil Pairing Properties

Proves Theorems 4, 5, and 6 of `Challenge.lean` with exact verbatim signatures:
4. `miller_function_divisor_existence`
5. `weil_pairing_well_defined_bilinear_alternating`
6. `weil_pairing_nondegenerate`
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators nonZeroDivisors
open WeierstrassCurve.Affine

/-- **Theorem 4 (M3).** Canonical Miller function divisor identity and exact additive composition law. -/
theorem miller_function_divisor_existence {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) (P : W.Point) :
    (∀ n : ℕ, 1 ≤ n → millerFun W n P ≠ 0 ∧
      principalDivisor W (millerFun W n P) = Finsupp.single P (n : ℤ) - Finsupp.single (n • P) 1 - Finsupp.single 0 ((n : ℤ) - 1) ∧
      (n • P = 0 → principalDivisor W (millerFun W n P) = Finsupp.single P (n : ℤ) - Finsupp.single 0 (n : ℤ))) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → millerFun W (a + b) P = millerFun W a P * millerFun W b P * chordTangentFun W (a • P) (b • P)) := by
  refine ⟨fun n hn => ⟨millerFun_ne_zero W n P, principalDivisor_millerFun W hΔ P n hn,
      fun h0 => principalDivisor_millerFun_of_nsmul_eq_zero W hΔ P hn h0⟩,
    fun a b ha hb => millerFun_add_eq W hΔ P ha hb⟩

/-- **Theorem 5 (M3).** Weil pairing shift-independence, bilinearity, alternation, and `n`-th root of unity. -/
theorem weil_pairing_well_defined_bilinear_alternating {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) (n : ℕ) (hn : 1 ≤ n) (hchar : (n : K) ≠ 0) :
    (∀ P Q S : W.Point, n • P = 0 → n • Q = 0 → S ≠ 0 → S ≠ P → Q + S ≠ 0 → Q + S ≠ P →
      weilPairing W n P Q = evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) /
        evalDiv W (millerFun W n Q * (chordTangentFun W Q S)⁻¹ ^ n) (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1)) ∧
    (∀ P₁ P₂ Q : W.Point, n • P₁ = 0 → n • P₂ = 0 → n • Q = 0 → weilPairing W n (P₁ + P₂) Q = weilPairing W n P₁ Q * weilPairing W n P₂ Q) ∧
    (∀ P Q₁ Q₂ : W.Point, n • P = 0 → n • Q₁ = 0 → n • Q₂ = 0 → weilPairing W n P (Q₁ + Q₂) = weilPairing W n P Q₁ * weilPairing W n P Q₂) ∧
    (∀ P : W.Point, n • P = 0 → weilPairing W n P P = 1) ∧
    (∀ P Q : W.Point, n • P = 0 → n • Q = 0 →
      weilPairing W n Q P = (weilPairing W n P Q)⁻¹ ∧ weilPairing W n P Q ≠ 0 ∧ (weilPairing W n P Q) ^ n = 1) := by
  have _ := hchar
  refine ⟨fun P Q S hP hQ hS0 hSP hQS0 hQSP =>
      weilPairing_eq_of_shift W hΔ hn hP hQ hS0 hSP hQS0 hQSP,
    fun P₁ P₂ Q hP₁ hP₂ hQ => weilPairing_add_left W hΔ hn hP₁ hP₂ hQ,
    fun P Q₁ Q₂ hP hQ₁ hQ₂ => weilPairing_add_right W hΔ hn hP hQ₁ hQ₂,
    fun P hP => weilPairing_self W hΔ hn hP,
    fun P Q hP hQ => ⟨weilPairing_skew W hΔ hn hP hQ,
      weilPairing_ne_zero W hΔ hn hP hQ,
      weilPairing_pow_eq_one W hΔ hn hP hQ⟩⟩

/-- **Theorem 6 (M3).** Full non-degeneracy of the Weil pairing (`char K ∤ n`). -/
theorem weil_pairing_nondegenerate {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) (n : ℕ) (hn : 1 ≤ n) (hchar : (n : K) ≠ 0)
    (P : W.Point) (hP : n • P = 0) (hker : ∀ Q : W.Point, n • Q = 0 → weilPairing W n P Q = 1) : P = 0 :=
  weil_pairing_nondegenerate_proof W hΔ hn hchar hP hker

end EcPairingsMiller

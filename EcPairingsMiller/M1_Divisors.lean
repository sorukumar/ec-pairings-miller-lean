/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.Dedekind
public import EcPairingsMiller.M1.Valuations
public import EcPairingsMiller.M1.PrincipalDivisors
public import EcPairingsMiller.M1.LineDivisors

/-!
# Milestone M1: Valuations, Dedekind Domain & Principal Divisors on `WeierstrassCurve.Affine.CoordinateRing`

Proves Theorems 1 and 2 of `Challenge.lean` with exact verbatim signatures:
1. `coordinateRing_isDedekindDomain_and_principal_deg_zero`
2. `line_and_vertical_divisor_group_law`
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators nonZeroDivisors
open WeierstrassCurve.Affine

/-- **Theorem 1 (M1).** Dedekind domain `W.CoordinateRing`, discrete valuations `ordAt`, finite support, and degree-0 principal divisors. -/
theorem coordinateRing_isDedekindDomain_and_principal_deg_zero {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) :
    IsDedekindDomain W.CoordinateRing ∧
    (∀ f : W.FunctionField, f ≠ 0 →
      (Function.support fun P => ordAt W P f).Finite ∧ (∀ P : W.Point, principalDivisor W f P = ordAt W P f) ∧
      (∀ P : W.Point, ∀ g : W.FunctionField, g ≠ 0 → ordAt W P (f * g) = ordAt W P f + ordAt W P g) ∧
      (∀ P : W.Point, ∀ g : W.FunctionField, g ≠ 0 → f + g ≠ 0 → min (ordAt W P f) (ordAt W P g) ≤ ordAt W P (f + g))) ∧
    (∀ r : W.CoordinateRing, r ≠ 0 →
      ordAt W 0 (algebraMap W.CoordinateRing W.FunctionField r) = -((Algebra.norm (Polynomial K) r).natDegree : ℤ) ∧
      ∀ (x y : K) (h : W.Nonsingular x y), ordAt W (.some x y h) (algebraMap W.CoordinateRing W.FunctionField r) =
        (multiplicity (CoordinateRing.XYIdeal W x (Polynomial.C y)) (Ideal.span {r}) : ℤ)) ∧
    (∀ [IsAlgClosed K] (f : W.FunctionField), f ≠ 0 →
      divDegree (principalDivisor W f) = 0 ∧ (principalDivisor W f = 0 → ∃ c : K, c ≠ 0 ∧ f = algebraMap K W.FunctionField c)) := by
  refine ⟨coordinateRing_isDedekindDomain W hΔ, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨ordAt_finite_support W hΔ f, fun P => principalDivisor_apply W hΔ f P,
      fun P g hg => ordAt_mul W hΔ P hf hg,
      fun P g hg hfg => ordAt_add_min W hΔ P hf hg hfg⟩
  · intro r hr
    refine ⟨?_, ?_⟩
    · rw [ordAt_algebraMap W hΔ, ordCoord_zero_eq W hr]
    · intro x y h
      rw [ordAt_algebraMap W hΔ, ordCoord_some_eq W h hr]
  · intro _ f hf
    exact ⟨divDegree_principalDivisor_eq_zero W hΔ hf,
      fun hdiv => eq_const_of_principalDivisor_eq_zero W hΔ hf hdiv⟩

/-- **Theorem 2 (M1).** Exact line, vertical, and chord-and-tangent principal divisor group law. -/
theorem line_and_vertical_divisor_group_law {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) (P Q : W.Point) :
    vertFun W P ≠ 0 ∧ lineFun W P Q ≠ 0 ∧ chordTangentFun W P Q ≠ 0 ∧
    principalDivisor W (vertFun W P) = Finsupp.single P (1 : ℤ) + Finsupp.single (-P) 1 - Finsupp.single 0 2 ∧
    (P ≠ 0 → Q ≠ 0 → principalDivisor W (lineFun W P Q) =
      Finsupp.single P (1 : ℤ) + Finsupp.single Q 1 + Finsupp.single (-(P + Q)) 1 - Finsupp.single 0 3) ∧
    principalDivisor W (chordTangentFun W P Q) = Finsupp.single P (1 : ℤ) + Finsupp.single Q 1 - Finsupp.single (P + Q) 1 - Finsupp.single 0 1 := by
  exact ⟨vertFun_ne_zero W P, lineFun_ne_zero W P Q, chordTangentFun_ne_zero W P Q,
    principalDivisor_vertFun W hΔ P, fun hP hQ => principalDivisor_lineFun W hΔ hP hQ,
    principalDivisor_chordTangentFun W hΔ P Q⟩

end EcPairingsMiller

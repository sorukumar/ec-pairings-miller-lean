/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M4.FieldMapEval
public import EcPairingsMiller.M4.MillerExec
public import EcPairingsMiller.M4.TatePairing
public import EcPairingsMiller.M4.OptimalAte

/-!
# Milestone M4: Executable Miller Loop, Reduced Tate Pairing & Optimal-Ate Pairing

Proves Theorems 7, 8, and 9 of `Challenge.lean` with exact verbatim signatures:
7. `executable_miller_loop_eq_divisor_function`
8. `tate_pairing_well_defined_and_bilinear`
9. `optimal_ate_pairing_bilinear_and_tate_relation`
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators nonZeroDivisors
open WeierstrassCurve.Affine

/-- **Theorem 7 (M4).** Exact algebraic equivalence between executable `millerLoopExec` and abstract `millerFun`. -/
theorem executable_miller_loop_eq_divisor_function {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) (n : ℕ) (hn : 1 ≤ n) (P Q : W.Point)
    (hQ0 : Q ≠ 0) (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ n → Q ≠ k • P ∧ Q ≠ -(k • P)) :
    (millerLoopAux W P Q n).2 = n • P ∧ millerLoopExec W n P Q = evalAt W Q (millerFun W n P) :=
  executable_miller_loop_eq_divisor_function_proof W hΔ n hn P Q hQ0 havoid

/-- **Theorem 8 (M4).** Reduced Tate–Lichtenbaum pairing well-definedness, bilinearity, and unshifted formula. -/
theorem tate_pairing_well_defined_and_bilinear {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (hΔ : W.Δ ≠ 0) (hcard : 8 < Nat.card W.Point) (n : ℕ) (hn : 1 ≤ n) (hdvd : n ∣ Fintype.card K - 1) :
    let q := Fintype.card K
    (∀ P Q S : W.Point, n • P = 0 → S ≠ 0 → S ≠ P → Q + S ≠ 0 → Q + S ≠ P →
      tatePairing W n q P Q = (evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1)) ^ ((q - 1) / n)) ∧
    (∀ P R : W.Point, n • P = 0 → tatePairing W n q P (n • R) = 1) ∧
    (∀ P₁ P₂ Q : W.Point, n • P₁ = 0 → n • P₂ = 0 → tatePairing W n q (P₁ + P₂) Q = tatePairing W n q P₁ Q * tatePairing W n q P₂ Q) ∧
    (∀ P Q₁ Q₂ : W.Point, n • P = 0 → tatePairing W n q P (Q₁ + Q₂) = tatePairing W n q P Q₁ * tatePairing W n q P Q₂) ∧
    (∀ P Q : W.Point, n • P = 0 → (tatePairing W n q P Q) ^ n = 1) ∧
    (∀ P Q : W.Point, n • P = 0 → Q ≠ 0 → Q ≠ P → tatePairing W n q P Q = (evalAt W Q (millerFun W n P)) ^ ((q - 1) / n)) :=
  tate_pairing_well_defined_and_bilinear_proof W hΔ hcard n hn hdvd

/-- **Theorem 9 (M4).** Optimal-Ate pairing power relation with Tate pairing and bilinearity on `G₂ × G₁`. -/
theorem optimal_ate_pairing_bilinear_and_tate_relation {p k r : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hr_dvd : r ∣ p ^ k - 1)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]
    (hcardK : Fintype.card K = p ^ k) (W₀ : WeierstrassCurve.Affine (ZMod p))
    (hΔ : (W₀.baseChange K).Δ ≠ 0) (hcardE : 8 < Nat.card (W₀.baseChange K).Point)
    (u : ℤ) (hu : u ≠ 0) (huk : (r : ℤ) ∣ u ^ k - 1) (hu1 : Int.gcd (u - 1) r = 1) :
    let W := W₀.baseChange K; let π := Point.map (W' := W₀) (frobAlgHom p K)
    let m : ℤ := (u ^ k - 1) / (r : ℤ); let c : ℤ := ∑ i ∈ Finset.range k, u ^ (k - 1 - i) * (p : ℤ) ^ i
    (∀ Q P : W.Point, r • Q = 0 → π Q = u • Q → π P = P →
      (optimalAtePairing W u r (p ^ k) Q P) ^ r = 1 ∧ (optimalAtePairing W u r (p ^ k) Q P) ^ c = (tatePairing W r (p ^ k) Q P) ^ m) ∧
    (Int.gcd c r = 1 →
      (∀ Q₁ Q₂ P : W.Point, r • Q₁ = 0 → π Q₁ = u • Q₁ → r • Q₂ = 0 → π Q₂ = u • Q₂ → π P = P →
        optimalAtePairing W u r (p ^ k) (Q₁ + Q₂) P = optimalAtePairing W u r (p ^ k) Q₁ P * optimalAtePairing W u r (p ^ k) Q₂ P) ∧
      (∀ Q P₁ P₂ : W.Point, r • Q = 0 → π Q = u • Q → π P₁ = P₁ → π P₂ = P₂ →
        optimalAtePairing W u r (p ^ k) Q (P₁ + P₂) = optimalAtePairing W u r (p ^ k) Q P₁ * optimalAtePairing W u r (p ^ k) Q P₂) ∧
      (Int.gcd m r = 1 → ∀ Q P : W.Point, r • Q = 0 → π Q = u • Q → π P = P →
        (optimalAtePairing W u r (p ^ k) Q P = 1 ↔ tatePairing W r (p ^ k) Q P = 1))) :=
  optimal_ate_pairing_bilinear_and_tate_relation_proof hk hr hr_dvd hcardK W₀ hΔ hcardE u hu huk hu1

end EcPairingsMiller

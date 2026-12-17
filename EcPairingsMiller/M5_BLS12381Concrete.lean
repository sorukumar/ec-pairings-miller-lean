/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M5.PrimeCert
public import EcPairingsMiller.M5.TowerField
public import EcPairingsMiller.M5.TransportAndAte

/-!
# Milestone M5: Concrete Kernel-Verified BLS12-381 `𝔽_{p¹²}` Optimal-Ate Evaluation

Proves Theorem 10 of `Challenge.lean` (`bls12381_concrete_optimal_ate_evaluation`) with exact
verbatim signature and pure kernel reduction:
- Primality of the 381-bit field modulus `bls12381_p` and 255-bit subgroup order `bls12381_r`,
  and embedding-degree divisibility `bls12381_r ∣ bls12381_p ^ 12 - 1`.
- Existence of the canonical tower field `𝔽_{p¹²} = 𝔽_p[α, v, w]` with `α² + 1 = 0`,
  `v³ = 1 + α`, `w² = v`.
- Universal evaluation over every field `K` carrying such roots `(α, v, w)`: exact subgroup
  orders `r • G₁ = 0` and `r • G₂ = 0`, exact 63-bit Miller loop output and accumulator point,
  exact HHT final exponentiation value `e`, exact inverse `e⁻¹ = optimalAtePairing ... G₂ G₁`,
  non-triviality `e ≠ 1`, `e ^ r = 1`, and bilinearity on `(G₂, 2 • G₁)` and `(2 • G₂, G₁)`.
-/

@[expose] public section

namespace EcPairingsMiller

/-- **Theorem 10 (M5).** Kernel-verified `BLS12-381` pairing on canonical `G₁`, `G₂`: `e = f ^ finalExp` is the ate pairing with loop length `|u|` (`py_ecc` convention), and `optimalAtePairing` at the negative seed `u = -0xd201000000010000` equals `e⁻¹ = towerEval α v (-w) bls12381_pairing_vec`. -/
theorem bls12381_concrete_optimal_ate_evaluation :
    Nat.Prime bls12381_p ∧ Nat.Prime bls12381_r ∧ bls12381_r ∣ bls12381_p ^ 12 - 1 ∧
    (∃ (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra (ZMod bls12381_p) K) (α v w : K),
      α ^ 2 + 1 = 0 ∧ v ^ 3 = 1 + α ∧ w ^ 2 = v) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod bls12381_p) K] (α v w : K),
      α ^ 2 + 1 = 0 → v ^ 3 = 1 + α → w ^ 2 = v →
      let ι : ℕ → K := fun n => algebraMap (ZMod bls12381_p) K (n : ZMod bls12381_p)
      let x₂ : K := (ι bls12381_G2x0 + ι bls12381_G2x1 * α) / w ^ 2
      let y₂ : K := (ι bls12381_G2y0 + ι bls12381_G2y1 * α) / w ^ 3
      ∃ (hG₁ : (bls12381Curve K).Nonsingular (ι bls12381_G1x) (ι bls12381_G1y)) (hG₂ : (bls12381Curve K).Nonsingular x₂ y₂),
        let G₁ : (bls12381Curve K).Point := .some _ _ hG₁; let G₂ : (bls12381Curve K).Point := .some _ _ hG₂
        let f := millerLoopExec (bls12381Curve K) bls12381_u_abs G₂ G₁; let e := f ^ bls12381_finalExp
        bls12381_r • G₁ = 0 ∧ bls12381_r • G₂ = 0 ∧
        (millerLoopAux (bls12381Curve K) G₂ G₁ bls12381_u_abs).2 = bls12381_u_abs • G₂ ∧
        f = towerEval α v w bls12381_miller_vec ∧ e = towerEval α v w bls12381_pairing_vec ∧
        e⁻¹ = towerEval α v (-w) bls12381_pairing_vec ∧
        optimalAtePairing (bls12381Curve K) (-(bls12381_u_abs : ℤ)) bls12381_r (bls12381_p ^ 12) G₂ G₁ =
          towerEval α v (-w) bls12381_pairing_vec ∧
        e ≠ 1 ∧ e ^ bls12381_r = 1 ∧
        (millerLoopExec (bls12381Curve K) bls12381_u_abs G₂ (2 • G₁)) ^ bls12381_finalExp = e ^ 2 ∧
        (millerLoopExec (bls12381Curve K) bls12381_u_abs (2 • G₂) G₁) ^ bls12381_finalExp = e ^ 2) :=
  ⟨M5.bls12381_p_prime, M5.bls12381_r_prime, M5.bls12381_r_dvd_p12_sub_one,
    ⟨M5.F12, inferInstance, inferInstance, inferInstance, M5.α₁₂, M5.v₁₂, M5.w₁₂,
      M5.α₁₂_sq_add_one, M5.v₁₂_cube, M5.w₁₂_sq⟩,
    fun K _ _ _ α v w hα hv hw => M5.bls12381_concrete_for_field K α v w hα hv hw⟩

end EcPairingsMiller

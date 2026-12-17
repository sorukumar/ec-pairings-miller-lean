/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1_Divisors
public import EcPairingsMiller.M2_WeilReciprocity
public import EcPairingsMiller.M3_WeilPairing
public import EcPairingsMiller.M4_MillerAndAte
public import EcPairingsMiller.M5_BLS12381Concrete

/-!
# Complete Machine-Checked Proofs for `ec-pairings-miller-lean`

Publicly exposes all ten frozen theorems from `Challenge.lean` across Milestones M1–M5 with
complete kernel-checked proofs containing no placeholders or unverified reductions, relying strictly
on standard foundations (`propext`, `Classical.choice`, `Quot.sound`):

- **M1 (`EcPairingsMiller.M1_Divisors`):**
  1. `EcPairingsMiller.coordinateRing_isDedekindDomain_and_principal_deg_zero`
  2. `EcPairingsMiller.line_and_vertical_divisor_group_law`
- **M2 (`EcPairingsMiller.M2_WeilReciprocity`):**
  3. `EcPairingsMiller.weil_reciprocity`
- **M3 (`EcPairingsMiller.M3_WeilPairing`):**
  4. `EcPairingsMiller.miller_function_divisor_existence`
  5. `EcPairingsMiller.weil_pairing_well_defined_bilinear_alternating`
  6. `EcPairingsMiller.weil_pairing_nondegenerate`
- **M4 (`EcPairingsMiller.M4_MillerAndAte`):**
  7. `EcPairingsMiller.executable_miller_loop_eq_divisor_function`
  8. `EcPairingsMiller.tate_pairing_well_defined_and_bilinear`
  9. `EcPairingsMiller.optimal_ate_pairing_bilinear_and_tate_relation`
- **M5 (`EcPairingsMiller.M5_BLS12381Concrete`):**
  10. `EcPairingsMiller.bls12381_concrete_optimal_ate_evaluation`
-/

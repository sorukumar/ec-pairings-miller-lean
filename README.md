# Complete Machine-Checked Elliptic Curve Pairings, Miller's Algorithm & Concrete BLS12-381 Evaluation

A complete, sorry-free **Lean 4 (`v4.35.0` + Mathlib)** formalization proving ten theorems across five milestones (`M1`–`M5`) from first principles over Mathlib's general affine Weierstrass curves (`WeierstrassCurve.Affine`, $W.\Delta \ne 0$): from the Dedekind domain structure of coordinate rings and all-characteristic tame-symbol Weil reciprocity, through canonical Miller functions, full Weil pairing non-degeneracy, executable binary Miller loops, reduced Tate–Lichtenbaum pairings, and signed Optimal-Ate pairings, down to a signed single-loop Ate theorem and a pure kernel-verified concrete evaluation of the **`BLS12-381`** Optimal-Ate pairing over $\mathbb{F}_{p^{12}}$ matching production reference vectors (`py_ecc` / IETF CFRG) with **zero `native_decide`**, **zero `sorry`**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes end-to-end machine-checked mathematical and algorithmic foundations for production pairing-based cryptographic libraries (`blst`, `arkworks`, `gnark`, `py_ecc`, Ethereum EIP-2537, Zcash, and Filecoin), anchored to Miller ([*J. Cryptology* 2004](https://doi.org/10.1007/s00145-004-0315-8)), Silverman ([GTM 106, 2009](https://doi.org/10.1007/978-0-387-09494-6)), Washington (2008), Frey–Rück ([*Math. Comp.* 1994](https://doi.org/10.1090/S0025-5718-1994-1218343-6)), Hess–Smart–Vercauteren ([*IEEE Trans. Inf. Theory* 2006](https://doi.org/10.1109/TIT.2006.881709)), Vercauteren ([*IEEE Trans. Inf. Theory* 2010](https://doi.org/10.1109/TIT.2009.2034881)), Barreto–Lynn–Scott ([SCN 2002](https://doi.org/10.1007/3-540-36413-7_19)), and Hayashida–Hayasaka–Teruya ([ePrint 2020/875](https://eprint.iacr.org/2020/875)).

- **Self-contained frozen theorem specification:** [`Challenge.lean`](Challenge.lean) (281 lines, 22.7 KiB, Mathlib-only imports, zero custom types)
- **Complete verified solution entrypoint:** [`Solution.lean`](Solution.lean) (publicly exposes all ten theorems across `EcPairingsMiller/M1`–`M5`)
- **Live executable `BLS12-381` $\mathbb{F}_{p^{12}}$ tower:** [`EcPairingsMiller/ExecutableBLS12381.lean`](EcPairingsMiller/ExecutableBLS12381.lean) (computable `[Field Fp12Exec]` for live `#eval`)
- **Full technical write-up:** [`PAPER.md`](PAPER.md)
- **Palomar metadata:** [`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json)

---

## Ten Theorems Across Five Milestones (`M1`–`M5`)

| # | Milestone | Lean Declaration (`EcPairingsMiller.*`) | Summary |
|---|---|---|---|
| 1 | `M1` | `coordinateRing_isDedekindDomain_and_principal_deg_zero` | `W.CoordinateRing` is a `DedekindDomain`; `ordAt` defines discrete valuations at each $K$-rational point (including infinity) with finite support (`principalDivisor` restricts the ordinary divisor to $K$-rational points, coinciding with it over `[IsAlgClosed K]`); over `[IsAlgClosed K]`, $\deg(\operatorname{div} f) = 0$ and $\operatorname{div} f = 0 \implies f \in K^\times$ (all characteristics). |
| 2 | `M1` | `line_and_vertical_divisor_group_law` | Exact principal divisors $\operatorname{div}(v_P) = [P] + [-P] - 2[0]$, $\operatorname{div}(\ell_{P,Q}) = [P] + [Q] + [-(P+Q)] - 3[0]$ ($P, Q \ne 0$), and $\operatorname{div}(g_{P,Q}) = [P] + [Q] - [P+Q] - [0]$ over any field $K$. |
| 3 | `M2` | `weil_reciprocity` | Genuine Weil Reciprocity $f(\operatorname{div} g) = g(\operatorname{div} f)$ for all nonzero $f, g$ with disjoint principal divisor supports, including evaluation at infinity ($0 = \infty$), over any `[IsAlgClosed K]` in all characteristics via the global tame-symbol product formula $\prod_P [f, g]_P = 1$. |
| 4 | `M3` | `miller_function_divisor_existence` | Canonical Miller functions satisfy $\operatorname{div}(f_{n, P}) = n[P] - [nP] - (n-1)[0]$ (reducing to $n[P] - n[0]$ when $nP = 0$) and the exact additive composition law $f_{a+b, P} = f_{a, P} \cdot f_{b, P} \cdot g_{aP, bP}$ over any field $K$. |
| 5 | `M3` | `weil_pairing_well_defined_bilinear_alternating` | Shift-independence, bilinearity in both arguments, alternation $e_n(P, P) = 1$, skew-symmetry $e_n(Q, P) = e_n(P, Q)^{-1}$, nonvanishing, and $e_n(P, Q)^n = 1$ over `[IsAlgClosed K]` ($\operatorname{char} K \nmid n$). |
| 6 | `M3` | `weil_pairing_nondegenerate` | Full non-degeneracy of the Weil pairing ($\forall Q \in E[n],\, e_n(P, Q) = 1 \implies P = 0$) in all characteristics via formal-group unramifiedness, an exact all-characteristic Bézout-discriminant pole-degree parallelogram law giving $|E[n]| = n^2$, Galois descent, and Abel–Jacobi. |
| 7 | `M4` | `executable_miller_loop_eq_divisor_function` | Exact algebraic equivalence between the computable binary double-and-add Miller loop `millerLoopExec W n P Q` (with accumulator `(millerLoopAux W P Q n).2 = n • P`) and abstract evaluation `evalAt W Q (millerFun W n P)` whenever $Q \ne 0$ avoids $\pm(k \cdot P)$ for $1 \le k \le n$. |
| 8 | `M4` | `tate_pairing_well_defined_and_bilinear` | For the shifted reduced Tate–Lichtenbaum pairing over finite fields ($8 < |E(K)|$), proves shift-independence, triviality on $n \cdot R$, bilinearity in both arguments (all valid for every $Q$, including $Q = 0$), and $n$-th root of unity, together with the direct unshifted formula $\langle P, Q \rangle_n = f_{n,P}(Q)^{(q-1)/n}$ whenever $Q \ne 0$ and $Q \ne P$. |
| 9 | `M4` | `optimal_ate_pairing_bilinear_and_tate_relation` | Signed single-loop Ate pairing (`millerFunInt W u Q` + final exponentiation, covering single-loop negative-seed curves such as `BLS12-381`): for any nonzero $u \in \mathbb{Z}$ with $r \mid u^k - 1$ and $\gcd(u - 1, r) = 1$, proves $e_{\mathrm{opt}}(Q, P)^r = 1$ and $e_{\mathrm{opt}}(Q, P)^c = \langle Q, P \rangle_r^m$ on $G_2 \times G_1$, bilinearity when $\gcd(c, r) = 1$, and $e_{\mathrm{opt}} = 1 \iff \langle Q, P \rangle_r = 1$ when $\gcd(c, r) = \gcd(m, r) = 1$. |
| 10 | `M5` | `bls12381_concrete_optimal_ate_evaluation` | Pure kernel-verified `BLS12-381` evaluation (zero `native_decide`): unconditional `Nat.Prime bls12381_p` (381-bit) and `Nat.Prime bls12381_r` (255-bit), $r \mid p^{12} - 1$, canonical $\mathbb{F}_{p^{12}} = \mathbb{F}_p[\alpha, v, w]$ tower existence, and universally across every field $K$ carrying roots $(\alpha, v, w)$: $r \cdot G_1 = 0$, $r \cdot G_2 = 0$, exact 63-bit Miller loop `f` and accumulator $|u| \cdot G_2$, exact HHT final exponentiation `e` (`py_ecc` $|u|$-loop convention), negative-seed `optimalAtePairing` at $u = -\text{0xd201000000010000}$ equal to $e^{-1} = \mathrm{towerEval}\ \alpha\ v\ (-w)\ \mathrm{bls12381\_pairing\_vec}$ (matching the IETF CFRG `draft-irtf-cfrg-pairing-friendly-curves-11` Appendix B `BLS12_381` vector), $e \ne 1$, $e^r = 1$, and concrete bilinearity on $(G_2, 2 G_1)$ and $(2 G_2, G_1)$. |

---

## Live `#eval` Demonstration: Executable `BLS12-381` Miller Loop + Final Exponentiation

Because [`EcPairingsMiller/ExecutableBLS12381.lean`](EcPairingsMiller/ExecutableBLS12381.lean) constructs a fully computable `[Field Fp12Exec]` realizing the canonical `BLS12-381` tower $\mathbb{F}_p[\alpha, v, w]$ with $O(\log e)$ binary exponentiation, the **exact** frozen specification's `millerLoopExec` and full 4,300-bit final exponentiation `^ bls12381_finalExp` run live inside Lean 4 via `#eval` and match the kernel-verified `bls12381_miller_vec` and `bls12381_pairing_vec` test vectors (`bls12381_pairing_vec` is the `py_ecc` value `e`; the IETF CFRG `draft-irtf-cfrg-pairing-friendly-curves-11` Appendix B `BLS12_381` vector equals its conjugate `e⁻¹ = towerEval α v (-w) bls12381_pairing_vec`):

```bash
lake env lean --stdin << 'EOF'
import EcPairingsMiller.ExecutableBLS12381
open EcPairingsMiller EcPairingsMiller.Executable

#eval
  let f := millerLoopExec (bls12381Curve Fp12Exec) bls12381_u_abs bls12381_G2_exec bls12381_G1_exec
  let e := f ^ bls12381_finalExp
  let e2G1 := (millerLoopExec (bls12381Curve Fp12Exec) bls12381_u_abs bls12381_G2_exec (2 • bls12381_G1_exec)) ^ bls12381_finalExp
  let e2G2 := (millerLoopExec (bls12381Curve Fp12Exec) bls12381_u_abs (2 • bls12381_G2_exec) bls12381_G1_exec) ^ bls12381_finalExp
  (f == towerEval α_exec v_exec w_exec bls12381_miller_vec,
   e == towerEval α_exec v_exec w_exec bls12381_pairing_vec,
   e⁻¹ == towerEval α_exec v_exec (-w_exec) bls12381_pairing_vec,
   e != 1,
   e ^ bls12381_r == 1,
   e2G1 == e ^ 2,
   e2G2 == e ^ 2)
EOF
```

Output (~11 s for all three full 381-bit `BLS12-381` Miller loops + final exponentiations):

```text
(true, true, true, true, true, true, true)
```

---

## Key Technical Highlights

1. **All-Characteristic Proof Architecture (Including $\operatorname{char} K = 2, 3$):**
   Every general theorem (`M1`–`M4`) works directly over Mathlib's general 5-coefficient affine Weierstrass equation $y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ with $W.\Delta \ne 0$, avoiding any short Weierstrass assumption. In particular, Weil reciprocity (Theorem 3) is proved via the global tame-symbol product formula $\prod_P [f, g]_P = 1$ using the general-characteristic coordinate-ring negation involution, and $|E[n]| = n^2$ (for Weil non-degeneracy, Theorem 6) is proved via an explicit universal $\mathbb{Z}[a_1, a_2, a_3, a_4, a_6, r]$ Bézout identity $U(r)\Psi_2^2(r) + V(r)\Phi_2(r) = W.\Delta$ establishing the exact pole-degree parallelogram law.
2. **Exact Bridge Between Abstract Divisors and Computable Pairing Loops:**
   Theorem 7 proves that the computable binary double-and-add Miller loop `millerLoopExec` agrees identically with the abstract function-field evaluation `evalAt W Q (millerFun W n P)`. Theorem 9 formalizes a signed single-loop Ate pairing (`millerFunInt W u Q` followed by final exponentiation for $u \in \mathbb{Z} \setminus \{0\}$) and proves $e_{\mathrm{opt}}(Q, P)^c = \langle Q, P \rangle_r^m$, directly covering the single-loop `BLS12-381` Optimal-Ate specialization ($u = -\text{0xd201000000010000}$).
3. **Pure Kernel-Verified `BLS12-381` Evaluation (Zero `native_decide`, Universal in $K$):**
   Theorem 10 certifies every arithmetic fact inside Lean's trusted kernel using logarithmic-depth balanced binary `Chain` certificates: `Nat.Prime bls12381_r` (Pocklington), `Nat.Prime bls12381_p` (136-step affine CM scalar-multiplication certificate + $|E(\mathbb{Z}/q\mathbb{Z})| \le 2q + 1$), existence of an $\mathbb{F}_p$-extension field containing the canonical $\mathbb{F}_{p^{12}} = \mathbb{F}_p[\alpha, v, w]$ tower roots (with supporting irreducibility proved in `M5/TowerField.lean`: $X^2 + 1$ via $-1$ nonsquare in $\mathbb{F}_p$ from odd $(p-1)/2$ and Fermat, then $X^3 - (1 + \alpha_0)$ and $X^2 - v_0$ via $c_2 = 2^{(p-1)/6} \bmod p$), exact 63-bit Miller loop (`bls12381_miller_vec`), exact Hayashida–Hayasaka–Teruya final exponentiation (`bls12381_pairing_vec`), exact reconciliation between the `|u|`-loop `py_ecc` convention (`e = towerEval α v w bls12381_pairing_vec`) and the negative-seed `optimalAtePairing` (`e⁻¹ = towerEval α v (-w) bls12381_pairing_vec`, which equals the IETF CFRG `draft-irtf-cfrg-pairing-friendly-curves-11` Appendix B `BLS12_381` vector), and functorial transport from the canonical `AdjoinRoot` tower `F12` to **every** field `K` carrying roots $(\alpha, v, w)$.

---

## Scope & Transparent Boundaries

- **Machine-checked inside Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):** All ten frozen theorems in [`Challenge.lean`](Challenge.lean), including unconditional kernel-checked primality of both `bls12381_p` (381-bit) and `bls12381_r` (255-bit), all-characteristic divisor/reciprocity/Weil/Miller/Tate/Optimal-Ate theory, concrete `BLS12-381` pairing evaluation and bilinearity, and the computable `[Field Fp12Exec]` tower in `ExecutableBLS12381.lean`.
- **Outside scope (explicitly scoped in hypotheses or prose):** General Galois-cohomological non-degeneracy of the reduced Tate pairing over arbitrary finite fields (Theorem 9 proves exact equivalence $e_{\mathrm{opt}} = 1 \iff \langle Q, P \rangle_r = 1$ when $\gcd(c, r) = \gcd(m, r) = 1$, and Theorem 10 proves concrete non-triviality $e \ne 1$ on `BLS12-381` $(G_2, G_1)$ directly), curve point-count identities $\#E(\mathbb{F}_p) = h_1 r$ and $\#E'(\mathbb{F}_{p^2}) = h_2 r$, and constant-time / side-channel hardware hardening.

---

## Repository Layout

```text
Challenge.lean                                  # Frozen 10-theorem specification (281 lines, Mathlib-only)
Solution.lean                                   # Complete sorry-free public exports matching Challenge.lean
EcPairingsMiller/
  Defs.lean                                     # Exact mirror of Challenge.lean definitions (164 lines)
  M1_Divisors.lean + M1/*.lean                  # Theorems 1–2: Dedekind, valuations, deg-0, line divisors (1,868 lines)
  M2_WeilReciprocity.lean + M2/*.lean           # Theorem 3: evalAt, tame symbols, norm reciprocity (3,154 lines)
  M3_WeilPairing.lean + M3/*.lean               # Theorems 4–6: Miller divisors, Weil pairing, |E[n]|=n², descent (6,240 lines)
  M4_MillerAndAte.lean + M4/*.lean              # Theorems 7–9: millerLoopExec, Tate, signed Optimal-Ate (2,123 lines)
  M5_BLS12381Concrete.lean + M5/*.lean          # Theorem 10: kernel-verified BLS12-381 evaluation & transport (3,881 lines)
  ExecutableBLS12381.lean                       # Computable [Field Fp12Exec] for live #eval (523 lines)
comparator.json                                 # Multi-kernel Palomar Comparator configuration
formalization.yaml                              # Palomar v0.4 registry metadata
PAPER.md                                        # Complete technical paper write-up
CITATION.cff / .zenodo.json                     # Citation and archival metadata
```

---

## Reproducing the Verification

Requires Lean 4 `v4.35.0` (see [`lean-toolchain`](lean-toolchain)):

```bash
# 1. Build all targets (Challenge, Solution, EcPairingsMiller including ExecutableBLS12381) with warnings as errors
lake build --wfail

# 2. Verify axioms on all ten compared declarations (strictly [propext, Classical.choice, Quot.sound])
lake env lean --stdin << 'EOF'
import Solution
#print axioms EcPairingsMiller.coordinateRing_isDedekindDomain_and_principal_deg_zero
#print axioms EcPairingsMiller.line_and_vertical_divisor_group_law
#print axioms EcPairingsMiller.weil_reciprocity
#print axioms EcPairingsMiller.miller_function_divisor_existence
#print axioms EcPairingsMiller.weil_pairing_well_defined_bilinear_alternating
#print axioms EcPairingsMiller.weil_pairing_nondegenerate
#print axioms EcPairingsMiller.executable_miller_loop_eq_divisor_function
#print axioms EcPairingsMiller.tate_pairing_well_defined_and_bilinear
#print axioms EcPairingsMiller.optimal_ate_pairing_bilinear_and_tate_relation
#print axioms EcPairingsMiller.bls12381_concrete_optimal_ate_evaluation
EOF

# 3. Run multi-kernel Comparator locally (separate from any Palomar Registry sandboxed run)
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Locally, all targets built with `lake build --wfail` (0 errors, 0 warnings), all ten compared declarations depended strictly on `[propext, Classical.choice, Quot.sound]`, and `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` passed across all six independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and `Lean default`: `Your solution is okay!`).

---

## Methodology & Verification

Problem formulation, five-milestone architecture, frozen theorem specification, literature and convention alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, engineer balanced logarithmic-depth kernel certificate chains, and cross-check edge cases. All ten compared theorems are machine-checked in Lean 4 with zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --paranoid` (distinct from any Palomar Registry sandboxed verification).

---

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).

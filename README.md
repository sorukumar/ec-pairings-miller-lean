# Weil Reciprocity and Elliptic-Curve Pairings in Lean 4, with a Kernel-Checked BLS12-381 Evaluation

A **Lean 4 (`v4.35.0` + Mathlib)** formalization proving ten theorems across five milestones (`M1`–`M5`) over Mathlib's general affine Weierstrass curves (`WeierstrassCurve.Affine`, $W.\Delta \ne 0$): from the Dedekind domain structure of coordinate rings and all-characteristic tame-symbol Weil reciprocity, through canonical Miller functions, full Weil pairing non-degeneracy, executable binary Miller loops, reduced Tate–Lichtenbaum pairings, and signed Optimal-Ate pairings, and an evaluation of the **`BLS12-381`** optimal ate pairing over $\mathbb{F}_{p^{12}}$, checked by Lean's kernel without `native_decide`, that matches `py_ecc` and the IETF CFRG test vector.

The proofs are in 33 modules with 17,989 lines (`EcPairingsMiller/` and `Solution.lean`), which contain no `sorry`, `admit` or `native_decide`. `Challenge.lean` (281 lines) is a specification only: it states the ten theorems with `sorry` as proof, and `lakefile.toml` switches off the `sorry` warning for that file alone. The theorems depend on the axioms `propext`, `Classical.choice` and `Quot.sound`. The kernel evaluates `ℕ` arithmetic with GMP, and Theorem 10 relies on this.

The curve `BLS12-381` is used, among others, by Ethereum's execution-layer precompiles (EIP-2537), Zcash and Filecoin. The theorems concern the mathematical functions, not the code of any production library. The sources are Miller ([*J. Cryptology* 2004](https://doi.org/10.1007/s00145-004-0315-8)), Silverman ([GTM 106, 2009](https://doi.org/10.1007/978-0-387-09494-6)), Washington (2008), Frey–Rück ([*Math. Comp.* 1994](https://doi.org/10.1090/S0025-5718-1994-1218343-6)), Hess–Smart–Vercauteren ([*IEEE Trans. Inf. Theory* 2006](https://doi.org/10.1109/TIT.2006.881709)), Vercauteren ([*IEEE Trans. Inf. Theory* 2010](https://doi.org/10.1109/TIT.2009.2034881)), Barreto–Lynn–Scott ([SCN 2002](https://doi.org/10.1007/3-540-36413-7_19)), and Hayashida–Hayasaka–Teruya ([ePrint 2020/875](https://eprint.iacr.org/2020/875)).

- **Frozen theorem specification:** [`Challenge.lean`](Challenge.lean) (281 lines, imports only Mathlib, ten statements with `sorry` in place of proofs)
- **Proofs:** [`Solution.lean`](Solution.lean) (exposes all ten theorems across `EcPairingsMiller/M1`–`M5`)
- **Live executable `BLS12-381` $\mathbb{F}_{p^{12}}$ tower:** [`EcPairingsMiller/ExecutableBLS12381.lean`](EcPairingsMiller/ExecutableBLS12381.lean) (computable `[Field Fp12Exec]` for live `#eval`)
- **Paper:** [`paper/main.tex`](paper/main.tex), with benchmark data in [`paper/data/benchmarks.json`](paper/data/benchmarks.json); a shorter technical write-up is in [`PAPER.md`](PAPER.md)
- **Palomar metadata:** [`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json)
- **Archival records:** Zenodo DOI [`10.5281/zenodo.25608632`](https://doi.org/10.5281/zenodo.25608632) · Palomar Registry [`PALOMAR-2026-12-24-000194`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000194&version=1) · Hexagon [`hexagon:2612.07280`](https://hexagonmath.org/2612.07280v1)

---

## Ten Theorems Across Five Milestones (`M1`–`M5`)

| # | Milestone | Lean Declaration (`EcPairingsMiller.*`) | Summary |
|---|---|---|---|
| 1 | `M1` | `coordinateRing_isDedekindDomain_and_principal_deg_zero` | `W.CoordinateRing` is a `DedekindDomain`; `ordAt` defines discrete valuations at each $K$-rational point (including infinity) with finite support (`principalDivisor` restricts the ordinary divisor to $K$-rational points, coinciding with it over `[IsAlgClosed K]`); over `[IsAlgClosed K]`, $\deg(\operatorname{div} f) = 0$ and $\operatorname{div} f = 0 \implies f \in K^\times$ (all characteristics). |
| 2 | `M1` | `line_and_vertical_divisor_group_law` | Exact principal divisors $\operatorname{div}(v_P) = [P] + [-P] - 2[0]$, $\operatorname{div}(\ell_{P,Q}) = [P] + [Q] + [-(P+Q)] - 3[0]$ ($P, Q \ne 0$), and $\operatorname{div}(g_{P,Q}) = [P] + [Q] - [P+Q] - [0]$ over any field $K$. |
| 3 | `M2` | `weil_reciprocity` | Weil reciprocity $f(\operatorname{div} g) = g(\operatorname{div} f)$ for all nonzero $f, g$ with disjoint principal divisor supports, including evaluation at infinity ($0 = \infty$), over any `[IsAlgClosed K]` in all characteristics via the global tame-symbol product formula $\prod_P [f, g]_P = 1$. |
| 4 | `M3` | `miller_function_divisor_existence` | Canonical Miller functions satisfy $\operatorname{div}(f_{n, P}) = n[P] - [nP] - (n-1)[0]$ (reducing to $n[P] - n[0]$ when $nP = 0$) and the exact additive composition law $f_{a+b, P} = f_{a, P} \cdot f_{b, P} \cdot g_{aP, bP}$ over any field $K$. |
| 5 | `M3` | `weil_pairing_well_defined_bilinear_alternating` | Shift-independence, bilinearity in both arguments, alternation $e_n(P, P) = 1$, skew-symmetry $e_n(Q, P) = e_n(P, Q)^{-1}$, nonvanishing, and $e_n(P, Q)^n = 1$ over `[IsAlgClosed K]` ($\operatorname{char} K \nmid n$). |
| 6 | `M3` | `weil_pairing_nondegenerate` | Full non-degeneracy of the Weil pairing ($\forall Q \in E[n],\, e_n(P, Q) = 1 \implies P = 0$) in all characteristics via formal-group unramifiedness, an exact all-characteristic Bézout-discriminant pole-degree parallelogram law giving $|E[n]| = n^2$, Galois descent, and Abel–Jacobi. |
| 7 | `M4` | `executable_miller_loop_eq_divisor_function` | Exact algebraic equivalence between the computable binary double-and-add Miller loop `millerLoopExec W n P Q` (with accumulator `(millerLoopAux W P Q n).2 = n • P`) and abstract evaluation `evalAt W Q (millerFun W n P)` whenever $Q \ne 0$ avoids $\pm(k \cdot P)$ for $1 \le k \le n$. |
| 8 | `M4` | `tate_pairing_well_defined_and_bilinear` | For the shifted reduced Tate–Lichtenbaum pairing over finite fields ($8 < |E(K)|$), proves shift-independence, triviality on $n \cdot R$, bilinearity in both arguments (all valid for every $Q$, including $Q = 0$), and $n$-th root of unity, together with the direct unshifted formula $\langle P, Q \rangle_n = f_{n,P}(Q)^{(q-1)/n}$ whenever $Q \ne 0$ and $Q \ne P$. |
| 9 | `M4` | `optimal_ate_pairing_bilinear_and_tate_relation` | Signed single-loop Ate pairing (`millerFunInt W u Q` + final exponentiation, covering single-loop negative-seed curves such as `BLS12-381`): for any nonzero $u \in \mathbb{Z}$ with $r \mid u^k - 1$ and $\gcd(u - 1, r) = 1$, proves $e_{\mathrm{opt}}(Q, P)^r = 1$ and $e_{\mathrm{opt}}(Q, P)^c = \langle Q, P \rangle_r^m$ on $G_2 \times G_1$, bilinearity when $\gcd(c, r) = 1$, and $e_{\mathrm{opt}} = 1 \iff \langle Q, P \rangle_r = 1$ when $\gcd(c, r) = \gcd(m, r) = 1$. |
| 10 | `M5` | `bls12381_concrete_optimal_ate_evaluation` | Kernel-checked `BLS12-381` evaluation (no `native_decide`): unconditional `Nat.Prime bls12381_p` (381-bit) and `Nat.Prime bls12381_r` (255-bit), $r \mid p^{12} - 1$, canonical $\mathbb{F}_{p^{12}} = \mathbb{F}_p[\alpha, v, w]$ tower existence, and universally across every field $K$ carrying roots $(\alpha, v, w)$: $r \cdot G_1 = 0$, $r \cdot G_2 = 0$, exact 63-bit Miller loop `f` and accumulator $|u| \cdot G_2$, exact HHT final exponentiation `e` (`py_ecc` $|u|$-loop convention), negative-seed `optimalAtePairing` at $u = -\text{0xd201000000010000}$ equal to $e^{-1} = \mathrm{towerEval}\ \alpha\ v\ (-w)\ \mathrm{bls12381\_pairing\_vec}$ (matching the IETF CFRG `draft-irtf-cfrg-pairing-friendly-curves-11` Appendix B `BLS12_381` vector), $e \ne 1$, $e^r = 1$, and concrete bilinearity on $(G_2, 2 G_1)$ and $(2 G_2, G_1)$. |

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

Output (about 5.7 s for one pairing and 10.7 s for all three, of which 3.2 s is loading the library; median of three runs on an Intel Xeon W-2135 at 3.70 GHz):

```text
(true, true, true, true, true, true, true)
```

---

## Key Technical Highlights

1. **All-Characteristic Proof Architecture (Including $\operatorname{char} K = 2, 3$):**
   Every general theorem (`M1`–`M4`) works directly over Mathlib's general 5-coefficient affine Weierstrass equation $y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ with $W.\Delta \ne 0$, avoiding any short Weierstrass assumption. In particular, Weil reciprocity (Theorem 3) is proved via the global tame-symbol product formula $\prod_P [f, g]_P = 1$ using the general-characteristic coordinate-ring negation involution, and $|E[n]| = n^2$ (for Weil non-degeneracy, Theorem 6) is proved via a Bézout identity $U(r)\Psi_2^2(r) + V(r)\Phi_2(r) = W.\Delta$ in $\mathbb{Z}[a_1, a_2, a_3, a_4, a_6, r]$ and a parallelogram law for pole degrees. The formulas for $x(A+B) + x(A-B)$ and $x(A+B)\,x(A-B)$ and the Bézout identity are classical (Silverman, *AEC*, VIII.4) and were formalized before in Mathlib by Michael Stoll (`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean`), who uses them for the approximate parallelogram law of heights. The step from a parallelogram law to a quadratic degree follows Manin's proof of the Hasse bound (see Chahal–Soomro–Top 2014). The contribution here is the exact law for pole degrees, where the local error terms cancel because $\deg \operatorname{div} = 0$, and its use to obtain $|E[n]| = n^2$ without general division polynomials.
2. **Exact Bridge Between Abstract Divisors and Computable Pairing Loops:**
   Theorem 7 proves that the computable binary double-and-add Miller loop `millerLoopExec` agrees identically with the abstract function-field evaluation `evalAt W Q (millerFun W n P)`. Theorem 9 formalizes a signed single-loop Ate pairing (`millerFunInt W u Q` followed by final exponentiation for $u \in \mathbb{Z} \setminus \{0\}$) and proves $e_{\mathrm{opt}}(Q, P)^c = \langle Q, P \rangle_r^m$, directly covering the single-loop `BLS12-381` Optimal-Ate specialization ($u = -\text{0xd201000000010000}$).
3. **Kernel-Checked `BLS12-381` Evaluation (no `native_decide`, for every such $K$):**
   Theorem 10 certifies every arithmetic fact inside Lean's kernel: `Nat.Prime bls12381_r` (Pocklington), `Nat.Prime bls12381_p` (136-step affine CM scalar-multiplication certificate + $|E(\mathbb{Z}/q\mathbb{Z})| \le 2q + 1$), existence of an $\mathbb{F}_p$-extension field containing the canonical $\mathbb{F}_{p^{12}} = \mathbb{F}_p[\alpha, v, w]$ tower roots (with supporting irreducibility proved in `M5/TowerField.lean`: $X^2 + 1$ via $-1$ nonsquare in $\mathbb{F}_p$ from odd $(p-1)/2$ and Fermat, then $X^3 - (1 + \alpha_0)$ and $X^2 - v_0$ via $\zeta_6 = 2^{(p-1)/6} \bmod p$ (`bls12381_c2`)), exact 63-bit Miller loop (`bls12381_miller_vec`), exact Hayashida–Hayasaka–Teruya final exponentiation (`bls12381_pairing_vec`), exact reconciliation between the `|u|`-loop `py_ecc` convention (`e = towerEval α v w bls12381_pairing_vec`) and the negative-seed `optimalAtePairing` (`e⁻¹ = towerEval α v (-w) bls12381_pairing_vec`, which equals the IETF CFRG `draft-irtf-cfrg-pairing-friendly-curves-11` Appendix B `BLS12_381` vector), and functorial transport from the canonical `AdjoinRoot` tower `F12` to **every** field `K` carrying roots $(\alpha, v, w)$.
4. **What the certificates are worth:**
   The checkers read long computations from a binary tree `Chain Step State` that stores intermediate states. We chose balanced trees because we expected sequential evaluation in the kernel to fail. Measurements reported in the paper (`paper/main.tex`, Section 10) do not support this: at the sizes used here the shape of the tree makes no measurable difference, and for exponentiation evaluating directly, with nothing stored, is faster. Storing modular inverses does pay off, in the Miller loop and in the scalar multiplications on $E(\mathbb{F}_p)$. The arithmetic is modular arithmetic on `ℕ` written so that truncated subtraction never underflows; only the step checker for $E(\mathbb{F}_p)$ avoids subtraction altogether.

---

## Related Work

[EthLib](https://github.com/ethereum/EthLib) (Lean 4) proved earlier, in pull requests merged in November 2026, that the `BLS12-381` and `alt_bn128` pairings used by Ethereum are bilinear for all scalars and non-degenerate, using Weil reciprocity for quotients of products of lines on any Weierstrass curve over any field; it also proves that $p$ and $r$ are prime. For `BLS12-381` its bilinearity statement is stronger than Theorem 10, which contains two instances. (Theorem 9 with the conditions checked in the proof of Theorem 10 gives bilinearity on all of $G_2 \times G_1$; the paper states this as a corollary, but it is not one of the ten Lean theorems.) What this repository adds is the general theory: the Dedekind property of the coordinate ring, reciprocity for arbitrary functions, the Weil pairing with non-degeneracy, $|E[n]| = n^2$, and the relation between the signed single-loop ate pairing and the Tate pairing for general curves over $\mathbb{F}_p$.

---

## Scope & Transparent Boundaries

- **Machine-checked inside Lean 4:** All ten theorems stated in [`Challenge.lean`](Challenge.lean), including unconditional kernel-checked primality of both `bls12381_p` (381-bit) and `bls12381_r` (255-bit), all-characteristic divisor/reciprocity/Weil/Miller/Tate/Optimal-Ate theory, concrete `BLS12-381` pairing evaluation and bilinearity, and the computable `[Field Fp12Exec]` tower in `ExecutableBLS12381.lean`.
- **Outside scope (explicitly scoped in hypotheses or prose):** General Galois-cohomological non-degeneracy of the reduced Tate pairing over arbitrary finite fields (Theorem 9 proves exact equivalence $e_{\mathrm{opt}} = 1 \iff \langle Q, P \rangle_r = 1$ when $\gcd(c, r) = \gcd(m, r) = 1$, and Theorem 10 proves concrete non-triviality $e \ne 1$ on `BLS12-381` $(G_2, G_1)$ directly), curve point-count identities $\#E(\mathbb{F}_p) = h_1 r$ and $\#E'(\mathbb{F}_{p^2}) = h_2 r$, and constant-time / side-channel hardware hardening.

---

## Repository Layout

```text
Challenge.lean                                  # Statements of the ten theorems, proofs left as `sorry` (281 lines)
Solution.lean                                   # Proved exports matching Challenge.lean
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
PAPER.md                                        # Technical write-up
paper/                                          # LaTeX paper; tables and figure are generated by paper/scripts/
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

Locally, `lake build --wfail` succeeds, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the ten theorems. `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` accepts the ten theorems and the roughly 32,400 declarations they depend on with six checkers (the Lean kernel in default mode, `leanchecker --paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`). This does not cover `ExecutableBLS12381.lean`. The sandbox was switched off, and the comparator prints a warning to that effect, so readers who do not trust the files should repeat the run with the sandbox on. It is distinct from any Palomar Registry sandboxed verification.

---

## Methodology

Saurabh Kumar formulated the problem, set the architecture, reviewed the formal statements, and takes responsibility for the content. AI agents (Gemini and Claude) played a substantial role: working from this plan, they drafted the file of formal statements and most of the Lean 4 proofs, generated the arithmetic certificates, ran the benchmarks, and helped to write and revise the text. Every theorem is checked by the Lean kernel.

---

## License

Apache License 2.0 — see [`LICENSE`](LICENSE).

# Complete Machine-Checked Elliptic Curve Pairings, Miller's Algorithm, and Concrete BLS12-381 Evaluation

**Author:** Saurabh Kumar ([ORCID: 0009-0004-7944-3492](https://orcid.org/0009-0004-7944-3492))  
**Formalization:** Lean 4 (`v4.35.0` + Mathlib), [`Challenge.lean`](Challenge.lean) & [`Solution.lean`](Solution.lean)  
**Repository:** `sorukumar/ec-pairings-miller-lean`

---

## Abstract

Bilinear pairings on elliptic curves — the Weil, Tate–Lichtenbaum, and Optimal-Ate pairings evaluated via Miller's algorithm — underpin modern cryptographic protocols including BLS aggregate signatures (Ethereum consensus / EIP-2537), zk-SNARKs (Groth16, PLONK, KZG polynomial commitments), identity-based encryption, and threshold signatures. In this work, we integrate divisor theory on Mathlib's general affine Weierstrass curves with executable binary Miller loops, pairing bilinearity and non-degeneracy theorems, and kernel-checked concrete 381-bit `BLS12-381` pairing evaluation over $\mathbb{F}_{p^{12}}$ within a single self-contained Lean 4 / Mathlib development.

We present a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization (~17,950 lines across 32 `EcPairingsMiller` modules, plus `Challenge.lean` and `Solution.lean`) proving ten frozen theorems across five milestones (`M1`–`M5`) directly on Mathlib's general 5-coefficient affine Weierstrass model `WeierstrassCurve.Affine` ($W.\Delta \ne 0$), relying strictly on standard foundations (`propext`, `Classical.choice`, `Quot.sound`) with **zero `native_decide`**:

1. **Divisor Theory (`M1`, Theorems 1–2):** Dedekind domain structure of `W.CoordinateRing`, discrete valuations `ordAt` at all affine points and infinity with finite support, degree-zero principal divisors and trivial-divisor constancy over algebraically closed fields, and exact principal divisor formulas for vertical, line, and chord-and-tangent functions — uniformly across all characteristics (including $\operatorname{char} K = 2, 3$).
2. **All-Characteristic Weil Reciprocity (`M2`, Theorem 3):** Genuine Weil reciprocity $f(\operatorname{div} g) = g(\operatorname{div} f)$ including evaluation at infinity ($0 = \infty$), proved via the global tame-symbol product formula $\prod_{P \in W} [f, g]_P = 1$, coordinate-ring negation involution, exact fiber-norm multiplicity, and Steinberg subtraction reduction.
3. **Canonical Miller Functions & Full Weil Pairing Theory (`M3`, Theorems 4–6):** Exact principal divisors and additive composition law for canonical Miller functions; shift-independence, bilinearity, alternation, skew-symmetry, nonvanishing, and $n$-th root of unity property of `weilPairing`; and full non-degeneracy ($\operatorname{char} K \nmid n$) in all characteristics via formal-group unramifiedness, an explicit universal $\mathbb{Z}[a_1, a_2, a_3, a_4, a_6, r]$ Bézout-discriminant pole-degree parallelogram law establishing $|E[n]| = n^2$, Galois descent under translation automorphisms, and Abel–Jacobi on `W.Point`.
4. **Executable Miller Loop, Tate Pairing & Signed Optimal-Ate Pairing (`M4`, Theorems 7–9):** Exact algebraic equivalence between the computable binary double-and-add loop `millerLoopExec` and abstract function-field evaluation `evalAt W Q (millerFun W n P)`; shift-independence, bilinearity, triviality on $n E(K)$, and unshifted formula for the reduced Tate–Lichtenbaum pairing over finite fields; and the signed single-loop Ate power identity $e_{\mathrm{opt}}(Q, P)^c = \langle Q, P \rangle_r^m$ (a single signed Miller function `millerFunInt W u Q` followed by final exponentiation, without quantifying over general multi-term Frobenius combinations or optimal loop-length criteria) for arbitrary nonzero $u \in \mathbb{Z}$ — covering single-loop negative-seed curves such as `BLS12-381` — with bilinearity and non-degeneracy equivalence on $G_2 \times G_1$.
5. **Pure Kernel-Verified Concrete `BLS12-381` Evaluation & Live `#eval` (`M5`, Theorem 10):** Unconditional kernel-checked primality of both the 381-bit field modulus `bls12381_p` and 255-bit subgroup order `bls12381_r`, embedding-degree divisibility $r \mid p^{12} - 1$, existence of an $\mathbb{F}_p$-extension field containing the canonical $\mathbb{F}_{p^{12}} = \mathbb{F}_p[\alpha, v, w]$ tower roots (with supporting irreducibility of the three tower polynomials proved in `EcPairingsMiller/M5/TowerField.lean`), balanced logarithmic-depth certificate chains certifying the 63-bit Miller loop (`bls12381_miller_vec`) and Hayashida–Hayasaka–Teruya final exponentiation (`bls12381_pairing_vec`), exact reconciliation of the positive-loop `py_ecc` value $e$ and the negative-seed `optimalAtePairing` value $e^{-1}$, concrete non-triviality $e \ne 1$, $e^r = 1$, concrete bilinearity on $(G_2, 2 G_1)$ and $(2 G_2, G_1)$, and functorial transport across **every** field $K$ carrying roots $(\alpha, v, w)$, complemented by a computable `[Field Fp12Exec]` tower executing `millerLoopExec` and `^ bls12381_finalExp` live via `#eval`.

---

## 1. Specification Architecture (`Challenge.lean`)

All ten theorem statements live in the frozen, Mathlib-only file [`Challenge.lean`](Challenge.lean) (281 lines, zero custom data structures beyond Mathlib's `WeierstrassCurve.Affine`). For any smooth affine Weierstrass curve $W : y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ over a field $K$ ($W.\Delta \ne 0$):

- **Valuations and divisors:** `ordCoord` assigns $-\deg(\operatorname{Nm}_{K(W)/K(X)}(r))$ at infinity (`Point.zero`) and `multiplicity (XYIdeal W x (C y)) (span {r})` at affine nonsingular points; `ordAt` extends this to `W.FunctionField`, defining `principalDivisor W f : W.Point →₀ ℤ` and `divDegree`.
- **Evaluation including infinity:** `evalCoord` evaluates coordinate-ring elements via `quotientXYIdealEquiv`, `lcInf` extracts the leading weight-degree coefficient at infinity ($2 \deg p$ vs $2 \deg q + 3$), `evalAt` evaluates rational functions uniformly at both affine points and infinity, and `evalDiv W f D = ∏_P (evalAt W P f)^{D(P)}`.
- **Canonical Miller functions and pairings:** `vertFun`, `lineFun`, and `chordTangentFun` build the canonical Miller functions `millerFun W n P` for $n \in \mathbb{N}$ and signed `millerFunInt W u P` for $u \in \mathbb{Z}$ (with `millerFunInt W (-m) P = (millerFun W m P * vertFun W (m • P))⁻¹`), from which `weilPairing`, `tatePairing`, and `optimalAtePairing` are defined explicitly.
- **Computable binary Miller loop:** `vertEvalExec`, `lineEvalExec`, `chordTangentEvalExec`, `millerLoopAux`, and `millerLoopExec` implement standard binary double-and-add evaluation purely computably over any `[Field K] [DecidableEq K]`.

---

## 2. Milestone M1: Coordinate Ring, Valuations & Line Divisors (Theorems 1–2)

### 2.1 Dedekind Domain & Degree-Zero Principal Divisors (`coordinateRing_isDedekindDomain_and_principal_deg_zero`)

Working in `EcPairingsMiller/M1/{Dedekind,Valuations,PrincipalDivisors}.lean`, we prove over **any** field $K$ and smooth affine Weierstrass curve $W$ ($W.\Delta \ne 0$):

1. `W.CoordinateRing` is a `DedekindDomain` (dimension $\le 1$, Noetherian, integrally closed domain in all characteristics including $\operatorname{char} K = 2, 3$). Over an algebraically closed field $L$, every nonzero prime ideal is of the form `XYIdeal W_L x (C y)` for a nonsingular point $(x, y)$ and localizes to a discrete valuation ring (`isDedekindDomain_of_isAlgClosed`). To prove integral closedness over an **arbitrary** field $K$, we base-change $W$ to $L = \mathrm{AlgebraicClosure}(K)$, lift an integral element $\alpha = a / s \in K(W)$ to an element $b \in W_L.\mathrm{CoordinateRing}$, clear the denominator $s$ via its norm $d = \operatorname{Nm}_{K[X]}(s) \in K[X]$ using the conjugate $s'$ ($s \cdot s' = d$), and descend $d$-divisibility of both $K[X]$-basis coefficients $(p_0, q_0)$ of $a \cdot s'$ (`dvd_of_map_dvd`) so that $\alpha \in W.\mathrm{CoordinateRing}$.
2. `ordAt W P` is a discrete valuation at every $P \in W.\text{Point}$ (including $P = 0$), independent of fraction representation $f = a/b$, with finite support for every $f \in W.\text{FunctionField}^\times$, making `principalDivisor W` a homomorphism $W.\text{FunctionField}^\times \to^+ (W.\text{Point} \to_0 \mathbb{Z})$.
3. Over `[IsAlgClosed K]`, every height-one prime ideal of `W.CoordinateRing` has the form `XYIdeal W x (C y)` for a unique affine point $(x, y)$, yielding a bijection $\{P \in W.\text{Point} \mid P \ne 0\} \simeq \text{HeightOneSpectrum } W.\text{CoordinateRing}$ and $\dim_K(W.\text{CoordinateRing} / \mathfrak{m}_P^e) = e$. For the degree-zero theorem, applying the Chinese Remainder isomorphism $W.\mathrm{CoordinateRing} / (r) \simeq \prod_{v \in S} W.\mathrm{CoordinateRing} / v.\mathrm{maxPowDividing}(r)$ gives $\deg(\operatorname{Nm}_{K[X]}(r)) = \dim_K(W.\mathrm{CoordinateRing} / (r)) = \sum_{P \ne 0} \operatorname{ord}_P(r) = -\operatorname{ord}_0(r)$, hence $\deg(\operatorname{div} f) = 0$. For constancy (`div f = 0 → f ∈ Kˣ`), regularity at all affine height-one primes (`mem_integers_of_valuation_le_one`) places $f = r \in W.\mathrm{CoordinateRing}$, and $0 \le \operatorname{ord}_0(r) = -\deg(\operatorname{Nm}_{K[X]}(r))$ forces $2\deg p \le 0$ and $2\deg q + 3 \le 0$ in `r = p + q Y`, leaving $q = 0$ and $\deg p = 0$, so $f \in K^\times$.

### 2.2 Exact Line, Vertical & Chord-and-Tangent Divisors (`line_and_vertical_divisor_group_law`)

In `EcPairingsMiller/M1/LineDivisors.lean`, over **any** field $K$ with `[DecidableEq K]` and $W.\Delta \ne 0$, we establish exact principal divisors for all $P, Q \in W.\text{Point}$:
$$\begin{aligned}
\operatorname{div}(\mathrm{vertFun}\ W\ P) &= [P] + [-P] - 2[0], \\
\operatorname{div}(\mathrm{lineFun}\ W\ P\ Q) &= [P] + [Q] + [-(P+Q)] - 3[0] \qquad (P \ne 0,\; Q \ne 0), \\
\operatorname{div}(\mathrm{chordTangentFun}\ W\ P\ Q) &= [P] + [Q] - [P+Q] - [0].
\end{aligned}$$

---

## 3. Milestone M2: All-Characteristic Weil Reciprocity via Tame Symbols (Theorem 3)

In `EcPairingsMiller/M2/{EvalAt,TameSymbol,NormReciprocity}.lean` and `M2_WeilReciprocity.lean`, we prove **Theorem 3 (`weil_reciprocity`)** uniformly across all characteristics (including $\operatorname{char} K = 2, 3$) for any smooth curve $W$ over `[IsAlgClosed K]`:
$$\operatorname{Disjoint}\bigl(\operatorname{supp}(\operatorname{div} f),\, \operatorname{supp}(\operatorname{div} g)\bigr) \implies f(\operatorname{div} g) = g(\operatorname{div} f).$$

Our proof avoids characteristic restrictions and projective coordinate charts by constructing the local tame symbol at every point $P \in W.\text{Point}$ (including $P = 0 = \infty$):
$$[f, g]_P = (-1)^{v_P(f)\,v_P(g)} \left(\frac{f^{v_P(g)}}{g^{v_P(f)}}\right)\!(P), \qquad \operatorname{tameProd}(f, g) = \prod_{P \in W.\text{Point}} [f, g]_P.$$

The proof proceeds in four clean stages:

1. **Valuation-ring evaluation API (`EvalAt.lean`):** Establishes multiplicativity, additivity, nonvanishing, and inversion for `evalAt W P` uniformly at affine points and infinity, and proves that `lcInf` is multiplicative and matches the leading norm sign.
2. **Tame-symbol algebra (`TameSymbol.lean`):** Proves bimultiplicativity, skew-symmetry, diagonal triviality $[f, -f]_P = 1$, and the Steinberg relation $[f, 1 - f]_P = 1$ at every point $P$, yielding the global subtraction reduction $\operatorname{tameProd}(f, g) = \operatorname{tameProd}(f, f - g)\cdot\operatorname{tameProd}(f - g, g)$ and the disjoint-support specialization $\operatorname{tameProd}(f, g) = f(\operatorname{div} g) / g(\operatorname{div} f)$.
3. **Base case against $X - x_0$ (`NormReciprocity.lean`):** Constructs the general-characteristic negation involution $\sigma : W.\text{CoordinateRing} \simeq^{+*} W.\text{CoordinateRing}$ satisfying $r \cdot \sigma(r) = \operatorname{Nm}_{K[X]}(r)$ and $v_{-P}(r) = v_P(\sigma(r))$, proves the exact fiber-multiplicity law (`fiber_ordCoord_sum_eq_rootMultiplicity`): $v_P(r) + v_{-P}(r) = \operatorname{rootMultiplicity}_x(\operatorname{Nm}_{K[X]}(r))$ when $P \ne -P$, and the single order $v_P(r) = \operatorname{rootMultiplicity}_x(\operatorname{Nm}_{K[X]}(r))$ at 2-torsion points $P = -P$, then evaluates $\operatorname{tameProd}(r, X - x_0) = 1$ directly from the root factorization of $\operatorname{Nm}_{K[X]}(r)$ over `[IsAlgClosed K]`.
4. **Global product formula (`M2_WeilReciprocity.lean`):** Factoring any polynomial $p(X) \in K[X]$ gives $\operatorname{tameProd}(f, u) = 1$ for every $u \in K(X)^\times$. Normalizing any two coordinate-ring elements $r_i = p_i + q_i Y$ ($q_i \ne 0$) to $f_i = Y + p_i/q_i$ makes $h = f_1 - f_2 \in K(X)$, so Steinberg subtraction gives $\operatorname{tameProd}(f_1, f_2) = \operatorname{tameProd}(f_1, h)\operatorname{tameProd}(h, f_2) = 1$. Bimultiplicativity extends $\operatorname{tameProd}(f, g) = 1$ to all $f, g \in K(W)^\times$, proving Theorem 3.

---

## 4. Milestone M3: Canonical Miller Functions & Weil Pairing Non-Degeneracy (Theorems 4–6)

### 4.1 Canonical Miller Functions (`miller_function_divisor_existence`)

In `EcPairingsMiller/M3/MillerDivisors.lean`, we prove that the leading coefficient at infinity `lcInfFF` is multiplicative and equals $1$ on `vertFun`, `lineFun`, `chordTangentFun`, and `millerFun`. Over `AlgebraicClosure K`, matching divisors and leading coefficients at infinity gives the exact additive composition law
$$f_{a+b, P} = f_{a, P} \cdot f_{b, P} \cdot g_{aP, bP} \qquad (\forall a, b \ge 1),$$
which pulls back immediately to any base field $K$ by injectivity of `FunctionField` base-change.

### 4.2 Weil Pairing Well-Definedness, Bilinearity & Alternation (`weil_pairing_well_defined_bilinear_alternating`)

In `EcPairingsMiller/M3/WeilBasic.lean`, choosing a shift $S \notin \{0, P, -Q, P - Q\}$ makes $\{P, 0\}$ disjoint from $\{Q + S, S\}$, so `evalDiv_ne_zero_of_disjoint` yields nonvanishing $e_n(P, Q) \ne 0$ immediately. Shift-independence (`weilRatio_shift_left`, `weilRatio_shift_right`) swaps one shift point $S_1 \to S_2$ (using an auxiliary shift avoiding finite forbidden points over `IsAlgClosed K`) by applying Theorem 3 (`weil_reciprocity`) to the shifted Miller function `weilShiftFun` and a quotient of chord-and-tangent functions `g_{Q, S_1} / g_{Q, S_2}`, and also establishes skew-symmetry $e_n(Q, P) = e_n(P, Q)^{-1}$ from the symmetric formulation. Left-additivity $e_n(P_1 + P_2, Q) = e_n(P_1, Q)\,e_n(P_2, Q)$ (`weilPairing_add_left`) avoids $\{0, P_1, P_2, P_1 + P_2, -Q, P_1 - Q, P_2 - Q, P_1 + P_2 - Q\}$ and applies Theorem 3 (`weil_reciprocity`) to the inverse chord-and-tangent function $g_{P_1, P_2}^{-1}$ and `weilShiftFun W n Q S` to cancel the divisor correction between $f_{n, P_1 + P_2}$ and $f_{n, P_1}\,f_{n, P_2}$; right-additivity then follows directly by skew-symmetry (`weilPairing_add_right`), and $e_n(P, Q)^n = 1$ follows by induction $e_n(k \cdot P, Q) = e_n(P, Q)^k$ from repeated left-additivity (`weilPairing_pow_eq_one`). Alternation $e_n(P, P) = 1$ applies `tameProd_eq_one` directly to $f_{n, P}$ and $g_{P, S}$ (accounting for the shared valuations at $0$ and $P$ without requiring disjoint supports).

### 4.3 Full Non-Degeneracy in All Characteristics (`weil_pairing_nondegenerate`)

Proving **Theorem 6 (`weil_pairing_nondegenerate`)** for every smooth Weierstrass curve over `[IsAlgClosed K]` when $\operatorname{char} K \nmid n$ — *without* assuming $\operatorname{char} K \ne 2, 3$ — is the deepest algebraic-geometry segment of the formalization (`EcPairingsMiller/M3/{Translation,Endomorphisms,Parallelogram,GaloisDescent,NonDegeneracy}.lean`, ~4,850 lines):

1. **Generic point and translation automorphisms (`Translation.lean`):** Constructs the generic point $G = (X, Y)$ on $W/K(W)$ and lifts translation by $Q \in W(K)$ to $K$-algebra automorphisms $\tau_Q^* : K(W) \simeq_K K(W)$ compatible with `ordAt` and `evalAt`.
2. **Formal group $\bmod \mathfrak{m}_0^2$ and unramifiedness of $[n]^*$ (`Endomorphisms.lean`):** Using the uniformizer $t = -x/y$ at infinity, proves $t(P_1 + P_2) \equiv t(P_1) + t(P_2) \pmod{\mathfrak{m}_0^2}$ in all characteristics. When $(n : K) \ne 0$, induction shows $n \cdot G$ is affine with $v_0(x_n) = -2$, $v_0(y_n) = -3$, inducing $[n]^* : K(W) \to_K K(W)$ with $v_R([n]^* f) = v_{nR}(f)$ (unramified everywhere), surjectivity of $[n]$ on $W(K)$, and finiteness of $E[n]$.
3. **Universal Bézout-discriminant pole-degree parallelogram law (`Parallelogram.lean`):** Establishes an explicit polynomial Bézout identity
   $$U(r)\,\Psi_2^2(r) + V(r)\,\Phi_2(r) = W.\Delta \quad \text{in } \mathbb{Z}[a_1, a_2, a_3, a_4, a_6, r],$$
   proving the exact doubling formula $x(2P) = \Phi_2(x)/\Psi_2^2(x)$ and addition/subtraction formulas without dividing by $2$ or $3$, from which follows the global parallelogram law `poleDeg_parallelogram`: $\deg_\infty(A + B) + \deg_\infty(A - B) = 2\deg_\infty(A) + 2\deg_\infty(B)$ under the hypotheses $A \ne 0$, $B \ne 0$, and distinct $x$-coordinates $x(A) \ne x(B)$. To deduce $\deg_\infty(m \cdot G) = 2m^2$ for all $m \ge 1$ (`poleDeg_nsmul_genericPoint`), Lean proves $m = 1$ directly and handles the doubling base case $m = 2$ separately (`poleDeg_two_smul_genericPoint`, giving $\deg_\infty(2 \cdot G) = 8$), then for $m \ge 3$ uses the preceding induction bounds $\deg_\infty((m-1)\cdot G) = 2(m-1)^2 \ge 8 \ne 2 = \deg_\infty(G)$ to establish $x((m-1)\cdot G) \ne x(G)$ (and $(m-1)\cdot G \ne -G$, so $m \cdot G \ne 0$) before applying `poleDeg_parallelogram` to $((m-1)\cdot G, G)$, yielding $[K(W) : [n]^*(K(W))] = n^2$ and exact torsion cardinality $|E[n]| = n^2$ whenever $(n : K) \ne 0$.
4. **Galois descent & Abel–Jacobi (`GaloisDescent.lean`, `NonDegeneracy.lean`):** Shows that $K(W) / [n]^*(K(W))$ is a Galois extension of degree $n^2$ with Galois group $\{\tau_Q^* : Q \in E[n]\}$, proves Abel–Jacobi on `W.Point` (every degree-zero divisor with vanishing point sum is principal) and that no function has a single simple pole ($\operatorname{div} h = [P] - [0] \implies P = 0$), constructs $g_P$ with $\operatorname{div}(g_P) = [n]^*([P] - [0])$, and proves via Weil reciprocity that $\tau_Q^*(g_P) = e_n(P, Q) \cdot g_P$ for every $Q \in E[n]$. Thus $e_n(P, Q) = 1$ for all $Q \in E[n]$ implies $g_P \in [n]^*(K(W))$, giving $h$ with $\operatorname{div} h = [P] - [0]$ and hence $P = 0$.

---

## 5. Milestone M4: Executable Miller Loop, Tate Pairing & Signed Optimal-Ate Pairing (Theorems 7–9)

### 5.1 Executable Binary Miller Loop Equivalence (`executable_miller_loop_eq_divisor_function`)

In `EcPairingsMiller/M4/MillerExec.lean`, we prove **Theorem 7** over any field $K$ with `[DecidableEq K]` and $W.\Delta \ne 0$: whenever $Q \ne 0$ and $Q \ne \pm(k \cdot P)$ for all $1 \le k \le n$,
$$(\mathrm{millerLoopAux}\ W\ P\ Q\ n).2 = n \cdot P \qquad \text{and} \qquad \mathrm{millerLoopExec}\ W\ n\ P\ Q = \mathrm{evalAt}\ W\ Q\ (\mathrm{millerFun}\ W\ n\ P).$$
The proof establishes exact agreement of `vertEvalExec`, `lineEvalExec`, and `chordTangentEvalExec` with `evalAt` away from poles, then proceeds by strong induction on $n$ using Theorem 4's additive composition law $f_{2m, P} = f_{m, P}^2 g_{mP, mP}$ and $f_{2m+1, P} = f_{2m, P} g_{2mP, P}$.

### 5.2 Reduced Tate–Lichtenbaum Pairing (`tate_pairing_well_defined_and_bilinear`)

In `EcPairingsMiller/M4/TatePairing.lean`, for any finite field $K$ of size $q = |K|$, smooth curve $W$ with $8 < |W(K)|$, and $n \ge 1$ with $n \mid q - 1$, we lift Weil reciprocity to `AlgebraicClosure K` via `FieldMapEval.lean` and apply Fermat's theorem $a^{q-1} = 1$ in $K^\times$ to prove shift-independence, triviality on $n \cdot R$, bilinearity in both arguments, $\langle P, Q \rangle_n^n = 1$, and the unshifted evaluation formula $\langle P, Q \rangle_n = f_{n, P}(Q)^{(q-1)/n}$ for $Q \ne 0, P$ (showing that the infinity tame-symbol factor $(-1)^n$ is always an $n$-th power in $K^\times$).

### 5.3 Signed Single-Loop Ate Pairing (`optimal_ate_pairing_bilinear_and_tate_relation`)

Theorem 9 formalizes a **signed single-loop Ate** construction — evaluating a single signed Miller function `millerFunInt W u Q` followed by final exponentiation, without quantifying over general multi-term Frobenius combinations or optimal loop-length criteria; for `BLS12-381`, the Optimal-Ate pairing reduces to this single-loop case at $u = -\text{0xd201000000010000}$. In `EcPairingsMiller/M4/OptimalAte.lean`, for $W = W_0 \times_{\mathbb{F}_p} K$ with $|K| = p^k$, $r \mid p^k - 1$, $8 < |W(K)|$, Frobenius $\pi = \operatorname{Point.map}(\operatorname{frobAlgHom} p K)$, and **any** nonzero signed integer $u \in \mathbb{Z}$ satisfying $r \mid u^k - 1$ and $\gcd(u - 1, r) = 1$, let
$$m = \frac{u^k - 1}{r}, \qquad c = \sum_{i=0}^{k-1} u^{k-1-i} p^i.$$
We establish the signed Miller divisor and Frobenius equivariance laws (`millerFunInt W (-m) Q = (millerFun W m Q · vertFun W (m • Q))⁻¹`) and prove two **exact** function-field identities **before** final exponentiation: $f_{u^k, Q} = \prod_{i=0}^{k-1} f_{u, u^i \cdot Q}^{u^{k-1-i}}$ (`millerFunInt_pow_eq_prod`) and, using $u^k = r m + 1$ and $r \cdot Q = 0$, $f_{u^k, Q} = f_{r, Q}^m$ (`millerFunInt_pow_eq_millerFun_zpow`). On the eigenspace $\pi(Q) = u \cdot Q$, induction gives $\pi^i(Q) = u^i \cdot Q$, so Frobenius equivariance evaluates each factor at $P \in G_1$ (`π P = P`) to $\operatorname{evalAt}_P(f_{u, Q})^{p^i}$. The proof handles the identity-input cases ($Q = 0 \lor P = 0$) separately first, showing directly that both `optimalAtePairing` and `tatePairing` equal $1$ (so $1^r = 1$ and $1^c = 1^m$). When **both** inputs are nonzero ($Q \ne 0$ and $P \ne 0$), `point_ne_zsmul_of_frob_eigen` combines $\pi(Q) = u \cdot Q$, $\pi(P) = P$, $r \cdot Q = 0$, and the Bézout identity for $\gcd(u - 1, r) = 1$ to prove $P \ne a \cdot Q$ for every $a \in \mathbb{Z}$, keeping $P$ outside $\langle Q \rangle$ (note that $P = 0 = 0 \cdot Q$ is excluded because $P \ne 0$). Consequently $\operatorname{ord}_P(f_{u, u^i \cdot Q}) = 0$ and $\operatorname{ord}_P(f_{r, Q}) = 0$ (no evaluation at a zero or pole), yielding the exact evaluated equality $\operatorname{evalAt}_P(f_{u, Q})^c = \operatorname{evalAt}_P(f_{r, Q})^m$ prior to raising both sides to $(p^k - 1)/r$. Together with the unshifted Tate formula of Theorem 8(4), this yields for all $Q \in G_2$ and $P \in G_1$:
$$e_{\mathrm{opt}}(Q, P)^r = 1, \qquad e_{\mathrm{opt}}(Q, P)^c = \langle Q, P \rangle_r^m,$$
together with bilinearity in both arguments whenever $\gcd(c, r) = 1$, and exact non-degeneracy equivalence $e_{\mathrm{opt}}(Q, P) = 1 \iff \langle Q, P \rangle_r = 1$ whenever $\gcd(c, r) = \gcd(m, r) = 1$.

---

## 6. Milestone M5: Pure Kernel-Verified `BLS12-381` Evaluation & Live `#eval` (Theorem 10)

Theorem 10 (`bls12381_concrete_optimal_ate_evaluation`, in `EcPairingsMiller/M5/` and `M5_BLS12381Concrete.lean`) instantiates the entire formalization concretely on the IETF / Ethereum / Zcash **`BLS12-381`** curve $E : y^2 = x^3 + 4$ over $\mathbb{F}_p$, with seed $u = -\text{0xd201000000010000}$ ($|u| = 2^{63} + 2^{62} + 2^{60} + 2^{57} + 2^{48} + 2^{16}$), 381-bit prime $p$, and 255-bit prime subgroup order $r$:

1. **Balanced Logarithmic-Depth Kernel Certificates (`Chain.lean`):** A binary tree `Chain Step State` splits sequential verification traces at explicit intermediate states, reducing kernel call-by-name reduction depth from $O(N)$ to $O(\log N)$ so every 381-bit check executes via pure kernel `rfl` with **zero `native_decide`**.
2. **Unconditional Primality of $r$ and $p$ (`PrimeCert.lean`):**
   - `Nat.Prime bls12381_r`: Pocklington primality certificate using $F = |u|^2 = 2^{32} \cdot 906349^2 \cdot 254760293^2 > \sqrt{r}$ ($F \mid r - 1$).
   - `Nat.Prime bls12381_p`: 136-step affine scalar-multiplication certificate showing $|u|^2 \cdot G_1 = (\beta x_{G_1}, -y_{G_1})$ together with the CM endomorphism $\phi_{\mathrm{CM}}(x, y) = (\beta x, y)$ satisfying $P + \phi_{\mathrm{CM}}(P) + \phi_{\mathrm{CM}}^2(P) = 0$. Over $\mathbb{Z}/q\mathbb{Z}$ for $q = p.\mathrm{minFac}$, this yields $r \cdot G_1 = 0$ with $G_1 \ne 0$, forcing $r \mid |E(\mathbb{Z}/q\mathbb{Z})| \le 2q + 1$; if $p$ were composite, $q \le \sqrt{p}$ would give $r \le 2\sqrt{p} + 1$, contradicting $r^2 > 4p + 4\sqrt{p} + 1$.
3. **Canonical Tower Field `F12` (`TowerField.lean`):** Constructs `F2 = AdjoinRoot (X² + 1)`, `F6 = AdjoinRoot (X³ - (1 + α₀))`, and `F12 = AdjoinRoot (X² - v₀)`, certifying irreducibility of all three defining polynomials in `TowerField.lean` (establishing the tower-root existence conjunct of Theorem 10): first, `irreducible_polyF2` proves $-1$ is not a square in $\mathbb{F}_p$ (`neg_one_not_sq_fp`) from $(p - 1)/2$ being odd via finite-field Fermat ($x^{p-1} = 1$, $(-1)^{(p-1)/2} = -1 \ne 1$); next, a balanced kernel witness $c_2 = 2^{(p-1)/6} \bmod p$ ($c_2^3 = -1$, $c_2^2 \ne 1$) proves $2$ is neither a square nor a cube in $\mathbb{F}_p$ (`two_not_sq_fp`, `two_not_cube_fp`), from which norm arguments on $1 + \alpha_0$ (`ξ₀_not_sq`, `ξ₀_not_cube`) certify `irreducible_polyF6` ($X^3 - (1 + \alpha_0)$) and `v₀_not_sq` certifies `irreducible_polyF12` ($X^2 - v_0$). This yields $|F_{12}| = p^{12}$, exact Frobenius conjugation on $\alpha_{12}, v_{12}, w_{12}$, and the universal $\mathbb{F}_p$-algebra embedding `towerLift : F12 →ₐ[ZMod bls12381_p] K` into **any** field $K$ carrying roots $(\alpha, v, w)$ of $\alpha^2 + 1 = 0$, $v^3 = 1 + \alpha$, $w^2 = v$.
4. **63-Bit Miller Loop, Frobenius Eigenvalue & $r \cdot G_2 = 0$ (`Fp12Arith.lean`, `MillerCert.lean`):** Four balanced `Chain` certificates (15–16 steps each) certify the full 63-bit cleared-denominator Miller loop on $(G_2, G_1)$ over `F12`, yielding both `millerLoopExec (bls12381Curve F12) bls12381_u_abs G₂₀ G₁₀ = towerEval α₁₂ v₁₂ w₁₂ bls12381_miller_vec` and the exact accumulator $|u| \cdot G_2$, from which $\pi(G_2) = (-|u|) \cdot G_2$ and $r \cdot G_2 = 0$ follow directly (using the $\pi^2$-CM horizontal-line relation with zero extra curve operations).
5. **Hayashida–Hayasaka–Teruya Final Exponentiation (`FinalExpCert.lean`):** Five balanced `Chain Bool Fp12Nat` certificates certify `f ^ bls12381_finalExp = towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec` via the Hayashida–Hayasaka–Teruya (`ePrint 2020/875`) factorization, together with $e \ne 1$, $e^r = 1$, and $e^{-1} = e^{p^6} = \mathrm{towerEval}\ \alpha\ v\ (-w)\ \mathrm{bls12381\_pairing\_vec}$.
6. **Exact Convention Reconciliation (`py_ecc` $e$ vs Negative-Seed / IETF CFRG $e^{-1}$) & Universal Transport (`TransportAndAte.lean`):**
   Production libraries such as `py_ecc` evaluate the positive-length $|u|$-loop $e = f_{|u|, G_2}(G_1)^{(p^{12}-1)/r}$, whereas the formal signed Optimal-Ate definition evaluates $f_{u, G_2}(G_1)^{(p^{12}-1)/r}$ at the negative seed $u = -|u|$. Because $v_{|u| G_2}(G_1) \in \mathbb{F}_{p^6}^\times$ is killed by the easy part $p^6 - 1$ of final exponentiation, we prove
   $$\mathrm{optimalAtePairing}\ E\ (-|u|)\ r\ p^{12}\ G_2\ G_1 = e^{-1} = \mathrm{towerEval}\ \alpha\ v\ (-w)\ \mathrm{bls12381\_pairing\_vec}.$$
   In particular, `bls12381_pairing_vec` is the `py_ecc` value $e$, while the IETF CFRG `draft-irtf-cfrg-pairing-friendly-curves-11` Appendix B `BLS12_381` test vector equals $e^{-1} = \mathrm{towerEval}\ \alpha\ v\ (-w)\ \mathrm{bls12381\_pairing\_vec}$, which Theorem 10 proves is the frozen negative-seed `optimalAtePairing`. We derive concrete bilinearity on $(G_2, 2 G_1)$ and $(2 G_2, G_1)$ from Theorem 9 (certifying $\gcd(u - 1, r) = \gcd(c, r) = 1$), and transport all clauses functorially along `towerLift` to every field $K$ satisfying the tower equations.

### 6.1 Computable `Fp12Exec` and Live `#eval` Execution

The companion module [`EcPairingsMiller/ExecutableBLS12381.lean`](EcPairingsMiller/ExecutableBLS12381.lean) builds a fully computable `[Field Fp12Exec]` isomorphic to `F12` with `O(log n)` binary exponentiation via `Nat.binaryRec`, allowing the exact `Challenge.lean` function `millerLoopExec` and `^ bls12381_finalExp` to execute live under `#eval` (taking ~11 s for all three pairings $(G_2, G_1)$, $(G_2, 2G_1)$, and $(2G_2, G_1)$, returning `(true, true, true, true, true, true, true)` against `bls12381_miller_vec` and `bls12381_pairing_vec`).

---

## 7. Methodology & Verification

Problem formulation, five-milestone decomposition, frozen theorem specification, literature and convention alignment, and final review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Antigravity / Gemini and Claude Code / Opus) under author direction to explore proof strategies, draft formal proofs, engineer logarithmic-depth kernel certificate chains, and cross-check edge cases. All ten compared theorems are machine-checked in Lean 4 (`v4.35.0` + Mathlib) with zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` across all six independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default`: `Your solution is okay!`; distinct from any Palomar Registry sandboxed verification).

---

## References

1. V. S. Miller, *The Weil Pairing, and Its Efficient Calculation*, Journal of Cryptology **17**(4), pp. 235–261 (2004). DOI: `10.1007/s00145-004-0315-8`.
2. J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106, Springer (2009). DOI: `10.1007/978-0-387-09494-6`.
3. L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, 2nd ed., Chapman & Hall/CRC (2008). ISBN: `978-1-4200-7146-7`.
4. G. Frey and H.-G. Rück, *A Remark Concerning $m$-Divisibility and the Discrete Logarithm in the Divisor Class Group of Curves*, Mathematics of Computation **62**(206), pp. 865–874 (1994). DOI: `10.1090/S0025-5718-1994-1218343-6`.
5. F. Hess, N. P. Smart, and F. Vercauteren, *The Eta Pairing Revisited*, IEEE Transactions on Information Theory **52**(10), pp. 4595–4602 (2006); IACR ePrint 2006/110. DOI: `10.1109/TIT.2006.881709`.
6. F. Vercauteren, *Optimal Pairings*, IEEE Transactions on Information Theory **56**(1), pp. 455–461 (2010); IACR ePrint 2008/096. DOI: `10.1109/TIT.2009.2034881`.
7. P. S. L. M. Barreto, B. Lynn, and M. Scott, *Constructing Elliptic Curves with Prescribed Embedding Degrees*, SCN 2002, LNCS 2576, pp. 257–267, Springer (2003). DOI: `10.1007/3-540-36413-7_19`.
8. D. Hayashida, K. Hayasaka, and T. Teruya, *Efficient Final Exponentiation via Cyclotomic Structure for Pairings over Families of Elliptic Curves*, IACR Cryptology ePrint Archive 2020/875 (2020).
9. Y. Sakemi, T. Kobayashi, T. Saito, and R. Wahby, *Pairing-Friendly Curves*, IETF CFRG Internet-Draft `draft-irtf-cfrg-pairing-friendly-curves-11` (§4.2.1: `BLS12-381` parameters and canonical generators; Appendix B: pairing test vector).

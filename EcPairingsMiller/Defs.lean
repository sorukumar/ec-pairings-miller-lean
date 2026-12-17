/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Int.GCD
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Definitions (exact mirror of `Challenge.lean`)

Every definition here is textually identical to its counterpart in `Challenge.lean`, so `Challenge`
and `Solution` elaborate all ten compared theorem statements to definitionally equal terms.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators nonZeroDivisors
open WeierstrassCurve.Affine

section NoncomputableDefs
open scoped Classical

noncomputable def ordCoord {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (P : W.Point) (r : W.CoordinateRing) : ℤ :=
  if r = 0 then 0 else match P with
    | .zero => -((Algebra.norm (Polynomial K) r).natDegree : ℤ)
    | .some x y _ => (multiplicity (CoordinateRing.XYIdeal W x (Polynomial.C y)) (Ideal.span {r}) : ℤ)

noncomputable def ordAt {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (P : W.Point) (f : W.FunctionField) : ℤ :=
  if f = 0 then 0 else let z := Classical.choose (IsLocalization.surj W.CoordinateRing⁰ f); ordCoord W P z.1 - ordCoord W P z.2.1

noncomputable def principalDivisor {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (f : W.FunctionField) : W.Point →₀ ℤ :=
  if h : (Function.support fun P => ordAt W P f).Finite then Finsupp.ofSupportFinite (fun P => ordAt W P f) h else 0

def divDegree {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} (D : W.Point →₀ ℤ) : ℤ := D.sum fun _ n => n

noncomputable def evalCoord {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (x y : K) (h : W.Equation x y) :
    W.CoordinateRing →+* K :=
  (CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := Polynomial.C y)
    (by simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)).toRingHom.comp
    (Ideal.Quotient.mk (CoordinateRing.XYIdeal W x (Polynomial.C y)))

noncomputable def lcInf {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (r : W.CoordinateRing) : K :=
  let p := (CoordinateRing.basis W).repr r 0; let q := (CoordinateRing.basis W).repr r 1
  if q = 0 ∨ 2 * q.natDegree + 3 < 2 * p.natDegree then p.leadingCoeff else q.leadingCoeff

noncomputable def evalAt {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (P : W.Point) (f : W.FunctionField) : K :=
  match P with
  | .zero =>
    if f ≠ 0 ∧ ordAt W 0 f = 0 then let z := Classical.choose (IsLocalization.surj W.CoordinateRing⁰ f); lcInf W z.1 / lcInf W z.2.1 else 0
  | .some x y h =>
    if hex : ∃ a b : W.CoordinateRing, evalCoord W x y h.1 b ≠ 0 ∧
        f = algebraMap W.CoordinateRing W.FunctionField a / algebraMap W.CoordinateRing W.FunctionField b then
      evalCoord W x y h.1 (Classical.choose hex) / evalCoord W x y h.1 (Classical.choose (Classical.choose_spec hex))
    else 0

noncomputable def evalDiv {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (f : W.FunctionField) (D : W.Point →₀ ℤ) : K :=
  D.prod fun P n => (evalAt W P f) ^ n

noncomputable def vertFun {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) : W.Point → W.FunctionField
  | .zero => 1 | .some x _ _ => algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x)

noncomputable def lineFun {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) : W.Point → W.Point → W.FunctionField
  | .zero, _ => 1 | _, .zero => 1
  | .some x₁ y₁ _, .some x₂ y₂ _ =>
    if x₁ = x₂ ∧ y₁ = W.negY x₂ y₂ then algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₁)
    else algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.YClass W (linePolynomial x₁ y₁ (W.slope x₁ x₂ y₁ y₂)))

noncomputable def chordTangentFun {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) : W.Point → W.Point → W.FunctionField
  | .zero, _ => 1 | _, .zero => 1 | P, Q => lineFun W P Q / vertFun W (P + Q)

noncomputable def millerFun {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) : ℕ → W.Point → W.FunctionField
  | 0, _ => 1 | n + 1, P => millerFun W n P * chordTangentFun W (n • P) P

noncomputable def millerFunInt {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (u : ℤ) (P : W.Point) : W.FunctionField :=
  if 0 ≤ u then millerFun W u.toNat P else (millerFun W u.natAbs P * vertFun W (u.natAbs • P))⁻¹

noncomputable def weilPairing {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (n : ℕ) (P Q : W.Point) : K :=
  if h : 1 ≤ n ∧ n • P = 0 ∧ n • Q = 0 ∧ ∃ S : W.Point, S ≠ 0 ∧ S ≠ P ∧ Q + S ≠ 0 ∧ Q + S ≠ P then
    let S := Classical.choose h.2.2.2
    evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1) /
      evalDiv W (millerFun W n Q * (chordTangentFun W Q S)⁻¹ ^ n) (Finsupp.single P (1 : ℤ) - Finsupp.single 0 1)
  else 1

noncomputable def tatePairing {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (n q : ℕ) (P Q : W.Point) : K :=
  if h : 1 ≤ n ∧ n • P = 0 ∧ ∃ S : W.Point, S ≠ 0 ∧ S ≠ P ∧ Q + S ≠ 0 ∧ Q + S ≠ P then
    let S := Classical.choose h.2.2
    (evalDiv W (millerFun W n P) (Finsupp.single (Q + S) (1 : ℤ) - Finsupp.single S 1)) ^ ((q - 1) / n)
  else 1

noncomputable def optimalAtePairing {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (u : ℤ) (r q : ℕ) (Q P : W.Point) : K :=
  if Q = 0 ∨ P = 0 then 1 else (evalAt W P (millerFunInt W u Q)) ^ ((q - 1) / r)

end NoncomputableDefs

/-! ## Computable Binary Miller Loop, Frobenius, and `BLS12-381` Parameters -/

def vertEvalExec {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (R Q : W.Point) : K :=
  match R, Q with | .some xR _ _, .some xQ _ _ => xQ - xR | _, _ => 1

def lineEvalExec {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (P₁ P₂ Q : W.Point) : K :=
  match P₁, P₂, Q with
  | .some x₁ y₁ _, .some x₂ y₂ _, .some xQ yQ _ =>
    if x₁ = x₂ ∧ y₁ = W.negY x₂ y₂ then xQ - x₁ else yQ - (W.slope x₁ x₂ y₁ y₂ * (xQ - x₁) + y₁)
  | _, _, _ => 1

def chordTangentEvalExec {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (P₁ P₂ Q : W.Point) : K :=
  match P₁, P₂ with | .zero, _ => 1 | _, .zero => 1 | _, _ => lineEvalExec W P₁ P₂ Q / vertEvalExec W (P₁ + P₂) Q

def millerLoopAux {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (P Q : W.Point) : ℕ → K × W.Point
  | 0 => (1, 0) | 1 => (1, P)
  | n + 2 =>
    let (f, T) := millerLoopAux W P Q ((n + 2) / 2)
    let f₂ := f * f * chordTangentEvalExec W T T Q; let T₂ := T + T
    if (n + 2) % 2 = 0 then (f₂, T₂) else (f₂ * chordTangentEvalExec W T₂ P Q, T₂ + P)

/-- Computable binary double-and-add Miller loop `f_{n, P}(Q)` (runnable via `#eval`). -/
def millerLoopExec {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (n : ℕ) (P Q : W.Point) : K :=
  (millerLoopAux W P Q n).1

def frobAlgHom (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p] [Algebra (ZMod p) K] : K →ₐ[ZMod p] K :=
  { frobenius K p with commutes' := fun c => by change (algebraMap (ZMod p) K c) ^ p = _; rw [← map_pow, ZMod.pow_card] }

def bls12381_p : ℕ := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def bls12381_r : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
def bls12381_u_abs : ℕ := 0xd201000000010000
def bls12381_finalExp : ℕ := (bls12381_p ^ 12 - 1) / bls12381_r
def bls12381_G1x : ℕ := 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
def bls12381_G1y : ℕ := 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
def bls12381_G2x0 : ℕ := 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
def bls12381_G2x1 : ℕ := 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e
def bls12381_G2y0 : ℕ := 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801
def bls12381_G2y1 : ℕ := 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be
abbrev bls12381Curve (R : Type*) [CommRing R] : WeierstrassCurve.Affine R := ⟨0, 0, 0, 0, 4⟩

def towerEval {K : Type*} [Field K] [Algebra (ZMod bls12381_p) K] (α v w : K) (c : Fin 12 → ℕ) : K :=
  let ι : ℕ → K := fun n => algebraMap (ZMod bls12381_p) K (n : ZMod bls12381_p)
  let f2 (a b : ℕ) : K := ι a + ι b * α
  let f6 (a0 a1 a2 a3 a4 a5 : ℕ) : K := f2 a0 a1 + f2 a2 a3 * v + f2 a4 a5 * v ^ 2
  f6 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) + f6 (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) * w

def bls12381_miller_vec : Fin 12 → ℕ :=
  ![0x0c227a29d42aa3e35c1457287568d9d6c0a88fbb7a1bbd119f7e82f57f05b4c78fdc112df96d89160090c936c9a5a8f7, 0x0842aea1bca0f180e6d727522a8e05e7de1c93f60ab81bd65bb523c12b89f4ee3bc9715defe11fe96ed5be5e79d7a22b, 0x0ca8fad870aeabbeb00ae1f556ba5c9d83714c55c68d8c3212d9c75ef79d1d85a1acadec10913ebbcdfbfe40e5d61492, 0x061e1851d5666a147b68e89e7f19fde4d5baa6700c205161c98d1ed6225702bfb86aa8df65782dee567423b6fc322d36,
    0x16c15d599ea1c4e585df9b85963172072724dcfa1a3fa196335661300a6689bcf662d10c6933dd44c37df1bf54484399, 0x0986f46f7190b45b97305e767942e317057df44f3ed28a2bc92979d7f771045c5e2788fe421efffb93885c6129ff3697, 0x152d9ad567d4a105601670837dbdd03bc90dede91faa0b93ef698fff9bd19cb4899e08f174f378ada7aa0fcab606558f, 0x02248f8023702afe974df3d4c6c11f23a173e4fbc45bbe758e4107cc8831f69e4eff8221830a4f1e32541b6dad2f6e0a,
    0x1845edd490625c50eda6215f1ba9fef33d1b60bb8c6de5171db193f0e4afb84cc481a5dfd7904fc4670d09501b8b8989, 0x13afcddc579ee9280a78f54f9ab8a93b6d2848f29e65efaf89bea05ee5b4dbfd0a2f566325b09ccef48723954d226586, 0x1847e04ac3b9e0d3fe02892b3d62ba0d2f4c31195c038d1aa46d9cbb932d97a54771f6b1e4f907d17bfd9bd6a6d8e502, 0x035f1fa8a1eb2568e8c54925eafd2f0812cdc58b6837a1a75bf63dbed06c754fcd97a591e8aa18d1585fb009685c8892]

def bls12381_pairing_vec : Fin 12 → ℕ :=
  ![0x11619b45f61edfe3b47a15fac19442526ff489dcda25e59121d9931438907dfd448299a87dde3a649bdba96e84d54558, 0x153ce14a76a53e205ba8f275ef1137c56a566f638b52d34ba3bf3bf22f277d70f76316218c0dfd583a394b8448d2be7f, 0x095668fb4a02fe930ed44767834c915b283b1c6ca98c047bd4c272e9ac3f3ba6ff0b05a93e59c71fba77bce995f04692, 0x16deedaa683124fe7260085184d88f7d036b86f53bb5b7f1fc5e248814782065413e7d958d17960109ea006b2afdeb5f,
    0x09c92cf02f3cd3d2f9d34bc44eee0dd50314ed44ca5d30ce6a9ec0539be7a86b121edc61839ccc908c4bdde256cd6048, 0x111061f398efc2a97ff825b04d21089e24fd8b93a47e41e60eae7e9b2a38d54fa4dedced0811c34ce528781ab9e929c7, 0x181414f71cf9c11f9b1060ac800c903b1676d52b16251674f3df408a79cf5f1e91b0b36a8ef580e44dd85264597046ef, 0x11780ac3c545c705a3026d9fdb4af55eed32a2d765557f598bba4c626d657c12466c6f263dfd816255a2308da4ccd83c,
    0x0b9f4a97f83340ba78c2be55d79fa3fc784d97a22e14b058d1da3d5144892232f89d120c5d0d5f79097ab432bc9b3e9b, 0x0a1ad2d1da290971360be31d875d054dfa8f6401ef4ef1e43339789b560e27c7da8014ff13b26a00a4e8b3ff5498eccd, 0x09710eb1905115e5d0299652d3ceaeeaf2fbcca0ba8423d5b134adb0f6a49daf4a2bec8bd60c767850e2a99573b86133, 0x05ac909b08f9f5b3eaf9604f2787a41b96574464de4e9132d7131553d61b189d5cbf747622fa9ee0595bfe508888ec6e]

end EcPairingsMiller

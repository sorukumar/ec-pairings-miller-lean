/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M5.PrimeCert
public import EcPairingsMiller.M5.TowerField
public import EcPairingsMiller.M5.TransportAndAte
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic

/-!
# Computable `BLS12-381` Tower Field `𝔽_{p¹²}` and Live `#eval` Pairing Demonstration

Constructs a fully computable `[Field Fp12Exec]` instance over `ZMod bls12381_p` realizing the
canonical tower `𝔽_p[α, v, w]` (`α² + 1 = 0`, `v³ = 1 + α`, `w² = v`) with `O(log n)` binary
exponentiation (`powBits`) and the canonical `BLS12-381` generators `bls12381_G1_exec` and
`bls12381_G2_exec` on `bls12381Curve Fp12Exec`.

Because `Fp12Exec` has computable field arithmetic, `O(log e)` exponentiation, and `DecidableEq`,
the frozen specification's `millerLoopExec` and final exponentiation `^ bls12381_finalExp` run
directly via `#eval` and match the kernel-verified `bls12381_miller_vec` and
`bls12381_pairing_vec` vectors from Theorem 10.
-/

@[expose] public section

namespace EcPairingsMiller.Executable

open EcPairingsMiller EcPairingsMiller.M5 WeierstrassCurve.Affine

/-- Computable `𝔽_{p²} = 𝔽_p[α] / (α² + 1)` representation over `ZMod bls12381_p`. -/
@[ext]
structure Fp2Exec where
  c0 : ZMod bls12381_p
  c1 : ZMod bls12381_p
  deriving DecidableEq

namespace Fp2Exec

def zero : Fp2Exec := ⟨0, 0⟩
def one : Fp2Exec := ⟨1, 0⟩
def add (a b : Fp2Exec) : Fp2Exec := ⟨a.c0 + b.c0, a.c1 + b.c1⟩
def neg (a : Fp2Exec) : Fp2Exec := ⟨-a.c0, -a.c1⟩
def sub (a b : Fp2Exec) : Fp2Exec := ⟨a.c0 - b.c0, a.c1 - b.c1⟩
def mul (a b : Fp2Exec) : Fp2Exec :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩
def mulXi (a : Fp2Exec) : Fp2Exec := ⟨a.c0 - a.c1, a.c0 + a.c1⟩
def inv (a : Fp2Exec) : Fp2Exec :=
  let d := (a.c0 * a.c0 + a.c1 * a.c1)⁻¹
  ⟨a.c0 * d, -(a.c1 * d)⟩

noncomputable def toF2 (a : Fp2Exec) : M5.F2 :=
  algebraMap (ZMod bls12381_p) M5.F2 a.c0 + algebraMap (ZMod bls12381_p) M5.F2 a.c1 * M5.α₀

lemma toF2_injective : Function.Injective toF2 := by
  intro a b h
  have h0 : algebraMap (ZMod bls12381_p) M5.F2 (a.c0 - b.c0) +
      algebraMap (ZMod bls12381_p) M5.F2 (a.c1 - b.c1) * M5.α₀ = 0 := by
    simp only [toF2] at h; simp only [map_sub]; linear_combination h
  have ⟨hc0, hc1⟩ := M5.fp2_linear_indep h0
  exact Fp2Exec.ext (sub_eq_zero.mp hc0) (sub_eq_zero.mp hc1)

lemma toF2_zero : toF2 zero = 0 := by simp [toF2, zero]
lemma toF2_one : toF2 one = 1 := by simp [toF2, one]
lemma toF2_add (a b : Fp2Exec) : toF2 (add a b) = toF2 a + toF2 b := by
  simp only [toF2, add, map_add]; ring
lemma toF2_neg (a : Fp2Exec) : toF2 (neg a) = -toF2 a := by
  simp only [toF2, neg, map_neg]; ring
lemma toF2_sub (a b : Fp2Exec) : toF2 (sub a b) = toF2 a - toF2 b := by
  simp only [toF2, sub, map_sub]; ring
lemma toF2_mul (a b : Fp2Exec) : toF2 (mul a b) = toF2 a * toF2 b := by
  simp only [toF2, mul, map_add, map_sub, map_mul]
  linear_combination -(algebraMap (ZMod bls12381_p) M5.F2 a.c1 *
    algebraMap (ZMod bls12381_p) M5.F2 b.c1) * M5.α₀_sq_add_one
lemma toF2_mulXi (a : Fp2Exec) : toF2 (mulXi a) = M5.ξ₀ * toF2 a := by
  simp only [toF2, mulXi, M5.ξ₀, map_add, map_sub]
  linear_combination -(algebraMap (ZMod bls12381_p) M5.F2 a.c1) * M5.α₀_sq_add_one

lemma toF2_inv (a : Fp2Exec) : toF2 (inv a) = (toF2 a)⁻¹ := by
  by_cases ha : toF2 a = 0
  · have ha0 : a = zero := toF2_injective (ha.trans toF2_zero.symm)
    subst ha0
    simp [inv, zero, toF2]
  · have hnorm : a.c0 * a.c0 + a.c1 * a.c1 ≠ 0 := by
      intro h0
      by_cases hc1 : a.c1 = 0
      · rw [hc1, mul_zero, add_zero] at h0
        have hc0 : a.c0 = 0 := mul_self_eq_zero.mp h0
        exact ha (by simp [toF2, hc0, hc1])
      · have hsq : (a.c0 / a.c1) ^ 2 = -1 := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hc1)]; linear_combination h0
        exact M5.neg_one_not_sq_fp (a.c0 / a.c1) hsq
    apply mul_left_cancel₀ ha
    rw [mul_inv_cancel₀ ha, ← toF2_mul]
    have hmul : mul a (inv a) = one := by
      set d := (a.c0 * a.c0 + a.c1 * a.c1)⁻¹
      apply Fp2Exec.ext
      · change a.c0 * (a.c0 * d) - a.c1 * -(a.c1 * d) = 1
        calc a.c0 * (a.c0 * d) - a.c1 * -(a.c1 * d)
            = (a.c0 * a.c0 + a.c1 * a.c1) * d := by ring
          _ = 1 := mul_inv_cancel₀ hnorm
      · change a.c0 * -(a.c1 * d) + a.c1 * (a.c0 * d) = 0; ring
    rw [hmul, toF2_one]

end Fp2Exec

/-- Computable `𝔽_{p⁶} = 𝔽_{p²}[v] / (v³ - (1 + α))` representation. -/
@[ext]
structure Fp6Exec where
  c0 : Fp2Exec
  c1 : Fp2Exec
  c2 : Fp2Exec
  deriving DecidableEq

namespace Fp6Exec

def zero : Fp6Exec := ⟨Fp2Exec.zero, Fp2Exec.zero, Fp2Exec.zero⟩
def one : Fp6Exec := ⟨Fp2Exec.one, Fp2Exec.zero, Fp2Exec.zero⟩
def add (a b : Fp6Exec) : Fp6Exec :=
  ⟨Fp2Exec.add a.c0 b.c0, Fp2Exec.add a.c1 b.c1, Fp2Exec.add a.c2 b.c2⟩
def neg (a : Fp6Exec) : Fp6Exec :=
  ⟨Fp2Exec.neg a.c0, Fp2Exec.neg a.c1, Fp2Exec.neg a.c2⟩
def sub (a b : Fp6Exec) : Fp6Exec :=
  ⟨Fp2Exec.sub a.c0 b.c0, Fp2Exec.sub a.c1 b.c1, Fp2Exec.sub a.c2 b.c2⟩
def mul (a b : Fp6Exec) : Fp6Exec :=
  ⟨Fp2Exec.add (Fp2Exec.mul a.c0 b.c0)
      (Fp2Exec.mulXi (Fp2Exec.add (Fp2Exec.mul a.c1 b.c2) (Fp2Exec.mul a.c2 b.c1))),
   Fp2Exec.add (Fp2Exec.add (Fp2Exec.mul a.c0 b.c1) (Fp2Exec.mul a.c1 b.c0))
      (Fp2Exec.mulXi (Fp2Exec.mul a.c2 b.c2)),
   Fp2Exec.add (Fp2Exec.add (Fp2Exec.mul a.c0 b.c2) (Fp2Exec.mul a.c1 b.c1))
      (Fp2Exec.mul a.c2 b.c0)⟩
def mulV (a : Fp6Exec) : Fp6Exec := ⟨Fp2Exec.mulXi a.c2, a.c0, a.c1⟩
def inv (a : Fp6Exec) : Fp6Exec :=
  let t0 := Fp2Exec.sub (Fp2Exec.mul a.c0 a.c0) (Fp2Exec.mulXi (Fp2Exec.mul a.c1 a.c2))
  let t1 := Fp2Exec.sub (Fp2Exec.mulXi (Fp2Exec.mul a.c2 a.c2)) (Fp2Exec.mul a.c0 a.c1)
  let t2 := Fp2Exec.sub (Fp2Exec.mul a.c1 a.c1) (Fp2Exec.mul a.c0 a.c2)
  let n := Fp2Exec.add (Fp2Exec.mul a.c0 t0)
      (Fp2Exec.mulXi (Fp2Exec.add (Fp2Exec.mul a.c2 t1) (Fp2Exec.mul a.c1 t2)))
  let ni := Fp2Exec.inv n
  ⟨Fp2Exec.mul t0 ni, Fp2Exec.mul t1 ni, Fp2Exec.mul t2 ni⟩

noncomputable def toF6 (a : Fp6Exec) : M5.F6 :=
  algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c0) +
    algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c1) * M5.v₀ +
    algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c2) * M5.v₀ ^ 2

lemma toF6_injective : Function.Injective toF6 := by
  intro a b h
  have h0 : algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c0 - Fp2Exec.toF2 b.c0) +
      algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c1 - Fp2Exec.toF2 b.c1) * M5.v₀ +
      algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c2 - Fp2Exec.toF2 b.c2) * M5.v₀ ^ 2 = 0 := by
    simp only [toF6] at h; simp only [map_sub]; linear_combination h
  have ⟨hc0, hc1, hc2⟩ := M5.fp6_linear_indep h0
  exact Fp6Exec.ext
    (Fp2Exec.toF2_injective (sub_eq_zero.mp hc0))
    (Fp2Exec.toF2_injective (sub_eq_zero.mp hc1))
    (Fp2Exec.toF2_injective (sub_eq_zero.mp hc2))

lemma toF6_zero : toF6 zero = 0 := by simp [toF6, zero, Fp2Exec.toF2_zero]
lemma toF6_one : toF6 one = 1 := by simp [toF6, one, Fp2Exec.toF2_one, Fp2Exec.toF2_zero]
lemma toF6_add (a b : Fp6Exec) : toF6 (add a b) = toF6 a + toF6 b := by
  simp only [toF6, add, Fp2Exec.toF2_add, map_add]; ring
lemma toF6_neg (a : Fp6Exec) : toF6 (neg a) = -toF6 a := by
  simp only [toF6, neg, Fp2Exec.toF2_neg, map_neg]; ring
lemma toF6_sub (a b : Fp6Exec) : toF6 (sub a b) = toF6 a - toF6 b := by
  simp only [toF6, sub, Fp2Exec.toF2_sub, map_sub]; ring
lemma toF6_mul (a b : Fp6Exec) : toF6 (mul a b) = toF6 a * toF6 b := by
  simp only [toF6, mul, Fp2Exec.toF2_add, Fp2Exec.toF2_mul, Fp2Exec.toF2_mulXi, map_add, map_mul]
  linear_combination
    -(algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c1) * algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 b.c2) +
      algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c2) * algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 b.c1) +
      algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c2) * algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 b.c2) * M5.v₀) *
      M5.v₀_cube
lemma toF6_mulV (a : Fp6Exec) : toF6 (mulV a) = M5.v₀ * toF6 a := by
  simp only [toF6, mulV, Fp2Exec.toF2_mulXi, map_mul]
  linear_combination -(algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c2)) * M5.v₀_cube

lemma toF6_inv (a : Fp6Exec) : toF6 (inv a) = (toF6 a)⁻¹ := by
  set t0 := Fp2Exec.sub (Fp2Exec.mul a.c0 a.c0) (Fp2Exec.mulXi (Fp2Exec.mul a.c1 a.c2))
  set t1 := Fp2Exec.sub (Fp2Exec.mulXi (Fp2Exec.mul a.c2 a.c2)) (Fp2Exec.mul a.c0 a.c1)
  set t2 := Fp2Exec.sub (Fp2Exec.mul a.c1 a.c1) (Fp2Exec.mul a.c0 a.c2)
  set n := Fp2Exec.add (Fp2Exec.mul a.c0 t0)
      (Fp2Exec.mulXi (Fp2Exec.add (Fp2Exec.mul a.c2 t1) (Fp2Exec.mul a.c1 t2)))
  by_cases ha : toF6 a = 0
  · have ha0 : a = zero := toF6_injective (ha.trans toF6_zero.symm)
    subst ha0
    simp [inv, zero, toF6, Fp2Exec.toF2_add, Fp2Exec.toF2_sub, Fp2Exec.toF2_mul,
      Fp2Exec.toF2_mulXi, Fp2Exec.toF2_inv, Fp2Exec.toF2_zero]
  · have hprod : toF6 a * toF6 ⟨t0, t1, t2⟩ = algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 n) := by
      simp only [toF6, t0, t1, t2, n, Fp2Exec.toF2_add, Fp2Exec.toF2_sub, Fp2Exec.toF2_mul,
        Fp2Exec.toF2_mulXi, map_add, map_sub, map_mul]
      set A0 := algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c0)
      set A1 := algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c1)
      set A2 := algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 a.c2)
      set X := algebraMap M5.F2 M5.F6 M5.ξ₀
      linear_combination (A1 ^ 3 - 2 * A0 * A1 * A2 + X * A2 ^ 3 +
        (A1 ^ 2 * A2 - A0 * A2 ^ 2) * M5.v₀) * M5.v₀_cube
    have hn : Fp2Exec.toF2 n ≠ 0 := by
      intro hn0
      rw [hn0, map_zero] at hprod
      have ht : toF6 ⟨t0, t1, t2⟩ = 0 := (mul_eq_zero.mp hprod).resolve_left ha
      have ⟨ht0, ht1, ht2⟩ := M5.fp6_linear_indep ht
      simp only [t0, t1, t2, Fp2Exec.toF2_sub, Fp2Exec.toF2_mul, Fp2Exec.toF2_mulXi] at ht0 ht1 ht2
      by_cases hc2 : Fp2Exec.toF2 a.c2 = 0
      · have hc1 : Fp2Exec.toF2 a.c1 = 0 := mul_self_eq_zero.mp (by simpa [hc2] using ht2)
        have hc0 : Fp2Exec.toF2 a.c0 = 0 := mul_self_eq_zero.mp (by simpa [hc2] using ht0)
        exact ha (by simp [toF6, hc0, hc1, hc2])
      · have hcube : (Fp2Exec.toF2 a.c1 / Fp2Exec.toF2 a.c2) ^ 3 = M5.ξ₀ := by
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hc2)]
          by_cases hc1 : Fp2Exec.toF2 a.c1 = 0
          · rw [hc1, mul_zero, sub_zero] at ht1
            have hξ0 : M5.ξ₀ = 0 := (mul_eq_zero.mp ht1).resolve_right (mul_ne_zero hc2 hc2)
            have hlin : algebraMap (ZMod bls12381_p) M5.F2 1 +
                algebraMap (ZMod bls12381_p) M5.F2 1 * M5.α₀ = 0 := by
              simpa [M5.ξ₀] using hξ0
            exact absurd (M5.fp2_linear_indep hlin).1 one_ne_zero
          · linear_combination -(Fp2Exec.toF2 a.c2) * ht1 + Fp2Exec.toF2 a.c1 * ht2
        exact M5.ξ₀_not_cube (Fp2Exec.toF2 a.c1 / Fp2Exec.toF2 a.c2) hcube
    apply mul_left_cancel₀ ha
    rw [mul_inv_cancel₀ ha]
    have hscale : toF6 (inv a) = toF6 ⟨t0, t1, t2⟩ * (algebraMap M5.F2 M5.F6 (Fp2Exec.toF2 n))⁻¹ := by
      change toF6 ⟨Fp2Exec.mul t0 (Fp2Exec.inv n), Fp2Exec.mul t1 (Fp2Exec.inv n),
        Fp2Exec.mul t2 (Fp2Exec.inv n)⟩ = _
      simp only [toF6, Fp2Exec.toF2_mul, Fp2Exec.toF2_inv, map_mul, map_inv₀]
      ring
    rw [hscale, ← mul_assoc, hprod,
      mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap M5.F2 M5.F6).injective).mpr hn)]

end Fp6Exec

/-- Computable `𝔽_{p¹²} = 𝔽_{p⁶}[w] / (w² - v)` over `ZMod bls12381_p`. -/
@[ext]
structure Fp12Exec where
  c0 : Fp6Exec
  c1 : Fp6Exec
  deriving DecidableEq

namespace Fp12Exec

def zero : Fp12Exec := ⟨Fp6Exec.zero, Fp6Exec.zero⟩
def one : Fp12Exec := ⟨Fp6Exec.one, Fp6Exec.zero⟩
def add (a b : Fp12Exec) : Fp12Exec := ⟨Fp6Exec.add a.c0 b.c0, Fp6Exec.add a.c1 b.c1⟩
def neg (a : Fp12Exec) : Fp12Exec := ⟨Fp6Exec.neg a.c0, Fp6Exec.neg a.c1⟩
def sub (a b : Fp12Exec) : Fp12Exec := ⟨Fp6Exec.sub a.c0 b.c0, Fp6Exec.sub a.c1 b.c1⟩
def mul (a b : Fp12Exec) : Fp12Exec :=
  ⟨Fp6Exec.add (Fp6Exec.mul a.c0 b.c0) (Fp6Exec.mulV (Fp6Exec.mul a.c1 b.c1)),
   Fp6Exec.add (Fp6Exec.mul a.c0 b.c1) (Fp6Exec.mul a.c1 b.c0)⟩
def inv (a : Fp12Exec) : Fp12Exec :=
  let d := Fp6Exec.inv (Fp6Exec.sub (Fp6Exec.mul a.c0 a.c0) (Fp6Exec.mulV (Fp6Exec.mul a.c1 a.c1)))
  ⟨Fp6Exec.mul a.c0 d, Fp6Exec.neg (Fp6Exec.mul a.c1 d)⟩

/-- Computable `ZMod bls12381_p` embedding into `Fp12Exec`. -/
def ofFp (x : ZMod bls12381_p) : Fp12Exec := ⟨⟨⟨x, 0⟩, Fp2Exec.zero, Fp2Exec.zero⟩, Fp6Exec.zero⟩

/-- Fast `O(log n)` binary exponentiation on `Fp12Exec` via `Nat.binaryRec`. -/
def powNat (n : ℕ) (a : Fp12Exec) : Fp12Exec :=
  Nat.binaryRec one (fun b _ r => let sq := mul r r; if b then mul sq a else sq) n

def powInt : ℤ → Fp12Exec → Fp12Exec
  | .ofNat n, a => powNat n a
  | .negSucc n, a => inv (powNat (n + 1) a)

noncomputable def toF12 (a : Fp12Exec) : M5.F12 :=
  algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) + algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * M5.w₁₂

lemma toF12_injective : Function.Injective toF12 := by
  intro a b h
  have h0 : algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0 - Fp6Exec.toF6 b.c0) +
      algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1 - Fp6Exec.toF6 b.c1) * M5.w₁₂ = 0 := by
    simp only [toF12] at h; simp only [map_sub]; linear_combination h
  have ⟨hc0, hc1⟩ := M5.fp12_linear_indep h0
  exact Fp12Exec.ext
    (Fp6Exec.toF6_injective (sub_eq_zero.mp hc0))
    (Fp6Exec.toF6_injective (sub_eq_zero.mp hc1))

lemma toF12_zero_def : toF12 zero = 0 := by simp [toF12, zero, Fp6Exec.toF6_zero]
lemma toF12_one_def : toF12 one = 1 := by simp [toF12, one, Fp6Exec.toF6_one, Fp6Exec.toF6_zero]
lemma toF12_add_def (a b : Fp12Exec) : toF12 (add a b) = toF12 a + toF12 b := by
  simp only [toF12, add, Fp6Exec.toF6_add, map_add]; ring
lemma toF12_neg_def (a : Fp12Exec) : toF12 (neg a) = -toF12 a := by
  simp only [toF12, neg, Fp6Exec.toF6_neg, map_neg]; ring
lemma toF12_sub_def (a b : Fp12Exec) : toF12 (sub a b) = toF12 a - toF12 b := by
  simp only [toF12, sub, Fp6Exec.toF6_sub, map_sub]; ring
lemma toF12_mul_def (a b : Fp12Exec) : toF12 (mul a b) = toF12 a * toF12 b := by
  simp only [toF12, mul, Fp6Exec.toF6_add, Fp6Exec.toF6_mul, Fp6Exec.toF6_mulV, map_add, map_mul]
  change algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 b.c0) +
      M5.v₁₂ * (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 b.c1)) +
      (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 b.c1) +
        algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 b.c0)) * M5.w₁₂ = _
  linear_combination -(algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) *
    algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 b.c1)) * M5.w₁₂_sq

lemma toF12_ofFp (x : ZMod bls12381_p) : toF12 (ofFp x) = algebraMap (ZMod bls12381_p) M5.F12 x := by
  simp only [ofFp, toF12, Fp6Exec.toF6_zero, map_zero, zero_mul, add_zero]
  simp only [Fp6Exec.toF6, Fp2Exec.toF2_zero, map_zero, zero_mul, add_zero]
  simp only [Fp2Exec.toF2, map_zero, zero_mul, add_zero]
  exact (M5.algebraMap_Fp_F12_eq_F2 x).symm

lemma toF12_inv_def (a : Fp12Exec) : toF12 (inv a) = (toF12 a)⁻¹ := by
  by_cases ha : toF12 a = 0
  · have ha0 : a = zero := toF12_injective (ha.trans toF12_zero_def.symm)
    subst ha0
    simp [inv, zero, toF12, Fp6Exec.toF6_sub, Fp6Exec.toF6_mul, Fp6Exec.toF6_mulV,
      Fp6Exec.toF6_inv, Fp6Exec.toF6_neg, Fp6Exec.toF6_zero]
  · have hd : Fp6Exec.toF6 a.c0 * Fp6Exec.toF6 a.c0 - M5.v₀ * (Fp6Exec.toF6 a.c1 * Fp6Exec.toF6 a.c1) ≠ 0 := by
      intro h0
      by_cases hc1 : Fp6Exec.toF6 a.c1 = 0
      · rw [hc1, mul_zero, mul_zero, sub_zero] at h0
        have hc0 : Fp6Exec.toF6 a.c0 = 0 := mul_self_eq_zero.mp h0
        exact ha (by simp [toF12, hc0, hc1])
      · have hsq : (Fp6Exec.toF6 a.c0 / Fp6Exec.toF6 a.c1) ^ 2 = M5.v₀ := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hc1)]; linear_combination h0
        exact M5.v₀_not_sq (Fp6Exec.toF6 a.c0 / Fp6Exec.toF6 a.c1) hsq
    apply mul_left_cancel₀ ha
    rw [mul_inv_cancel₀ ha]
    simp only [inv, toF12, Fp6Exec.toF6_mul, Fp6Exec.toF6_neg, Fp6Exec.toF6_inv,
      Fp6Exec.toF6_sub, Fp6Exec.toF6_mulV, map_mul, map_neg, map_inv₀, map_sub]
    have hd12 : algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) -
        algebraMap M5.F6 M5.F12 M5.v₀ * (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1)) ≠ 0 := by
      have hne := (map_ne_zero_iff _ (algebraMap M5.F6 M5.F12).injective).mpr hd
      simpa only [map_sub, map_mul] using hne
    have hcalc : (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) + algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * M5.w₁₂) *
        (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) - algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * M5.w₁₂) =
        algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) -
        algebraMap M5.F6 M5.F12 M5.v₀ * (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1)) := by
      have hw : M5.w₁₂ ^ 2 = algebraMap M5.F6 M5.F12 M5.v₀ := M5.w₁₂_sq
      linear_combination -(algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) ^ 2) * hw
    calc _ = ((algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) + algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * M5.w₁₂) *
          (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) - algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * M5.w₁₂)) *
          (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c0) -
            algebraMap M5.F6 M5.F12 M5.v₀ * (algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1) * algebraMap M5.F6 M5.F12 (Fp6Exec.toF6 a.c1)))⁻¹ := by ring
      _ = 1 := by rw [hcalc, mul_inv_cancel₀ hd12]

lemma toF12_powNat (n : ℕ) (a : Fp12Exec) : toF12 (powNat n a) = (toF12 a) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [powNat, toF12_one_def]
  | bit b m ih =>
    have h0 : mul one one = one := toF12_injective (by rw [toF12_mul_def, toF12_one_def, mul_one])
    rw [powNat, Nat.binaryRec_eq b m (by simp [h0])]
    cases b with
    | false =>
      change toF12 (mul (powNat m a) (powNat m a)) = (toF12 a) ^ (Nat.bit false m)
      rw [toF12_mul_def, ih, Nat.bit_false, ← pow_add, ← two_mul]
    | true =>
      change toF12 (mul (mul (powNat m a) (powNat m a)) a) = (toF12 a) ^ (Nat.bit true m)
      rw [toF12_mul_def, toF12_mul_def, ih, Nat.bit_true, ← pow_add, ← two_mul, ← pow_succ]

instance : Zero Fp12Exec := ⟨zero⟩
instance : One Fp12Exec := ⟨one⟩
instance : Add Fp12Exec := ⟨add⟩
instance : Neg Fp12Exec := ⟨neg⟩
instance : Sub Fp12Exec := ⟨sub⟩
instance : Mul Fp12Exec := ⟨mul⟩
instance : Inv Fp12Exec := ⟨inv⟩
instance : Div Fp12Exec := ⟨fun a b => mul a (inv b)⟩
instance : NatCast Fp12Exec := ⟨fun n => ofFp n⟩
instance : IntCast Fp12Exec := ⟨fun n => ofFp n⟩

lemma toF12_zero : toF12 0 = 0 := toF12_zero_def
lemma toF12_one : toF12 1 = 1 := toF12_one_def
lemma toF12_add (a b : Fp12Exec) : toF12 (a + b) = toF12 a + toF12 b := toF12_add_def a b
lemma toF12_neg (a : Fp12Exec) : toF12 (-a) = -toF12 a := toF12_neg_def a
lemma toF12_sub (a b : Fp12Exec) : toF12 (a - b) = toF12 a - toF12 b := toF12_sub_def a b
lemma toF12_mul (a b : Fp12Exec) : toF12 (a * b) = toF12 a * toF12 b := toF12_mul_def a b

instance : CommRing Fp12Exec where
  add_assoc a b c := toF12_injective (by simp only [toF12_add, add_assoc])
  zero_add a := toF12_injective (by simp only [toF12_add, toF12_zero, zero_add])
  add_zero a := toF12_injective (by simp only [toF12_add, toF12_zero, add_zero])
  nsmul := nsmulRec
  add_comm a b := toF12_injective (by simp only [toF12_add, add_comm])
  zsmul := zsmulRec
  neg_add_cancel a := toF12_injective (by simp only [toF12_add, toF12_neg, toF12_zero, neg_add_cancel])
  sub_eq_add_neg a b := toF12_injective (by simp only [toF12_sub, toF12_add, toF12_neg, sub_eq_add_neg])
  mul_assoc a b c := toF12_injective (by simp only [toF12_mul, mul_assoc])
  one_mul a := toF12_injective (by simp only [toF12_mul, toF12_one, one_mul])
  mul_one a := toF12_injective (by simp only [toF12_mul, toF12_one, mul_one])
  zero_mul a := toF12_injective (by simp only [toF12_mul, toF12_zero, zero_mul])
  mul_zero a := toF12_injective (by simp only [toF12_mul, toF12_zero, mul_zero])
  left_distrib a b c := toF12_injective (by simp only [toF12_mul, toF12_add, left_distrib])
  right_distrib a b c := toF12_injective (by simp only [toF12_mul, toF12_add, right_distrib])
  mul_comm a b := toF12_injective (by simp only [toF12_mul, mul_comm])
  npow := powNat
  npow_zero a := toF12_injective (by
    change toF12 (powNat 0 a) = toF12 one
    rw [toF12_powNat, pow_zero, toF12_one_def])
  npow_succ n a := toF12_injective (by
    change toF12 (powNat (n + 1) a) = toF12 (mul (powNat n a) a)
    rw [toF12_powNat, toF12_mul_def, toF12_powNat, pow_succ])
  natCast_zero := toF12_injective (by
    change toF12 (ofFp 0) = toF12 zero
    rw [toF12_ofFp, map_zero, toF12_zero_def])
  natCast_succ n := toF12_injective (by
    change toF12 (ofFp (n + 1 : ℕ)) = toF12 (add (ofFp n) one)
    rw [toF12_ofFp, toF12_add_def, toF12_ofFp, toF12_one_def, Nat.cast_add, Nat.cast_one, map_add, map_one])
  intCast_ofNat n := rfl
  intCast_negSucc n := toF12_injective (by
    change toF12 (ofFp (Int.negSucc n : ZMod bls12381_p)) = toF12 (neg (ofFp (n + 1 : ℕ)))
    rw [toF12_ofFp, toF12_neg_def, toF12_ofFp, Int.cast_negSucc, map_neg, Nat.cast_add, Nat.cast_one])

instance : Field Fp12Exec where
  exists_pair_ne := ⟨zero, one, fun h => zero_ne_one (toF12_zero_def.symm.trans ((congrArg toF12 h).trans toF12_one_def))⟩
  mul_inv_cancel a ha := toF12_injective (by
    change toF12 (mul a (inv a)) = toF12 one
    rw [toF12_mul_def, toF12_inv_def, toF12_one_def]
    exact mul_inv_cancel₀ (fun h => ha (toF12_injective (h.trans toF12_zero_def.symm))))
  inv_zero := toF12_injective (by
    change toF12 (inv zero) = toF12 zero
    rw [toF12_inv_def, toF12_zero_def, inv_zero])
  div_eq_mul_inv _ _ := rfl
  zpow := powInt
  zpow_zero' _ := rfl
  zpow_succ' n a := toF12_injective (by
    change toF12 (powNat (n + 1) a) = toF12 (mul (powNat n a) a)
    rw [toF12_powNat, toF12_mul_def, toF12_powNat, pow_succ])
  zpow_neg' _ _ := rfl
  nnqsmul := _
  qsmul := _

instance : Algebra (ZMod bls12381_p) Fp12Exec where
  algebraMap :=
    { toFun := ofFp
      map_one' := toF12_injective (by rw [toF12_ofFp, map_one]; exact toF12_one_def.symm)
      map_mul' := fun x y => toF12_injective (by
        change toF12 (ofFp (x * y)) = toF12 (mul (ofFp x) (ofFp y))
        rw [toF12_ofFp, toF12_mul_def, toF12_ofFp, toF12_ofFp, map_mul])
      map_zero' := toF12_injective (by rw [toF12_ofFp, map_zero]; exact toF12_zero_def.symm)
      map_add' := fun x y => toF12_injective (by
        change toF12 (ofFp (x + y)) = toF12 (add (ofFp x) (ofFp y))
        rw [toF12_ofFp, toF12_add_def, toF12_ofFp, toF12_ofFp, map_add]) }
  smul x a := ofFp x * a
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

/-- Extract the 12 canonical base-field coordinates in `0 .. bls12381_p - 1`. -/
def toNatList (a : Fp12Exec) : List ℕ :=
  [a.c0.c0.c0.val, a.c0.c0.c1.val, a.c0.c1.c0.val, a.c0.c1.c1.val, a.c0.c2.c0.val, a.c0.c2.c1.val,
   a.c1.c0.c0.val, a.c1.c0.c1.val, a.c1.c1.c0.val, a.c1.c1.c1.val, a.c1.c2.c0.val, a.c1.c2.c1.val]

end Fp12Exec

/-- Canonical tower generators in `Fp12Exec`. -/
def α_exec : Fp12Exec := ⟨⟨⟨0, 1⟩, Fp2Exec.zero, Fp2Exec.zero⟩, Fp6Exec.zero⟩
def v_exec : Fp12Exec := ⟨⟨Fp2Exec.zero, Fp2Exec.one, Fp2Exec.zero⟩, Fp6Exec.zero⟩
def w_exec : Fp12Exec := ⟨Fp6Exec.zero, Fp6Exec.one⟩

lemma toF12_α_exec : Fp12Exec.toF12 α_exec = M5.α₁₂ := by
  dsimp only [α_exec, Fp12Exec.toF12]
  rw [Fp6Exec.toF6_zero, map_zero, zero_mul, add_zero]
  dsimp only [Fp6Exec.toF6]
  rw [Fp2Exec.toF2_zero, map_zero, zero_mul, zero_mul, add_zero, add_zero]
  simp [Fp2Exec.toF2, M5.α₁₂, M5.algebraMap_F2_F12_apply]

lemma toF12_v_exec : Fp12Exec.toF12 v_exec = M5.v₁₂ := by
  dsimp only [v_exec, Fp12Exec.toF12]
  rw [Fp6Exec.toF6_zero, map_zero, zero_mul, add_zero]
  dsimp only [Fp6Exec.toF6]
  rw [Fp2Exec.toF2_zero, Fp2Exec.toF2_one]
  simp [M5.v₁₂]

lemma toF12_w_exec : Fp12Exec.toF12 w_exec = M5.w₁₂ := by
  simp [w_exec, Fp12Exec.toF12, Fp6Exec.toF6_zero, Fp6Exec.toF6_one]

theorem α_exec_sq_add_one : α_exec ^ 2 + 1 = 0 :=
  Fp12Exec.toF12_injective (by
    change Fp12Exec.toF12 (Fp12Exec.add (Fp12Exec.powNat 2 α_exec) Fp12Exec.one) =
      Fp12Exec.toF12 Fp12Exec.zero
    rw [Fp12Exec.toF12_add_def, Fp12Exec.toF12_powNat, toF12_α_exec, Fp12Exec.toF12_one_def,
      Fp12Exec.toF12_zero_def]
    exact M5.α₁₂_sq_add_one)

theorem v_exec_cube : v_exec ^ 3 = 1 + α_exec :=
  Fp12Exec.toF12_injective (by
    change Fp12Exec.toF12 (Fp12Exec.powNat 3 v_exec) =
      Fp12Exec.toF12 (Fp12Exec.add Fp12Exec.one α_exec)
    rw [Fp12Exec.toF12_powNat, toF12_v_exec, Fp12Exec.toF12_add_def, Fp12Exec.toF12_one_def,
      toF12_α_exec]
    exact M5.v₁₂_cube)

theorem w_exec_sq : w_exec ^ 2 = v_exec :=
  Fp12Exec.toF12_injective (by
    change Fp12Exec.toF12 (Fp12Exec.powNat 2 w_exec) = Fp12Exec.toF12 v_exec
    rw [Fp12Exec.toF12_powNat, toF12_w_exec, toF12_v_exec]
    exact M5.w₁₂_sq)

lemma nonsingular_G1_G2_exec :
    (bls12381Curve Fp12Exec).Nonsingular
      (algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G1x)
      (algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G1y) ∧
    (bls12381Curve Fp12Exec).Nonsingular
      ((algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2x0 +
        algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2x1 * α_exec) / w_exec ^ 2)
      ((algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2y0 +
        algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2y1 * α_exec) / w_exec ^ 3) := by
  obtain ⟨hG₁, hG₂, _⟩ := M5.bls12381_concrete_for_field Fp12Exec α_exec v_exec w_exec
    α_exec_sq_add_one v_exec_cube w_exec_sq
  exact ⟨hG₁, hG₂⟩

/-- Computable canonical `BLS12-381` `G₁` generator on `bls12381Curve Fp12Exec`. -/
def bls12381_G1_exec : (bls12381Curve Fp12Exec).Point :=
  Point.some
    (algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G1x)
    (algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G1y)
    nonsingular_G1_G2_exec.1

/-- Computable canonical `BLS12-381` `G₂` generator (untwisted into `E(𝔽_{p¹²})`). -/
def bls12381_G2_exec : (bls12381Curve Fp12Exec).Point :=
  Point.some
    ((algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2x0 +
      algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2x1 * α_exec) / w_exec ^ 2)
    ((algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2y0 +
      algebraMap (ZMod bls12381_p) Fp12Exec bls12381_G2y1 * α_exec) / w_exec ^ 3)
    nonsingular_G1_G2_exec.2

/-- Computable `BLS12-381` Miller loop (`|u|`-loop) + full final exponentiation via `millerLoopExec`. -/
def bls12381_pairing_exec : Fp12Exec × Fp12Exec :=
  let f := millerLoopExec (bls12381Curve Fp12Exec) bls12381_u_abs bls12381_G2_exec bls12381_G1_exec
  (f, f ^ bls12381_finalExp)

end EcPairingsMiller.Executable

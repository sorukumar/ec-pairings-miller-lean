/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.Defs
public import EcPairingsMiller.M1.LineDivisors
public import EcPairingsMiller.M2.EvalAt
public import EcPairingsMiller.M3.MillerDivisors
public import EcPairingsMiller.M4.FieldMapEval
public import EcPairingsMiller.M4.MillerExec
public import EcPairingsMiller.M4.OptimalAte
public import EcPairingsMiller.M5.PrimeCert
public import EcPairingsMiller.M5.TowerField
public import EcPairingsMiller.M5.MillerCert
public import EcPairingsMiller.M5.FinalExpCert
import Mathlib.Tactic

/-!
# Optimal-Ate Evaluation, Bilinearity, and Functorial Transport for BLS12-381

Combines the kernel-verified `F12` Miller loop and HHT final exponentiation certificates with
M4 Theorems 7 and 9 to establish in `F12`:
- `optimalAtePairing (bls12381Curve F12) (-(bls12381_u_abs : ℤ)) bls12381_r (bls12381_p ^ 12) G₂₀ G₁₀ =
    towerEval α₁₂ v₁₂ (-w₁₂) bls12381_pairing_vec`
- `(millerLoopExec (bls12381Curve F12) bls12381_u_abs G₂₀ (2 • G₁₀)) ^ bls12381_finalExp = e₀ ^ 2`
- `(millerLoopExec (bls12381Curve F12) bls12381_u_abs (2 • G₂₀) G₁₀) ^ bls12381_finalExp = e₀ ^ 2`

Then proves functorial transport of `millerLoopExec`, `millerLoopAux`, and `optimalAtePairing`
along any injective field homomorphism `φ : F →+* K`, and applies it to `towerLift K α v w`
to derive the universal `∀ K ...` clause of `bls12381_concrete_optimal_ate_evaluation`.
-/

@[expose] public section

namespace EcPairingsMiller.M5

open scoped BigOperators
open WeierstrassCurve.Affine

section CurveAndParamFacts

/-- The discriminant `Δ = -6912` of `bls12381Curve F12` is nonzero. -/
lemma bls12381Curve_F12_Delta_ne_zero : (bls12381Curve F12).Δ ≠ 0 := by
  have hinv : (6912 * 739449797745669742678604977931821413183324560338847376963113171271757583575925919110722237036711950662093603307125) % bls12381_p = 1 := rfl
  have h6912_fp : (6912 : ZMod bls12381_p) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun k : ℕ => (k : ZMod bls12381_p)) hinv
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h0, zero_mul] at hc
    exact zero_ne_one hc
  have h6912_F12 : (6912 : F12) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod bls12381_p) F12)]
    exact (map_ne_zero_iff _ (algebraMap (ZMod bls12381_p) F12).injective).mpr h6912_fp
  have hΔ : (bls12381Curve F12).Δ = -(6912 : F12) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact neg_ne_zero.mpr h6912_F12

/-- `bls12381Curve F12` has strictly more than 8 rational points (its order is divisible by `r`). -/
lemma bls12381Curve_F12_card_gt_eight :
    8 < Nat.card ((bls12381Curve (ZMod bls12381_p)).baseChange F12).Point := by
  rw [bls12381Curve_baseChange_eq]
  have hfin : Finite (bls12381Curve F12).Point := by
    let emb : (bls12381Curve F12).Point → Option (F12 × F12) := fun P =>
      match P with
      | .zero => none
      | .some x y _ => some (x, y)
    have hinj : Function.Injective emb := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
      · rfl
      · cases h
      · cases h
      · simp only [emb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    exact Finite.of_injective emb hinj
  have : Finite (bls12381Curve F12).Point := hfin
  have : Fact bls12381_r.Prime := ⟨bls12381_r_prime⟩
  have hG1_ne : G₁₀ ≠ 0 := by simp [G₁₀]
  have hord : addOrderOf G₁₀ = bls12381_r := addOrderOf_eq_prime bls12381_r_smul_G₁₀ hG1_ne
  have hdvd : bls12381_r ∣ Nat.card (bls12381Curve F12).Point := by
    rw [← hord]
    exact addOrderOf_dvd_natCard G₁₀
  have hpos : 0 < Nat.card (bls12381Curve F12).Point := Nat.card_pos
  have hle : bls12381_r ≤ Nat.card (bls12381Curve F12).Point := Nat.le_of_dvd hpos hdvd
  have hr8 : 8 < bls12381_r := by norm_num [bls12381_r]
  omega

lemma bls12381_r_eq_u_poly_int :
    (bls12381_r : ℤ) = (bls12381_u_abs : ℤ) ^ 4 - (bls12381_u_abs : ℤ) ^ 2 + 1 := by
  have h := congr_arg (Nat.cast (R := ℤ)) bls12381_r_eq_u_poly
  push_cast at h
  linarith

lemma bls12381_r_dvd_u6_add_one :
    (bls12381_r : ℤ) ∣ (-(bls12381_u_abs : ℤ)) ^ 6 + 1 := by
  refine ⟨(bls12381_u_abs : ℤ) ^ 2 + 1, ?_⟩
  rw [bls12381_r_eq_u_poly_int]
  ring

lemma bls12381_r_dvd_u12_sub_one :
    (bls12381_r : ℤ) ∣ (-(bls12381_u_abs : ℤ)) ^ 12 - 1 := by
  refine ⟨(bls12381_u_abs : ℤ) ^ 8 + (bls12381_u_abs : ℤ) ^ 6 - (bls12381_u_abs : ℤ) ^ 2 - 1, ?_⟩
  rw [bls12381_r_eq_u_poly_int]
  ring

lemma bls12381_u_sub_one_gcd_r :
    Int.gcd (-(bls12381_u_abs : ℤ) - 1) bls12381_r = 1 := by
  set u : ℤ := -(bls12381_u_abs : ℤ)
  have hr : (bls12381_r : ℤ) = u ^ 4 - u ^ 2 + 1 := by
    rw [bls12381_r_eq_u_poly_int]; dsimp only [u]; ring
  set g : ℕ := Int.gcd (u - 1) (bls12381_r : ℤ)
  have hd1 : (g : ℤ) ∣ u - 1 := Int.gcd_dvd_left (u - 1) (bls12381_r : ℤ)
  have hd2 : (g : ℤ) ∣ (bls12381_r : ℤ) := Int.gcd_dvd_right (u - 1) (bls12381_r : ℤ)
  have hd_one : (g : ℤ) ∣ 1 := by
    have hcomb : (g : ℤ) ∣ (bls12381_r : ℤ) - (u - 1) * (u ^ 3 + u ^ 2) :=
      dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
    have heq : (bls12381_r : ℤ) - (u - 1) * (u ^ 3 + u ^ 2) = 1 := by rw [hr]; ring
    rwa [heq] at hcomb
  have hg1 : g ∣ 1 := Int.ofNat_dvd.mp hd_one
  exact Nat.dvd_one.mp hg1

lemma bls12381_c_gcd_r :
    Int.gcd (∑ i ∈ Finset.range 12,
      (-(bls12381_u_abs : ℤ)) ^ (11 - i) * (bls12381_p : ℤ) ^ i) bls12381_r = 1 := by
  set u : ℤ := -(bls12381_u_abs : ℤ)
  set c : ℤ := ∑ i ∈ Finset.range 12, u ^ (11 - i) * (bls12381_p : ℤ) ^ i
  have : Fact bls12381_r.Prime := ⟨bls12381_r_prime⟩
  have hp_mod : ((bls12381_p : ℤ) : ZMod bls12381_r) = (u : ZMod bls12381_r) := by
    set q3 : ℕ := (bls12381_u_abs + 1) / 3
    have hpZ : (bls12381_p : ℤ) - u = ((q3 * (bls12381_u_abs + 1) : ℕ) : ℤ) * (bls12381_r : ℤ) := by
      have h := congr_arg (Nat.cast (R := ℤ)) bls12381_p_add_u_eq
      change ((bls12381_p + bls12381_u_abs : ℕ) : ℤ) =
        ((q3 * (bls12381_u_abs + 1) * bls12381_r : ℕ) : ℤ) at h
      rw [Nat.cast_add, Nat.cast_mul] at h
      dsimp only [u]
      linarith
    have h0 : (((bls12381_p : ℤ) - u : ℤ) : ZMod bls12381_r) = 0 := by
      rw [hpZ]; simp
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  have hc_mod : (c : ZMod bls12381_r) = 12 * (u : ZMod bls12381_r) ^ 11 := by
    dsimp only [c]
    rw [Int.cast_sum]
    have hterm : ∀ i ∈ Finset.range 12,
        ((u ^ (11 - i) * (bls12381_p : ℤ) ^ i : ℤ) : ZMod bls12381_r) = (u : ZMod bls12381_r) ^ 11 := by
      intro i hi
      have hi' : i < 12 := Finset.mem_range.mp hi
      rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, hp_mod, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have hc_ne : (c : ZMod bls12381_r) ≠ 0 := by
    rw [hc_mod]
    have h12 : (12 : ZMod bls12381_r) ≠ 0 := by
      intro h0
      have hd : bls12381_r ∣ 12 := (ZMod.natCast_eq_zero_iff 12 bls12381_r).mp h0
      have hle : bls12381_r ≤ 12 := Nat.le_of_dvd (by omega) hd
      have hgt : 12 < bls12381_r := by norm_num [bls12381_r]
      omega
    have hu_ne : (u : ZMod bls12381_r) ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := bls12381_r_dvd_u12_sub_one
      have h1 : ((u ^ 12 - 1 : ℤ) : ZMod bls12381_r) = 0 := by
        rw [hq, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      rw [Int.cast_sub, Int.cast_pow, Int.cast_one, h0, zero_pow (by omega), zero_sub,
        neg_eq_zero] at h1
      exact one_ne_zero h1
    exact mul_ne_zero h12 (pow_ne_zero 11 hu_ne)
  set g : ℕ := Int.gcd c (bls12381_r : ℤ)
  have hg_dvd_r : g ∣ bls12381_r := Int.ofNat_dvd.mp (Int.gcd_dvd_right c (bls12381_r : ℤ))
  rcases bls12381_r_prime.eq_one_or_self_of_dvd g hg_dvd_r with hg1 | hgr
  · exact hg1
  · exfalso
    have hr_dvd_c : (bls12381_r : ℤ) ∣ c := by
      rw [← hgr]; exact Int.gcd_dvd_left c (bls12381_r : ℤ)
    obtain ⟨k, hk⟩ := hr_dvd_c
    apply hc_ne
    rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end CurveAndParamFacts

section OptimalAteInF12

/-- Eigenvalue disjointness: if `π Q = u • Q`, `r • Q = 0`, `π P = P`, `P ≠ 0`, and
`gcd(u - 1, r) = 1`, then `P` is not any integer multiple of `Q`. -/
private lemma point_ne_zsmul_of_frob {G : Type*} [AddCommGroup G]
    (π : G →+ G) {r : ℕ} {u : ℤ} (hu1 : Int.gcd (u - 1) r = 1)
    {Q P : G} (hQ : r • Q = 0) (hπQ : π Q = u • Q) (hπP : π P = P) (hP0 : P ≠ 0) :
    ∀ a : ℤ, P ≠ a • Q := by
  intro a hPa
  apply hP0
  have huP : (u - 1) • P = 0 := by
    calc (u - 1) • P = u • P - P := by rw [sub_smul, one_zsmul]
      _ = u • (a • Q) - a • Q := by rw [hPa]
      _ = a • (u • Q) - a • Q := by rw [← mul_zsmul, mul_comm u a, mul_zsmul]
      _ = a • (π Q) - a • Q := by rw [hπQ]
      _ = π (a • Q) - a • Q := by rw [map_zsmul]
      _ = π P - P := by rw [← hPa]
      _ = 0 := by rw [hπP, sub_self]
  have hrP : (r : ℤ) • P = 0 := by
    rw [hPa, ← mul_zsmul, mul_comm (r : ℤ) a, mul_zsmul, natCast_zsmul, hQ, smul_zero]
  have hbez : (1 : ℤ) = (u - 1) * Int.gcdA (u - 1) (r : ℤ) + (r : ℤ) * Int.gcdB (u - 1) (r : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (u - 1) (r : ℤ)
    rw [hu1] at h
    simpa using h
  calc P = (1 : ℤ) • P := (one_zsmul P).symm
    _ = ((u - 1) * Int.gcdA (u - 1) (r : ℤ) + (r : ℤ) * Int.gcdB (u - 1) (r : ℤ)) • P := by
        rw [← hbez]
    _ = Int.gcdA (u - 1) (r : ℤ) • ((u - 1) • P) + Int.gcdB (u - 1) (r : ℤ) • ((r : ℤ) • P) := by
        rw [add_smul, mul_comm (u - 1), mul_zsmul, mul_comm (r : ℤ), mul_zsmul]
    _ = 0 := by rw [huP, hrP, smul_zero, smul_zero, add_zero]

private lemma nsmul_ne_zero_of_prime_order {G : Type*} [AddCommGroup G]
    {r n : ℕ} (hr : Nat.Prime r) (hn1 : 1 ≤ n) (hnr : n < r)
    {P : G} (hP0 : P ≠ 0) (hrP : r • P = 0) :
    n • P ≠ 0 := by
  intro hn0
  have : Fact r.Prime := ⟨hr⟩
  have hord : addOrderOf P = r := addOrderOf_eq_prime hrP hP0
  have hdvd : r ∣ n := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hn0
  have hle : r ≤ n := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma frob_iter6_neg_of_dvd {G : Type*} [AddCommGroup G] (π : G →+ G)
    {r u : ℕ} (h6 : (r : ℤ) ∣ (-(u : ℤ)) ^ 6 + 1)
    {Q : G} (hrQ : r • Q = 0) (hπQ : π Q = (-(u : ℤ)) • Q) :
    π^[6] (u • Q) = -(u • Q) := by
  have hiter : ∀ k : ℕ, π^[k] Q = ((-(u : ℤ)) ^ k) • Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zsmul, hπQ, ← mul_zsmul, pow_succ]
  have hπ6Q : π^[6] Q = -Q := by
    obtain ⟨q, hq⟩ := h6
    have hsum : ((-(u : ℤ)) ^ 6 + 1) • Q = 0 := by
      rw [hq, mul_comm, mul_zsmul, natCast_zsmul, hrQ, smul_zero]
    rw [add_smul, one_zsmul] at hsum
    rw [hiter 6]
    exact eq_neg_of_add_eq_zero_left hsum
  have hcomm : ∀ (k : ℕ) (x : G), π^[k] (u • x) = u • (π^[k] x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_nsmul]
  rw [hcomm 6 Q, hπ6Q, show u • (-Q) = -(u • Q) from map_neg (nsmulAddMonoidHom (α := G) u) Q]

private lemma frob_iter_some_coords (n : ℕ) {x y : F12}
    (h : ((bls12381Curve (ZMod bls12381_p)).baseChange F12).Nonsingular x y) :
    ∃ h' : ((bls12381Curve (ZMod bls12381_p)).baseChange F12).Nonsingular
        (x ^ (bls12381_p ^ n)) (y ^ (bls12381_p ^ n)),
      (Point.map (W' := bls12381Curve (ZMod bls12381_p)) (frobAlgHom bls12381_p F12))^[n]
        (Point.some x y h) = Point.some (x ^ (bls12381_p ^ n)) (y ^ (bls12381_p ^ n)) h' := by
  induction n with
  | zero => exact ⟨by simpa using h, by simp⟩
  | succ k ih =>
    obtain ⟨hk, hpt⟩ := ih
    have hx : frobAlgHom bls12381_p F12 (x ^ (bls12381_p ^ k)) = x ^ (bls12381_p ^ (k + 1)) := by
      change (x ^ (bls12381_p ^ k)) ^ bls12381_p = _; rw [← pow_mul, ← pow_succ]
    have hy : frobAlgHom bls12381_p F12 (y ^ (bls12381_p ^ k)) = y ^ (bls12381_p ^ (k + 1)) := by
      change (y ^ (bls12381_p ^ k)) ^ bls12381_p = _; rw [← pow_mul, ← pow_succ]
    have hstep := Point.map_some (W' := bls12381Curve (ZMod bls12381_p)) (frobAlgHom bls12381_p F12) hk
    simp only [hx, hy] at hstep
    exact ⟨_, by rw [Function.iterate_succ_apply', hpt, hstep]⟩

/-- Abstract-exponent helper: if `v ≠ 0`, `v ^ (p ^ 6) = v`, and `(p ^ 6 - 1) ∣ E`, then `v ^ E = 1`. -/
private lemma pow_eq_one_of_pow_p6_eq_self {p E q : ℕ} (hp : 1 ≤ p)
    (hE : E = (p ^ 6 - 1) * q) {v : F12} (hv0 : v ≠ 0) (hv6 : v ^ (p ^ 6) = v) :
    v ^ E = 1 := by
  have hp6 : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp
  have hv_sub : v ^ (p ^ 6 - 1) = 1 := by
    apply mul_right_cancel₀ hv0
    rw [← pow_succ, Nat.sub_add_cancel hp6, hv6, one_mul]
  rw [hE, pow_mul, hv_sub, one_pow]

/-- Core identity on `W_bc = (bls12381Curve (ZMod p)).baseChange F12`: for any nonzero
`Q ∈ G₂` (`r • Q = 0, π Q = -|u| • Q`) and nonzero `P ∈ G₁` (`π P = P`),
`optimalAtePairing W_bc (-|u|) r (p^12) Q P = ((millerLoopExec W_bc |u| Q P) ^ finalExp)⁻¹`. -/
private lemma optimalAte_eq_millerExec_finalExp_inv
    {Q P : ((bls12381Curve (ZMod bls12381_p)).baseChange F12).Point}
    (hQ0 : Q ≠ 0) (hP0 : P ≠ 0)
    (hrQ : bls12381_r • Q = 0)
    (hπQ : Point.map (W' := bls12381Curve (ZMod bls12381_p)) (frobAlgHom bls12381_p F12) Q =
      (-(bls12381_u_abs : ℤ)) • Q)
    (hπP : Point.map (W' := bls12381Curve (ZMod bls12381_p)) (frobAlgHom bls12381_p F12) P = P) :
    let W_bc := (bls12381Curve (ZMod bls12381_p)).baseChange F12
    optimalAtePairing W_bc (-(bls12381_u_abs : ℤ)) bls12381_r (bls12381_p ^ 12) Q P =
      ((millerLoopExec W_bc bls12381_u_abs Q P) ^ bls12381_finalExp)⁻¹ := by
  intro W_bc
  let π := Point.map (W' := bls12381Curve (ZMod bls12381_p)) (frobAlgHom bls12381_p F12)
  have hΔ : W_bc.Δ ≠ 0 := by
    dsimp only [W_bc]; rw [bls12381Curve_baseChange_eq]; exact bls12381Curve_F12_Delta_ne_zero
  have hdisj : ∀ a : ℤ, P ≠ a • Q :=
    point_ne_zsmul_of_frob π bls12381_u_sub_one_gcd_r hrQ hπQ hπP hP0
  have havoid : ∀ k : ℕ, 1 ≤ k → k ≤ bls12381_u_abs → P ≠ k • Q ∧ P ≠ -(k • Q) := by
    intro k _ _
    exact ⟨by simpa [natCast_zsmul] using hdisj (k : ℤ),
      by simpa [neg_zsmul, natCast_zsmul] using hdisj (-(k : ℤ))⟩
  have hu1 : 1 ≤ bls12381_u_abs := by norm_num [bls12381_u_abs]
  have hur : bls12381_u_abs < bls12381_r := by norm_num [bls12381_u_abs, bls12381_r]
  have hmiller_exec : millerLoopExec W_bc bls12381_u_abs Q P =
      evalAt W_bc P (millerFun W_bc bls12381_u_abs Q) :=
    (executable_miller_loop_eq_divisor_function_proof W_bc hΔ bls12381_u_abs hu1 Q P hP0 havoid).2
  have hP_ne_Q : P ≠ Q := by simpa using (havoid 1 le_rfl hu1).1
  have hP_ne_uQ : P ≠ bls12381_u_abs • Q := (havoid bls12381_u_abs hu1 le_rfl).1
  have hP_ne_neguQ : P ≠ -(bls12381_u_abs • Q) := (havoid bls12381_u_abs hu1 le_rfl).2
  have hord_m : ordAt W_bc P (millerFun W_bc bls12381_u_abs Q) = 0 := by
    rw [← principalDivisor_apply W_bc hΔ (millerFun W_bc bls12381_u_abs Q) P,
      principalDivisor_millerFun W_bc hΔ Q bls12381_u_abs hu1]
    simp [hP_ne_Q.symm, hP_ne_uQ.symm, hP0.symm]
  have hord_v : ordAt W_bc P (vertFun W_bc (bls12381_u_abs • Q)) = 0 :=
    ordAt_vertFun_eq_zero W_bc hΔ (bls12381_u_abs • Q) hP0 hP_ne_uQ hP_ne_neguQ
  have hord_mv : ordAt W_bc P (millerFun W_bc bls12381_u_abs Q * vertFun W_bc (bls12381_u_abs • Q)) = 0 := by
    rw [ordAt_mul W_bc hΔ P (millerFun_ne_zero W_bc bls12381_u_abs Q) (vertFun_ne_zero W_bc _),
      hord_m, hord_v, add_zero]
  -- Evaluate `millerFunInt W_bc (-|u|) Q` at `P`
  have hu_neg : ¬ (0 : ℤ) ≤ -(bls12381_u_abs : ℤ) := by omega
  have heval_int : evalAt W_bc P (millerFunInt W_bc (-(bls12381_u_abs : ℤ)) Q) =
      (millerLoopExec W_bc bls12381_u_abs Q P * vertEvalExec W_bc (bls12381_u_abs • Q) P)⁻¹ := by
    unfold millerFunInt
    simp only [hu_neg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    rw [evalAt_inv W_bc hΔ P (mul_ne_zero (millerFun_ne_zero W_bc bls12381_u_abs Q) (vertFun_ne_zero W_bc _)) hord_mv,
      evalAt_mul W_bc hΔ P (Or.inr hord_m.ge) (Or.inr hord_v.ge),
      ← hmiller_exec, ← vertEvalExec_eq_evalAt W_bc hΔ (bls12381_u_abs • Q) hP0]
  -- Show `vertEvalExec W_bc (|u| • Q) P` is nonzero and fixed by `x ↦ x^(p^6)`, hence killed by `^ finalExp`.
  have hv_ne : vertEvalExec W_bc (bls12381_u_abs • Q) P ≠ 0 := by
    rw [vertEvalExec_eq_evalAt W_bc hΔ (bls12381_u_abs • Q) hP0]
    exact evalAt_ne_zero_of_ordAt_eq_zero W_bc hΔ P (vertFun_ne_zero W_bc _) hord_v
  have huQ_ne : bls12381_u_abs • Q ≠ 0 :=
    nsmul_ne_zero_of_prime_order bls12381_r_prime hu1 hur hQ0 hrQ
  have hv_p6 : (vertEvalExec W_bc (bls12381_u_abs • Q) P) ^ (bls12381_p ^ 6) =
      vertEvalExec W_bc (bls12381_u_abs • Q) P := by
    cases hP_eq : P with
    | zero => exact absurd hP_eq hP0
    | some xP yP hP =>
      cases hR_eq : bls12381_u_abs • Q with
      | zero => exact absurd hR_eq huQ_ne
      | some xR yR hR =>
        simp only [vertEvalExec]
        -- `xP ^ (p ^ 6) = xP` from `π P = P`
        have hxP_p6 : xP ^ (bls12381_p ^ 6) = xP := by
          have hiterP : π^[6] P = P := by
            have hstep : ∀ k : ℕ, π^[k] P = P := by
              intro k; induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hπP
            exact hstep 6
          rw [hP_eq] at hiterP
          obtain ⟨_, hcoords⟩ := frob_iter_some_coords 6 hP
          rw [hcoords, Point.some.injEq] at hiterP
          exact hiterP.1
        -- `xR ^ (p ^ 6) = xR` from `π^[6] (u • Q) = -(u • Q)`
        have hxR_p6 : xR ^ (bls12381_p ^ 6) = xR := by
          have hneg := frob_iter6_neg_of_dvd π bls12381_r_dvd_u6_add_one hrQ hπQ
          rw [hR_eq] at hneg
          obtain ⟨_, hcoords⟩ := frob_iter_some_coords 6 hR
          rw [hcoords] at hneg
          change Point.some (xR ^ (bls12381_p ^ 6)) (yR ^ (bls12381_p ^ 6)) _ =
            Point.some xR (W_bc.negY xR yR) _ at hneg
          rw [Point.some.injEq] at hneg
          exact hneg.1
        -- `frobenius^6` is a ring hom in `CharP F12 bls12381_p`
        let f1 : F12 →+* F12 := frobenius F12 bls12381_p
        let f2 : F12 →+* F12 := f1.comp f1
        let f6 : F12 →+* F12 := f2.comp (f2.comp f2)
        have hf6 : ∀ a : F12, f6 a = a ^ (bls12381_p ^ 6) := by
          intro a
          simp only [f6, f2, f1, RingHom.comp_apply, frobenius_def, ← pow_mul]
          congr 1
        rw [← hf6, map_sub, hf6, hf6, hxP_p6, hxR_p6]
  have hv_pow : (vertEvalExec W_bc (bls12381_u_abs • Q) P) ^ bls12381_finalExp = 1 := by
    have hE : bls12381_finalExp = (bls12381_p ^ 6 - 1) * ((bls12381_p ^ 2 + 1) * bls12381_hardExp) := by
      rw [bls12381_finalExp_eq_hht, mul_assoc]
    exact pow_eq_one_of_pow_p6_eq_self (by norm_num [bls12381_p]) hE hv_ne hv_p6
  -- Assemble `optimalAtePairing`
  have hQP : ¬ (Q = 0 ∨ P = 0) := by rintro (h | h); exact hQ0 h; exact hP0 h
  unfold optimalAtePairing
  simp only [hQP, ↓reduceIte]
  change (evalAt W_bc P (millerFunInt W_bc (-(bls12381_u_abs : ℤ)) Q)) ^ bls12381_finalExp = _
  rw [heval_int, inv_pow, mul_pow, hv_pow, mul_one]

/-- Transport of `optimalAte`, bilinearity on `2 • G₁`, and bilinearity on `2 • G₂`
from `W_bc = (bls12381Curve (ZMod p)).baseChange F12` to `bls12381Curve F12` (abstract scalars). -/
private lemma transfer_bc_to_F12
    {W₁ W₂ : WeierstrassCurve.Affine F12} (hW : W₁ = W₂) {u r q E : ℕ}
    {x₁ y₁ x₂ y₂ : F12}
    (h₁ : W₁.Nonsingular x₁ y₁) (h₂ : W₁.Nonsingular x₂ y₂)
    (h₁' : W₂.Nonsingular x₁ y₁) (h₂' : W₂.Nonsingular x₂ y₂)
    {e₀ e₀_inv : F12}
    (h1 : optimalAtePairing W₁ (-(u : ℤ)) r q (.some x₂ y₂ h₂) (.some x₁ y₁ h₁) = e₀_inv)
    (h2 : (millerLoopExec W₁ u (.some x₂ y₂ h₂) (2 • (.some x₁ y₁ h₁))) ^ E = e₀ ^ 2)
    (h3 : (millerLoopExec W₁ u (2 • (.some x₂ y₂ h₂)) (.some x₁ y₁ h₁)) ^ E = e₀ ^ 2) :
    optimalAtePairing W₂ (-(u : ℤ)) r q (.some x₂ y₂ h₂') (.some x₁ y₁ h₁') = e₀_inv ∧
    (millerLoopExec W₂ u (.some x₂ y₂ h₂') (2 • (.some x₁ y₁ h₁'))) ^ E = e₀ ^ 2 ∧
    (millerLoopExec W₂ u (2 • (.some x₂ y₂ h₂')) (.some x₁ y₁ h₁')) ^ E = e₀ ^ 2 := by
  subst hW
  exact ⟨h1, h2, h3⟩

/-- All optimal-Ate and bilinearity identities in the canonical field `F12`. -/
theorem bls12381_F12_ate_and_bilinearity :
    let e₀ := towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec
    optimalAtePairing (bls12381Curve F12) (-(bls12381_u_abs : ℤ)) bls12381_r (bls12381_p ^ 12) G₂₀ G₁₀ =
      towerEval α₁₂ v₁₂ (-w₁₂) bls12381_pairing_vec ∧
    (millerLoopExec (bls12381Curve F12) bls12381_u_abs G₂₀ (2 • G₁₀)) ^ bls12381_finalExp = e₀ ^ 2 ∧
    (millerLoopExec (bls12381Curve F12) bls12381_u_abs (2 • G₂₀) G₁₀) ^ bls12381_finalExp = e₀ ^ 2 := by
  let W_bc := (bls12381Curve (ZMod bls12381_p)).baseChange F12
  let π := Point.map (W' := bls12381Curve (ZMod bls12381_p)) (frobAlgHom bls12381_p F12)
  have hG₁_bc : W_bc.Nonsingular G₁₀_x G₁₀_y := by
    dsimp only [W_bc]; rw [bls12381Curve_baseChange_eq]; exact hG₁₀
  have hG₂_bc : W_bc.Nonsingular (untwistX G₂'_x) (untwistY G₂'_y) := by
    dsimp only [W_bc]; rw [bls12381Curve_baseChange_eq]; exact hG₂₀
  let G₁_bc : W_bc.Point := Point.some G₁₀_x G₁₀_y hG₁_bc
  let G₂_bc : W_bc.Point := Point.some (untwistX G₂'_x) (untwistY G₂'_y) hG₂_bc
  have hG₁_ne : G₁_bc ≠ 0 := by simp [G₁_bc]
  have hG₂_ne : G₂_bc ≠ 0 := by simp [G₂_bc]
  -- Transport `r • G₁₀ = 0`, `r • G₂₀ = 0`, and `millerLoopExec = f₀` to `W_bc` (abstract scalars).
  have hnsmul_eq : ∀ {W₁ W₂ : WeierstrassCurve.Affine F12} (hW : W₁ = W₂) (r : ℕ)
      {x y : F12} (h₁ : W₁.Nonsingular x y) (h₂ : W₂.Nonsingular x y),
      r • (Point.some x y h₁ : W₁.Point) = 0 → r • (Point.some x y h₂ : W₂.Point) = 0 := by
    intro W₁ W₂ hW r x y h₁ h₂ hr; subst hW; exact hr
  have hrG₁ : bls12381_r • G₁_bc = 0 :=
    hnsmul_eq bls12381Curve_baseChange_eq.symm bls12381_r hG₁₀ hG₁_bc bls12381_r_smul_G₁₀
  have hrG₂ : bls12381_r • G₂_bc = 0 :=
    hnsmul_eq bls12381Curve_baseChange_eq.symm bls12381_r hG₂₀ hG₂_bc bls12381_r_smul_G₂₀
  have hmiller_bc : millerLoopExec W_bc bls12381_u_abs G₂_bc G₁_bc =
      towerEval α₁₂ v₁₂ w₁₂ bls12381_miller_vec := by
    have htr : ∀ {W₁ W₂ : WeierstrassCurve.Affine F12} (hW : W₁ = W₂) (u : ℕ)
        {x₁ y₁ x₂ y₂ : F12} (h₁ : W₁.Nonsingular x₁ y₁) (h₂ : W₁.Nonsingular x₂ y₂)
        (h₁' : W₂.Nonsingular x₁ y₁) (h₂' : W₂.Nonsingular x₂ y₂) (v : F12),
        millerLoopExec W₁ u (.some x₂ y₂ h₂) (.some x₁ y₁ h₁) = v →
        millerLoopExec W₂ u (.some x₂ y₂ h₂') (.some x₁ y₁ h₁') = v := by
      intro W₁ W₂ hW u x₁ y₁ x₂ y₂ h₁ h₂ h₁' h₂' v hv; subst hW; exact hv
    exact htr bls12381Curve_baseChange_eq.symm bls12381_u_abs hG₁₀ hG₂₀ hG₁_bc hG₂_bc _
      bls12381_miller_exec_eq
  -- Frobenius actions on `G₁_bc` and `G₂_bc`
  have hπG₁ : π G₁_bc = G₁_bc := by
    dsimp only [π, G₁_bc]
    rw [Point.map_some, Point.some.injEq]
    exact ⟨AlgHom.commutes (frobAlgHom bls12381_p F12) _, AlgHom.commutes (frobAlgHom bls12381_p F12) _⟩
  have hπG₂ : π G₂_bc = (-(bls12381_u_abs : ℤ)) • G₂_bc := frob_G₂₀_eq_neg_u_smul
  -- Exact optimal-Ate value on `(G₂_bc, G₁_bc)`
  have hate_val : optimalAtePairing W_bc (-(bls12381_u_abs : ℤ)) bls12381_r (bls12381_p ^ 12) G₂_bc G₁_bc =
      towerEval α₁₂ v₁₂ (-w₁₂) bls12381_pairing_vec := by
    rw [optimalAte_eq_millerExec_finalExp_inv hG₂_ne hG₁_ne hrG₂ hπG₂ hπG₁,
      hmiller_bc, bls12381_finalExp_eval, bls12381_pairing_inv]
  -- Invoke M4 Theorem 9 (`optimal_ate_pairing_bilinear_and_tate_relation_proof`) on `W_bc`
  have hΔ_bc : W_bc.Δ ≠ 0 := by
    dsimp only [W_bc]; rw [bls12381Curve_baseChange_eq]; exact bls12381Curve_F12_Delta_ne_zero
  have hthm9 := optimal_ate_pairing_bilinear_and_tate_relation_proof
    (p := bls12381_p) (k := 12) (r := bls12381_r) (K := F12)
    (hk := by omega)
    (hr := by norm_num [bls12381_r])
    (hr_dvd := bls12381_r_dvd_p12_sub_one)
    (hcardK := fintype_card_F12)
    (W₀ := bls12381Curve (ZMod bls12381_p))
    (hΔ := hΔ_bc)
    (hcardE := bls12381Curve_F12_card_gt_eight)
    (u := -(bls12381_u_abs : ℤ))
    (hu := by norm_num [bls12381_u_abs])
    (huk := bls12381_r_dvd_u12_sub_one)
    (hu1 := bls12381_u_sub_one_gcd_r)
  have hbil := hthm9.2 bls12381_c_gcd_r
  have hbil_Q := hbil.1
  have hbil_P := hbil.2.1
  -- Deduce `(millerLoopExec W_bc |u| G₂_bc (2 • G₁_bc)) ^ finalExp = e₀ ^ 2`
  have h2lt : 2 < bls12381_r := by norm_num [bls12381_r]
  have h2G₁_ne : 2 • G₁_bc ≠ 0 :=
    nsmul_ne_zero_of_prime_order bls12381_r_prime (by omega) h2lt hG₁_ne hrG₁
  have hπ2G₁ : π (2 • G₁_bc) = 2 • G₁_bc := by rw [map_nsmul, hπG₁]
  have hbil1_bc : (millerLoopExec W_bc bls12381_u_abs G₂_bc (2 • G₁_bc)) ^ bls12381_finalExp =
      (towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec) ^ 2 := by
    have hinv_eq : ((millerLoopExec W_bc bls12381_u_abs G₂_bc (2 • G₁_bc)) ^ bls12381_finalExp)⁻¹ =
        ((towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec) ^ 2)⁻¹ := by
      rw [← optimalAte_eq_millerExec_finalExp_inv hG₂_ne h2G₁_ne hrG₂ hπG₂ hπ2G₁,
        two_nsmul, hbil_P G₂_bc G₁_bc G₁_bc hrG₂ hπG₂ hπG₁ hπG₁,
        hate_val, ← bls12381_pairing_inv, sq, mul_inv]
    exact inv_injective hinv_eq
  -- Deduce `(millerLoopExec W_bc |u| (2 • G₂_bc) G₁_bc) ^ finalExp = e₀ ^ 2`
  have h2G₂_ne : 2 • G₂_bc ≠ 0 :=
    nsmul_ne_zero_of_prime_order bls12381_r_prime (by omega) h2lt hG₂_ne hrG₂
  have hr2G₂ : bls12381_r • (2 • G₂_bc) = 0 := by
    have hcomm : ∀ (r : ℕ) (x : W_bc.Point), r • x = 0 → r • (2 • x) = 0 := by
      intro r x hx; rw [two_nsmul, nsmul_add, hx, add_zero]
    exact hcomm bls12381_r G₂_bc hrG₂
  have hπ2G₂ : π (2 • G₂_bc) = (-(bls12381_u_abs : ℤ)) • (2 • G₂_bc) := by
    have hstep : ∀ (u : ℤ) (x : W_bc.Point), π x = u • x → π (2 • x) = u • (2 • x) := by
      intro u x hx; rw [two_nsmul, map_add, hx, smul_add]
    exact hstep (-(bls12381_u_abs : ℤ)) G₂_bc hπG₂
  have hbil2_bc : (millerLoopExec W_bc bls12381_u_abs (2 • G₂_bc) G₁_bc) ^ bls12381_finalExp =
      (towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec) ^ 2 := by
    have hinv_eq : ((millerLoopExec W_bc bls12381_u_abs (2 • G₂_bc) G₁_bc) ^ bls12381_finalExp)⁻¹ =
        ((towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec) ^ 2)⁻¹ := by
      rw [← optimalAte_eq_millerExec_finalExp_inv h2G₂_ne hG₁_ne hr2G₂ hπ2G₂ hπG₁,
        two_nsmul, hbil_Q G₂_bc G₂_bc G₁_bc hrG₂ hπG₂ hrG₂ hπG₂ hπG₁,
        hate_val, ← bls12381_pairing_inv, sq, mul_inv]
    exact inv_injective hinv_eq
  exact transfer_bc_to_F12 bls12381Curve_baseChange_eq hG₁_bc hG₂_bc hG₁₀ hG₂₀ hate_val hbil1_bc hbil2_bc

end OptimalAteInF12

section FunctorialTransport

lemma vertEvalExec_pointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine F) (φ : F →+* K) (R Q : W.Point) :
    vertEvalExec (W.map φ) (pointMap W φ R) (pointMap W φ Q) = φ (vertEvalExec W R Q) := by
  cases R <;> cases Q <;> simp [vertEvalExec, pointMap]

lemma lineEvalExec_pointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine F) (φ : F →+* K) (P₁ P₂ Q : W.Point) :
    lineEvalExec (W.map φ) (pointMap W φ P₁) (pointMap W φ P₂) (pointMap W φ Q) =
      φ (lineEvalExec W P₁ P₂ Q) := by
  cases P₁ with
  | zero => simp [lineEvalExec, pointMap]
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero => simp [lineEvalExec, pointMap]
    | some x₂ y₂ h₂ =>
      cases Q with
      | zero => simp [lineEvalExec, pointMap]
      | some xQ yQ hQ =>
        change (if φ x₁ = φ x₂ ∧ φ y₁ = (W.map φ).negY (φ x₂) (φ y₂) then φ xQ - φ x₁
            else φ yQ - ((W.map φ).slope (φ x₁) (φ x₂) (φ y₁) (φ y₂) * (φ xQ - φ x₁) + φ y₁)) =
          φ (if x₁ = x₂ ∧ y₁ = W.negY x₂ y₂ then xQ - x₁
            else yQ - (W.slope x₁ x₂ y₁ y₂ * (xQ - x₁) + y₁))
        split_ifs with h1 h2 h2
        · exact (map_sub φ xQ x₁).symm
        · exfalso
          have h1y := h1.2
          rw [W.map_negY] at h1y
          exact h2 ⟨φ.injective h1.1, φ.injective h1y⟩
        · exfalso
          exact h1 ⟨congrArg φ h2.1, by rw [h2.2, W.map_negY]⟩
        · rw [W.map_slope, map_sub, map_add, map_mul, map_sub]

lemma chordTangentEvalExec_pointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine F) (φ : F →+* K) (P₁ P₂ Q : W.Point) :
    chordTangentEvalExec (W.map φ) (pointMap W φ P₁) (pointMap W φ P₂) (pointMap W φ Q) =
      φ (chordTangentEvalExec W P₁ P₂ Q) := by
  cases P₁ with
  | zero => simp [chordTangentEvalExec, pointMap]
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero => simp [chordTangentEvalExec, pointMap]
    | some x₂ y₂ h₂ =>
      simp only [chordTangentEvalExec, pointMap_some]
      rw [← pointMap_some, ← pointMap_some, ← map_add,
        lineEvalExec_pointMap, vertEvalExec_pointMap, map_div₀]

lemma millerLoopAux_pointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine F) (φ : F →+* K) (P Q : W.Point) (n : ℕ) :
    millerLoopAux (W.map φ) (pointMap W φ P) (pointMap W φ Q) n =
      (φ (millerLoopAux W P Q n).1, pointMap W φ (millerLoopAux W P Q n).2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [millerLoopAux, pointMap_zero]
    | 1 => simp [millerLoopAux]
    | m + 2 =>
      have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by omega)
      have hih := ih ((m + 2) / 2) hlt
      rw [millerLoopAux, millerLoopAux, hih]
      dsimp only
      split_ifs with hmod
      · refine Prod.ext ?_ (map_add (pointMap W φ) _ _).symm
        simp only [map_mul, chordTangentEvalExec_pointMap]
      · refine Prod.ext ?_ (by simp only [map_add])
        simp only [map_mul, ← map_add, chordTangentEvalExec_pointMap]

lemma millerLoopExec_pointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine F) (φ : F →+* K) (n : ℕ) (P Q : W.Point) :
    millerLoopExec (W.map φ) n (pointMap W φ P) (pointMap W φ Q) =
      φ (millerLoopExec W n P Q) := by
  unfold millerLoopExec
  rw [millerLoopAux_pointMap]

lemma optimalAtePairing_pointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ ≠ 0) (φ : F →+* K)
    (u : ℤ) (r q : ℕ) (Q P : W.Point) :
    optimalAtePairing (W.map φ) u r q (pointMap W φ Q) (pointMap W φ P) =
      φ (optimalAtePairing W u r q Q P) := by
  unfold optimalAtePairing
  have hQ0 : pointMap W φ Q = 0 ↔ Q = 0 :=
    ⟨fun h => pointMap_injective W φ (by simpa [pointMap_zero] using h), fun h => by simp [h]⟩
  have hP0 : pointMap W φ P = 0 ↔ P = 0 :=
    ⟨fun h => pointMap_injective W φ (by simpa [pointMap_zero] using h), fun h => by simp [h]⟩
  by_cases h : Q = 0 ∨ P = 0
  · have h' : pointMap W φ Q = 0 ∨ pointMap W φ P = 0 := by rwa [hQ0, hP0]
    simp [h, h']
  · have h' : ¬ (pointMap W φ Q = 0 ∨ pointMap W φ P = 0) := by rwa [hQ0, hP0]
    simp only [h, h', ↓reduceIte, map_pow]
    rw [← functionFieldMap_millerFunInt W φ u Q, evalAt_functionFieldMap W φ hΔ P]

/-- Generic transport of all pairing equations across any field homomorphism `φ : F →+* K`
with `W.map φ = W'` (all big scalars remain abstract `ℕ` parameters). -/
private lemma transport_pairing_props
    {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine F} {W' : WeierstrassCurve.Affine K}
    (φ : F →+* K) (hW : W.map φ = W') (hΔ : W.Δ ≠ 0)
    {u_abs r q E : ℕ}
    {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    {f₀ e₀ e₀_inv : F}
    (hr1 : r • (Point.some x₁ y₁ h₁ : W.Point) = 0)
    (hr2 : r • (Point.some x₂ y₂ h₂ : W.Point) = 0)
    (hf : millerLoopExec W u_abs (.some x₂ y₂ h₂) (.some x₁ y₁ h₁) = f₀)
    (he : f₀ ^ E = e₀)
    (heinv : e₀⁻¹ = e₀_inv)
    (hate : optimalAtePairing W (-(u_abs : ℤ)) r q (.some x₂ y₂ h₂) (.some x₁ y₁ h₁) = e₀_inv)
    (hne1 : e₀ ≠ 1)
    (her : e₀ ^ r = 1)
    (hbil1 : (millerLoopExec W u_abs (.some x₂ y₂ h₂) (2 • (.some x₁ y₁ h₁))) ^ E = e₀ ^ 2)
    (hbil2 : (millerLoopExec W u_abs (2 • (.some x₂ y₂ h₂)) (.some x₁ y₁ h₁)) ^ E = e₀ ^ 2) :
    ∃ (h₁' : W'.Nonsingular (φ x₁) (φ y₁)) (h₂' : W'.Nonsingular (φ x₂) (φ y₂)),
      let G₁ : W'.Point := .some _ _ h₁'; let G₂ : W'.Point := .some _ _ h₂'
      let f := millerLoopExec W' u_abs G₂ G₁; let e := f ^ E
      r • G₁ = 0 ∧ r • G₂ = 0 ∧
      (millerLoopAux W' G₂ G₁ u_abs).2 = u_abs • G₂ ∧
      f = φ f₀ ∧ e = φ e₀ ∧ e⁻¹ = φ e₀_inv ∧
      optimalAtePairing W' (-(u_abs : ℤ)) r q G₂ G₁ = φ e₀_inv ∧
      e ≠ 1 ∧ e ^ r = 1 ∧
      (millerLoopExec W' u_abs G₂ (2 • G₁)) ^ E = e ^ 2 ∧
      (millerLoopExec W' u_abs (2 • G₂) G₁) ^ E = e ^ 2 := by
  subst hW
  refine ⟨(W.map_nonsingular φ.injective x₁ y₁).mpr h₁,
    (W.map_nonsingular φ.injective x₂ y₂).mpr h₂, ?_⟩
  let P₁ : W.Point := .some x₁ y₁ h₁
  let P₂ : W.Point := .some x₂ y₂ h₂
  change let G₁ := pointMap W φ P₁; let G₂ := pointMap W φ P₂
    let f := millerLoopExec (W.map φ) u_abs G₂ G₁; let e := f ^ E
    r • G₁ = 0 ∧ r • G₂ = 0 ∧
    (millerLoopAux (W.map φ) G₂ G₁ u_abs).2 = u_abs • G₂ ∧
    f = φ f₀ ∧ e = φ e₀ ∧ e⁻¹ = φ e₀_inv ∧
    optimalAtePairing (W.map φ) (-(u_abs : ℤ)) r q G₂ G₁ = φ e₀_inv ∧
    e ≠ 1 ∧ e ^ r = 1 ∧
    (millerLoopExec (W.map φ) u_abs G₂ (2 • G₁)) ^ E = e ^ 2 ∧
    (millerLoopExec (W.map φ) u_abs (2 • G₂) G₁) ^ E = e ^ 2
  dsimp only
  have hf' : millerLoopExec (W.map φ) u_abs (pointMap W φ P₂) (pointMap W φ P₁) = φ f₀ := by
    rw [millerLoopExec_pointMap, hf]
  have he' : (millerLoopExec (W.map φ) u_abs (pointMap W φ P₂) (pointMap W φ P₁)) ^ E = φ e₀ := by
    rw [hf', ← map_pow, he]
  refine ⟨?_, ?_, ?_, hf', he', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_nsmul, hr1, map_zero]
  · rw [← map_nsmul, hr2, map_zero]
  · exact millerLoopAux_snd_eq_nsmul (W.map φ) (pointMap W φ P₂) (pointMap W φ P₁) u_abs
  · rw [he', ← map_inv₀, heinv]
  · rw [optimalAtePairing_pointMap W hΔ φ, hate]
  · rw [he']
    intro h1
    exact hne1 (φ.injective (by simpa using h1))
  · rw [he', ← map_pow, her, map_one]
  · rw [← map_nsmul, millerLoopExec_pointMap, ← map_pow, hbil1, map_pow, he']
  · rw [← map_nsmul, millerLoopExec_pointMap, ← map_pow, hbil2, map_pow, he']

/-- Universal transport of the concrete BLS12-381 optimal-Ate theorem to any field `K`
carrying tower roots `α, v, w`. -/
theorem bls12381_concrete_for_field (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod bls12381_p) K] (α v w : K)
    (hα : α ^ 2 + 1 = 0) (hv : v ^ 3 = 1 + α) (hw : w ^ 2 = v) :
    let ι : ℕ → K := fun n => algebraMap (ZMod bls12381_p) K (n : ZMod bls12381_p)
    let x₂ : K := (ι bls12381_G2x0 + ι bls12381_G2x1 * α) / w ^ 2
    let y₂ : K := (ι bls12381_G2y0 + ι bls12381_G2y1 * α) / w ^ 3
    ∃ (hG₁ : (bls12381Curve K).Nonsingular (ι bls12381_G1x) (ι bls12381_G1y))
      (hG₂ : (bls12381Curve K).Nonsingular x₂ y₂),
      let G₁ : (bls12381Curve K).Point := .some _ _ hG₁
      let G₂ : (bls12381Curve K).Point := .some _ _ hG₂
      let f := millerLoopExec (bls12381Curve K) bls12381_u_abs G₂ G₁
      let e := f ^ bls12381_finalExp
      bls12381_r • G₁ = 0 ∧ bls12381_r • G₂ = 0 ∧
      (millerLoopAux (bls12381Curve K) G₂ G₁ bls12381_u_abs).2 = bls12381_u_abs • G₂ ∧
      f = towerEval α v w bls12381_miller_vec ∧ e = towerEval α v w bls12381_pairing_vec ∧
      e⁻¹ = towerEval α v (-w) bls12381_pairing_vec ∧
      optimalAtePairing (bls12381Curve K) (-(bls12381_u_abs : ℤ)) bls12381_r (bls12381_p ^ 12) G₂ G₁ =
        towerEval α v (-w) bls12381_pairing_vec ∧
      e ≠ 1 ∧ e ^ bls12381_r = 1 ∧
      (millerLoopExec (bls12381Curve K) bls12381_u_abs G₂ (2 • G₁)) ^ bls12381_finalExp = e ^ 2 ∧
      (millerLoopExec (bls12381Curve K) bls12381_u_abs (2 • G₂) G₁) ^ bls12381_finalExp = e ^ 2 := by
  let ψ : F12 →ₐ[ZMod bls12381_p] K := towerLift K α v w hα hv hw
  let φ : F12 →+* K := ψ.toRingHom
  have hW : (bls12381Curve F12).map φ = bls12381Curve K := by
    ext <;> simp [bls12381Curve, WeierstrassCurve.Affine.map, map_ofNat]
  obtain ⟨hate, hbil1, hbil2⟩ := bls12381_F12_ate_and_bilinearity
  have htr := transport_pairing_props φ hW bls12381Curve_F12_Delta_ne_zero
    hG₁₀ hG₂₀ bls12381_r_smul_G₁₀ bls12381_r_smul_G₂₀
    bls12381_miller_exec_eq bls12381_finalExp_eval bls12381_pairing_inv
    hate bls12381_pairing_ne_one bls12381_pairing_pow_r hbil1 hbil2
  have hx1 : φ G₁₀_x = algebraMap (ZMod bls12381_p) K (bls12381_G1x : ZMod bls12381_p) :=
    ψ.commutes _
  have hy1 : φ G₁₀_y = algebraMap (ZMod bls12381_p) K (bls12381_G1y : ZMod bls12381_p) :=
    ψ.commutes _
  have hx2 : φ (untwistX G₂'_x) =
      (algebraMap (ZMod bls12381_p) K (bls12381_G2x0 : ZMod bls12381_p) +
        algebraMap (ZMod bls12381_p) K (bls12381_G2x1 : ZMod bls12381_p) * α) / w ^ 2 := by
    rw [untwistX_G₂'_eq]
    change ψ ((algebraMap (ZMod bls12381_p) F12 _ + algebraMap (ZMod bls12381_p) F12 _ * α₁₂) / w₁₂ ^ 2) = _
    simp only [map_div₀, map_add, map_mul, map_pow, AlgHom.commutes]
    dsimp only [ψ]
    rw [towerLift_α, towerLift_w]
  have hy2 : φ (untwistY G₂'_y) =
      (algebraMap (ZMod bls12381_p) K (bls12381_G2y0 : ZMod bls12381_p) +
        algebraMap (ZMod bls12381_p) K (bls12381_G2y1 : ZMod bls12381_p) * α) / w ^ 3 := by
    rw [untwistY_G₂'_eq]
    change ψ ((algebraMap (ZMod bls12381_p) F12 _ + algebraMap (ZMod bls12381_p) F12 _ * α₁₂) / w₁₂ ^ 3) = _
    simp only [map_div₀, map_add, map_mul, map_pow, AlgHom.commutes]
    dsimp only [ψ]
    rw [towerLift_α, towerLift_w]
  have hfm : φ (towerEval α₁₂ v₁₂ w₁₂ bls12381_miller_vec) = towerEval α v w bls12381_miller_vec :=
    towerLift_towerEval K α v w hα hv hw bls12381_miller_vec
  have hep : φ (towerEval α₁₂ v₁₂ w₁₂ bls12381_pairing_vec) = towerEval α v w bls12381_pairing_vec :=
    towerLift_towerEval K α v w hα hv hw bls12381_pairing_vec
  have hen : φ (towerEval α₁₂ v₁₂ (-w₁₂) bls12381_pairing_vec) = towerEval α v (-w) bls12381_pairing_vec :=
    towerLift_towerEval_neg K α v w hα hv hw bls12381_pairing_vec
  rw [hx1, hy1, hx2, hy2, hfm, hep, hen] at htr
  exact htr

end FunctorialTransport

end EcPairingsMiller.M5

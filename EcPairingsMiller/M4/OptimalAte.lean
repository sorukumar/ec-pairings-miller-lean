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
public import EcPairingsMiller.M4.TatePairing
public import Mathlib.Data.Int.GCD
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Signed Miller Functions & Optimal-Ate Pairing

Proves Theorem 9 of `Challenge.lean` (`optimal_ate_pairing_bilinear_and_tate_relation`):
- Full divisor, leading-coefficient, additive, and multiplicative laws for `millerFunInt W u P`
  over all integers `u : ℤ` (positive, zero, and negative).
- Frobenius action on `W₀.baseChange K`: `evalAt W (π P) (millerFunInt W u (π Q)) = (evalAt W P (millerFunInt W u Q)) ^ p`.
- Power relation `(optimalAtePairing W u r (p^k) Q P) ^ c = (tatePairing W r (p^k) Q P) ^ m`
  via `f_{u^k, Q} = ∏ f_{u, π^i(Q)}^{u^{k-1-i}} = f_{r, Q}^m`.
- Bilinearity on `G₂ × G₁` and non-degeneracy equivalence with the Tate pairing when
  `Int.gcd c r = 1` (and `Int.gcd m r = 1`).
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

section SignedMillerFunctions

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

omit [DecidableEq K] in
lemma lcInfFF_zpow {f : W.FunctionField} (hf : f ≠ 0) (k : ℤ) :
    lcInfFF W (f ^ k) = (lcInfFF W f) ^ k := by
  have hnat : ∀ n : ℕ, lcInfFF W (f ^ n) = (lcInfFF W f) ^ n := by
    intro n
    induction n with
    | zero => simp [lcInfFF_one]
    | succ n ih => rw [pow_succ, pow_succ, lcInfFF_mul W (pow_ne_zero n hf) hf, ih]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, lcInfFF_inv W (pow_ne_zero (n + 1) hf), hnat]

lemma millerFunInt_ofNat (n : ℕ) (P : W.Point) :
    millerFunInt W (n : ℤ) P = millerFun W n P := by
  unfold millerFunInt
  simp

lemma millerFunInt_zero (P : W.Point) : millerFunInt W 0 P = 1 := by
  simpa [millerFun_zero] using millerFunInt_ofNat W 0 P

lemma millerFunInt_one (P : W.Point) : millerFunInt W 1 P = 1 := by
  have h := millerFunInt_ofNat W 1 P
  simpa [millerFun_one] using h

lemma millerFunInt_zero_point (u : ℤ) : millerFunInt W u 0 = 1 := by
  unfold millerFunInt
  split_ifs
  · exact millerFun_zero_point W _
  · rw [millerFun_zero_point, nsmul_zero]
    change (1 * 1)⁻¹ = (1 : W.FunctionField)
    norm_num

lemma millerFunInt_ne_zero (u : ℤ) (P : W.Point) : millerFunInt W u P ≠ 0 := by
  unfold millerFunInt
  split_ifs
  · exact millerFun_ne_zero W _ P
  · exact inv_ne_zero (mul_ne_zero (millerFun_ne_zero W _ P) (vertFun_ne_zero W _))

lemma lcInfFF_millerFunInt (u : ℤ) (P : W.Point) : lcInfFF W (millerFunInt W u P) = 1 := by
  unfold millerFunInt
  split_ifs
  · exact lcInfFF_millerFun W _ P
  · rw [lcInfFF_inv W (mul_ne_zero (millerFun_ne_zero W _ P) (vertFun_ne_zero W _)),
      lcInfFF_mul W (millerFun_ne_zero W _ P) (vertFun_ne_zero W _),
      lcInfFF_millerFun, lcInfFF_vertFun, mul_one, inv_one]

lemma functionFieldMap_millerFunInt {L : Type*} [Field L] [DecidableEq L]
    (ι : K →+* L) (u : ℤ) (P : W.Point) :
    functionFieldMap W ι (millerFunInt W u P) =
      millerFunInt (W.map ι) u (pointMap W ι P) := by
  unfold millerFunInt
  split_ifs
  · exact functionFieldMap_millerFun W ι _ P
  · rw [map_inv₀, map_mul, functionFieldMap_millerFun, functionFieldMap_vertFun, map_nsmul]

theorem principalDivisor_millerFunInt (hΔ : W.Δ ≠ 0) (u : ℤ) (P : W.Point) :
    principalDivisor W (millerFunInt W u P) =
      Finsupp.single P u - Finsupp.single (u • P) 1 - Finsupp.single 0 (u - 1) := by
  unfold millerFunInt
  split_ifs with hu
  · by_cases hu0 : u = 0
    · subst hu0
      simp only [Int.toNat_zero, millerFun_zero, principalDivisor_one W hΔ, Finsupp.single_zero,
        zero_zsmul, zero_sub]
      ext R
      simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_apply]
      split_ifs <;> ring
    · have hpos : 1 ≤ u.toNat := by omega
      have hcast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
      have hsmul : u.toNat • P = u • P := by rw [← natCast_zsmul, hcast]
      rw [principalDivisor_millerFun W hΔ P u.toNat hpos, hcast, hsmul]
  · push Not at hu
    set m : ℕ := u.natAbs
    have hm1 : 1 ≤ m := by omega
    have hm_eq : (m : ℤ) = -u := Int.ofNat_natAbs_of_nonpos (le_of_lt hu)
    have hu_eq : u = -(m : ℤ) := by omega
    have hsmul : u • P = -(m • P) := by
      rw [hu_eq, neg_zsmul, natCast_zsmul]
    rw [principalDivisor_inv W hΔ (mul_ne_zero (millerFun_ne_zero W m P) (vertFun_ne_zero W (m • P))),
      principalDivisor_mul W hΔ (millerFun_ne_zero W m P) (vertFun_ne_zero W (m • P)),
      principalDivisor_millerFun W hΔ P m hm1,
      principalDivisor_vertFun W hΔ (m • P),
      hsmul, hu_eq]
    ext R
    simp only [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring

private lemma millerFunInt_add_eq_of_isAlgClosed [IsAlgClosed K] (hΔ : W.Δ ≠ 0)
    (a b : ℤ) (P : W.Point) :
    millerFunInt W (a + b) P =
      millerFunInt W a P * millerFunInt W b P * chordTangentFun W (a • P) (b • P) := by
  set lhs := millerFunInt W (a + b) P
  set rhs := millerFunInt W a P * millerFunInt W b P * chordTangentFun W (a • P) (b • P)
  have hlhs : lhs ≠ 0 := millerFunInt_ne_zero W (a + b) P
  have hrhs : rhs ≠ 0 :=
    mul_ne_zero (mul_ne_zero (millerFunInt_ne_zero W a P) (millerFunInt_ne_zero W b P))
      (chordTangentFun_ne_zero W (a • P) (b • P))
  have hdiv : principalDivisor W lhs = principalDivisor W rhs := by
    dsimp only [lhs, rhs]
    rw [principalDivisor_mul W hΔ
        (mul_ne_zero (millerFunInt_ne_zero W a P) (millerFunInt_ne_zero W b P))
        (chordTangentFun_ne_zero W (a • P) (b • P)),
      principalDivisor_mul W hΔ (millerFunInt_ne_zero W a P) (millerFunInt_ne_zero W b P),
      principalDivisor_millerFunInt W hΔ (a + b) P,
      principalDivisor_millerFunInt W hΔ a P,
      principalDivisor_millerFunInt W hΔ b P,
      principalDivisor_chordTangentFun W hΔ (a • P) (b • P),
      add_zsmul]
    ext R
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hdiv0 : principalDivisor W (lhs / rhs) = 0 := by
    rw [principalDivisor_div W hΔ hlhs hrhs, hdiv, sub_self]
  obtain ⟨c, _, hceq⟩ := eq_const_of_principalDivisor_eq_zero W hΔ (div_ne_zero hlhs hrhs) hdiv0
  have hlc : lcInfFF W (lhs / rhs) = 1 := by
    rw [lcInfFF_div W hlhs hrhs]
    dsimp only [lhs, rhs]
    rw [lcInfFF_mul W (mul_ne_zero (millerFunInt_ne_zero W a P) (millerFunInt_ne_zero W b P))
        (chordTangentFun_ne_zero W (a • P) (b • P)),
      lcInfFF_mul W (millerFunInt_ne_zero W a P) (millerFunInt_ne_zero W b P),
      lcInfFF_millerFunInt, lcInfFF_millerFunInt, lcInfFF_millerFunInt, lcInfFF_chordTangentFun]
    norm_num
  have hc1 : c = 1 := by rw [hceq, lcInfFF_algebraMap_K] at hlc; exact hlc
  rw [hc1, map_one] at hceq
  exact (div_eq_one_iff_eq hrhs).mp hceq

theorem millerFunInt_add_eq (hΔ : W.Δ ≠ 0) (a b : ℤ) (P : W.Point) :
    millerFunInt W (a + b) P =
      millerFunInt W a P * millerFunInt W b P * chordTangentFun W (a • P) (b • P) := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let W_L := W.map ι
  have hΔ_L : W_L.Δ ≠ 0 := by
    change (W.map ι).Δ ≠ 0
    rw [W.map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  apply functionFieldMap_injective W ι
  rw [map_mul, map_mul,
    functionFieldMap_millerFunInt, functionFieldMap_millerFunInt, functionFieldMap_millerFunInt,
    functionFieldMap_chordTangentFun, map_zsmul, map_zsmul]
  exact millerFunInt_add_eq_of_isAlgClosed W_L hΔ_L a b (pointMap W ι P)

private lemma millerFunInt_mul_eq_of_isAlgClosed [IsAlgClosed K] (hΔ : W.Δ ≠ 0)
    (a b : ℤ) (P : W.Point) :
    millerFunInt W (a * b) P = (millerFunInt W a P) ^ b * millerFunInt W b (a • P) := by
  set lhs := millerFunInt W (a * b) P
  set rhs := (millerFunInt W a P) ^ b * millerFunInt W b (a • P)
  have hlhs : lhs ≠ 0 := millerFunInt_ne_zero W (a * b) P
  have hrhs : rhs ≠ 0 :=
    mul_ne_zero (zpow_ne_zero b (millerFunInt_ne_zero W a P)) (millerFunInt_ne_zero W b (a • P))
  have hdiv_zpow : principalDivisor W ((millerFunInt W a P) ^ b) =
      b • principalDivisor W (millerFunInt W a P) := by
    ext R
    rw [principalDivisor_apply W hΔ, ordAt_zpow W hΔ R (millerFunInt_ne_zero W a P) b,
      Finsupp.smul_apply, principalDivisor_apply W hΔ, smul_eq_mul]
  have hdiv : principalDivisor W lhs = principalDivisor W rhs := by
    dsimp only [lhs, rhs]
    rw [principalDivisor_mul W hΔ (zpow_ne_zero b (millerFunInt_ne_zero W a P))
        (millerFunInt_ne_zero W b (a • P)),
      hdiv_zpow,
      principalDivisor_millerFunInt W hΔ (a * b) P,
      principalDivisor_millerFunInt W hΔ a P,
      principalDivisor_millerFunInt W hΔ b (a • P),
      ← mul_zsmul, mul_comm b a]
    ext R
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hdiv0 : principalDivisor W (lhs / rhs) = 0 := by
    rw [principalDivisor_div W hΔ hlhs hrhs, hdiv, sub_self]
  obtain ⟨c, _, hceq⟩ := eq_const_of_principalDivisor_eq_zero W hΔ (div_ne_zero hlhs hrhs) hdiv0
  have hlc : lcInfFF W (lhs / rhs) = 1 := by
    rw [lcInfFF_div W hlhs hrhs]
    dsimp only [lhs, rhs]
    rw [lcInfFF_mul W (zpow_ne_zero b (millerFunInt_ne_zero W a P)) (millerFunInt_ne_zero W b (a • P)),
      lcInfFF_zpow W (millerFunInt_ne_zero W a P) b,
      lcInfFF_millerFunInt, lcInfFF_millerFunInt, lcInfFF_millerFunInt]
    simp
  have hc1 : c = 1 := by rw [hceq, lcInfFF_algebraMap_K] at hlc; exact hlc
  rw [hc1, map_one] at hceq
  exact (div_eq_one_iff_eq hrhs).mp hceq

theorem millerFunInt_mul_eq (hΔ : W.Δ ≠ 0) (a b : ℤ) (P : W.Point) :
    millerFunInt W (a * b) P = (millerFunInt W a P) ^ b * millerFunInt W b (a • P) := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let W_L := W.map ι
  have hΔ_L : W_L.Δ ≠ 0 := by
    change (W.map ι).Δ ≠ 0
    rw [W.map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hΔ
  apply functionFieldMap_injective W ι
  rw [map_mul, map_zpow₀,
    functionFieldMap_millerFunInt, functionFieldMap_millerFunInt, functionFieldMap_millerFunInt,
    map_zsmul]
  exact millerFunInt_mul_eq_of_isAlgClosed W_L hΔ_L a b (pointMap W ι P)

private lemma finset_prod_zpow {G : Type*} [CommGroupWithZero G] {α : Type*}
    (s : Finset α) (f : α → G) (z : ℤ) :
    (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, (f i) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

theorem millerFunInt_pow_eq_prod (hΔ : W.Δ ≠ 0) (u : ℤ) (k : ℕ) (Q : W.Point) :
    millerFunInt W (u ^ k) Q =
      ∏ i ∈ Finset.range k, (millerFunInt W u ((u ^ i) • Q)) ^ (u ^ (k - 1 - i)) := by
  induction k with
  | zero =>
    simp [millerFunInt_one]
  | succ k ih =>
    rw [pow_succ, millerFunInt_mul_eq W hΔ (u ^ k) u Q, ih, finset_prod_zpow,
      Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [← zpow_mul, ← pow_succ]
      congr 2
      omega
    · simp

theorem millerFunInt_pow_eq_millerFun_zpow (hΔ : W.Δ ≠ 0) {r k : ℕ} {u m : ℤ} {Q : W.Point}
    (hQ : r • Q = 0) (huk : u ^ k = (r : ℤ) * m + 1) :
    millerFunInt W (u ^ k) Q = (millerFun W r Q) ^ m := by
  have hrmQ : ((r : ℤ) * m) • Q = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hQ, smul_zero]
  rw [huk, millerFunInt_add_eq W hΔ ((r : ℤ) * m) 1 Q, millerFunInt_one, mul_one, hrmQ]
  change millerFunInt W ((r : ℤ) * m) Q * 1 = (millerFun W r Q) ^ m
  rw [mul_one, millerFunInt_mul_eq W hΔ (r : ℤ) m Q, natCast_zsmul, hQ,
    millerFunInt_zero_point, mul_one, millerFunInt_ofNat]

end SignedMillerFunctions

section FrobeniusOnBaseChange

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [DecidableEq K] [CharP K p] [Algebra (ZMod p) K]

omit [DecidableEq K] in
lemma baseChange_map_frobAlgHom (W₀ : WeierstrassCurve.Affine (ZMod p)) :
    (W₀.baseChange K).map (frobAlgHom p K).toRingHom = W₀.baseChange K := by
  cases W₀
  simp [WeierstrassCurve.Affine.map, WeierstrassCurve.map, AlgHom.commutes]
  rfl

lemma pointMap_frob_heq (W₀ : WeierstrassCurve.Affine (ZMod p))
    (Q : (W₀.baseChange K).Point) :
    HEq (pointMap (W₀.baseChange K) (frobAlgHom p K).toRingHom Q)
      (Point.map (W' := W₀) (frobAlgHom p K) Q) := by
  refine point_heq_of_curve_eq (baseChange_map_frobAlgHom (p := p) (K := K) W₀) _ _ ?_
  cases Q with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | some x y h => exact Or.inr ⟨(frobAlgHom p K) x, (frobAlgHom p K) y, _, _, rfl, rfl⟩

lemma evalAt_millerFunInt_frob (W₀ : WeierstrassCurve.Affine (ZMod p))
    (hΔ : (W₀.baseChange K).Δ ≠ 0) (u : ℤ) (Q P : (W₀.baseChange K).Point) :
    evalAt (W₀.baseChange K) (Point.map (W' := W₀) (frobAlgHom p K) P)
        (millerFunInt (W₀.baseChange K) u (Point.map (W' := W₀) (frobAlgHom p K) Q)) =
      (evalAt (W₀.baseChange K) P (millerFunInt (W₀.baseChange K) u Q)) ^ p := by
  let W := W₀.baseChange K
  let φ := frobAlgHom p K
  have h1 := evalAt_millerFunInt_of_curve_eq (baseChange_map_frobAlgHom (p := p) (K := K) W₀) u
    (pointMap W φ.toRingHom Q) (pointMap W φ.toRingHom P)
    (Point.map (W' := W₀) φ Q) (Point.map (W' := W₀) φ P)
    (pointMap_frob_heq W₀ Q) (pointMap_frob_heq W₀ P)
  rw [← h1, ← functionFieldMap_millerFunInt W φ.toRingHom u Q,
    evalAt_functionFieldMap W φ.toRingHom hΔ P (millerFunInt W u Q)]
  rfl

lemma evalAt_millerFunInt_frob_iterate (W₀ : WeierstrassCurve.Affine (ZMod p))
    (hΔ : (W₀.baseChange K).Δ ≠ 0) (u : ℤ)
    {Q P : (W₀.baseChange K).Point}
    (hπQ : Point.map (W' := W₀) (frobAlgHom p K) Q = u • Q)
    (hπP : Point.map (W' := W₀) (frobAlgHom p K) P = P) :
    ∀ i : ℕ,
      evalAt (W₀.baseChange K) P (millerFunInt (W₀.baseChange K) u ((u ^ i) • Q)) =
        (evalAt (W₀.baseChange K) P (millerFunInt (W₀.baseChange K) u Q)) ^ (p ^ i) := by
  let π := Point.map (W' := W₀) (frobAlgHom p K)
  have hiter : ∀ i : ℕ, π^[i] Q = (u ^ i) • Q := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_zsmul, hπQ, ← mul_zsmul, pow_succ]
  intro i
  rw [← hiter i]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← hπP, evalAt_millerFunInt_frob W₀ hΔ u (π^[i] Q) P,
      hπP, ih, ← pow_mul, ← pow_succ]

end FrobeniusOnBaseChange

section OptimalAteMain

private lemma point_ne_zsmul_of_frob_eigen {G : Type*} [AddCommGroup G]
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

private lemma finset_prod_zpow_base {K : Type*} [Field K] {α : Type*}
    (s : Finset α) {a : K} (ha : a ≠ 0) (e : α → ℤ) :
    ∏ i ∈ s, a ^ (e i) = a ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

private lemma zpow_pow_comm {K : Type*} [Field K] (x : K) (z : ℤ) (n : ℕ) :
    (x ^ z) ^ n = (x ^ n) ^ z := by
  rw [← zpow_natCast (x ^ z), ← zpow_natCast x, ← zpow_mul, ← zpow_mul, mul_comm]

theorem optimal_ate_pairing_bilinear_and_tate_relation_proof {p k r : ℕ} [Fact p.Prime]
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
        (optimalAtePairing W u r (p ^ k) Q P = 1 ↔ tatePairing W r (p ^ k) Q P = 1))) := by
  have _ := hk
  have _ := hu
  let W := W₀.baseChange K
  let π := Point.map (W' := W₀) (frobAlgHom p K)
  let m : ℤ := (u ^ k - 1) / (r : ℤ)
  let c : ℤ := ∑ i ∈ Finset.range k, u ^ (k - 1 - i) * (p : ℤ) ^ i
  have hdvdK : r ∣ Fintype.card K - 1 := by rw [hcardK]; exact hr_dvd
  have huk_eq : u ^ k = (r : ℤ) * m + 1 := by
    have hmul : (r : ℤ) * m = u ^ k - 1 := Int.mul_ediv_cancel' huk
    omega
  have hmain : ∀ Q P : W.Point, r • Q = 0 → π Q = u • Q → π P = P →
      (optimalAtePairing W u r (p ^ k) Q P) ^ r = 1 ∧
        (optimalAtePairing W u r (p ^ k) Q P) ^ c = (tatePairing W r (p ^ k) Q P) ^ m := by
    intro Q P hQ hπQ hπP
    by_cases hQP0 : Q = 0 ∨ P = 0
    · have hate1 : optimalAtePairing W u r (p ^ k) Q P = 1 := by
        unfold optimalAtePairing; simp [hQP0]
      have htate1 : tatePairing W r (p ^ k) Q P = 1 := by
        rw [← hcardK]
        rcases hQP0 with rfl | rfl
        · obtain ⟨S, hS0, hSP, hQS0, hQSP⟩ := exists_tate_shift W hcardE 0 P
          rw [tatePairing_eq_of_shift W hΔ hcardE hr hdvdK hQ hS0 hSP hQS0 hQSP,
            millerFun_zero_point]
          have h1 : evalDiv W 1 (Finsupp.single (P + S) (1 : ℤ) - Finsupp.single S 1) = 1 := by
            rw [evalDiv_single_sub_single W 1 (by rw [evalAt_one W hΔ]; exact one_ne_zero)
              (by rw [evalAt_one W hΔ]; exact one_ne_zero),
              evalAt_one W hΔ, evalAt_one W hΔ, div_one]
          rw [h1, one_pow]
        · exact tatePairing_zero_right W hΔ hcardE hr hdvdK hQ
      rw [hate1, htate1, one_pow, one_zpow, one_zpow]
      exact ⟨rfl, rfl⟩
    · push Not at hQP0
      rcases hQP0 with ⟨hQ0, hP0⟩
      have hPne : ∀ a : ℤ, P ≠ a • Q :=
        point_ne_zsmul_of_frob_eigen π hu1 hQ hπQ hπP hP0
      have hPQ : P ≠ Q := by simpa using hPne 1
      have hord_u : ∀ i : ℕ, ordAt W P (millerFunInt W u ((u ^ i) • Q)) = 0 := by
        intro i
        rw [← principalDivisor_apply W hΔ (millerFunInt W u ((u ^ i) • Q)) P,
          principalDivisor_millerFunInt W hΔ u ((u ^ i) • Q)]
        have h1 : P ≠ (u ^ i) • Q := hPne (u ^ i)
        have h2 : P ≠ u • ((u ^ i) • Q) := by
          rw [← mul_zsmul]; exact hPne (u * u ^ i)
        simp [h1.symm, h2.symm, hP0.symm]
      have hord_u0 : ordAt W P (millerFunInt W u Q) = 0 := by
        simpa using hord_u 0
      have heval_u_ne : evalAt W P (millerFunInt W u Q) ≠ 0 :=
        evalAt_ne_zero_of_ordAt_eq_zero W hΔ P (millerFunInt_ne_zero W u Q) hord_u0
      have hate_eq : optimalAtePairing W u r (p ^ k) Q P =
          (evalAt W P (millerFunInt W u Q)) ^ ((p ^ k - 1) / r) := by
        unfold optimalAtePairing
        simp [hQ0, hP0]
      have hpow_r : (optimalAtePairing W u r (p ^ k) Q P) ^ r = 1 := by
        rw [hate_eq, ← pow_mul, mul_comm, Nat.mul_div_cancel' hr_dvd, ← hcardK]
        exact FiniteField.pow_card_sub_one_eq_one _ heval_u_ne
      -- Compute `evalAt W P (millerFunInt W (u ^ k) Q)` in two ways
      have hprod_eval : evalAt W P (millerFunInt W (u ^ k) Q) =
          (evalAt W P (millerFunInt W u Q)) ^ c := by
        rw [millerFunInt_pow_eq_prod W hΔ u k Q,
          evalAt_finset_prod W hΔ P (Finset.range k) _
            (fun i _ => zpow_ne_zero _ (millerFunInt_ne_zero W u _))
            (fun i _ => by rw [ordAt_zpow W hΔ P (millerFunInt_ne_zero W u _) _, hord_u i, mul_zero])]
        have hcongr : ∏ i ∈ Finset.range k,
              evalAt W P ((millerFunInt W u ((u ^ i) • Q)) ^ (u ^ (k - 1 - i))) =
            ∏ i ∈ Finset.range k,
              (evalAt W P (millerFunInt W u Q)) ^ (u ^ (k - 1 - i) * (p : ℤ) ^ i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [evalAt_zpow W hΔ P (millerFunInt_ne_zero W u _) (hord_u i),
            evalAt_millerFunInt_frob_iterate W₀ hΔ u hπQ hπP i,
            ← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_comm]
        rw [hcongr, finset_prod_zpow_base (Finset.range k) heval_u_ne]
      have hord_r : ordAt W P (millerFun W r Q) = 0 := by
        rw [← principalDivisor_apply W hΔ (millerFun W r Q) P,
          principalDivisor_millerFun_of_nsmul_eq_zero W hΔ Q hr hQ]
        simp [hPQ.symm, hP0.symm]
      have hr_eval : evalAt W P (millerFunInt W (u ^ k) Q) =
          (evalAt W P (millerFun W r Q)) ^ m := by
        rw [millerFunInt_pow_eq_millerFun_zpow W hΔ hQ huk_eq,
          evalAt_zpow W hΔ P (millerFun_ne_zero W r Q) hord_r]
      have hval_eq : (evalAt W P (millerFunInt W u Q)) ^ c =
          (evalAt W P (millerFun W r Q)) ^ m :=
        hprod_eval.symm.trans hr_eval
      have htate_eq : tatePairing W r (p ^ k) Q P =
          (evalAt W P (millerFun W r Q)) ^ ((p ^ k - 1) / r) := by
        rw [← hcardK]
        exact tatePairing_eq_unshifted W hΔ hcardE hr hdvdK hQ hP0 hPQ
      have hrel : (optimalAtePairing W u r (p ^ k) Q P) ^ c =
          (tatePairing W r (p ^ k) Q P) ^ m := by
        rw [hate_eq, htate_eq, ← zpow_pow_comm, ← zpow_pow_comm, hval_eq]
      exact ⟨hpow_r, hrel⟩
  refine ⟨hmain, fun hcr => ?_⟩
  -- When `Int.gcd c r = 1`, `optimalAtePairing = tatePairing ^ (m * s)` where `c * s ≡ 1 (mod r)`.
  let s : ℤ := Int.gcdA c (r : ℤ)
  let t : ℤ := Int.gcdB c (r : ℤ)
  have hbez_cr : (1 : ℤ) = c * s + (r : ℤ) * t := by
    have h := Int.gcd_eq_gcd_ab c (r : ℤ)
    rw [hcr] at h
    simpa [s, t] using h
  have hate_eq_tate_pow : ∀ Q P : W.Point, r • Q = 0 → π Q = u • Q → π P = P →
      optimalAtePairing W u r (p ^ k) Q P = (tatePairing W r (p ^ k) Q P) ^ (m * s) := by
    intro Q P hQ hπQ hπP
    obtain ⟨hpow_r, hrel⟩ := hmain Q P hQ hπQ hπP
    have ha_ne : optimalAtePairing W u r (p ^ k) Q P ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : r ≠ 0)] at hpow_r
      exact zero_ne_one hpow_r
    calc optimalAtePairing W u r (p ^ k) Q P
        = (optimalAtePairing W u r (p ^ k) Q P) ^ (1 : ℤ) := (zpow_one _).symm
      _ = (optimalAtePairing W u r (p ^ k) Q P) ^ (c * s + (r : ℤ) * t) := by rw [← hbez_cr]
      _ = ((optimalAtePairing W u r (p ^ k) Q P) ^ c) ^ s *
            ((optimalAtePairing W u r (p ^ k) Q P) ^ (r : ℤ)) ^ t := by
          rw [zpow_add₀ ha_ne, zpow_mul, zpow_mul]
      _ = ((tatePairing W r (p ^ k) Q P) ^ m) ^ s * 1 := by
          rw [hrel, zpow_natCast, hpow_r, one_zpow]
      _ = (tatePairing W r (p ^ k) Q P) ^ (m * s) := by rw [mul_one, ← zpow_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro Q₁ Q₂ P hQ₁ hπQ₁ hQ₂ hπQ₂ hπP
    have hQ₁₂ : r • (Q₁ + Q₂) = 0 := by rw [smul_add, hQ₁, hQ₂, add_zero]
    have hπQ₁₂ : π (Q₁ + Q₂) = u • (Q₁ + Q₂) := by rw [map_add, hπQ₁, hπQ₂, smul_add]
    rw [hate_eq_tate_pow (Q₁ + Q₂) P hQ₁₂ hπQ₁₂ hπP,
      hate_eq_tate_pow Q₁ P hQ₁ hπQ₁ hπP,
      hate_eq_tate_pow Q₂ P hQ₂ hπQ₂ hπP,
      ← hcardK, tatePairing_add_left W hΔ hcardE hr hdvdK hQ₁ hQ₂, mul_zpow]
  · intro Q P₁ P₂ hQ hπQ hπP₁ hπP₂
    have hπP₁₂ : π (P₁ + P₂) = P₁ + P₂ := by rw [map_add, hπP₁, hπP₂]
    rw [hate_eq_tate_pow Q (P₁ + P₂) hQ hπQ hπP₁₂,
      hate_eq_tate_pow Q P₁ hQ hπQ hπP₁,
      hate_eq_tate_pow Q P₂ hQ hπQ hπP₂,
      ← hcardK, tatePairing_add_right W hΔ hcardE hr hdvdK hQ, mul_zpow]
  · intro hmr Q P hQ hπQ hπP
    constructor
    · intro hate1
      obtain ⟨_, hrel⟩ := hmain Q P hQ hπQ hπP
      have hτm : (tatePairing W r (p ^ k) Q P) ^ m = 1 := by
        rw [← hrel, hate1, one_zpow]
      have hτr : (tatePairing W r (p ^ k) Q P) ^ r = 1 := by
        rw [← hcardK]
        exact tatePairing_pow_eq_one W hΔ hcardE hr hdvdK hQ
      have hτ_ne : tatePairing W r (p ^ k) Q P ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega : r ≠ 0)] at hτr
        exact zero_ne_one hτr
      have hbez_mr : (1 : ℤ) = m * Int.gcdA m (r : ℤ) + (r : ℤ) * Int.gcdB m (r : ℤ) := by
        have h := Int.gcd_eq_gcd_ab m (r : ℤ)
        rw [hmr] at h
        simpa using h
      calc tatePairing W r (p ^ k) Q P
          = (tatePairing W r (p ^ k) Q P) ^ (1 : ℤ) := (zpow_one _).symm
        _ = (tatePairing W r (p ^ k) Q P) ^ (m * Int.gcdA m (r : ℤ) + (r : ℤ) * Int.gcdB m (r : ℤ)) := by
            rw [← hbez_mr]
        _ = ((tatePairing W r (p ^ k) Q P) ^ m) ^ Int.gcdA m (r : ℤ) *
              ((tatePairing W r (p ^ k) Q P) ^ (r : ℤ)) ^ Int.gcdB m (r : ℤ) := by
            rw [zpow_add₀ hτ_ne, zpow_mul, zpow_mul]
        _ = 1 := by rw [hτm, zpow_natCast, hτr, one_zpow, one_zpow, mul_one]
    · intro htate1
      rw [hate_eq_tate_pow Q P hQ hπQ hπP, htate1, one_zpow]

end OptimalAteMain

end EcPairingsMiller

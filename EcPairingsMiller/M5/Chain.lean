/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Balanced Certificate Chains and Pocklington Primality

Provides logarithmic-depth balanced binary tree certificate checkers (`Chain`) that execute
via pure kernel reduction without call-by-name expression blowup, together with a completely
elementary Pocklington primality theorem.
-/

@[expose] public section

namespace EcPairingsMiller.M5

/-- A logarithmic-depth binary tree splitting a sequential chain of transitions at explicit
intermediate states `mid`, keeping kernel reduction depth `O(log N)`. -/
inductive Chain (Step State : Type) where
  | single (step : Step) : Chain Step State
  | split (mid : State) (left right : Chain Step State) : Chain Step State

/-- Verify every single-step transition of a `Chain` against a Boolean predicate `ok`. -/
def checkChain {Step State : Type} (ok : State → Step → State → Bool) :
    State → Chain Step State → State → Bool
  | a, .single s, b => ok a s b
  | a, .split mid l r, b => checkChain ok a l mid && checkChain ok mid r b

/-- Generic soundness of `checkChain` for any transitive relation `R`. -/
theorem checkChain_sound {Step State : Type} {ok : State → Step → State → Bool}
    {R : State → State → Prop}
    (hstep : ∀ a s b, ok a s b = true → R a b)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {a b : State} {c : Chain Step State}
    (h : checkChain ok a c b = true) : R a b := by
  induction c generalizing a b with
  | single s => exact hstep a s b h
  | split mid l r ihl ihr =>
    simp only [checkChain, Bool.and_eq_true] at h
    exact htrans a mid b (ihl h.1) (ihr h.2)

/-- Bottom-up divide-and-conquer exponent & bit-multiplier `(exp, 2^len)` for a `Chain Bool State`,
keeping kernel reduction depth `O(log N)`. -/
def chainExpLen {State : Type} : Chain Bool State → ℕ × ℕ
  | .single false => (0, 2)
  | .single true => (1, 2)
  | .split _ l r =>
    let (eL, pL) := chainExpLen l
    let (eR, pR) := chainExpLen r
    (eL * pR + eR, pL * pR)

/-- Binary exponent represented by a `Chain Bool State` (depth `O(log N)`). -/
def chainExp {State : Type} (c : Chain Bool State) : ℕ := (chainExpLen c).1

/-- Generic soundness of an MSB-first binary exponentiation chain in any monoid `M`. -/
theorem checkChain_pow_sound {State : Type} {M : Type*} [Monoid M]
    (interp : State → M) (g : M) {ok : State → Bool → State → Bool}
    (hstep : ∀ a b a', ok a b a' = true →
      interp a' = if b then interp a * interp a * g else interp a * interp a)
    {a b : State} {c : Chain Bool State}
    (h : checkChain ok a c b = true) :
    ∀ e : ℕ, interp a = g ^ e → interp b = g ^ (e * (chainExpLen c).2 + (chainExpLen c).1) := by
  induction c generalizing a b with
  | single bit =>
    intro e ha
    have hs := hstep a bit b h
    cases bit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      simp only [chainExpLen, add_zero]
      rw [hs, ha, ← pow_add, ← mul_two]
    | true =>
      simp only [↓reduceIte] at hs
      simp only [chainExpLen]
      rw [hs, ha, ← pow_add, ← mul_two, ← pow_succ]
  | split mid l r ihl ihr =>
    simp only [checkChain, Bool.and_eq_true] at h
    intro e ha
    simp only [chainExpLen]
    have hm := ihl h.1 e ha
    have hb := ihr h.2 (e * (chainExpLen l).2 + (chainExpLen l).1) hm
    rw [hb]
    congr 1
    ring

/-- Single MSB-first modular squaring (and optional multiply by `g`) step modulo `m`. -/
def modPowStep (m g a : ℕ) (b : Bool) (a' : ℕ) : Bool :=
  let sq := (a * a) % m
  let expected := if b then (sq * g) % m else sq
  expected == a'

lemma modPowStep_sound (m g a : ℕ) (b : Bool) (a' : ℕ)
    (h : modPowStep m g a b a' = true) :
    (a' : ZMod m) = if b then (a : ZMod m) * (a : ZMod m) * (g : ZMod m)
      else (a : ZMod m) * (a : ZMod m) := by
  simp only [modPowStep, beq_iff_eq] at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [← h, ZMod.natCast_mod, Nat.cast_mul]
  | true =>
    simp only [↓reduceIte] at h ⊢
    rw [← h, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]

/-- Soundness of a `Chain Bool ℕ` modular exponentiation certificate in `ZMod m`. -/
theorem checkModPow_sound {m g res : ℕ} {c : Chain Bool ℕ}
    (h : checkChain (modPowStep m g) 1 c res = true) :
    (res : ZMod m) = (g : ZMod m) ^ (chainExp c) := by
  have h0 := checkChain_pow_sound (fun x : ℕ => (x : ZMod m)) (g : ZMod m) (modPowStep_sound m g) h 0
    (by simp)
  simpa [chainExp] using h0

/-- Check `(a - 1) * u ≡ 1 (mod m)` using pure `Nat` arithmetic with no underflow. -/
def checkSubOneInv (m a u : ℕ) : Bool :=
  (((a % m + m - 1) % m) * u) % m == 1

lemma checkSubOneInv_sound {m a u : ℕ} (hm : 1 ≤ m) (h : checkSubOneInv m a u = true) :
    ((a : ZMod m) - 1) * (u : ZMod m) = 1 := by
  simp only [checkSubOneInv, beq_iff_eq] at h
  have h1 : (((a % m + m - 1) % m * u) % m : ℕ) = (1 : ℕ) := h
  have hcast := congr_arg (fun k : ℕ => (k : ZMod m)) h1
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] at hcast
  have hle : 1 ≤ a % m + m := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero,
    Nat.cast_one] at hcast
  exact hcast

/-- Helper: if pairwise-distinct primes `qᵢ` satisfy `qᵢ ^ eᵢ ∣ M`, then their product divides `M`. -/
private lemma list_prod_prime_pow_dvd {M : ℕ} :
    ∀ (ps : List (ℕ × ℕ)),
      (ps.map Prod.fst).Nodup →
      (∀ qe ∈ ps, Nat.Prime qe.1 ∧ qe.1 ^ qe.2 ∣ M) →
      (ps.map fun qe => qe.1 ^ qe.2).prod ∣ M
  | [], _, _ => one_dvd M
  | (q, e) :: rest, hnodup, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.prod_cons] at hnodup ⊢
    have hqe := hmem (q, e) (List.mem_cons_self ..)
    have hrest := list_prod_prime_pow_dvd rest hnodup.2
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    have hcop : Nat.Coprime (q ^ e) (rest.map fun qe => qe.1 ^ qe.2).prod := by
      have haux : ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, x.1 ≠ q ∧ Nat.Prime x.1) →
          Nat.Coprime (q ^ e) (xs.map fun qe => qe.1 ^ qe.2).prod := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons y ys ih =>
          intro hy
          simp only [List.map_cons, List.prod_cons]
          have hy0 := hy y (List.mem_cons_self ..)
          have hc1 : Nat.Coprime (q ^ e) (y.1 ^ y.2) :=
            ((hqe.1.coprime_iff_not_dvd.mpr fun hdvd =>
              hy0.1 ((hy0.2.eq_one_or_self_of_dvd q hdvd).resolve_left hqe.1.ne_one).symm).pow_left
                e).pow_right y.2
          exact hc1.mul_right (ih fun z hz => hy z (List.mem_cons_of_mem _ hz))
      refine haux rest fun x hx => ?_
      refine ⟨?_, (hmem x (List.mem_cons_of_mem _ hx)).1⟩
      intro heq
      apply hnodup.1
      rw [← heq]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    exact hcop.mul_dvd_of_dvd_of_dvd hqe.2 hrest

/-- Elementary Pocklington primality theorem using explicit modular inverse witnesses. -/
theorem pocklington_prime {n F a : ℕ} (hn : 2 ≤ n) (hF_dvd : F ∣ n - 1)
    (hF_sq : n < F * F) (ha_pow : (a : ZMod n) ^ (n - 1) = 1)
    (ps : List (ℕ × ℕ))
    (hnodup : (ps.map Prod.fst).Nodup)
    (hF_eq : F = (ps.map fun qe => qe.1 ^ qe.2).prod)
    (hps : ∀ qe ∈ ps, Nat.Prime qe.1 ∧
      ∃ u : ℕ, ((a : ZMod n) ^ ((n - 1) / qe.1) - 1) * (u : ZMod n) = 1) :
    Nat.Prime n := by
  by_contra hnot
  let l := n.minFac
  have hl_prime : Nat.Prime l := Nat.minFac_prime (by omega)
  have hl_dvd : l ∣ n := Nat.minFac_dvd n
  have hl_sq : l * l ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have : Fact l.Prime := ⟨hl_prime⟩
  let φ : ZMod n →+* ZMod l := ZMod.castHom hl_dvd (ZMod l)
  let x : ZMod l := (a : ZMod l)
  have hφa : φ (a : ZMod n) = x := by simp [φ, x]
  have hx_pow : x ^ (n - 1) = 1 := by
    have := congr_arg φ ha_pow
    rw [map_pow, map_one, hφa] at this
    exact this
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hord_dvd_n : orderOf x ∣ n - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hord_dvd_l : orderOf x ∣ l - 1 :=
    orderOf_dvd_of_pow_eq_one (by simpa [ZMod.card] using ZMod.pow_card_sub_one_eq_one hx0)
  have hF_dvd_ord : F ∣ orderOf x := by
    rw [hF_eq]
    refine list_prod_prime_pow_dvd ps hnodup fun ⟨q, e⟩ hmem => ?_
    obtain ⟨hq, u, hu⟩ := hps (q, e) hmem
    refine ⟨hq, ?_⟩
    have hqe_dvd_F : q ^ e ∣ F := by
      rw [hF_eq]
      exact List.dvd_prod (List.mem_map.mpr ⟨(q, e), hmem, rfl⟩)
    have hqe_dvd_n : q ^ e ∣ n - 1 := dvd_trans hqe_dvd_F hF_dvd
    obtain ⟨t, ht⟩ := hord_dvd_n
    have hnot_q_t : ¬ q ∣ t := by
      intro hqt
      obtain ⟨t', rfl⟩ := hqt
      have hdiv : (n - 1) / q = orderOf x * t' := by
        rw [ht]
        have : orderOf x * (q * t') = q * (orderOf x * t') := by ring
        rw [this, Nat.mul_div_right _ hq.pos]
      have hx1 : x ^ ((n - 1) / q) = 1 := by
        rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
      have hφu := congr_arg φ hu
      rw [map_mul, map_sub, map_pow, map_one, hφa, hx1, sub_self, zero_mul] at hφu
      exact zero_ne_one hφu
    have hcop : Nat.Coprime (q ^ e) t := (hq.coprime_iff_not_dvd.mpr hnot_q_t).pow_left e
    rw [ht] at hqe_dvd_n
    exact hcop.dvd_of_dvd_mul_right hqe_dvd_n
  have hF_dvd_l : F ∣ l - 1 := dvd_trans hF_dvd_ord hord_dvd_l
  have hl1_pos : 0 < l - 1 := Nat.sub_pos_of_lt hl_prime.one_lt
  have hF_le : F ≤ l - 1 := Nat.le_of_dvd hl1_pos hF_dvd_l
  have hF_lt : F < l := by omega
  have hF_sq_lt : F * F < l * l := Nat.mul_lt_mul'' hF_lt hF_lt
  omega

end EcPairingsMiller.M5

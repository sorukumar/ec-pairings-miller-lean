/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M2.TameSymbol
public import EcPairingsMiller.M1.LineDivisors
import Mathlib.Tactic

/-!
# Coordinate Involution, Norm Multiplicity, and Reciprocity against `X - x₀`

Proves the key base case of Weil Reciprocity over an algebraically closed field `K`:
for every smooth affine Weierstrass curve `W` (`W.Δ ≠ 0`), every nonzero `r : W.CoordinateRing`,
and every `x₀ : K`,
`tameProd W (algebraMap r) (algebraMap (CoordinateRing.XClass W x₀)) = 1`.

The proof works uniformly in all characteristics (including char 2 and char 3):
1. Constructs the negation involution `coordNegEquiv : W.CoordinateRing ≃+* W.CoordinateRing`
   satisfying `r * coordNegEquiv r = mk W (C (Algebra.norm K[X] r))` and
   `ordCoord W (-P) r = ordCoord W P (coordNegEquiv r)`.
2. Proves the exact fiber-multiplicity identity: for any `x : K` with point `P = (x, y)`,
   the sum of `ordCoord W · r` over the fiber `{P, -P}` equals `(Algebra.norm K[X] r).rootMultiplicity x`.
3. Reduces by dividing out `CoordinateRing.XClass W x₀` whenever it divides `r`, and evaluates
   the remaining three cases (`v = (0,0)`, `v = (k,0)` for `P₀ ≠ -P₀`, and `v = 1` for `P₀ = -P₀`)
   against the polynomial root factorization of `Algebra.norm K[X] r`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial IsDedekindDomain

section CoordNeg

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- The image of `Y` under the negation involution: `-Y - a₁ X - a₃`. -/
noncomputable def negYCoord : W.CoordinateRing :=
  -(CoordinateRing.mk W Y) - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃))

lemma eval₂_negYCoord_polynomial :
    W.polynomial.eval₂ (algebraMap K[X] W.CoordinateRing) (negYCoord W) = 0 := by
  have hY : W.polynomial.eval₂ (algebraMap K[X] W.CoordinateRing) (CoordinateRing.mk W Y) = 0 :=
    AdjoinRoot.eval₂_root W.polynomial
  simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X] at hY ⊢
  have hdef : negYCoord W = -(CoordinateRing.mk W Y) -
      algebraMap K[X] W.CoordinateRing (C W.a₁ * X + C W.a₃) := rfl
  rw [hdef]
  linear_combination hY

/-- The negation involution on `W.CoordinateRing`, fixing `K[X]` and sending `Y ↦ -Y - a₁ X - a₃`. -/
noncomputable def coordNegHom : W.CoordinateRing →ₐ[K[X]] W.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.polynomial (Algebra.ofId K[X] W.CoordinateRing) (negYCoord W)
    (eval₂_negYCoord_polynomial W)

lemma coordNegHom_mk_C (p : K[X]) :
    coordNegHom W (CoordinateRing.mk W (C p)) = CoordinateRing.mk W (C p) := by
  change coordNegHom W (algebraMap K[X] W.CoordinateRing p) = algebraMap K[X] W.CoordinateRing p
  exact AlgHom.commutes (coordNegHom W) p

lemma coordNegHom_mk_Y :
    coordNegHom W (CoordinateRing.mk W Y) =
      -(CoordinateRing.mk W Y) - CoordinateRing.mk W (C (C W.a₁ * X + C W.a₃)) := by
  unfold coordNegHom
  exact AdjoinRoot.liftAlgHom_root W.polynomial (Algebra.ofId K[X] W.CoordinateRing)
    (negYCoord W) (eval₂_negYCoord_polynomial W)

lemma coordNegHom_smul_basis (p q : K[X]) :
    coordNegHom W (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      (p - q * (C W.a₁ * X + C W.a₃)) • (1 : W.CoordinateRing) +
        (-q) • CoordinateRing.mk W Y := by
  rw [map_add, map_smul, map_smul, map_one, coordNegHom_mk_Y]
  simp only [CoordinateRing.smul, mul_one, map_sub, map_mul, map_neg]
  ring

lemma coordNegHom_comp_self (r : W.CoordinateRing) :
    coordNegHom W (coordNegHom W r) = r := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  rw [coordNegHom_smul_basis, coordNegHom_smul_basis]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- `coordNegHom` as a `K[X]`-algebra involution equivalence. -/
noncomputable def coordNegEquiv : W.CoordinateRing ≃ₐ[K[X]] W.CoordinateRing :=
  AlgEquiv.ofAlgHom (coordNegHom W) (coordNegHom W)
    (AlgHom.ext fun x => coordNegHom_comp_self W x)
    (AlgHom.ext fun x => coordNegHom_comp_self W x)

lemma coordNegEquiv_apply (r : W.CoordinateRing) : coordNegEquiv W r = coordNegHom W r := rfl

lemma mul_coordNegHom_eq_norm (r : W.CoordinateRing) :
    r * coordNegHom W r = CoordinateRing.mk W (C (Algebra.norm K[X] r)) := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  rw [coordNegHom_smul_basis, coordinateRing_conjugate_mul_eq_norm, CoordinateRing.smul, mul_one]

lemma add_coordNegHom_eq_mk_C (r : W.CoordinateRing) :
    ∃ s : K[X], r + coordNegHom W r = CoordinateRing.mk W (C s) := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  refine ⟨2 * p - q * (C W.a₁ * X + C W.a₃), ?_⟩
  rw [coordNegHom_smul_basis]
  simp only [CoordinateRing.smul, mul_one, map_sub, map_mul, map_neg, map_ofNat]
  ring

lemma evalCoord_coordNegHom {x y : K} (h : W.Equation x y) (r : W.CoordinateRing) :
    evalCoord W x y h (coordNegHom W r) =
      evalCoord W x (W.negY x y) ((W.equation_neg x y).mpr h) r := by
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  rw [coordNegHom_smul_basis]
  simp only [CoordinateRing.smul, mul_one, map_add, map_mul, map_sub, map_neg,
    evalCoord_mk_C, evalCoord_mk_Y, eval_C, eval_X, WeierstrassCurve.Affine.negY]
  ring

lemma map_coordNegEquiv_XYIdeal {x y : K} (h : W.Equation x y) :
    Ideal.map (coordNegEquiv W).toRingHom (CoordinateRing.XYIdeal W x (C y)) =
      CoordinateRing.XYIdeal W x (C (W.negY x y)) := by
  ext r
  rw [Ideal.mem_map_iff_of_surjective (coordNegEquiv W).toRingHom (coordNegEquiv W).surjective]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← evalCoord_eq_zero_iff W ((W.equation_neg x y).mpr h)]
    have hev := evalCoord_coordNegHom W ((W.equation_neg x y).mpr h) s
    have hfn : ∀ (y' : K) (hy' : W.Equation x y'), y' = y →
        evalCoord W x y' hy' s = evalCoord W x y h s := by
      intro y' hy' heq; subst heq; rfl
    change evalCoord W x (W.negY x y) ((W.equation_neg x y).mpr h) (coordNegHom W s) = 0
    rw [hev, hfn _ _ (W.negY_negY x y)]
    exact (evalCoord_eq_zero_iff W h s).mpr hs
  · intro hr
    refine ⟨coordNegHom W r, ?_, coordNegHom_comp_self W r⟩
    rw [← evalCoord_eq_zero_iff W h, evalCoord_coordNegHom W h r]
    exact (evalCoord_eq_zero_iff W ((W.equation_neg x y).mpr h) r).mpr hr

lemma ordCoord_neg_point (P : W.Point) (r : W.CoordinateRing) :
    ordCoord W (-P) r = ordCoord W P (coordNegHom W r) := by
  by_cases hr : r = 0
  · simp [hr, ordCoord_zero_right]
  have hnr : coordNegHom W r ≠ 0 := by
    intro h0
    apply hr
    rw [← coordNegHom_comp_self W r, h0, map_zero]
  cases P with
  | zero =>
    rw [show -(Point.zero : W.Point) = 0 from neg_zero, show (Point.zero : W.Point) = 0 from rfl,
      ordCoord_zero_eq W hr, ordCoord_zero_eq W hnr]
    have hnorm_eq : Algebra.norm K[X] (coordNegHom W r) = Algebra.norm K[X] r := by
      have h1 := mul_coordNegHom_eq_norm W r
      have h2 := mul_coordNegHom_eq_norm W (coordNegHom W r)
      rw [coordNegHom_comp_self, mul_comm] at h2
      have hmk : CoordinateRing.mk W (C (Algebra.norm K[X] (coordNegHom W r))) =
          CoordinateRing.mk W (C (Algebra.norm K[X] r)) := h2.symm.trans h1
      have hsub : (Algebra.norm K[X] (coordNegHom W r) - Algebra.norm K[X] r) • (1 : W.CoordinateRing) +
          (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
        rw [zero_smul, add_zero, CoordinateRing.smul, mul_one, map_sub, map_sub, sub_eq_zero]
        exact hmk
      exact sub_eq_zero.mp (CoordinateRing.smul_basis_eq_zero hsub).1
    rw [hnorm_eq]
  | some x y h =>
    rw [Point.neg_some, ordCoord_some_eq W _ hr, ordCoord_some_eq W h hnr]
    congr 1
    let e := (coordNegEquiv W).toRingEquiv
    have hmap_span : Ideal.map e.toRingHom (Ideal.span {coordNegHom W r}) = Ideal.span {r} := by
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {coordNegHom W (coordNegHom W r)} = Ideal.span {r}
      rw [coordNegHom_comp_self]
    have hmap_ideal : Ideal.map e.toRingHom (CoordinateRing.XYIdeal W x (C y)) =
        CoordinateRing.XYIdeal W x (C (W.negY x y)) := map_coordNegEquiv_XYIdeal W h.1
    rw [← hmap_span, ← hmap_ideal]
    let mEquiv : Ideal W.CoordinateRing ≃* Ideal W.CoordinateRing :=
      { toFun := Ideal.map e.toRingHom
        invFun := Ideal.map e.symm.toRingHom
        left_inv := fun I => by
          rw [Ideal.map_map]
          have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
            RingHom.ext fun z => e.symm_apply_apply z
          rw [hcomp, Ideal.map_id]
        right_inv := fun I => by
          rw [Ideal.map_map]
          have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
            RingHom.ext fun z => e.apply_symm_apply z
          rw [hcomp, Ideal.map_id]
        map_mul' := fun I J => Ideal.map_mul e.toRingHom I J }
    exact multiplicity_map_eq mEquiv

lemma mk_C_ne_zero_iff (p : K[X]) : CoordinateRing.mk W (C p) ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; apply h; simp [hp]
  · intro hp h0
    have hsmul : p • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
      rw [zero_smul, add_zero, CoordinateRing.smul, mul_one]; exact h0
    exact hp (CoordinateRing.smul_basis_eq_zero hsmul).1

end CoordNeg

section FiberMultiplicity

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K)

lemma exists_nonsingular_of_x (hΔ : W.Δ ≠ 0) (x : K) : ∃ y : K, W.Nonsingular x y := by
  let poly : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : poly.degree = 2 := by
    have hlt : (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) : K[X]).degree <
        (X ^ 2 : K[X]).degree := by
      rw [degree_X_pow]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
      · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    rw [show poly = X ^ 2 + (C (W.a₁ * x + W.a₃) * X -
        C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) by dsimp only [poly]; ring,
      degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root poly (by rw [hdeg]; decide)
  have heq : W.Equation x y := by
    rw [IsRoot, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_C] at hy
    rw [WeierstrassCurve.Affine.equation_iff]
    linear_combination hy
  exact ⟨y, (W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq⟩

lemma ordCoord_XClass_some (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y) (x₀ : K) :
    ordCoord W (.some x y h) (CoordinateRing.XClass W x₀) =
      if x = x₀ then (if Point.some x y h = -Point.some x y h then 2 else 1) else 0 := by
  obtain ⟨y₀, h₀⟩ := exists_nonsingular_of_x W hΔ x₀
  let P₀ : W.Point := .some x₀ y₀ h₀
  have hdiv := principalDivisor_vertFun W hΔ P₀
  have happly := congr_arg (fun D => D (Point.some x y h)) hdiv
  rw [principalDivisor_apply W hΔ] at happly
  change ordAt W (.some x y h) (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) = _ at happly
  rw [ordAt_algebraMap W hΔ] at happly
  rw [happly]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hne0 : (0 : W.Point) ≠ .some x y h := by intro h0; cases h0
  simp only [hne0, ↓reduceIte, sub_zero]
  by_cases hx : x = x₀
  · subst hx
    simp only [↓reduceIte]
    have hmem : Point.some x y h = P₀ ∨ Point.some x y h = -P₀ := Point.X_eq_iff.mp rfl
    by_cases h2 : Point.some x y h = -Point.some x y h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      rcases hmem with hP | hP
      · have hP0 : -P₀ = P₀ := by rw [← hP]; exact h2.symm
        rw [hP, hP0]
        norm_num
      · have hP0 : P₀ = -P₀ := by
          have := h2; rw [hP, neg_neg] at this; exact this.symm
        rw [hP, ← hP0]
        norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      rcases hmem with hP | hP
      · have hne : -P₀ ≠ P₀ := by rw [← hP]; exact fun heq => h2 heq.symm
        rw [hP]
        simp only [↓reduceIte, hne, add_zero]
      · have hne : P₀ ≠ -P₀ := by
          intro heq; apply h2; rw [hP, neg_neg]; exact heq.symm
        rw [hP]
        simp only [↓reduceIte, hne, zero_add]
  · simp only [hx, ↓reduceIte]
    have hnot : ¬ (Point.some x y h = P₀ ∨ Point.some x y h = -P₀) := by
      rwa [← Point.X_eq_iff]
    push Not at hnot
    have h1 : P₀ ≠ .some x y h := hnot.1.symm
    have h2 : -P₀ ≠ .some x y h := hnot.2.symm
    simp [h1, h2]

lemma ordCoord_mk_C_some (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y) {g : K[X]} (hg : g ≠ 0) :
    ordCoord W (.some x y h) (CoordinateRing.mk W (C g)) =
      (if Point.some x y h = -Point.some x y h then 2 else 1) * (g.rootMultiplicity x : ℤ) := by
  set m := g.rootMultiplicity x
  have hdvd : (X - C x) ^ m ∣ g := pow_rootMultiplicity_dvd g x
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun h0 => hg (by rw [hq_eq, h0, mul_zero])
  have hq_eval : q.eval x ≠ 0 := by
    intro h0
    have hdvd1 : (X - C x) ∣ q := dvd_iff_isRoot.mpr h0
    obtain ⟨q', hq'⟩ := hdvd1
    have hdvd_succ : (X - C x) ^ (m + 1) ∣ g := by
      refine ⟨q', ?_⟩
      rw [hq_eq, hq', pow_succ]
      ring
    have hle := (le_rootMultiplicity_iff hg).mpr hdvd_succ
    omega
  have hmk : CoordinateRing.mk W (C g) =
      (CoordinateRing.XClass W x) ^ m * CoordinateRing.mk W (C q) := by
    rw [hq_eq, map_mul, map_mul, map_pow, map_pow]
    rfl
  rw [hmk, ordCoord_mul W hΔ (.some x y h)
    (pow_ne_zero m (CoordinateRing.XClass_ne_zero (W' := W) x)) ((mk_C_ne_zero_iff W q).mpr hq_ne)]
  have hord_q : ordCoord W (.some x y h) (CoordinateRing.mk W (C q)) = 0 := by
    rw [ordCoord_some_eq_zero_iff_evalCoord_ne_zero W hΔ h ((mk_C_ne_zero_iff W q).mpr hq_ne),
      evalCoord_mk_C]
    exact hq_eval
  have hord_pow : ordCoord W (.some x y h) ((CoordinateRing.XClass W x) ^ m) =
      (m : ℤ) * ordCoord W (.some x y h) (CoordinateRing.XClass W x) := by
    induction m with
    | zero => simp [ordCoord_one]
    | succ k ih =>
      rw [pow_succ, ordCoord_mul W hΔ (.some x y h)
        (pow_ne_zero k (CoordinateRing.XClass_ne_zero (W' := W) x))
        (CoordinateRing.XClass_ne_zero (W' := W) x),
        ih, Nat.cast_succ]
      ring
  rw [hord_q, add_zero, hord_pow, ordCoord_XClass_some W hΔ h x]
  simp only [↓reduceIte]
  ring

lemma fiber_ordCoord_sum_eq_rootMultiplicity (hΔ : W.Δ ≠ 0) {x y : K} (h : W.Nonsingular x y)
    {r : W.CoordinateRing} (hr : r ≠ 0) :
    (Point.some x y h ≠ -Point.some x y h →
      ordCoord W (.some x y h) r + ordCoord W (-Point.some x y h) r =
        ((Algebra.norm K[X] r).rootMultiplicity x : ℤ)) ∧
    (Point.some x y h = -Point.some x y h →
      ordCoord W (.some x y h) r = ((Algebra.norm K[X] r).rootMultiplicity x : ℤ)) := by
  have hnr : coordNegHom W r ≠ 0 := by
    intro h0; apply hr; rw [← coordNegHom_comp_self W r, h0, map_zero]
  have hmul : ordCoord W (.some x y h) (CoordinateRing.mk W (C (Algebra.norm K[X] r))) =
      ordCoord W (.some x y h) r + ordCoord W (-Point.some x y h) r := by
    rw [← mul_coordNegHom_eq_norm W r, ordCoord_mul W hΔ (.some x y h) hr hnr,
      ordCoord_neg_point W (.some x y h) r]
  rw [ordCoord_mk_C_some W hΔ h ((norm_ne_zero_iff W r).mpr hr)] at hmul
  constructor
  · intro hne
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), one_mul] at hmul
    exact hmul.symm
  · intro heq
    rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hmul
    rw [← heq] at hmul; omega

lemma XClass_dvd_iff_ordCoord (hΔ : W.Δ ≠ 0) {x₀ y₀ : K} (h₀ : W.Nonsingular x₀ y₀)
    {r : W.CoordinateRing} (hr : r ≠ 0) :
    CoordinateRing.XClass W x₀ ∣ r ↔
      (Point.some x₀ y₀ h₀ ≠ -Point.some x₀ y₀ h₀ ∧
        1 ≤ ordCoord W (.some x₀ y₀ h₀) r ∧ 1 ≤ ordCoord W (-Point.some x₀ y₀ h₀) r) ∨
      (Point.some x₀ y₀ h₀ = -Point.some x₀ y₀ h₀ ∧ 2 ≤ ordCoord W (.some x₀ y₀ h₀) r) := by
  have hXne : CoordinateRing.XClass W x₀ ≠ 0 := CoordinateRing.XClass_ne_zero (W' := W) x₀
  constructor
  · rintro ⟨r', rfl⟩
    have hr' : r' ≠ 0 := fun h0 => hr (by simp [h0])
    have hP := ordCoord_mul W hΔ (.some x₀ y₀ h₀) hXne hr'
    have hnegP := ordCoord_mul W hΔ (-Point.some x₀ y₀ h₀) hXne hr'
    have hge1 := ordCoord_some_nonneg W h₀ r'
    have hge2 := ordCoord_some_nonneg W ((W.nonsingular_neg ..).mpr h₀) r'
    by_cases h2 : Point.some x₀ y₀ h₀ = -Point.some x₀ y₀ h₀
    · right
      refine ⟨h2, ?_⟩
      rw [ordCoord_XClass_some W hΔ h₀ x₀] at hP
      simp only [↓reduceIte] at hP
      split_ifs at hP
      omega
    · left
      refine ⟨h2, ?_, ?_⟩
      · rw [ordCoord_XClass_some W hΔ h₀ x₀] at hP
        simp only [↓reduceIte] at hP
        split_ifs at hP
        omega
      · rw [Point.neg_some, ordCoord_XClass_some W hΔ _ x₀] at hnegP
        simp only [↓reduceIte] at hnegP
        split_ifs at hnegP with hEq
        · exfalso; rw [← Point.neg_some h₀, neg_neg] at hEq; exact h2 hEq.symm
        · rw [Point.neg_some]; omega
  · intro hcond
    have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
    let f : W.FunctionField := algebraMap W.CoordinateRing W.FunctionField r /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)
    have hf0 : f ≠ 0 := div_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr)
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hXne)
    have hval_le : ∀ v : HeightOneSpectrum W.CoordinateRing, v.valuation W.FunctionField f ≤ 1 := by
      intro v
      obtain ⟨x, y, h, hv⟩ := heightOneSpectrum_eq_pointHeightOneSpectrum W hΔ v
      rw [← hv, valuation_eq_exp_neg_ordAt W hΔ h hf0, ← WithZero.exp_zero, WithZero.exp_le_exp]
      have hord_f : ordAt W (.some x y h) f =
          ordCoord W (.some x y h) r - ordCoord W (.some x y h) (CoordinateRing.XClass W x₀) := by
        dsimp only [f]
        rw [ordAt_div W hΔ (.some x y h)
            ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr)
            ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hXne),
          ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ]
      rw [hord_f, ordCoord_XClass_some W hΔ h x₀]
      by_cases hx : x = x₀
      · subst hx
        simp only [↓reduceIte]
        have hmem : Point.some x y h = .some x y₀ h₀ ∨ Point.some x y h = -Point.some x y₀ h₀ :=
          Point.X_eq_iff.mp rfl
        split_ifs with h2p
        · rcases hcond with ⟨hne, _, _⟩ | ⟨heq, hge2⟩
          · exfalso
            rcases hmem with hP | hP
            · rw [hP] at h2p; exact hne h2p
            · rw [hP, neg_neg] at h2p; exact hne h2p.symm
          · rcases hmem with hP | hP
            · rw [hP]; omega
            · rw [hP, ← heq]; omega
        · rcases hcond with ⟨_, hge1, hge2⟩ | ⟨heq, _⟩
          · rcases hmem with hP | hP
            · rw [hP]; omega
            · rw [hP]; omega
          · exfalso
            rcases hmem with hP | hP
            · rw [hP] at h2p; exact h2p heq
            · rw [hP, ← heq] at h2p; exact h2p heq
      · simp only [hx, ↓reduceIte, sub_zero]
        have := ordCoord_some_nonneg W h r
        omega
    obtain ⟨r', hr'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one W.FunctionField f hval_le
    refine ⟨r', ?_⟩
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul, hr']
    have hXm : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hXne
    dsimp only [f]
    exact (mul_div_cancel₀ _ hXm).symm

end FiberMultiplicity

section PolyFactorization

variable {K : Type*} [Field K] [IsAlgClosed K]

lemma eval_eq_leadingCoeff_mul_prod_rootMultiplicity (h : K[X]) (x₀ : K) :
    h.eval x₀ = h.leadingCoeff * (-1 : K) ^ h.natDegree *
      ∏ x ∈ h.roots.toFinset, (x - x₀) ^ h.rootMultiplicity x := by
  have hprod : C h.leadingCoeff * (h.roots.map (fun a => X - C a)).prod = h :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hev := congr_arg (Polynomial.eval x₀) hprod.symm
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at hev
  have hneg : (h.roots.map ((eval x₀) ∘ fun a => X - C a)).prod =
      (-1 : K) ^ h.roots.card * (h.roots.map (fun a => a - x₀)).prod := by
    have hfun : ((eval x₀) ∘ fun a : K => X - C a) = fun a : K => (-1 : K) * (a - x₀) := by
      ext a; simp [Function.comp]
    rw [hfun]
    clear hfun hev hprod
    induction h.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
        Multiset.map_cons, Multiset.prod_cons, ih]
      ring
  have hfin : (h.roots.map (fun a => a - x₀)).prod =
      ∏ x ∈ h.roots.toFinset, (x - x₀) ^ h.rootMultiplicity x := by
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [count_roots]
  rw [hev, hneg, hfin, IsAlgClosed.card_roots_eq_natDegree]
  ring

end PolyFactorization

section NormReciprocityMain

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K)

private def pointX : W.Point → K
  | .zero => 0
  | .some x _ _ => x

/-- **Base Case 2 of Weil Reciprocity:** for any nonzero `r : W.CoordinateRing` and `x₀ : K`,
`tameProd W (algebraMap r) (algebraMap (CoordinateRing.XClass W x₀)) = 1`. -/
theorem tameProd_coord_XClass (hΔ : W.Δ ≠ 0) (r : W.CoordinateRing) (hr : r ≠ 0) (x₀ : K) :
    tameProd W (algebraMap W.CoordinateRing W.FunctionField r)
      (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) = 1 := by
  suffices ∀ n : ℕ, ∀ r : W.CoordinateRing, r ≠ 0 → (Algebra.norm K[X] r).natDegree = n →
      tameProd W (algebraMap W.CoordinateRing W.FunctionField r)
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) = 1 from
    this _ r hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr hnd
    have hXne : CoordinateRing.XClass W x₀ ≠ 0 := CoordinateRing.XClass_ne_zero (W' := W) x₀
    have hXm : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hXne
    have hrm : algebraMap W.CoordinateRing W.FunctionField r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr
    -- If X - x₀ divides r, factor it out and apply the induction hypothesis
    by_cases hdvd : CoordinateRing.XClass W x₀ ∣ r
    · rcases hdvd with ⟨r', rfl⟩
      have hr' : r' ≠ 0 := fun h0 => hr (by simp [h0])
      have hr'm : algebraMap W.CoordinateRing W.FunctionField r' ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hr'
      have hnd_X : (Algebra.norm K[X] (CoordinateRing.XClass W x₀)).natDegree = 2 := by
        have h := ordCoord_XClass_zero W x₀
        rw [ordCoord_zero_eq W hXne] at h
        omega
      have hnd_lt : (Algebra.norm K[X] r').natDegree < n := by
        rw [← hnd, map_mul,
          natDegree_mul ((norm_ne_zero_iff W _).mpr hXne) ((norm_ne_zero_iff W r').mpr hr'), hnd_X]
        omega
      rw [map_mul, tameProd_mul_left W hΔ hXm hr'm hXm, tameProd_self W hΔ hXm, one_mul]
      exact ih _ hnd_lt r' hr' rfl
    -- Otherwise X - x₀ does not divide r
    obtain ⟨y₀, h₀⟩ := exists_nonsingular_of_x W hΔ x₀
    let P₀ : W.Point := .some x₀ y₀ h₀
    -- Factor norm(r) = (X - C x₀)^k * h with h.eval x₀ ≠ 0
    set N := Algebra.norm K[X] r
    have hN : N ≠ 0 := (norm_ne_zero_iff W r).mpr hr
    set k := N.rootMultiplicity x₀
    obtain ⟨h, hN_eq'⟩ := pow_rootMultiplicity_dvd N x₀
    have hN_eq : N = (X - C x₀) ^ k * h := hN_eq'
    have hh_ne : h ≠ 0 := fun h0 => hN (by rw [hN_eq, h0, mul_zero])
    have hh_eval : h.eval x₀ ≠ 0 := by
      intro h0
      obtain ⟨h', hh'⟩ := dvd_iff_isRoot.mpr h0
      have hdvd' : (X - C x₀) ^ (k + 1) ∣ N := ⟨h', by rw [hN_eq, hh', pow_succ]; ring⟩
      have hle := (le_rootMultiplicity_iff hN).mpr hdvd'
      omega
    have hh_lc : h.leadingCoeff = N.leadingCoeff := by
      rw [hN_eq, leadingCoeff_mul, ((monic_X_sub_C x₀).pow k).leadingCoeff, one_mul]
    have hh_deg : h.natDegree + k = n := by
      rw [← hnd, hN_eq, natDegree_mul ((monic_X_sub_C x₀).pow k).ne_zero hh_ne,
        (monic_X_sub_C x₀).natDegree_pow, natDegree_X_sub_C, mul_one, add_comm]
    -- Step 1: Infinity tame symbol [r, X - x₀]_0 = (-1)^n * N.leadingCoeff⁻¹
    have htame_inf : tameSymbol W 0 (algebraMap W.CoordinateRing W.FunctionField r)
        (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
        (-1 : K) ^ n * (N.leadingCoeff)⁻¹ := by
      rw [tameSymbol_eq W 0 hrm hXm, ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ,
        ordCoord_zero_eq W hr, ordCoord_XClass_zero W x₀, hnd]
      have heven : Even (-(n : ℤ) * (-2 : ℤ)) := ⟨(n : ℤ), by ring⟩
      rw [neg_one_zpow_even heven, one_mul]
      have hrat : (algebraMap W.CoordinateRing W.FunctionField r) ^ (-2 : ℤ) /
          (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) ^ (-(n : ℤ)) =
          algebraMap W.CoordinateRing W.FunctionField ((CoordinateRing.XClass W x₀) ^ n) /
          algebraMap W.CoordinateRing W.FunctionField (r ^ 2) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
          map_pow, map_pow, div_inv_eq_mul, inv_mul_eq_div]
      have hord_rat : ordAt W 0
          (algebraMap W.CoordinateRing W.FunctionField ((CoordinateRing.XClass W x₀) ^ n) /
            algebraMap W.CoordinateRing W.FunctionField (r ^ 2)) = 0 := by
        rw [← hrat]
        have := ordAt_tameRatio_eq_zero W hΔ 0 hrm hXm
        rwa [ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ,
          ordCoord_zero_eq W hr, ordCoord_XClass_zero W x₀, hnd] at this
      have hmul_eq : (algebraMap W.CoordinateRing W.FunctionField ((CoordinateRing.XClass W x₀) ^ n) /
          algebraMap W.CoordinateRing W.FunctionField (r ^ 2)) *
          algebraMap W.CoordinateRing W.FunctionField (r ^ 2) =
          algebraMap W.CoordinateRing W.FunctionField ((CoordinateRing.XClass W x₀) ^ n) :=
        div_mul_cancel₀ _ (by rw [map_pow]; exact pow_ne_zero 2 hrm)
      rw [hrat, evalAt_zero_eq_div W (pow_ne_zero n hXne) (pow_ne_zero 2 hr) hmul_eq hord_rat]
      have hlc_pow : ∀ (a : W.CoordinateRing) (m : ℕ), lcInf W (a ^ m) = (lcInf W a) ^ m := by
        intro a m; induction m with
        | zero => simp [lcInf_one]
        | succ j ihj => rw [pow_succ, lcInf_mul, ihj, pow_succ]
      rw [hlc_pow, hlc_pow, lcInf_XClass, one_pow, one_div]
      have hlcN := leadingCoeff_norm_eq W r
      change N.leadingCoeff = (-1 : K) ^ N.natDegree * (lcInf W r) ^ 2 at hlcN
      rw [hnd] at hlcN
      rw [hlcN, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)), one_mul]
    -- Step 2: Fiber over x₀: ∏ P ∈ {P₀, -P₀}, [r, X - x₀]_P = (-1)^k * h.eval x₀
    have htame_x0 : ∏ P ∈ ({P₀, -P₀} : Finset W.Point),
        tameSymbol W P (algebraMap W.CoordinateRing W.FunctionField r)
          (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
        (-1 : K) ^ k * h.eval x₀ := by
      have hnotdvd_cond := (XClass_dvd_iff_ordCoord W hΔ h₀ hr).not.mp hdvd
      push Not at hnotdvd_cond
      by_cases h2 : P₀ = -P₀
      · -- Case: 2-torsion point P₀ = -P₀
        have h2s : Point.some x₀ y₀ h₀ = -Point.some x₀ y₀ h₀ := h2
        have hpair : ({P₀, -P₀} : Finset W.Point) = {P₀} := by rw [← h2]; simp
        rw [hpair, Finset.prod_singleton]
        have hlt2 : ordCoord W P₀ r < 2 := hnotdvd_cond.2 h2s
        have hge0 : 0 ≤ ordCoord W P₀ r := ordCoord_some_nonneg W h₀ r
        have hk_eq : ordCoord W P₀ r = (k : ℤ) :=
          (fiber_ordCoord_sum_eq_rootMultiplicity W hΔ h₀ hr).2 h2s
        have hordX : ordCoord W P₀ (CoordinateRing.XClass W x₀) = 2 := by
          change ordCoord W (.some x₀ y₀ h₀) (CoordinateRing.XClass W x₀) = 2
          rw [ordCoord_XClass_some W hΔ h₀ x₀]
          simp only [↓reduceIte]
          split_ifs
          rfl
        have hcas : ordCoord W P₀ r = 0 ∨ ordCoord W P₀ r = 1 := by omega
        rcases hcas with hord0 | hord1
        · -- Subcase 2a: ord_{P₀}(r) = 0, so k = 0 and N = h
          have hk0 : k = 0 := by omega
          have hNh : N = h := by rw [hN_eq, hk0, pow_zero, one_mul]
          rw [tameSymbol_of_ordAt_left_zero W hΔ P₀ hrm hXm
              (by rw [ordAt_algebraMap W hΔ, hord0]),
            ordAt_algebraMap W hΔ, hordX, hk0, pow_zero, one_mul]
          change (evalAt W (.some x₀ y₀ h₀) (algebraMap W.CoordinateRing W.FunctionField r)) ^ (2 : ℤ) = _
          rw [evalAt_some_algebraMap W h₀, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
          have hneg_ev : evalCoord W x₀ y₀ h₀.1 (coordNegHom W r) = evalCoord W x₀ y₀ h₀.1 r := by
            rw [evalCoord_coordNegHom W h₀.1 r]
            have hy_eq : W.negY x₀ y₀ = y₀ := by
              have h2' : Point.some x₀ y₀ h₀ = Point.some x₀ (W.negY x₀ y₀) ((W.nonsingular_neg ..).mpr h₀) := h2s
              exact ((Point.some.injEq ..).mp h2').2.symm
            have hfn : ∀ (y' : K) (hy' : W.Equation x₀ y'), y' = y₀ →
                evalCoord W x₀ y' hy' r = evalCoord W x₀ y₀ h₀.1 r := by
              intro y' hy' heq; subst heq; rfl
            exact hfn _ _ hy_eq
          calc evalCoord W x₀ y₀ h₀.1 r * evalCoord W x₀ y₀ h₀.1 r
              = evalCoord W x₀ y₀ h₀.1 r * evalCoord W x₀ y₀ h₀.1 (coordNegHom W r) := by rw [hneg_ev]
            _ = evalCoord W x₀ y₀ h₀.1 (r * coordNegHom W r) := (map_mul _ _ _).symm
            _ = evalCoord W x₀ y₀ h₀.1 (CoordinateRing.mk W (C N)) := by rw [mul_coordNegHom_eq_norm]
            _ = N.eval x₀ := evalCoord_mk_C W h₀.1 N
            _ = h.eval x₀ := by rw [hNh]
        · -- Subcase 2b: ord_{P₀}(r) = 1, so k = 1 and N = (X - C x₀) * h
          have hk1 : k = 1 := by omega
          have hNh : N = (X - C x₀) * h := by rw [hN_eq, hk1, pow_one]
          rw [tameSymbol_eq W P₀ hrm hXm, ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ,
            hord1, hordX, hk1, pow_one]
          have hsign : (-1 : K) ^ ((1 : ℤ) * 2) = 1 := neg_one_zpow_even ⟨1, by ring⟩
          rw [hsign, one_mul, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          have hnr : coordNegHom W r ≠ 0 := by
            intro h0; apply hr; rw [← coordNegHom_comp_self W r, h0, map_zero]
          have hnrm : algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hnr
          have hord_neg : ordAt W P₀ (algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r)) = 1 := by
            rw [ordAt_algebraMap W hΔ, ← ordCoord_neg_point W P₀ r, ← h2, hord1]
          have hord_ratio : ordAt W P₀
              (algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r) /
                algebraMap W.CoordinateRing W.FunctionField r) = 0 := by
            rw [ordAt_div W hΔ P₀ hnrm hrm, hord_neg, ordAt_algebraMap W hΔ, hord1, sub_self]
          have hord_sq : ordAt W P₀
              ((algebraMap W.CoordinateRing W.FunctionField r) ^ 2 /
                algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) = 0 := by
            rw [ordAt_div W hΔ P₀ (pow_ne_zero 2 hrm) hXm, ordAt_pow W hΔ P₀ hrm 2,
              ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ, hord1, hordX]
            ring
          -- Show evalAt P₀ (coordNegHom r / r) = -1 using r + coordNegHom r ∈ K[X]
          have heval_ratio : evalAt W P₀
              (algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r) /
                algebraMap W.CoordinateRing W.FunctionField r) = -1 := by
            obtain ⟨s, hs⟩ := add_coordNegHom_eq_mk_C W r
            have hadd_eq : algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r) /
                algebraMap W.CoordinateRing W.FunctionField r + 1 =
                algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C s)) /
                algebraMap W.CoordinateRing W.FunctionField r := by
              rw [← hs, map_add]
              field_simp [hrm]
              ring
            have heval_sum : evalAt W P₀
                (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C s)) /
                  algebraMap W.CoordinateRing W.FunctionField r) = 0 := by
              by_cases hs0 : s = 0
              · simp [hs0, evalAt_zero_arg]
              · have hsm : CoordinateRing.mk W (C s) ≠ 0 := (mk_C_ne_zero_iff W s).mpr hs0
                have hord_s_ge1 : 1 ≤ ordCoord W P₀ (CoordinateRing.mk W (C s)) := by
                  rw [← hs]
                  have hmin := ordCoord_add_min W hΔ P₀ hr hnr (by rw [hs]; exact hsm)
                  rw [← ordCoord_neg_point W P₀ r, ← h2, hord1, min_self] at hmin
                  exact hmin
                have hord_s_even : ordCoord W P₀ (CoordinateRing.mk W (C s)) =
                    2 * (s.rootMultiplicity x₀ : ℤ) := by
                  change ordCoord W (.some x₀ y₀ h₀) (CoordinateRing.mk W (C s)) = _
                  rw [ordCoord_mk_C_some W hΔ h₀ hs0]
                  split_ifs
                  rfl
                have hord_s_ge2 : 2 ≤ ordCoord W P₀ (CoordinateRing.mk W (C s)) := by omega
                have hpos : 0 < ordAt W P₀
                    (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C s)) /
                      algebraMap W.CoordinateRing W.FunctionField r) := by
                  rw [ordAt_div W hΔ P₀
                      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hsm) hrm,
                    ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ, hord1]
                  omega
                exact evalAt_of_ordAt_pos W hΔ P₀ hpos
            have hev := congr_arg (evalAt W P₀) hadd_eq
            rw [evalAt_add W hΔ P₀ (Or.inr hord_ratio.ge) (Or.inr (by rw [ordAt_one W hΔ P₀])),
              evalAt_one W hΔ P₀, heval_sum] at hev
            exact eq_neg_of_add_eq_zero_left hev
          -- Now multiply (r^2 / (X - x₀)) * (coordNeg r / r) = mk W (C h)
          have hprod_eq : ((algebraMap W.CoordinateRing W.FunctionField r) ^ 2 /
              algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) *
              (algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r) /
                algebraMap W.CoordinateRing W.FunctionField r) =
              algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C h)) := by
            have hnorm_fac : r * coordNegHom W r =
                CoordinateRing.XClass W x₀ * CoordinateRing.mk W (C h) := by
              rw [mul_coordNegHom_eq_norm]
              change CoordinateRing.mk W (C N) = _
              rw [hNh, map_mul, map_mul]
              rfl
            have hnorm_m := congr_arg (algebraMap W.CoordinateRing W.FunctionField) hnorm_fac
            rw [map_mul, map_mul] at hnorm_m
            field_simp [hrm, hXm]
            linear_combination hnorm_m
          have hev_prod := congr_arg (evalAt W P₀) hprod_eq
          rw [evalAt_mul W hΔ P₀ (Or.inr hord_sq.ge) (Or.inr hord_ratio.ge),
            heval_ratio] at hev_prod
          change evalAt W P₀ _ * (-1) = evalAt W (.some x₀ y₀ h₀) _ at hev_prod
          rw [evalAt_some_algebraMap W h₀, evalCoord_mk_C] at hev_prod
          linear_combination -hev_prod
      · -- Case: P₀ ≠ -P₀ (distinct points over x₀)
        have h2s : Point.some x₀ y₀ h₀ ≠ -Point.some x₀ y₀ h₀ := h2
        rw [Finset.prod_pair h2]
        have hsum_k : ordCoord W P₀ r + ordCoord W (-P₀) r = (k : ℤ) :=
          (fiber_ordCoord_sum_eq_rootMultiplicity W hΔ h₀ hr).1 h2s
        have hgeP0 : 0 ≤ ordCoord W P₀ r := ordCoord_some_nonneg W h₀ r
        have hgeNeg : 0 ≤ ordCoord W (-P₀) r := ordCoord_some_nonneg W ((W.nonsingular_neg ..).mpr h₀) r
        have hzero_or : ordCoord W P₀ r = 0 ∨ ordCoord W (-P₀) r = 0 := by
          have h1 : 1 ≤ ordCoord W P₀ r → ordCoord W (-P₀) r < 1 := hnotdvd_cond.1 h2s
          omega
        -- Helper to handle the symmetric case where ord at Q₁ is k and ord at -Q₁ is 0
        have haux : ∀ (y₁ : K) (h₁ : W.Nonsingular x₀ y₁),
            let Q₁ : W.Point := .some x₀ y₁ h₁
            Q₁ ≠ -Q₁ → ordCoord W (-Q₁) r = 0 → ordCoord W Q₁ r = (k : ℤ) →
            tameSymbol W Q₁ (algebraMap W.CoordinateRing W.FunctionField r)
              (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) *
            tameSymbol W (-Q₁) (algebraMap W.CoordinateRing W.FunctionField r)
              (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
              (-1 : K) ^ k * h.eval x₀ := by
          intro y₁ h₁ Q₁ hQ_ne hord_neg0 hord_pos
          have hQ_ne' : Point.some x₀ y₁ h₁ ≠ -Point.some x₀ y₁ h₁ := hQ_ne
          have hordX_Q : ordCoord W Q₁ (CoordinateRing.XClass W x₀) = 1 := by
            change ordCoord W (.some x₀ y₁ h₁) (CoordinateRing.XClass W x₀) = 1
            rw [ordCoord_XClass_some W hΔ h₁ x₀]
            simp only [hQ_ne', ↓reduceIte]
          have hordX_negQ : ordCoord W (-Q₁) (CoordinateRing.XClass W x₀) = 1 := by
            change ordCoord W (.some x₀ (W.negY x₀ y₁) ((W.nonsingular_neg ..).mpr h₁))
              (CoordinateRing.XClass W x₀) = 1
            rw [ordCoord_XClass_some W hΔ _ x₀]
            have hne' : Point.some x₀ (W.negY x₀ y₁) ((W.nonsingular_neg ..).mpr h₁) ≠
                -Point.some x₀ (W.negY x₀ y₁) ((W.nonsingular_neg ..).mpr h₁) := by
              rw [← Point.neg_some h₁, neg_neg]
              exact fun heq => hQ_ne' heq.symm
            simp only [hne', ↓reduceIte]
          rw [tameSymbol_eq W Q₁ hrm hXm,
            tameSymbol_of_ordAt_left_zero W hΔ (-Q₁) hrm hXm
              (by rw [ordAt_algebraMap W hΔ, hord_neg0]),
            ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ,
            hord_pos, hordX_Q, hordX_negQ, mul_one, zpow_one, zpow_one, zpow_natCast, zpow_natCast]
          rw [mul_assoc]
          congr 1
          have hord_quot : ordAt W Q₁
              (algebraMap W.CoordinateRing W.FunctionField r /
                (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) ^ k) = 0 := by
            rw [ordAt_div W hΔ Q₁ hrm (pow_ne_zero k hXm), ordAt_pow W hΔ Q₁ hXm k,
              ordAt_algebraMap W hΔ, ordAt_algebraMap W hΔ, hord_pos, hordX_Q]
            ring
          have hord_cn : ordAt W Q₁
              (algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r)) = 0 := by
            rw [ordAt_algebraMap W hΔ, ← ordCoord_neg_point W Q₁ r, hord_neg0]
          have hev_neg : evalAt W (-Q₁) (algebraMap W.CoordinateRing W.FunctionField r) =
              evalAt W Q₁ (algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r)) := by
            change evalAt W (.some x₀ (W.negY x₀ y₁) ((W.nonsingular_neg ..).mpr h₁)) _ =
              evalAt W (.some x₀ y₁ h₁) _
            rw [evalAt_some_algebraMap W _, evalAt_some_algebraMap W h₁,
              evalCoord_coordNegHom W h₁.1 r]
          rw [hev_neg, ← evalAt_mul W hΔ Q₁ (Or.inr hord_quot.ge) (Or.inr hord_cn.ge)]
          have hprod_eq : (algebraMap W.CoordinateRing W.FunctionField r /
              (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) ^ k) *
              algebraMap W.CoordinateRing W.FunctionField (coordNegHom W r) =
              algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C h)) := by
            have hnorm_fac : r * coordNegHom W r =
                (CoordinateRing.XClass W x₀) ^ k * CoordinateRing.mk W (C h) := by
              rw [mul_coordNegHom_eq_norm]
              change CoordinateRing.mk W (C N) = _
              rw [hN_eq, map_mul, map_mul, map_pow, map_pow]
              rfl
            have hnorm_m := congr_arg (algebraMap W.CoordinateRing W.FunctionField) hnorm_fac
            rw [map_mul, map_mul, map_pow] at hnorm_m
            field_simp [pow_ne_zero k hXm]
            linear_combination hnorm_m
          rw [hprod_eq]
          change evalAt W (.some x₀ y₁ h₁) _ = _
          rw [evalAt_some_algebraMap W h₁, evalCoord_mk_C]
        rcases hzero_or with h0_left | h0_right
        · rw [mul_comm]
          have hne_neg : Point.some x₀ (W.negY x₀ y₀) ((W.nonsingular_neg ..).mpr h₀) ≠
              -Point.some x₀ (W.negY x₀ y₀) ((W.nonsingular_neg ..).mpr h₀) := by
            rw [← Point.neg_some h₀, neg_neg]; exact fun heq => h2s heq.symm
          have hord_neg : ordCoord W (-P₀) r = (k : ℤ) := by omega
          have haux' := haux (W.negY x₀ y₀) ((W.nonsingular_neg ..).mpr h₀) hne_neg
            (by rw [← Point.neg_some h₀, neg_neg]; exact h0_left) hord_neg
          change tameSymbol W (-P₀) _ _ * tameSymbol W (-(-P₀)) _ _ = _ at haux'
          rwa [neg_neg] at haux'
        · exact haux y₀ h₀ h2 h0_right (by change ordCoord W P₀ r = (k : ℤ); omega)
    -- Step 3: All other affine points grouped by x ∈ h.roots.toFinset
    let Xset : Finset K := h.roots.toFinset
    let pickPt (x : K) : W.Point :=
      .some x (Classical.choose (exists_nonsingular_of_x W hΔ x))
        (Classical.choose_spec (exists_nonsingular_of_x W hΔ x))
    have hpickX : ∀ x : K, pointX W (pickPt x) = x := fun _ => rfl
    have hpickNegX : ∀ x : K, pointX W (-pickPt x) = x := fun x => by
      dsimp only [pickPt]
      rw [Point.neg_some]
      rfl
    have hx0_notMem : x₀ ∉ Xset := by
      simp only [Xset, Multiset.mem_toFinset, mem_roots hh_ne, IsRoot]
      exact hh_eval
    let S_aff : Finset W.Point := Xset.biUnion (fun x => {pickPt x, -pickPt x})
    have hdisj_fibers : Set.PairwiseDisjoint (Xset : Set K)
        (fun x => ({pickPt x, -pickPt x} : Finset W.Point)) := by
      intro x₁ _ x₂ _ hne
      change Disjoint ({pickPt x₁, -pickPt x₁} : Finset W.Point) {pickPt x₂, -pickPt x₂}
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have hx1 : pointX W P = x₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP1
        rcases hP1 with rfl | rfl
        · exact hpickX x₁
        · exact hpickNegX x₁
      have hx2 : pointX W P = x₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP2
        rcases hP2 with rfl | rfl
        · exact hpickX x₂
        · exact hpickNegX x₂
      exact hne (hx1.symm.trans hx2)
    have htame_aff : ∏ P ∈ S_aff,
        tameSymbol W P (algebraMap W.CoordinateRing W.FunctionField r)
          (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
        ∏ x ∈ Xset, ((x - x₀) ^ h.rootMultiplicity x)⁻¹ := by
      dsimp only [S_aff]
      rw [Finset.prod_biUnion hdisj_fibers]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx_ne : x ≠ x₀ := fun heq => hx0_notMem (heq ▸ hx)
      let yx := Classical.choose (exists_nonsingular_of_x W hΔ x)
      let hyx : W.Nonsingular x yx := Classical.choose_spec (exists_nonsingular_of_x W hΔ x)
      have hroot_eq : N.rootMultiplicity x = h.rootMultiplicity x := by
        rw [hN_eq, rootMultiplicity_mul (mul_ne_zero ((monic_X_sub_C x₀).pow k).ne_zero hh_ne),
          rootMultiplicity_eq_zero (by simp [IsRoot, pow_ne_zero k (sub_ne_zero.mpr hx_ne)]),
          zero_add]
      have htame_pt : ∀ (y : K) (hy : W.Nonsingular x y),
          tameSymbol W (.some x y hy) (algebraMap W.CoordinateRing W.FunctionField r)
            (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
            (x - x₀) ^ (-ordCoord W (.some x y hy) r) := by
        intro y hy
        have hordX0 : ordAt W (.some x y hy)
            (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) = 0 := by
          rw [ordAt_algebraMap W hΔ, ordCoord_XClass_some W hΔ hy x₀]
          simp [hx_ne]
        rw [tameSymbol_of_ordAt_right_zero W hΔ (.some x y hy) hrm hXm hordX0,
          evalAt_some_algebraMap W hy, evalCoord_XClass W hy.1 x₀, ordAt_algebraMap W hΔ]
      by_cases h2x : pickPt x = -pickPt x
      · have hpair : ({pickPt x, -pickPt x} : Finset W.Point) = {pickPt x} := by
          rw [← h2x]; simp
        rw [hpair, Finset.prod_singleton]
        change tameSymbol W (.some x yx hyx) _ _ = _
        rw [htame_pt yx hyx,
          (fiber_ordCoord_sum_eq_rootMultiplicity W hΔ hyx hr).2 h2x,
          hroot_eq, zpow_neg, zpow_natCast]
      · rw [Finset.prod_pair h2x]
        have h1 : tameSymbol W (pickPt x) (algebraMap W.CoordinateRing W.FunctionField r)
            (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
            (x - x₀) ^ (-ordCoord W (pickPt x) r) := htame_pt yx hyx
        have h2' : tameSymbol W (-pickPt x) (algebraMap W.CoordinateRing W.FunctionField r)
            (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.XClass W x₀)) =
            (x - x₀) ^ (-ordCoord W (-pickPt x) r) := by
          change tameSymbol W (.some x (W.negY x yx) ((W.nonsingular_neg ..).mpr hyx)) _ _ = _
          exact htame_pt (W.negY x yx) ((W.nonsingular_neg ..).mpr hyx)
        rw [h1, h2', ← zpow_add₀ (sub_ne_zero.mpr hx_ne), ← neg_add,
          (fiber_ordCoord_sum_eq_rootMultiplicity W hΔ hyx hr).1 h2x,
          hroot_eq, zpow_neg, zpow_natCast]
    -- Step 4: Assemble S = insert 0 ({P₀, -P₀} ∪ S_aff) and multiply all three pieces
    let S : Finset W.Point := insert 0 (({P₀, -P₀} : Finset W.Point) ∪ S_aff)
    have h0_notMem : (0 : W.Point) ∉ ({P₀, -P₀} : Finset W.Point) ∪ S_aff := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S_aff, Finset.mem_biUnion]
      rintro ((h | h) | ⟨x, _, h | h⟩)
      · dsimp only [P₀] at h; cases h
      · dsimp only [P₀] at h; rw [Point.neg_some] at h; cases h
      · dsimp only [pickPt] at h; cases h
      · dsimp only [pickPt] at h; rw [Point.neg_some] at h; cases h
    have hdisj_x0_aff : Disjoint ({P₀, -P₀} : Finset W.Point) S_aff := by
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have hx1 : pointX W P = x₀ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP1
        rcases hP1 with rfl | rfl
        · rfl
        · rw [Point.neg_some]; rfl
      simp only [S_aff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hP2
      obtain ⟨x, hx, rfl | rfl⟩ := hP2
      · rw [hpickX] at hx1; exact hx0_notMem (hx1 ▸ hx)
      · rw [hpickNegX] at hx1; exact hx0_notMem (hx1 ▸ hx)
    have hsub : (principalDivisor W (algebraMap W.CoordinateRing W.FunctionField r)).support ∪
        (principalDivisor W (algebraMap W.CoordinateRing W.FunctionField
          (CoordinateRing.XClass W x₀))).support ⊆ S := by
      intro P hP
      simp only [Finset.mem_union, Finsupp.mem_support_iff, principalDivisor_apply W hΔ,
        ordAt_algebraMap W hΔ] at hP
      cases P with
      | zero => exact Finset.mem_insert_self 0 _
      | some x y hy =>
        apply Finset.mem_insert_of_mem
        by_cases hx : x = x₀
        · apply Finset.mem_union_left
          have hmem : Point.some x y hy = P₀ ∨ Point.some x y hy = -P₀ := Point.X_eq_iff.mp hx
          simp [hmem]
        · apply Finset.mem_union_right
          have hordX0 : ordCoord W (.some x y hy) (CoordinateRing.XClass W x₀) = 0 := by
            rw [ordCoord_XClass_some W hΔ hy x₀]; simp [hx]
          have hordr_ne : ordCoord W (.some x y hy) r ≠ 0 := hP.resolve_right (by simp [hordX0])
          have hordr_pos : 0 < ordCoord W (.some x y hy) r :=
            lt_of_le_of_ne (ordCoord_some_nonneg W hy r) (Ne.symm hordr_ne)
          have hN_mult_pos : 0 < N.rootMultiplicity x := by
            by_cases h2y : Point.some x y hy = -Point.some x y hy
            · have heq := (fiber_ordCoord_sum_eq_rootMultiplicity W hΔ hy hr).2 h2y
              change ordCoord W (.some x y hy) r = (N.rootMultiplicity x : ℤ) at heq
              omega
            · have heq := (fiber_ordCoord_sum_eq_rootMultiplicity W hΔ hy hr).1 h2y
              change ordCoord W (.some x y hy) r + ordCoord W (-Point.some x y hy) r =
                (N.rootMultiplicity x : ℤ) at heq
              have hge_neg : 0 ≤ ordCoord W (-Point.some x y hy) r :=
                ordCoord_some_nonneg W ((W.nonsingular_neg ..).mpr hy) r
              omega
          have hh_mult_pos : 0 < h.rootMultiplicity x := by
            have hroot_eq : N.rootMultiplicity x = h.rootMultiplicity x := by
              rw [hN_eq, rootMultiplicity_mul (mul_ne_zero ((monic_X_sub_C x₀).pow k).ne_zero hh_ne),
                rootMultiplicity_eq_zero (by simp [IsRoot, pow_ne_zero k (sub_ne_zero.mpr hx)]),
                zero_add]
            omega
          have hx_mem : x ∈ Xset := by
            simp only [Xset, Multiset.mem_toFinset, mem_roots hh_ne]
            exact (rootMultiplicity_pos hh_ne).mp hh_mult_pos
          simp only [S_aff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨x, hx_mem, Point.X_eq_iff.mp rfl⟩
    rw [tameProd_eq_prod_of_subset W hΔ hsub,
      Finset.prod_insert h0_notMem, Finset.prod_union hdisj_x0_aff,
      htame_inf, htame_x0, htame_aff, Finset.prod_inv_distrib]
    have hfac := eval_eq_leadingCoeff_mul_prod_rootMultiplicity h x₀
    have hprod_eq : ∏ x ∈ Xset, (x - x₀) ^ h.rootMultiplicity x =
        h.eval x₀ / (h.leadingCoeff * (-1 : K) ^ h.natDegree) := by
      have hden : h.leadingCoeff * (-1 : K) ^ h.natDegree ≠ 0 :=
        mul_ne_zero (leadingCoeff_ne_zero.mpr hh_ne) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hfac.symm)
    rw [hprod_eq, inv_div, ← hh_lc]
    have hlc_ne : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh_ne
    have hsign_prod : (-1 : K) ^ n * (-1 : K) ^ k * (-1 : K) ^ h.natDegree = 1 := by
      rw [← pow_add, ← pow_add]
      have hev : Even (n + k + h.natDegree) := ⟨n, by omega⟩
      exact Even.neg_one_pow hev
    calc (-1 : K) ^ n * h.leadingCoeff⁻¹ * ((-1 : K) ^ k * h.eval x₀ *
          (h.leadingCoeff * (-1 : K) ^ h.natDegree / h.eval x₀))
        = ((-1 : K) ^ n * (-1 : K) ^ k * (-1 : K) ^ h.natDegree) *
            (h.leadingCoeff⁻¹ * h.leadingCoeff) * (h.eval x₀ / h.eval x₀) := by ring
      _ = 1 * 1 * 1 := by rw [hsign_prod, inv_mul_cancel₀ hlc_ne, div_self hh_eval]
      _ = 1 := by ring

end NormReciprocityMain

end EcPairingsMiller

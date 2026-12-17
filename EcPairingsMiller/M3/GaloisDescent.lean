/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M3.Parallelogram
public import Mathlib.FieldTheory.Fixed
import Mathlib.Tactic

/-!
# Galois Descent for `[n]^* : K(W) → K(W)`

Proves, in ALL characteristics (including char 2 and char 3) for any smooth Weierstrass curve `W`
over `[IsAlgClosed K]` with `W.Δ ≠ 0`, `1 ≤ n`, and `(n : K) ≠ 0`:
- Uniformizers at every point `P : W.Point` via `transAut`.
- Elementary Riemann-Roch upper bound `L(D) ↪ (Fin ((divDegree D).toNat + 1) → K)`.
- Function field degree bound `[K(W) : F₀] ≤ poleDegFun W f` for any subfield `F₀` containing `K`
  and a nonconstant `f`.
- Parity of `ordAt W 0` on `K(x_n)` giving `2 ≤ [range([n]^*) : K(x_n)]`.
- Artin's theorem (`FixedPoints.finrank_eq_card`) applied to the faithful action of `E[n]` by
  `transAut`, combined with `|E[n]| = n^2` and the tower law, yielding **Galois descent**:
  `fixed_by_torsion_iff_mem_range_mulEnd`:
  `(∀ Q : W.Point, n • Q = 0 → transAut W hΔ Q f = f) ↔ ∃ h, mulEnd W hΔ hchar h = f`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Classical Polynomial nonZeroDivisors
open WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

section RiemannRochAndDegreeBound

/-- Every point `P : W.Point` has a uniformizer `t ∈ W.FunctionField` with `ordAt W P t = 1`. -/
lemma exists_uniformizer [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0) (P : W.Point) :
    ∃ t : W.FunctionField, t ≠ 0 ∧ ordAt W P t = 1 := by
  refine ⟨transAut W hΔ (-P) (xGen W / yGen W), ?_, ?_⟩
  · exact (map_ne_zero_iff _ (transAut W hΔ (-P)).injective).mpr
      (div_ne_zero (xGen_ne_zero W) (yGen_ne_zero W))
  · rw [ordAt_transAut W hΔ (-P) P, add_neg_cancel,
      ordAt_div W hΔ 0 (xGen_ne_zero W) (yGen_ne_zero W),
      ordAt_zero_xGen W hΔ, ordAt_zero_yGen W hΔ]
    norm_num

/-- The Riemann-Roch space `L(D) = {g ∈ K(W) | g = 0 ∨ ∀ P, -D P ≤ ordAt W P g}` as a
`K`-submodule of `W.FunctionField`. -/
noncomputable def riemannRochSpace (hΔ : W.Δ ≠ 0) (D : W.Point →₀ ℤ) :
    Submodule K W.FunctionField where
  carrier := {g : W.FunctionField | g = 0 ∨ ∀ P : W.Point, -D P ≤ ordAt W P g}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro g₁ g₂ h₁ h₂
    by_cases hsum : g₁ + g₂ = 0
    · exact Or.inl hsum
    · right; intro P
      have h1P : g₁ = 0 ∨ -D P ≤ ordAt W P g₁ := h₁.imp id (fun h => h P)
      have h2P : g₂ = 0 ∨ -D P ≤ ordAt W P g₂ := h₂.imp id (fun h => h P)
      exact (ordAt_ge_of_add W hΔ P h1P h2P).resolve_left hsum
  smul_mem' := by
    intro c g hg
    rw [Algebra.smul_def]
    by_cases hcg : algebraMap K W.FunctionField c * g = 0
    · exact Or.inl hcg
    · right; intro P
      have hgP : g = 0 ∨ -D P ≤ ordAt W P g := hg.imp id (fun h => h P)
      have hres := ordAt_ge_of_mul W hΔ P (ordAt_const_ge W hΔ P c) hgP
      have := hres.resolve_left hcg
      omega

/-- Elementary Riemann-Roch upper bound: for any effective divisor `D` (`∀ P, 0 ≤ D P`) with
`divDegree D = d`, `L(D)` injects `K`-linearly into `Fin (d + 1) → K`. -/
lemma exists_inj_riemannRochSpace [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0) :
    ∀ (d : ℕ) (D : W.Point →₀ ℤ), (∀ P, 0 ≤ D P) → divDegree D = (d : ℤ) →
      ∃ φ : riemannRochSpace W hΔ D →ₗ[K] (Fin (d + 1) → K), Function.Injective φ := by
  intro d
  induction d with
  | zero =>
    intro D hD hd
    have hD0 : D = 0 := by
      ext P
      by_contra hne
      have hpos : 0 < D P := lt_of_le_of_ne (hD P) (Ne.symm hne)
      have hmem : P ∈ D.support := Finsupp.mem_support_iff.mpr hne
      have hge : D P ≤ ∑ Q ∈ D.support, D Q :=
        Finset.single_le_sum (fun Q _ => hD Q) hmem
      change (∑ Q ∈ D.support, D Q) = 0 at hd
      omega
    subst hD0
    have hge0 : ∀ g : riemannRochSpace W hΔ 0, g.1 = 0 ∨ (0 : ℤ) ≤ ordAt W 0 g.1 := by
      intro g
      rcases g.2 with h0 | hall
      · exact Or.inl h0
      · right; have := hall 0; simp at this; exact this
    refine ⟨{
      toFun := fun g _ => evalAt W 0 g.1
      map_add' := fun g₁ g₂ => by
        ext _
        change evalAt W 0 (g₁.1 + g₂.1) = evalAt W 0 g₁.1 + evalAt W 0 g₂.1
        exact evalAt_add W hΔ 0 (hge0 g₁) (hge0 g₂)
      map_smul' := fun c g => by
        ext _
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower,
          Algebra.smul_def]
        rw [evalAt_mul W hΔ 0 (ordAt_const_ge W hΔ 0 c) (hge0 g),
          evalAt_algebraMap_K W hΔ 0 c]
    }, ?_⟩
    intro g₁ g₂ hEq
    apply Subtype.ext
    have hsub_mem : g₁.1 - g₂.1 ∈ riemannRochSpace W hΔ 0 :=
      (riemannRochSpace W hΔ 0).sub_mem g₁.2 g₂.2
    by_contra hne
    have hdiff_ne : g₁.1 - g₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hall : ∀ P, 0 ≤ ordAt W P (g₁.1 - g₂.1) := by
      rcases hsub_mem with h0 | h
      · exact absurd h0 hdiff_ne
      · intro P; have := h P; simp at this; exact this
    obtain ⟨c, hc0, hc_eq⟩ := eq_const_of_ordAt_nonneg W hΔ hdiff_ne hall
    have hev : evalAt W 0 (g₁.1 - g₂.1) = 0 := by
      have h0eq : evalAt W 0 g₁.1 = evalAt W 0 g₂.1 := congrFun hEq 0
      rw [evalAt_sub W hΔ 0 (hge0 g₁) (hge0 g₂), h0eq, sub_self]
    rw [hc_eq, evalAt_algebraMap_K W hΔ 0 c] at hev
    exact hc0 hev
  | succ d ih =>
    intro D hD hd
    have hsupp : D.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : divDegree D = 0 := by
        change ∑ P ∈ D.support, D P = 0; rw [hempty, Finset.sum_empty]
      omega
    obtain ⟨P, hP⟩ := hsupp
    have hDP_pos : 1 ≤ D P := by
      have hne : D P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have hge := hD P
      omega
    set D' : W.Point →₀ ℤ := D - Finsupp.single P 1
    have hD' : ∀ Q, 0 ≤ D' Q := by
      intro Q
      dsimp only [D']
      rw [Finsupp.sub_apply]
      by_cases hQP : Q = P
      · subst hQP; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hQP]; have := hD Q; omega
    have hd' : divDegree D' = (d : ℤ) := by
      dsimp only [D']
      rw [divDegree_sub, divDegree_single, hd]
      push_cast; ring
    obtain ⟨φ', hφ'_inj⟩ := ih D' hD' hd'
    obtain ⟨t, ht0, hvt⟩ := exists_uniformizer W hΔ P
    set m : ℕ := (D P).toNat
    have hm_eq : (m : ℤ) = D P := Int.toNat_of_nonneg (by omega)
    have htm0 : t ^ m ≠ 0 := pow_ne_zero m ht0
    have hvtm : ordAt W P (t ^ m) = D P := by
      rw [ordAt_pow W hΔ P ht0 m, hvt, mul_one, hm_eq]
    have hge_tm : ∀ g : riemannRochSpace W hΔ D,
        g.1 * t ^ m = 0 ∨ (0 : ℤ) ≤ ordAt W P (g.1 * t ^ m) := by
      intro g
      by_cases hg0 : g.1 = 0
      · exact Or.inl (by rw [hg0, zero_mul])
      · right
        have hord := g.2.resolve_left hg0 P
        rw [ordAt_mul W hΔ P hg0 htm0, hvtm]; omega
    let ev : riemannRochSpace W hΔ D →ₗ[K] K := {
      toFun := fun g => evalAt W P (g.1 * t ^ m)
      map_add' := fun g₁ g₂ => by
        change evalAt W P ((g₁.1 + g₂.1) * t ^ m) =
          evalAt W P (g₁.1 * t ^ m) + evalAt W P (g₂.1 * t ^ m)
        rw [add_mul]
        exact evalAt_add W hΔ P (hge_tm g₁) (hge_tm g₂)
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, smul_eq_mul, Submodule.coe_smul_of_tower, Algebra.smul_def,
          mul_assoc]
        rw [evalAt_mul W hΔ P (ordAt_const_ge W hΔ P c) (hge_tm g),
          evalAt_algebraMap_K W hΔ P c]
    }
    have hker_mem : ∀ g : riemannRochSpace W hΔ D, ev g = 0 →
        g.1 ∈ riemannRochSpace W hΔ D' := by
      intro g hev0
      by_cases hg0 : g.1 = 0
      · exact Or.inl hg0
      · right; intro Q
        have hall := g.2.resolve_left hg0
        dsimp only [D']
        rw [Finsupp.sub_apply]
        by_cases hQP : Q = P
        · rw [hQP, Finsupp.single_eq_same]
          have hmul0 : g.1 * t ^ m ≠ 0 := mul_ne_zero hg0 htm0
          have hge0 := (hge_tm g).resolve_left hmul0
          have hne0 : ordAt W P (g.1 * t ^ m) ≠ 0 := by
            intro hord0
            exact evalAt_ne_zero_of_ordAt_eq_zero W hΔ P hmul0 hord0 hev0
          rw [ordAt_mul W hΔ P hg0 htm0, hvtm] at hge0 hne0
          omega
        · rw [Finsupp.single_eq_of_ne hQP]
          have := hall Q; omega
    by_cases hev_zero : ∀ g : riemannRochSpace W hΔ D, ev g = 0
    · let incl : riemannRochSpace W hΔ D →ₗ[K] riemannRochSpace W hΔ D' := {
        toFun := fun g => ⟨g.1, hker_mem g (hev_zero g)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      refine ⟨{
        toFun := fun g => Fin.cons (0 : K) (φ' (incl g))
        map_add' := fun g₁ g₂ => by
          ext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [map_add]
        map_smul' := fun c g => by
          ext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [map_smul]
      }, ?_⟩
      intro g₁ g₂ hEq
      apply Subtype.ext
      have htail : φ' (incl g₁) = φ' (incl g₂) := by
        ext j
        have := congrFun hEq j.succ
        simpa using this
      exact congrArg (fun x : riemannRochSpace W hΔ D' => x.1) (hφ'_inj htail)
    · push Not at hev_zero
      obtain ⟨g₀, hg₀⟩ := hev_zero
      set g₁ : riemannRochSpace W hΔ D := (ev g₀)⁻¹ • g₀
      have hev1 : ev g₁ = 1 := by
        dsimp only [g₁]
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hg₀]
      let proj : riemannRochSpace W hΔ D →ₗ[K] riemannRochSpace W hΔ D' := {
        toFun := fun g => ⟨(g - (ev g) • g₁).1, hker_mem (g - (ev g) • g₁) (by
          rw [map_sub, map_smul, smul_eq_mul, hev1, mul_one, sub_self])⟩
        map_add' := fun a b => by
          apply Subtype.ext
          change (a + b - ev (a + b) • g₁).1 = (a - ev a • g₁).1 + (b - ev b • g₁).1
          rw [map_add, add_smul]
          change a.1 + b.1 - (ev a • g₁.1 + ev b • g₁.1) =
            (a.1 - ev a • g₁.1) + (b.1 - ev b • g₁.1)
          abel
        map_smul' := fun c a => by
          apply Subtype.ext
          change (c • a - ev (c • a) • g₁).1 = c • (a - ev a • g₁).1
          rw [map_smul, smul_eq_mul, mul_smul]
          change c • a.1 - c • (ev a • g₁.1) = c • (a.1 - ev a • g₁.1)
          rw [smul_sub]
      }
      refine ⟨{
        toFun := fun g => Fin.cons (ev g) (φ' (proj g))
        map_add' := fun g₁' g₂' => by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [map_add]
          · intro j; simp [map_add]
        map_smul' := fun c g => by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [map_smul]
          · intro j; simp [map_smul]
      }, ?_⟩
      intro a b hEq
      have hev_ab : ev a = ev b := by
        have := congrFun hEq 0
        simpa using this
      have hproj_ab : proj a = proj b := by
        apply hφ'_inj
        ext j
        have := congrFun hEq j.succ
        simpa using this
      have hval : (a - ev a • g₁).1 = (b - ev b • g₁).1 :=
        congrArg (fun x : riemannRochSpace W hΔ D' => x.1) hproj_ab
      apply Subtype.ext
      change a.1 - ev a • g₁.1 = b.1 - ev b • g₁.1 at hval
      rw [hev_ab] at hval
      exact sub_left_inj.mp hval

/-- Every nonconstant rational function in `W.FunctionField` over `[IsAlgClosed K]` is
transcendental over `K`. -/
lemma aeval_ne_zero_of_nonconstant [IsAlgClosed K] {f : W.FunctionField}
    (hf : ∀ c : K, f ≠ algebraMap K W.FunctionField c) {p : K[X]} (hp : p ≠ 0) :
    Polynomial.aeval f p ≠ 0 := by
  suffices ∀ d : ℕ, ∀ p : K[X], p ≠ 0 → p.natDegree = d → Polynomial.aeval f p ≠ 0 from
    this _ p hp rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp hnd
    by_cases hd0 : d = 0
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [hpC, h, map_zero])
      rw [hpC, aeval_C]
      exact (map_ne_zero_iff _ (algebraMap K W.FunctionField).injective).mpr hc0
    · have hdeg_pos : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree hp, hnd]; exact_mod_cast (Nat.pos_of_ne_zero hd0)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (ne_of_gt hdeg_pos)
      obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpq; exact hp hpq
      have hq_lt : q.natDegree < d := by
        have hnd_eq : p.natDegree = (X - C r).natDegree + q.natDegree := by
          rw [hpq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0]
        rw [Polynomial.natDegree_X_sub_C] at hnd_eq
        omega
      rw [hpq, map_mul]
      refine mul_ne_zero ?_ (ih q.natDegree hq_lt q hq0 rfl)
      rw [map_sub, aeval_X, aeval_C]
      exact sub_ne_zero.mpr (hf r)

/-- The effective pole divisor of `g ∈ W.FunctionField`: `(poleDiv W hΔ g) P = max 0 (-ordAt W P g)`. -/
noncomputable def poleDiv (hΔ : W.Δ ≠ 0) (g : W.FunctionField) : W.Point →₀ ℤ :=
  Finsupp.onFinset (principalDivisor W g).support (fun P => max (0 : ℤ) (-ordAt W P g)) (by
    intro P hne
    rw [Finsupp.mem_support_iff, principalDivisor_apply W hΔ]
    intro h0; rw [h0] at hne; simp at hne)

@[simp]
lemma poleDiv_apply (hΔ : W.Δ ≠ 0) (g : W.FunctionField) (P : W.Point) :
    poleDiv W hΔ g P = max (0 : ℤ) (-ordAt W P g) := rfl

lemma poleDiv_nonneg (hΔ : W.Δ ≠ 0) (g : W.FunctionField) (P : W.Point) :
    0 ≤ poleDiv W hΔ g P := le_max_left _ _

lemma neg_poleDiv_le_ordAt (hΔ : W.Δ ≠ 0) (g : W.FunctionField) (P : W.Point) :
    -poleDiv W hΔ g P ≤ ordAt W P g := by
  simp only [poleDiv_apply]; omega

lemma divDegree_poleDiv (hΔ : W.Δ ≠ 0) (g : W.FunctionField) :
    divDegree (poleDiv W hΔ g) = poleDegFun W g := by
  have hsub : (poleDiv W hΔ g).support ⊆ (principalDivisor W g).support :=
    Finsupp.support_onFinset_subset
  change ∑ P ∈ (poleDiv W hΔ g).support, poleDiv W hΔ g P =
    ∑ P ∈ (principalDivisor W g).support, max (0 : ℤ) (-ordAt W P g)
  rw [Finset.sum_subset hsub]
  · rfl
  · intro P _ hnot
    exact Finsupp.notMem_support_iff.mp hnot

/-- **Function field degree bound:** For any nonconstant `f ∈ W.FunctionField` and any subfield `F₀`
containing `K` and `f`, `[K(W) : F₀] ≤ poleDegFun W f` (and the extension is finite). -/
theorem finrank_subfield_le_poleDeg [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {f : W.FunctionField} (hf : ∀ c : K, f ≠ algebraMap K W.FunctionField c)
    (F₀ : Subfield W.FunctionField)
    (hK : ∀ c : K, algebraMap K W.FunctionField c ∈ F₀)
    (hfF : f ∈ F₀) :
    Module.Finite F₀ W.FunctionField ∧
    Module.finrank F₀ W.FunctionField ≤ (poleDegFun W f).toNat := by
  set d : ℕ := (poleDegFun W f).toNat
  have hpf_nn : 0 ≤ poleDegFun W f := by
    rw [← divDegree_poleDiv W hΔ f]
    exact Finset.sum_nonneg (fun P _ => poleDiv_nonneg W hΔ f P)
  have hd_eq : (d : ℤ) = poleDegFun W f := Int.toNat_of_nonneg hpf_nn
  -- Core claim: no `d + 1` elements of `W.FunctionField` are linearly independent over `F₀`.
  have hno_indep : ∀ u : Fin (d + 1) → W.FunctionField, ¬ LinearIndependent F₀ u := by
    intro u hind
    set D_u : W.Point →₀ ℤ := ∑ i : Fin (d + 1), poleDiv W hΔ (u i)
    have hDu_nn : ∀ P, 0 ≤ D_u P := by
      intro P; dsimp only [D_u]; rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg (fun i _ => poleDiv_nonneg W hΔ (u i) P)
    have hDu_ge : ∀ (i : Fin (d + 1)) (P : W.Point), -D_u P ≤ ordAt W P (u i) := by
      intro i P
      have hle : poleDiv W hΔ (u i) P ≤ D_u P := by
        dsimp only [D_u]; rw [Finsupp.finsetSum_apply]
        exact Finset.single_le_sum (fun j _ => poleDiv_nonneg W hΔ (u j) P) (Finset.mem_univ i)
      have hord := neg_poleDiv_le_ordAt W hΔ (u i) P
      omega
    have hdeg_Du_nn : 0 ≤ divDegree D_u :=
      Finset.sum_nonneg (fun P _ => hDu_nn P)
    set m : ℕ := (divDegree D_u).toNat + 1
    have hm_ge : divDegree D_u + 1 = (m : ℤ) := by
      dsimp only [m]; have := Int.toNat_of_nonneg hdeg_Du_nn; omega
    set D : W.Point →₀ ℤ := D_u + (m : ℤ) • poleDiv W hΔ f
    have hD_nn : ∀ P, 0 ≤ D P := by
      intro P; dsimp only [D]
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have h1 := hDu_nn P; have h2 := poleDiv_nonneg W hΔ f P
      have h3 : (0 : ℤ) ≤ (m : ℤ) * poleDiv W hΔ f P := mul_nonneg (by omega) h2
      omega
    have hdivDegree_smul : ∀ (c : ℤ) (E : W.Point →₀ ℤ), divDegree (c • E) = c * divDegree E := by
      intro c E
      change ∑ P ∈ (c • E).support, (c • E) P = c * ∑ P ∈ E.support, E P
      rw [Finset.mul_sum]
      rw [Finset.sum_subset Finsupp.support_smul]
      · refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [Finsupp.smul_apply, smul_eq_mul]
      · intro P _ hnot
        exact Finsupp.notMem_support_iff.mp hnot
    have hD_deg : divDegree D = ((divDegree D_u).toNat + m * d : ℕ) := by
      dsimp only [D]
      rw [divDegree_add, hdivDegree_smul, divDegree_poleDiv W hΔ f, ← hd_eq]
      have hto : ((divDegree D_u).toNat : ℤ) = divDegree D_u := Int.toNat_of_nonneg hdeg_Du_nn
      push_cast
      linarith
    obtain ⟨φ, hφ_inj⟩ := exists_inj_riemannRochSpace W hΔ ((divDegree D_u).toNat + m * d) D hD_nn hD_deg
    -- Every basis term `f^j * u i` lies in `L(D)`.
    have hmem_term : ∀ (i : Fin (d + 1)) (j : Fin (m + 1)),
        f ^ (j : ℕ) * u i ∈ riemannRochSpace W hΔ D := by
      intro i j
      by_cases h0 : f ^ (j : ℕ) * u i = 0
      · exact Or.inl h0
      · right; intro P
        have hf0 : f ≠ 0 := fun h => hf 0 (by rw [h, map_zero])
        have hfj0 : f ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hf0
        have hui0 : u i ≠ 0 := fun h => h0 (by rw [h, mul_zero])
        rw [ordAt_mul W hΔ P hfj0 hui0, ordAt_pow W hΔ P hf0]
        have h1 := hDu_ge i P
        have h2 := neg_poleDiv_le_ordAt W hΔ f P
        have h3 := poleDiv_nonneg W hΔ f P
        have hj_le : ((j : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
        have hmul_le : ((j : ℕ) : ℤ) * poleDiv W hΔ f P ≤ (m : ℤ) * poleDiv W hΔ f P :=
          mul_le_mul_of_nonneg_right hj_le h3
        have hfj_ge : -((j : ℕ) : ℤ) * poleDiv W hΔ f P ≤ ((j : ℕ) : ℤ) * ordAt W P f := by
          have : ((j : ℕ) : ℤ) * (-poleDiv W hΔ f P) ≤ ((j : ℕ) : ℤ) * ordAt W P f :=
            mul_le_mul_of_nonneg_left h2 (by omega)
          linarith
        dsimp only [D]
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        linarith
    -- Linear map `(Fin (d+1) × Fin (m+1) → K) →ₗ[K] L(D)`
    let Φ : (Fin (d + 1) × Fin (m + 1) → K) →ₗ[K] riemannRochSpace W hΔ D := {
      toFun := fun a =>
        ⟨∑ p : Fin (d + 1) × Fin (m + 1), a p • (f ^ (p.2 : ℕ) * u p.1),
          Submodule.sum_mem _ (fun p _ =>
            (riemannRochSpace W hΔ D).smul_mem (a p) (hmem_term p.1 p.2))⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change ∑ p, (a p + b p) • _ = (∑ p, a p • _) + (∑ p, b p • _)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        apply Subtype.ext
        change ∑ p, (c * a p) • _ = c • ∑ p, a p • _
        simp only [Finset.smul_sum, mul_smul]
    }
    -- `φ.comp Φ` maps a space of dimension `(d+1)*(m+1)` into one of dimension `m*d + m`, so not injective!
    have hnot_inj : ¬ Function.Injective (φ.comp Φ) := by
      intro hinj
      have hcard := ((Pi.basisFun K (Fin (d + 1) × Fin (m + 1))).linearIndependent.map'
        (φ.comp Φ) (LinearMap.ker_eq_bot.mpr hinj)).fintype_card_le_finrank
      rw [Module.finrank_pi K, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin] at hcard
      have hm_eq : (divDegree D_u).toNat + 1 = m := rfl
      have hlt : (divDegree D_u).toNat + m * d + 1 < (d + 1) * (m + 1) := by
        nlinarith
      omega
    -- Extract a nonzero `a` in `ker Φ`.
    have hex_ker : ∃ a : Fin (d + 1) × Fin (m + 1) → K, a ≠ 0 ∧ Φ a = 0 := by
      by_contra hno
      push Not at hno
      apply hnot_inj
      intro a b hEq
      have hsub : Φ (a - b) = 0 := hφ_inj (by
        change (φ.comp Φ) (a - b) = φ 0
        rw [map_sub, map_zero, hEq, sub_self])
      by_contra hne
      exact hno (a - b) (sub_ne_zero.mpr hne) hsub
    obtain ⟨a, ha0, hΦa⟩ := hex_ker
    have hex_nz : ∃ i₀ : Fin (d + 1), ∃ j₀ : Fin (m + 1), a (i₀, j₀) ≠ 0 := by
      by_contra hall; push Not at hall
      exact ha0 (funext fun ⟨i, j⟩ => hall i j)
    obtain ⟨i₀, j₀, hai₀j₀⟩ := hex_nz
    -- Form polynomials `p_i = ∑ j, C (a (i, j)) * X^j` and evaluate at `f`.
    let p_poly : Fin (d + 1) → K[X] := fun i =>
      ∑ j : Fin (m + 1), C (a (i, j)) * X ^ (j : ℕ)
    have hcoeff : ∀ (i : Fin (d + 1)) (j : Fin (m + 1)), (p_poly i).coeff (j : ℕ) = a (i, j) := by
      intro i j
      dsimp only [p_poly]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro k _ hkj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h.symm) hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hp_i0_ne : p_poly i₀ ≠ 0 := by
      intro h0
      have := hcoeff i₀ j₀
      rw [h0, Polynomial.coeff_zero] at this
      exact hai₀j₀ this.symm
    have hmem_aeval : ∀ (q : K[X]), Polynomial.aeval f q ∈ F₀ := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add]; exact F₀.add_mem h₁ h₂
      | monomial k c =>
        rw [Polynomial.aeval_monomial]
        exact F₀.mul_mem (hK c) (F₀.pow_mem hfF k)
    let c_vec : Fin (d + 1) → F₀ := fun i => ⟨Polynomial.aeval f (p_poly i), hmem_aeval (p_poly i)⟩
    have hlin : ∑ i : Fin (d + 1), c_vec i • u i = 0 := by
      have hΦ0 : (Φ a).1 = 0 := congrArg Subtype.val hΦa
      rw [← hΦ0]
      change ∑ i : Fin (d + 1), Polynomial.aeval f (p_poly i) * u i =
        ∑ p : Fin (d + 1) × Fin (m + 1), a p • (f ^ (p.2 : ℕ) * u p.1)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [p_poly]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, mul_assoc]
    have hc_zero := Fintype.linearIndependent_iff.mp hind c_vec hlin i₀
    have hc_val : Polynomial.aeval f (p_poly i₀) = 0 := congrArg Subtype.val hc_zero
    exact aeval_ne_zero_of_nonconstant W hf hp_i0_ne hc_val
  -- Deduce `Module.Finite F₀ W.FunctionField` and `Module.finrank F₀ W.FunctionField ≤ d` from `hno_indep`.
  let b := Module.Basis.ofVectorSpace F₀ W.FunctionField
  let I := Module.Basis.ofVectorSpaceIndex F₀ W.FunctionField
  have hfinI : Finite I := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (d + 1) ↪ I :=
      ⟨fun i => Infinite.natEmbedding I (i : ℕ),
        fun i j h => Fin.ext ((Infinite.natEmbedding I).injective h)⟩
    exact hno_indep (b ∘ e) (b.linearIndependent.comp e e.injective)
  have : Fintype I := Fintype.ofFinite I
  have hfinM : Module.Finite F₀ W.FunctionField := Module.Finite.of_basis b
  refine ⟨hfinM, ?_⟩
  rw [Module.finrank_eq_card_basis b]
  by_contra hgt
  have hle : d + 1 ≤ Fintype.card I := by
    change ¬ Fintype.card I ≤ d at hgt
    omega
  let e : Fin (d + 1) ↪ I :=
    ⟨fun i => (Fintype.equivFin I).symm (Fin.castLE hle i),
      fun i j h => by
        have h1 := (Fintype.equivFin I).symm.injective h
        exact Fin.ext (congrArg (fun k : Fin (Fintype.card I) => k.val) h1)⟩
  exact hno_indep (b ∘ e) (b.linearIndependent.comp e e.injective)

end RiemannRochAndDegreeBound

section GaloisDescentMain

/-- The `n`-torsion subgroup `E[n] ≤ W.Point` as an `AddSubgroup`. -/
def torsionAddSubgroup [DecidableEq K] (n : ℕ) : AddSubgroup W.Point where
  carrier := {Q : W.Point | n • Q = 0}
  zero_mem' := smul_zero n
  add_mem' := fun ha hb => by
    change n • (_ + _) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun ha => by
    change n • (-_) = 0
    rw [smul_neg, ha, neg_zero]

/-- The explicit subfield `K(u) = {p(u) / q(u) | p, q ∈ K[X], q ≠ 0}` of `W.FunctionField`
for any nonconstant `u ∈ W.FunctionField`. -/
noncomputable def ratSubfield [IsAlgClosed K] {u : W.FunctionField}
    (hu : ∀ c : K, u ≠ algebraMap K W.FunctionField c) : Subfield W.FunctionField where
  carrier := {z : W.FunctionField | ∃ p q : K[X], q ≠ 0 ∧
    z = Polynomial.aeval u p / Polynomial.aeval u q}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    have h1 := aeval_ne_zero_of_nonconstant W hu hq₁
    have h2 := aeval_ne_zero_of_nonconstant W hu hq₂
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
    ring
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    refine ⟨-p, q, hq, ?_⟩
    rw [map_neg, neg_div]
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  inv_mem' := by
    rintro z ⟨p, q, hq, rfl⟩
    by_cases hp : p = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      simp [hp]
    · refine ⟨q, p, hp, ?_⟩
      rw [inv_div]

/-- **Galois Descent for `[n]^*`:** Over an algebraically closed field with `W.Δ ≠ 0`, `1 ≤ n`,
and `(n : K) ≠ 0`, a rational function `f ∈ W.FunctionField` is invariant under all `n`-torsion
translations `transAut W hΔ Q` (`n • Q = 0`) if and only if `f` lies in the range of `mulEnd W hΔ hchar`. -/
theorem fixed_by_torsion_iff_mem_range_mulEnd [IsAlgClosed K] [DecidableEq K] (hΔ : W.Δ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hchar : (n : K) ≠ 0) (f : W.FunctionField) :
    (∀ Q : W.Point, n • Q = 0 → transAut W hΔ Q f = f) ↔
      ∃ h : W.FunctionField, mulEnd W hΔ hchar h = f := by
  constructor
  · intro hfix
    set x_n : W.FunctionField := mulEnd W hΔ hchar (xGen W)
    set y_n : W.FunctionField := mulEnd W hΔ hchar (yGen W)
    have hx_n_spec := ordAt_zero_mulEnd_xGen W hΔ hchar
    have hy_n_spec := ordAt_zero_mulEnd_yGen W hΔ hchar
    have hx_n_nc : ∀ c : K, x_n ≠ algebraMap K W.FunctionField c := by
      intro c heq
      have h0 : ordAt W 0 x_n = 0 := by rw [heq, ordAt_algebraMap_K W hΔ 0 c]
      dsimp only [x_n] at h0; omega
    -- Define the chain of subfields `F₀ ≤ F₁ ≤ F₂ ≤ W.FunctionField`.
    let F₀ : Subfield W.FunctionField := ratSubfield W hx_n_nc
    let F₁ : Subfield W.FunctionField := (mulEnd W hΔ hchar).fieldRange.toSubfield
    -- Torsion group action on `W.FunctionField` via `transAut`.
    let G := Multiplicative (torsionAddSubgroup W n)
    let : MulSemiringAction G W.FunctionField := {
      smul := fun g u => transAut W hΔ (Multiplicative.toAdd g).1 u
      one_smul := fun u => transAut_zero W hΔ u
      mul_smul := fun g₁ g₂ u =>
        transAut_add W hΔ (Multiplicative.toAdd g₁).1 (Multiplicative.toAdd g₂).1 u
      smul_zero := fun g => map_zero _
      smul_add := fun g u v => map_add _ u v
      smul_one := fun g => map_one _
      smul_mul := fun g u v => map_mul _ u v
    }
    have : FaithfulSMul G W.FunctionField := ⟨fun {g₁ g₂} h => by
      have haut : transAut W hΔ (Multiplicative.toAdd g₁).1 =
          transAut W hΔ (Multiplicative.toAdd g₂).1 := AlgEquiv.ext h
      have hpt : (Multiplicative.toAdd g₁).1 = (Multiplicative.toAdd g₂).1 :=
        transAut_injective W hΔ haut
      exact Multiplicative.toAdd.injective (Subtype.ext hpt)⟩
    let eG : ↥(torsionFinset W hΔ hchar) ≃ G := {
      toFun := fun x => Multiplicative.ofAdd ⟨x.1, (mem_torsionFinset W hΔ hchar x.1).mp x.2⟩
      invFun := fun g => ⟨(Multiplicative.toAdd g).1,
        (mem_torsionFinset W hΔ hchar _).mpr (Multiplicative.toAdd g).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    let : Fintype G := Fintype.ofEquiv _ eG
    have hcardG : Fintype.card G = n ^ 2 := by
      rw [← Fintype.card_congr eG, Fintype.card_coe, card_torsion_eq_sq W hΔ hn hchar]
    let F₂ : Subfield W.FunctionField := FixedPoints.subfield G W.FunctionField
    -- Step 1: Inclusions `F₀ ≤ F₁` and `F₁ ≤ F₂`.
    have h01 : F₀ ≤ F₁ := by
      rintro z ⟨p, q, hq, rfl⟩
      refine ⟨Polynomial.aeval (xGen W) p / Polynomial.aeval (xGen W) q, ?_⟩
      change mulEnd W hΔ hchar (Polynomial.aeval (xGen W) p / Polynomial.aeval (xGen W) q) = _
      rw [map_div₀, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
    have h12 : F₁ ≤ F₂ := by
      rintro z ⟨h, rfl⟩ g
      exact transAut_mulEnd_of_nsmul_eq_zero W hΔ hchar (Multiplicative.toAdd g).2 h
    -- Equip the tower `F₀ ≤ F₁ ≤ F₂ ≤ W.FunctionField` with compatible `Algebra` and `IsScalarTower` instances.
    let : Algebra F₀ F₁ := (Subfield.inclusion h01).toAlgebra
    let : Algebra F₁ F₂ := (Subfield.inclusion h12).toAlgebra
    let : Algebra F₀ F₂ := (Subfield.inclusion (h01.trans h12)).toAlgebra
    have : IsScalarTower F₀ F₁ W.FunctionField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower F₁ F₂ W.FunctionField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower F₀ F₂ W.FunctionField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower F₀ F₁ F₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    -- Step 2: Upper bound `[W.FunctionField : F₀] ≤ 2 * n^2`.
    have hK_F0 : ∀ c : K, algebraMap K W.FunctionField c ∈ F₀ := fun c =>
      ⟨C c, 1, one_ne_zero, by simp⟩
    have hxn_F0 : x_n ∈ F₀ := ⟨X, 1, one_ne_zero, by simp⟩
    have hdeg_xn : poleDegFun W x_n = 2 * (n : ℤ) ^ 2 := by
      have hx_eq : xCoord W (n • genericPoint W hΔ) = x_n := by
        have hpt := pointMapFF_mulEnd_genericPoint W hΔ hchar
        rw [← hpt, genericPoint, pointMapFF_some]; rfl
      rw [← hx_eq]
      exact (poleDeg_nsmul_genericPoint W hΔ n hn).2
    obtain ⟨hfin_0E, hrank_0E⟩ := finrank_subfield_le_poleDeg W hΔ hx_n_nc F₀ hK_F0 hxn_F0
    have : Module.Finite F₀ W.FunctionField := hfin_0E
    have hrank_0E' : Module.finrank F₀ W.FunctionField ≤ 2 * n ^ 2 := by
      have htoNat : (poleDegFun W x_n).toNat = 2 * n ^ 2 := by
        rw [hdeg_xn]; exact_mod_cast Int.toNat_natCast (2 * n ^ 2)
      rwa [htoNat] at hrank_0E
    -- Step 3: Finite-dimensionality of intermediate steps in the tower.
    have : FiniteDimensional F₀ F₁ :=
      FiniteDimensional.of_injective (IsScalarTower.toAlgHom F₀ F₁ W.FunctionField).toLinearMap
        Subtype.val_injective
    have : FiniteDimensional F₀ F₂ :=
      FiniteDimensional.of_injective (IsScalarTower.toAlgHom F₀ F₂ W.FunctionField).toLinearMap
        Subtype.val_injective
    have : Module.Finite F₁ W.FunctionField :=
      Module.Finite.of_restrictScalars_finite F₀ F₁ W.FunctionField
    have : Module.Finite F₂ W.FunctionField :=
      Module.Finite.of_restrictScalars_finite F₀ F₂ W.FunctionField
    have : FiniteDimensional F₁ F₂ :=
      FiniteDimensional.of_injective (IsScalarTower.toAlgHom F₁ F₂ W.FunctionField).toLinearMap
        Subtype.val_injective
    -- Step 4: Lower bound `2 ≤ [F₁ : F₀]` from parity of `ordAt W 0`.
    have heven_F0 : ∀ z : W.FunctionField, z ∈ F₀ → z ≠ 0 → Even (ordAt W 0 z) := by
      rintro z ⟨p, q, hq, rfl⟩ hz0
      have hp : p ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_div] at hz0; exact hz0 rfl
      have hp_ord := ordAt_zero_aeval_of_ord_neg_two W hΔ hx_n_spec.1 hx_n_spec.2 hp
      have hq_ord := ordAt_zero_aeval_of_ord_neg_two W hΔ hx_n_spec.1 hx_n_spec.2 hq
      rw [ordAt_div W hΔ 0 hp_ord.1 hq_ord.1, hp_ord.2, hq_ord.2]
      refine ⟨(q.natDegree : ℤ) - (p.natDegree : ℤ), ?_⟩
      ring
    have hyn_mem : y_n ∈ F₁ := ⟨yGen W, rfl⟩
    let v : Fin 2 → F₁ := ![1, ⟨y_n, hyn_mem⟩]
    have hv_ind : LinearIndependent F₀ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : (c 0 : W.FunctionField) + (c 1 : W.FunctionField) * y_n = 0 := by
        have hsum := congrArg Subtype.val hc
        simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Subfield.coe_add, Subfield.coe_mul, Algebra.smul_def, mul_one] at hsum
        exact hsum
      have hc1 : c 1 = 0 := by
        by_contra h1
        have h1E : (c 1 : W.FunctionField) ≠ 0 := fun h => h1 (Subtype.ext h)
        have hyn_eq : y_n = -(c 0 : W.FunctionField) / (c 1 : W.FunctionField) := by
          rw [eq_div_iff h1E]; linear_combination hval
        have hyn_F0 : y_n ∈ F₀ := by
          rw [hyn_eq]; exact F₀.div_mem (F₀.neg_mem (c 0).2) (c 1).2
        obtain ⟨k, hk⟩ := heven_F0 y_n hyn_F0 hy_n_spec.1
        change ordAt W 0 y_n = k + k at hk
        dsimp only [y_n] at hk
        omega
      have hc0 : c 0 = 0 := by
        rw [hc1] at hval
        apply Subtype.ext
        simpa using hval
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    have hrank_01 : 2 ≤ Module.finrank F₀ F₁ := by
      simpa using hv_ind.fintype_card_le_finrank
    -- Step 5: Exact degree `[W.FunctionField : F₂] = n^2` by Artin's theorem.
    have hrank_2E : Module.finrank F₂ W.FunctionField = n ^ 2 := by
      rw [FixedPoints.finrank_eq_card G W.FunctionField, hcardG]
    -- Step 6: Tower law forces `[F₂ : F₁] = 1`.
    have htower : Module.finrank F₀ F₁ * Module.finrank F₁ F₂ * Module.finrank F₂ W.FunctionField =
        Module.finrank F₀ W.FunctionField := by
      rw [Module.finrank_mul_finrank F₀ F₁ F₂, Module.finrank_mul_finrank F₀ F₂ W.FunctionField]
    have hrank_12_pos : 0 < Module.finrank F₁ F₂ := Module.finrank_pos
    have hrank_12_eq : Module.finrank F₁ F₂ = 1 := by
      have hn2_pos : 0 < n ^ 2 := pow_pos (by omega) 2
      have hmul : 2 * Module.finrank F₁ F₂ ≤ Module.finrank F₀ F₁ * Module.finrank F₁ F₂ :=
        Nat.mul_le_mul_right _ hrank_01
      rw [hrank_2E] at htower
      nlinarith
    -- Step 7: Every element of `F₂` (in particular `f`) lies in `F₁`.
    have hf_F2 : f ∈ F₂ := fun g => hfix (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2
    by_contra hnot_F1
    push Not at hnot_F1
    have hf_not_F1 : f ∉ F₁ := by
      rintro ⟨h, hh⟩; exact hnot_F1 h hh
    let w : Fin 2 → F₂ := ![1, ⟨f, hf_F2⟩]
    have hw_ind : LinearIndependent F₁ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : (c 0 : W.FunctionField) + (c 1 : W.FunctionField) * f = 0 := by
        have hsum := congrArg Subtype.val hc
        simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Subfield.coe_add, Subfield.coe_mul, Algebra.smul_def, mul_one] at hsum
        exact hsum
      have hc1 : c 1 = 0 := by
        by_contra h1
        have h1E : (c 1 : W.FunctionField) ≠ 0 := fun h => h1 (Subtype.ext h)
        have hf_eq : f = -(c 0 : W.FunctionField) / (c 1 : W.FunctionField) := by
          rw [eq_div_iff h1E]; linear_combination hval
        exact hf_not_F1 (by rw [hf_eq]; exact F₁.div_mem (F₁.neg_mem (c 0).2) (c 1).2)
      have hc0 : c 0 = 0 := by
        rw [hc1] at hval
        apply Subtype.ext
        simpa using hval
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    have hle2 : 2 ≤ Module.finrank F₁ F₂ := by
      simpa using hw_ind.fintype_card_le_finrank
    omega
  · rintro ⟨h, rfl⟩ Q hQ
    exact transAut_mulEnd_of_nsmul_eq_zero W hΔ hchar hQ h

end GaloisDescentMain

end EcPairingsMiller

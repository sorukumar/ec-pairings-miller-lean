/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import EcPairingsMiller.M1.Valuations
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.Norm
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Degree-Zero Principal Divisors & Trivial-Divisor Constancy over Algebraically Closed Fields

Proves over any algebraically closed field `K` and nonsingular affine Weierstrass curve `W`
(`W.Δ ≠ 0`):
- Bijection between affine points `{P : W.Point // P ≠ 0}` and `HeightOneSpectrum W.CoordinateRing`;
- `Module.finrank K (W.CoordinateRing ⧸ v.asIdeal ^ e) = e`;
- `divDegree (principalDivisor W f) = 0` for all `f ≠ 0`;
- If `ordAt W P f ≥ 0` for all `P` (in particular, if `principalDivisor W f = 0`), then `f` is a
  nonzero constant in `K`.
-/

@[expose] public section

namespace EcPairingsMiller

open scoped BigOperators Polynomial Polynomial.Bivariate nonZeroDivisors
open WeierstrassCurve.Affine Polynomial IsDedekindDomain

section AlgClosedDivisors

open scoped Classical

variable {K : Type*} [Field K] [IsAlgClosed K] (W : WeierstrassCurve.Affine K)

lemma heightOneSpectrum_eq_pointHeightOneSpectrum (hΔ : W.Δ ≠ 0)
    [IsDedekindDomain W.CoordinateRing] (v : HeightOneSpectrum W.CoordinateRing) :
    ∃ (x y : K) (h : W.Nonsingular x y), pointHeightOneSpectrum W h = v := by
  obtain ⟨x, y, h, heq⟩ := exists_XYIdeal_eq_of_isPrime W hΔ v.asIdeal v.ne_bot
  exact ⟨x, y, h, HeightOneSpectrum.ext heq.symm⟩

/-- Over an algebraically closed field with `W.Δ ≠ 0`, nonzero points of `W` correspond
bijectively to height-one prime ideals of `W.CoordinateRing`. -/
noncomputable def affinePointEquivHeightOneSpectrum (hΔ : W.Δ ≠ 0)
    [IsDedekindDomain W.CoordinateRing] :
    {P : W.Point // P ≠ 0} ≃ HeightOneSpectrum W.CoordinateRing :=
  Equiv.ofBijective
    (fun ⟨P, hP⟩ =>
      match P, hP with
      | .zero, h0 => False.elim (h0 rfl)
      | .some _ _ h, _ => pointHeightOneSpectrum W h)
    ⟨by
      rintro ⟨_ | ⟨x₁, y₁, h₁⟩, hP₁⟩ ⟨_ | ⟨x₂, y₂, h₂⟩, hP₂⟩ heq
      · exact False.elim (hP₁ rfl)
      · exact False.elim (hP₁ rfl)
      · exact False.elim (hP₂ rfl)
      · obtain ⟨rfl, rfl⟩ := (pointHeightOneSpectrum_eq_iff W h₁ h₂).mp heq
        rfl,
     by
      intro v
      obtain ⟨x, y, h, hv⟩ := heightOneSpectrum_eq_pointHeightOneSpectrum W hΔ v
      exact ⟨⟨.some x y h, Point.some_ne_zero h⟩, hv⟩⟩

@[simp]
lemma affinePointEquivHeightOneSpectrum_some (hΔ : W.Δ ≠ 0)
    [IsDedekindDomain W.CoordinateRing] {x y : K} (h : W.Nonsingular x y) :
    affinePointEquivHeightOneSpectrum W hΔ ⟨.some x y h, Point.some_ne_zero h⟩ =
      pointHeightOneSpectrum W h := rfl

lemma finrank_quotient_heightOneSpectrum (hΔ : W.Δ ≠ 0)
    [IsDedekindDomain W.CoordinateRing] (v : HeightOneSpectrum W.CoordinateRing) :
    Module.Finite K (W.CoordinateRing ⧸ v.asIdeal) ∧
      Module.finrank K (W.CoordinateRing ⧸ v.asIdeal) = 1 := by
  obtain ⟨x, y, h, hv⟩ := heightOneSpectrum_eq_pointHeightOneSpectrum W hΔ v
  have hI : v.asIdeal = CoordinateRing.XYIdeal W x (C y) := by
    rw [← hv]; rfl
  let e1 : (W.CoordinateRing ⧸ v.asIdeal) ≃ₐ[K]
      (W.CoordinateRing ⧸ CoordinateRing.XYIdeal W x (C y)) :=
    Ideal.quotientEquivAlgOfEq K hI
  let e2 : (W.CoordinateRing ⧸ CoordinateRing.XYIdeal W x (C y)) ≃ₐ[K] K :=
    CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := C y)
      (by simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h.1)
  let e : (W.CoordinateRing ⧸ v.asIdeal) ≃ₗ[K] K := (e1.trans e2).toLinearEquiv
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_self]⟩

lemma finrank_quotient_pow_eq (hΔ : W.Δ ≠ 0) [IsDedekindDomain W.CoordinateRing]
    (v : HeightOneSpectrum W.CoordinateRing) :
    ∀ e : ℕ, Module.Finite K (W.CoordinateRing ⧸ v.asIdeal ^ e) ∧
      Module.finrank K (W.CoordinateRing ⧸ v.asIdeal ^ e) = e
  | 0 => by
    have htop : v.asIdeal ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (W.CoordinateRing ⧸ v.asIdeal ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Module.Finite.of_finite, Module.finrank_zero_of_subsingleton⟩
  | e + 1 => by
    obtain ⟨hfin_e, hdim_e⟩ := finrank_quotient_pow_eq hΔ v e
    obtain ⟨hfin_1, hdim_1⟩ := finrank_quotient_heightOneSpectrum W hΔ v
    let Q := W.CoordinateRing ⧸ v.asIdeal ^ (e + 1)
    let mkQ : W.CoordinateRing →ₗ[K] Q := (Ideal.Quotient.mkₐ K (v.asIdeal ^ (e + 1))).toLinearMap
    let M : Submodule K Q := Submodule.map mkQ ((v.asIdeal ^ e).restrictScalars K)
    -- Step 1: Q / M ≃ₗ[K] W.CoordinateRing / v^e
    have hle : v.asIdeal ^ (e + 1) ≤ v.asIdeal ^ e := Ideal.pow_le_pow_right (Nat.le_succ e)
    let π : Q →ₗ[K] (W.CoordinateRing ⧸ v.asIdeal ^ e) :=
      (Ideal.Quotient.factorₐ K hle).toLinearMap
    have hπ_surj : Function.Surjective π := by
      intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) r, rfl⟩
    have hπ_ker : LinearMap.ker π = M := by
      ext q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      constructor
      · intro hr
        have hr_mem : r ∈ v.asIdeal ^ e :=
          Ideal.Quotient.eq_zero_iff_mem.mp hr
        exact ⟨r, hr_mem, rfl⟩
      · rintro ⟨s, hs, hsq⟩
        have hdiff : s - r ∈ v.asIdeal ^ (e + 1) :=
          Ideal.Quotient.eq.mp hsq
        have hr_mem : r ∈ v.asIdeal ^ e := by
          have : r = s - (s - r) := by ring
          rw [this]
          exact Ideal.sub_mem _ hs (hle hdiff)
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem
    let eQuot : (Q ⧸ M) ≃ₗ[K] (W.CoordinateRing ⧸ v.asIdeal ^ e) :=
      (Submodule.quotEquivOfEq M (LinearMap.ker π) hπ_ker.symm).trans
        (π.quotKerEquivOfSurjective hπ_surj)
    have hfin_quot : Module.Finite K (Q ⧸ M) := Module.Finite.equiv eQuot.symm
    -- Step 2: M ≃ₗ[K] W.CoordinateRing / v via multiplication by a = π₀ ^ e
    obtain ⟨π₀, hπ₀⟩ := v.intValuation_exists_uniformizer
    let a : W.CoordinateRing := π₀ ^ e
    have ha_val : v.intValuation a = WithZero.exp (-(e : ℤ)) := by
      simp only [a, map_pow, hπ₀, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha_val
      exact WithZero.coe_ne_zero ha_val.symm
    have ha_mem : a ∈ v.asIdeal ^ e := by
      rw [← v.intValuation_le_pow_iff_mem, ha_val]
    let ψ : W.CoordinateRing →ₗ[K] Q :=
      { toFun := fun r => Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (r * a)
        map_add' := fun r₁ r₂ => by rw [add_mul, map_add]
        map_smul' := fun c r => by
          change (Ideal.Quotient.mkₐ K (v.asIdeal ^ (e + 1))) (c • r * a) =
            c • (Ideal.Quotient.mkₐ K (v.asIdeal ^ (e + 1))) (r * a)
          rw [smul_mul_assoc, map_smul] }
    have hψ_ker : LinearMap.ker ψ = (v.asIdeal).restrictScalars K := by
      ext r
      change Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (r * a) = 0 ↔ r ∈ v.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem, ← v.intValuation_le_pow_iff_mem, map_mul, ha_val]
      constructor
      · intro h
        rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem]
        by_cases hr : r = 0
        · simp [hr]
        · have hv := v.intValuation_if_neg hr
          rw [hv] at h ⊢
          rw [← WithZero.exp_add, WithZero.exp_le_exp] at h
          rw [WithZero.exp_le_exp]
          push_cast at h ⊢
          linarith
      · intro hr
        rw [← pow_one v.asIdeal, ← v.intValuation_le_pow_iff_mem] at hr
        calc v.intValuation r * WithZero.exp (-(e : ℤ))
            ≤ WithZero.exp (-(1 : ℕ) : ℤ) * WithZero.exp (-(e : ℤ)) :=
              mul_le_mul_of_nonneg_right hr zero_le
          _ = WithZero.exp (-((e + 1 : ℕ) : ℤ)) := by
              rw [← WithZero.exp_add]; congr 1; push_cast; ring
    have hJ_eq : Ideal.span {a} ⊔ v.asIdeal ^ (e + 1) = v.asIdeal ^ e := by
      let J : Ideal W.CoordinateRing := Ideal.span {a} ⊔ v.asIdeal ^ (e + 1)
      have hv_pow_ne : ∀ n : ℕ, v.asIdeal ^ n ≠ 0 := fun n => pow_ne_zero n v.ne_bot
      have hJ_ne : J ≠ 0 := by
        intro h0
        apply hv_pow_ne (e + 1)
        exact le_bot_iff.mp (le_sup_right.trans (le_of_eq h0))
      have hJ_le : J ≤ v.asIdeal ^ e :=
        sup_le ((Ideal.span_singleton_le_iff_mem (v.asIdeal ^ e)).mpr ha_mem) hle
      have hJ_coe_ne : (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
        (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr hJ_ne
      have hve_coe_ne : ((v.asIdeal ^ e : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
        (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr (hv_pow_ne e)
      have ha_count : FractionalIdeal.count W.FunctionField v ((Ideal.span {a} : Ideal W.CoordinateRing) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (e : ℤ) := by
        have hI_ne : (Ideal.span {a} : Ideal W.CoordinateRing) ≠ 0 :=
          Submodule.span_singleton_eq_bot.not.mpr ha_ne
        rw [FractionalIdeal.count_coe W.FunctionField v hI_ne]
        have hv_eq := v.intValuation_if_neg ha_ne
        rw [ha_val, WithZero.exp_inj] at hv_eq
        linarith
      have hcount_eq : ∀ w : HeightOneSpectrum W.CoordinateRing,
          FractionalIdeal.count W.FunctionField w (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
            FractionalIdeal.count W.FunctionField w ((v.asIdeal ^ e : Ideal W.CoordinateRing) :
              FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
        intro w
        by_cases hw : w = v
        · subst hw
          have h1 : (e : ℤ) ≤ FractionalIdeal.count W.FunctionField w (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
            have hmono := FractionalIdeal.count_mono W.FunctionField w hJ_coe_ne
              ((FractionalIdeal.coeIdeal_le_coeIdeal (K := W.FunctionField)).mpr hJ_le)
            rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow,
              FractionalIdeal.count_self, mul_one] at hmono
            exact hmono
          have h2 : FractionalIdeal.count W.FunctionField w (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≤ (e : ℤ) := by
            have hsp_ne : ((Ideal.span {a} : Ideal W.CoordinateRing) :
                FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
              (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
                (Submodule.span_singleton_eq_bot.not.mpr ha_ne)
            have hle_sp : (Ideal.span {a} : Ideal W.CoordinateRing) ≤ J := le_sup_left
            have hmono := FractionalIdeal.count_mono W.FunctionField w hsp_ne
              ((FractionalIdeal.coeIdeal_le_coeIdeal (K := W.FunctionField)).mpr hle_sp)
            exact hmono.trans_eq ha_count
          rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow,
            FractionalIdeal.count_self, mul_one]
          exact le_antisymm h2 h1
        · have h1 : 0 ≤ FractionalIdeal.count W.FunctionField w (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) :=
            FractionalIdeal.count_coe_nonneg W.FunctionField w J
          have h2 : FractionalIdeal.count W.FunctionField w (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≤ 0 := by
            have hv1_ne : ((v.asIdeal ^ (e + 1) : Ideal W.CoordinateRing) :
                FractionalIdeal W.CoordinateRing⁰ W.FunctionField) ≠ 0 :=
              (FractionalIdeal.coeIdeal_ne_zero (R := W.CoordinateRing) (K := W.FunctionField)).mpr
                (hv_pow_ne (e + 1))
            have hle_v1 : v.asIdeal ^ (e + 1) ≤ J := le_sup_right
            have hmono := FractionalIdeal.count_mono W.FunctionField w hv1_ne
              ((FractionalIdeal.coeIdeal_le_coeIdeal (K := W.FunctionField)).mpr hle_v1)
            rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow,
              FractionalIdeal.count_maximal_coprime W.FunctionField w (Ne.symm hw), mul_zero] at hmono
            exact hmono
          rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow,
            FractionalIdeal.count_maximal_coprime W.FunctionField w (Ne.symm hw), mul_zero]
          exact le_antisymm h2 h1
      have hfrac_eq : (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
          ((v.asIdeal ^ e : Ideal W.CoordinateRing) :
            FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
        rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' W.FunctionField hJ_coe_ne,
          ← FractionalIdeal.finprod_heightOneSpectrum_factorization' W.FunctionField hve_coe_ne]
        exact finprod_congr fun w => by rw [hcount_eq w]
      exact (FractionalIdeal.coeIdeal_inj (R := W.CoordinateRing) (K := W.FunctionField)).mp hfrac_eq
    have hψ_range : LinearMap.range ψ = M := by
      ext q
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨r * a, Ideal.mul_mem_left _ r ha_mem, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [← hJ_eq] at hx
        rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
        refine ⟨r, ?_⟩
        change Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (r * a) =
          Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (a * r + z)
        rw [mul_comm r a, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
    let eM : (W.CoordinateRing ⧸ v.asIdeal) ≃ₗ[K] M :=
      (Submodule.quotEquivOfEq ((v.asIdeal).restrictScalars K) (LinearMap.ker ψ) hψ_ker.symm).trans
        (ψ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hψ_range))
    have hfin_M : Module.Finite K M := Module.Finite.equiv eM
    have hfin_Q : Module.Finite K Q := Module.Finite.of_submodule_quotient M
    refine ⟨hfin_Q, ?_⟩
    have hsum := Submodule.finrank_quotient_add_finrank M
    rw [eQuot.finrank_eq, hdim_e, ← eM.finrank_eq, hdim_1] at hsum
    exact hsum.symm

/-- Over an algebraically closed field with `W.Δ ≠ 0`, the sum of affine multiplicities of a
nonzero `r ∈ W.CoordinateRing` equals `(Algebra.norm K[X] r).natDegree`. -/
lemma sum_ordCoord_affine_eq_natDegree_norm (hΔ : W.Δ ≠ 0) {r : W.CoordinateRing} (hr : r ≠ 0) :
    ∑ P ∈ (principalDivisor W (algebraMap W.CoordinateRing W.FunctionField r)).support.erase 0,
      ordCoord W P r = ((Algebra.norm K[X] r).natDegree : ℤ) := by
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  let I : Ideal W.CoordinateRing := Ideal.span {r}
  have hI0 : I ≠ 0 := Submodule.span_singleton_eq_bot.not.mpr hr
  have hfinS : (Function.mulSupport fun v : HeightOneSpectrum W.CoordinateRing => v.maxPowDividing I).Finite :=
    Ideal.hasFiniteMulSupport hI0
  let S : Finset (HeightOneSpectrum W.CoordinateRing) := hfinS.toFinset
  have hI_iInf : I = ⨅ v : S, v.1.maxPowDividing I := by
    nth_rw 1 [← Ideal.iInf_maxPowDividing_eq hI0]
    apply le_antisymm
    · exact le_iInf fun v => iInf_le (fun w : HeightOneSpectrum W.CoordinateRing => w.maxPowDividing I) v.1
    · refine le_iInf fun v => ?_
      by_cases hv : v ∈ S
      · exact iInf_le (fun w : S => w.1.maxPowDividing I) ⟨v, hv⟩
      · have htop : v.maxPowDividing I = ⊤ := by
          have hv' : v.maxPowDividing I = 1 := by
            by_contra hne
            exact hv ((Set.Finite.mem_toFinset _).mpr hne)
          rw [hv', Ideal.one_eq_top]
        rw [htop]
        exact le_top
  have hcop : Pairwise (fun (v₁ v₂ : S) => IsCoprime (v₁.1.maxPowDividing I) (v₂.1.maxPowDividing I)) := by
    intro v₁ v₂ hne
    have hne' : v₁.1.asIdeal ≠ v₂.1.asIdeal := fun heq => hne (Subtype.ext (HeightOneSpectrum.ext heq))
    have hcop_base : IsCoprime v₁.1.asIdeal v₂.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (v₁.1.isMaximal.coprime_of_ne v₂.1.isMaximal hne')
    exact hcop_base.pow
  -- Upgrade CRT RingEquiv to a K-LinearEquiv
  let eCRT_ring : (W.CoordinateRing ⧸ ⨅ v : S, v.1.maxPowDividing I) ≃+*
      (∀ v : S, W.CoordinateRing ⧸ v.1.maxPowDividing I) :=
    Ideal.quotientInfRingEquivPiQuotient (fun v : S => v.1.maxPowDividing I) hcop
  let eCRT : (W.CoordinateRing ⧸ I) ≃ₗ[K]
      (∀ v : S, W.CoordinateRing ⧸ v.1.maxPowDividing I) :=
    (Ideal.quotientEquivAlgOfEq K hI_iInf).toLinearEquiv.trans
      { eCRT_ring with
        map_smul' := fun c x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          ext v
          change eCRT_ring (c • Ideal.Quotient.mk _ a) v = c • (eCRT_ring (Ideal.Quotient.mk _ a) v)
          have hsmul : c • Ideal.Quotient.mk (⨅ w : S, w.1.maxPowDividing I) a =
              Ideal.Quotient.mk (⨅ w : S, w.1.maxPowDividing I) (algebraMap K W.CoordinateRing c * a) := by
            rw [Algebra.smul_def, map_mul]; rfl
          rw [hsmul, Ideal.quotientInfRingEquivPiQuotient_mk_apply,
            Ideal.quotientInfRingEquivPiQuotient_mk_apply, map_mul, Algebra.smul_def]
          rfl }
  have hfin_each : ∀ v : S, Module.Finite K (W.CoordinateRing ⧸ v.1.maxPowDividing I) := by
    intro v
    exact (finrank_quotient_pow_eq W hΔ v.1 _).1
  have hdim_each : ∀ v : S, Module.finrank K (W.CoordinateRing ⧸ v.1.maxPowDividing I) =
      multiplicity v.1.asIdeal I := by
    intro v
    have h1 := (finrank_quotient_pow_eq W hΔ v.1
      ((Associates.mk v.1.asIdeal).count (Associates.mk I).factors)).2
    have h2 : (Associates.mk v.1.asIdeal).count (Associates.mk I).factors =
        multiplicity v.1.asIdeal I := by
      have hv_val1 := v.1.intValuation_if_neg hr
      have hv_val2 := v.1.intValuation_eq_exp_neg_multiplicity hr
      rw [hv_val1, WithZero.exp_inj, neg_inj, Int.natCast_inj] at hv_val2
      exact hv_val2
    exact h1.trans h2
  have hnorm_eq : (Algebra.norm K[X] r).natDegree = ∑ v ∈ S, multiplicity v.asIdeal I := by
    rw [← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hr,
      eCRT.finrank_eq, Module.finrank_pi_fintype (R := K)]
    simp_rw [hdim_each]
    exact Finset.sum_coe_sort S (fun v => multiplicity v.asIdeal I)
  -- Reindex sum over S to sum over affine support of principalDivisor
  rw [hnorm_eq, Nat.cast_sum]
  let eAff := affinePointEquivHeightOneSpectrum W hΔ
  let T := (principalDivisor W (algebraMap W.CoordinateRing W.FunctionField r)).support.erase 0
  refine Finset.sum_bij (fun P hP => eAff ⟨P, Finset.ne_of_mem_erase hP⟩) ?_ ?_ ?_ ?_
  · intro P hP
    have hP0 : P ≠ 0 := Finset.ne_of_mem_erase hP
    have hord : ordCoord W P r ≠ 0 := by
      have hmem := Finset.mem_of_mem_erase hP
      rw [Finsupp.mem_support_iff, principalDivisor_apply W hΔ, ordAt_algebraMap W hΔ] at hmem
      exact hmem
    cases P with
    | zero => exact False.elim (hP0 rfl)
    | some x y h =>
      dsimp only [S]
      rw [hfinS.mem_toFinset]
      change (eAff ⟨.some x y h, hP0⟩).maxPowDividing I ≠ 1
      rw [affinePointEquivHeightOneSpectrum_some]
      intro h1
      have hcount0 : (Associates.mk (pointHeightOneSpectrum W h).asIdeal).count
          (Associates.mk I).factors = 0 := by
        by_contra hne
        have hlt : (pointHeightOneSpectrum W h).maxPowDividing I < ⊤ := by
          unfold HeightOneSpectrum.maxPowDividing
          exact (Ideal.pow_le_self hne).trans_lt (pointHeightOneSpectrum W h).isMaximal.lt_top
        rw [h1, Ideal.one_eq_top] at hlt
        exact lt_irrefl ⊤ hlt
      have hv_eq := (pointHeightOneSpectrum W h).intValuation_if_neg hr
      rw [intValuation_eq_exp_neg_ordCoord W h hr, WithZero.exp_inj] at hv_eq
      change (Associates.mk (pointHeightOneSpectrum W h).asIdeal).count
        (Associates.mk (Ideal.span {r})).factors = 0 at hcount0
      rw [hcount0] at hv_eq
      simp only [Nat.cast_zero, neg_zero, neg_eq_zero] at hv_eq
      exact hord hv_eq
  · intro P₁ hP₁ P₂ hP₂ heq
    have := eAff.injective heq
    exact congrArg Subtype.val this
  · intro v hv
    obtain ⟨⟨P, hP0⟩, hPv⟩ := eAff.surjective v
    refine ⟨P, ?_, hPv⟩
    rw [Finset.mem_erase]
    refine ⟨hP0, ?_⟩
    rw [Finsupp.mem_support_iff, principalDivisor_apply W hΔ, ordAt_algebraMap W hΔ]
    cases P with
    | zero => exact False.elim (hP0 rfl)
    | some x y h =>
      rw [affinePointEquivHeightOneSpectrum_some] at hPv
      subst hPv
      have hv' : (pointHeightOneSpectrum W h).maxPowDividing I ≠ 1 :=
        (Set.Finite.mem_toFinset _).mp hv
      intro hord0
      apply hv'
      unfold HeightOneSpectrum.maxPowDividing
      have hv_eq := (pointHeightOneSpectrum W h).intValuation_if_neg hr
      rw [intValuation_eq_exp_neg_ordCoord W h hr, hord0, neg_zero, WithZero.exp_inj] at hv_eq
      have hcount0 : (Associates.mk (pointHeightOneSpectrum W h).asIdeal).count
          (Associates.mk I).factors = 0 := by
        change (Associates.mk (pointHeightOneSpectrum W h).asIdeal).count
          (Associates.mk (Ideal.span {r})).factors = 0
        omega
      rw [hcount0, pow_zero]
  · intro P hP
    have hP0 : P ≠ 0 := Finset.ne_of_mem_erase hP
    cases P with
    | zero => exact False.elim (hP0 rfl)
    | some x y h =>
      change ordCoord W (.some x y h) r = (multiplicity (eAff ⟨.some x y h, hP0⟩).asIdeal I : ℤ)
      rw [affinePointEquivHeightOneSpectrum_some, pointHeightOneSpectrum_asIdeal,
        ordCoord_some_eq W h hr]

lemma divDegree_principalDivisor_algebraMap (hΔ : W.Δ ≠ 0) {r : W.CoordinateRing} (hr : r ≠ 0) :
    divDegree (principalDivisor W (algebraMap W.CoordinateRing W.FunctionField r)) = 0 := by
  let D := principalDivisor W (algebraMap W.CoordinateRing W.FunctionField r)
  have hsum_aff := sum_ordCoord_affine_eq_natDegree_norm W hΔ hr
  have hD_apply : ∀ P : W.Point, D P = ordCoord W P r := fun P => by
    rw [principalDivisor_apply W hΔ, ordAt_algebraMap W hΔ]
  have hD0 : D 0 = -((Algebra.norm K[X] r).natDegree : ℤ) := by
    rw [hD_apply 0, ordCoord_zero_eq W hr]
  unfold divDegree
  rw [Finsupp.sum]
  by_cases h0 : (0 : W.Point) ∈ D.support
  · rw [← Finset.add_sum_erase _ _ h0, hD0]
    have heq : ∑ x ∈ D.support.erase 0, D x = ∑ x ∈ D.support.erase 0, ordCoord W x r :=
      Finset.sum_congr rfl fun x _ => hD_apply x
    rw [heq, hsum_aff, neg_add_cancel]
  · have hD0_zero : D 0 = 0 := Finsupp.notMem_support_iff.mp h0
    have hdeg0 : ((Algebra.norm K[X] r).natDegree : ℤ) = 0 := by linarith
    have herase : D.support.erase 0 = D.support := Finset.erase_eq_of_notMem h0
    have heq : ∑ x ∈ D.support, D x = ∑ x ∈ D.support.erase 0, ordCoord W x r := by
      rw [herase]
      exact Finset.sum_congr rfl fun x _ => hD_apply x
    rw [heq, hsum_aff, hdeg0]

/-- Every nonzero rational function on `W` over an algebraically closed field has a principal
divisor of degree zero. -/
theorem divDegree_principalDivisor_eq_zero (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0) :
    divDegree (principalDivisor W f) = 0 := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj W.CoordinateRing⁰ f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hab
    exact hf ((mul_eq_zero.mp hab).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0))
  have hb' : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr hb0
  have ha' : algebraMap W.CoordinateRing W.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr ha0
  have hf_eq : f = algebraMap W.CoordinateRing W.FunctionField a /
      algebraMap W.CoordinateRing W.FunctionField b := eq_div_of_mul_eq hb' hab
  rw [hf_eq, principalDivisor_div W hΔ ha' hb', divDegree_sub,
    divDegree_principalDivisor_algebraMap W hΔ ha0,
    divDegree_principalDivisor_algebraMap W hΔ hb0, sub_self]

/-- Over an algebraically closed field with `W.Δ ≠ 0`, a nonzero rational function with no poles
anywhere (in particular with zero principal divisor) is a nonzero constant in `K`. -/
theorem eq_const_of_ordAt_nonneg (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    (hge : ∀ P : W.Point, 0 ≤ ordAt W P f) :
    ∃ c : K, c ≠ 0 ∧ f = algebraMap K W.FunctionField c := by
  have : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekindDomain W hΔ
  have hval_le : ∀ v : HeightOneSpectrum W.CoordinateRing, v.valuation W.FunctionField f ≤ 1 := by
    intro v
    obtain ⟨x, y, h, hv⟩ := heightOneSpectrum_eq_pointHeightOneSpectrum W hΔ v
    rw [← hv, valuation_eq_exp_neg_ordAt W hΔ h hf, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have := hge (.some x y h)
    linarith
  obtain ⟨r, hr_eq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one W.FunctionField f hval_le
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr_eq; exact hf hr_eq.symm
  have h0_ge : 0 ≤ ordAt W 0 f := hge 0
  rw [← hr_eq, ordAt_algebraMap W hΔ, ordCoord_zero_eq W hr0] at h0_ge
  have hnd0 : (Algebra.norm K[X] r).natDegree = 0 := by omega
  rcases CoordinateRing.exists_smul_basis_eq r with ⟨p, q, rfl⟩
  have hnorm_ne : Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) ≠ 0 :=
    (norm_ne_zero_iff W _).mpr hr0
  have hdeg0 : (Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)).degree = 0 := by
    rw [Polynomial.degree_eq_natDegree hnorm_ne, hnd0]
    rfl
  rw [CoordinateRing.degree_norm_smul_basis] at hdeg0
  have hq0 : q = 0 := by
    by_contra hqne
    have hqle : 2 • q.degree + 3 ≤ 0 := (le_max_right _ _).trans_eq hdeg0
    rw [Polynomial.degree_eq_natDegree hqne, two_nsmul] at hqle
    have hqle' : q.natDegree + q.natDegree + 3 ≤ 0 := by exact_mod_cast hqle
    omega
  have hpne : p ≠ 0 := by
    intro hp0; exact hr0 (by simp [hp0, hq0])
  have hpnd0 : p.natDegree = 0 := by
    have hple : 2 • p.degree ≤ 0 := (le_max_left _ _).trans_eq hdeg0
    rw [Polynomial.degree_eq_natDegree hpne, two_nsmul] at hple
    have hple' : p.natDegree + p.natDegree ≤ 0 := by exact_mod_cast hple
    omega
  let c : K := p.coeff 0
  have hpC : p = C c := Polynomial.eq_C_of_natDegree_eq_zero hpnd0
  have hc0 : c ≠ 0 := by
    intro hc; apply hpne; rw [hpC, hc, map_zero]
  refine ⟨c, hc0, ?_⟩
  rw [← hr_eq, hq0, zero_smul, add_zero, hpC]
  rw [Algebra.smul_def, mul_one, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing,
    ← IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]

theorem eq_const_of_principalDivisor_eq_zero (hΔ : W.Δ ≠ 0) {f : W.FunctionField} (hf : f ≠ 0)
    (hdiv : principalDivisor W f = 0) :
    ∃ c : K, c ≠ 0 ∧ f = algebraMap K W.FunctionField c := by
  apply eq_const_of_ordAt_nonneg W hΔ hf
  intro P
  rw [← principalDivisor_apply W hΔ f P, hdiv, Finsupp.zero_apply]

end AlgClosedDivisors

end EcPairingsMiller

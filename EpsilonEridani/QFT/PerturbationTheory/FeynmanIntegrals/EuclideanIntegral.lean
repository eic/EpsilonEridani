/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Measure
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The scalar Feynman integral in Euclidean signature

Let `G` be a Feynman graph whose edges `e` carry masses `m e` and propagator powers `ν e`, and let
`p` be external momenta in a Euclidean space `M` of dimension `d`. The scalar Feynman integral of
`G` is the integral of the product of the propagators

`∏ e, (‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e)`

over the momentum routings `k` with external momenta `p`, where each loop momentum is integrated
with the measure `d ^ d k / π ^ (d / 2)`.

The integrand is nonnegative, so the integral always has a value in `ℝ≥0∞`. This value is
`euclideanLIntegral`, and it is `∞` when the integral diverges. The real number `euclideanIntegral`
is the Bochner integral. It is the value in `ℝ≥0∞` with `∞` replaced by `0`, so a statement about it
has content only together with convergence.

Both integrals are taken against `routingMeasure`, so no choice of loop momenta appears in their
notation. That measure is defined with a chosen spanning forest, and `routingMeasure_eq_map` shows
that every spanning forest gives the same one. The formula in terms of the loop momenta therefore
holds for every spanning forest.

A massless propagator with positive power is infinite at zero momentum. Its value in `ℝ≥0∞` is `∞`
there, while the real power in the real integrand is `0`. In positive dimension the two integrals
see the difference only when a massless bridge with positive power carries no momentum: the real
integral is then `0`, while the integral in `ℝ≥0∞` is `∞` unless the other factors vanish almost
everywhere.

## Main definitions

* `loopMeasure`: the measure `d ^ d k / π ^ (d / 2)` for one loop momentum.
* `euclideanLIntegrand` and `euclideanIntegrand`: the product of the propagators, in `ℝ≥0∞` and
  in `ℝ`.
* `euclideanLIntegral` and `euclideanIntegral`: the Feynman integral, in `ℝ≥0∞` and in `ℝ`.

## Main results

* `euclideanLIntegral_eq_lintegral_loopRouting` and `euclideanIntegral_eq_integral_loopRouting`: the
  integral as an integral over the loop momenta of any spanning forest.
* `euclideanIntegral_eq_toReal`: the Bochner integral is `ENNReal.toReal` of the integral in
  `ℝ≥0∞`.
* `integrable_euclideanIntegrand_iff`: in positive dimension, unless a massless bridge with positive
  power carries no momentum, the integrand is integrable if and only if the integral in `ℝ≥0∞` is
  finite.
* `euclideanLIntegral_orientation_eq`: the integral does not depend on the orientation.
* `euclideanLIntegral_comp_linearIsometryEquiv` and `euclideanLIntegral_eq_of_gram_eq`: it is
  invariant under orthogonal transformations of the external momenta, and hence a function of
  their Gram matrix.
* `euclideanLIntegral_eq_mul_of_isBridge`: the propagator of a bridge factors out.

## References

* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2-3 and §8-1.
* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 2.
* S. Weinzierl, *Feynman Integrals*, Springer (2022), ch. 2.
-/

public section

open Finset Graph MeasureTheory Module Real
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

section LoopMeasure

variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The measure `d ^ d k / π ^ (d / 2)` for one loop momentum in a Euclidean space of
dimension `d`. -/
noncomputable def loopMeasure : Measure M :=
  ENNReal.ofReal (π ^ (-(finrank ℝ M : ℝ) / 2)) • volume

theorem loopMeasure_def :
    loopMeasure M = ENNReal.ofReal (π ^ (-(finrank ℝ M : ℝ) / 2)) • volume :=
  (rfl)

instance : (loopMeasure M).IsAddHaarMeasure :=
  .smul _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- The loop measure is normalised so that the Gaussian `exp (-‖k‖ ^ 2)` has integral `1`. -/
theorem integral_exp_neg_norm_sq_loopMeasure : ∫ k, rexp (-‖k‖ ^ 2) ∂loopMeasure M = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := M) one_pos
  simp only [neg_mul, one_mul, div_one] at h
  rw [loopMeasure_def, integral_smul_measure, h, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← Real.rpow_add pi_pos]
  simp [neg_div]

/-- The product of the measures of several loop momenta is Lebesgue measure divided by `π ^ (d / 2)`
for each of them. -/
theorem pi_loopMeasure (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => loopMeasure M) =
      ENNReal.ofReal (π ^ (-(Fintype.card ι * finrank ℝ M : ℝ) / 2)) • volume := by
  have hexp : -(Fintype.card ι * finrank ℝ M : ℝ) / 2 =
      -(finrank ℝ M : ℝ) / 2 * Fintype.card ι := by ring
  have hpi := Measure.pi_smul (fun _ : ι => (π ^ (-(finrank ℝ M : ℝ) / 2)).toNNReal)
    fun _ => (volume : Measure M)
  rw [prod_const, card_univ, ← Real.toNNReal_pow (by positivity)] at hpi
  rw [hexp, Real.rpow_mul pi_pos.le, Real.rpow_natCast, volume_pi]
  simpa only [loopMeasure_def, ← ENNReal.ofNNReal_toNNReal, Measure.coe_nnreal_smul] using hpi

variable {M} in
/-- Linear isometries preserve the loop measure. -/
theorem _root_.LinearIsometryEquiv.measurePreserving_loopMeasure (φ : M ≃ₗᵢ[ℝ] M) :
    MeasurePreserving φ (loopMeasure M) (loopMeasure M) :=
  φ.measurePreserving.smul_measure _

end LoopMeasure

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [NormedAddCommGroup M]
  {m ν : β → ℝ} {k : E(G) → M}

section Integrand

/-- The integrand of the Feynman integral as a function of the edge momenta, with values in `ℝ≥0∞`:
the product of the propagators `(‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e)`. For `0 < ν e`, a massless
propagator is `∞` at zero momentum. -/
noncomputable def euclideanLIntegrand (m ν : β → ℝ) (k : E(G) → M) : ℝ≥0∞ :=
  ∏ e, ENNReal.ofReal (‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e)

theorem euclideanLIntegrand_def (m ν : β → ℝ) (k : E(G) → M) :
    euclideanLIntegrand m ν k = ∏ e, ENNReal.ofReal (‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e) :=
  (rfl)

/-- The integrand of the Feynman integral as a real function of the edge momenta: the product of the
propagators `(‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e)`. -/
noncomputable def euclideanIntegrand (m ν : β → ℝ) (k : E(G) → M) : ℝ :=
  ∏ e, (‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e)

theorem euclideanIntegrand_def (m ν : β → ℝ) (k : E(G) → M) :
    euclideanIntegrand m ν k = ∏ e, (‖k e‖ ^ 2 + m e ^ 2) ^ (-ν e) :=
  (rfl)

/-- The real integrand is `ENNReal.toReal` of the integrand in `ℝ≥0∞`. -/
@[simp]
theorem toReal_euclideanLIntegrand (m ν : β → ℝ) (k : E(G) → M) :
    (euclideanLIntegrand m ν k).toReal = euclideanIntegrand m ν k := by
  rw [euclideanLIntegrand_def, euclideanIntegrand_def, ENNReal.toReal_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]

theorem euclideanIntegrand_nonneg (m ν : β → ℝ) (k : E(G) → M) : 0 ≤ euclideanIntegrand m ν k := by
  rw [euclideanIntegrand_def]
  positivity

/-- The integrand is finite unless a massless edge carries no momentum. -/
theorem euclideanLIntegrand_ne_top (h : ∀ e : E(G), 0 < ν e → m e = 0 → k e ≠ 0) :
    euclideanLIntegrand m ν k ≠ ∞ := by
  rw [euclideanLIntegrand_def]
  refine ENNReal.prod_ne_top fun e _ => ?_
  rcases le_or_gt (ν e) 0 with hν | hν
  · exact ENNReal.rpow_ne_top_of_nonneg (neg_nonneg.mpr hν) ENNReal.ofReal_ne_top
  · refine ENNReal.rpow_ne_top_of_ne_zero ?_ ENNReal.ofReal_ne_top
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    by_cases hm : m e = 0
    · have := norm_pos_iff.mpr (h e hν hm)
      positivity
    · positivity

/-- The integrand depends on the edge momenta only through their norms. -/
theorem euclideanLIntegrand_congr_norm {M' : Type*} [NormedAddCommGroup M'] {k' : E(G) → M'}
    (h : ∀ e, ‖k e‖ = ‖k' e‖) : euclideanLIntegrand m ν k = euclideanLIntegrand m ν k' := by
  simp only [euclideanLIntegrand_def, h]

variable [MeasurableSpace M] [BorelSpace M]

@[fun_prop]
theorem measurable_euclideanLIntegrand (m ν : β → ℝ) :
    Measurable (euclideanLIntegrand m ν : (E(G) → M) → ℝ≥0∞) := by
  unfold euclideanLIntegrand
  fun_prop

@[fun_prop]
theorem measurable_euclideanIntegrand (m ν : β → ℝ) :
    Measurable (euclideanIntegrand m ν : (E(G) → M) → ℝ) := by
  unfold euclideanIntegrand
  fun_prop

end Integrand

variable [DecidableEq V(G)] [Fintype L] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace M] [BorelSpace M] {o : G.Orientation} {a : L → V(G)} {p : L → M}

/-- **The scalar Feynman integral in Euclidean signature**, with values in `ℝ≥0∞`: the integral of
the product of the propagators over the momentum routings with external momenta `p`. It is `∞` when
the integral diverges, and `0` when the external momenta admit no routing. -/
noncomputable def euclideanLIntegral (o : G.Orientation) (a : L → V(G)) (p : L → M) (m ν : β → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ k, euclideanLIntegrand m ν k ∂routingMeasure (loopMeasure M) o a p

theorem euclideanLIntegral_def (o : G.Orientation) (a : L → V(G)) (p : L → M) (m ν : β → ℝ) :
    euclideanLIntegral o a p m ν =
      ∫⁻ k, euclideanLIntegrand m ν k ∂routingMeasure (loopMeasure M) o a p :=
  (rfl)

/-- The scalar Feynman integral in Euclidean signature as a real number: the Bochner integral of the
product of the propagators over the momentum routings with external momenta `p`. It is `0` when the
integral diverges, and also when the external momenta admit no routing. -/
noncomputable def euclideanIntegral (o : G.Orientation) (a : L → V(G)) (p : L → M) (m ν : β → ℝ) :
    ℝ :=
  ∫ k, euclideanIntegrand m ν k ∂routingMeasure (loopMeasure M) o a p

theorem euclideanIntegral_def (o : G.Orientation) (a : L → V(G)) (p : L → M) (m ν : β → ℝ) :
    euclideanIntegral o a p m ν =
      ∫ k, euclideanIntegrand m ν k ∂routingMeasure (loopMeasure M) o a p :=
  (rfl)

/-- The Feynman integral is nonnegative: with real masses and powers, every propagator is. -/
theorem euclideanIntegral_nonneg (o : G.Orientation) (a : L → V(G)) (p : L → M) (m ν : β → ℝ) :
    0 ≤ euclideanIntegral o a p m ν := by
  rw [euclideanIntegral_def]
  exact integral_nonneg (euclideanIntegrand_nonneg m ν)

/-- The Feynman integral is zero when the external momenta admit no routing. -/
theorem euclideanLIntegral_eq_zero (h : ¬ (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    euclideanLIntegral o a p m ν = 0 := by
  rw [euclideanLIntegral_def, routingMeasure_eq_zero h, lintegral_zero_measure]

/-- The Bochner form of `euclideanLIntegral_eq_zero`. -/
theorem euclideanIntegral_eq_zero (h : ¬ (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    euclideanIntegral o a p m ν = 0 := by
  rw [euclideanIntegral_def, routingMeasure_eq_zero h, integral_zero_measure]

section LoopMomenta

variable [Finite V(G)] {T : Set β} [Fintype (E(G) \ T : Set β)]

omit [DecidableEq V(G)] [Fintype E(G)] in
/-- The product of the measures of the loop momenta outside a spanning forest is Lebesgue measure
divided by `π ^ (d / 2)` for each loop. -/
theorem pi_loopMeasure_of_isSpanningForest [Finite E(G)] (hT : G.IsSpanningForest T) :
    Measure.pi (fun _ : (E(G) \ T : Set β) => loopMeasure M) =
      ENNReal.ofReal (π ^ (-(G.loopNumber * finrank ℝ M : ℝ) / 2)) • volume := by
  rw [pi_loopMeasure, Set.fintypeCard_eq_ncard, hT.ncard_sdiff_eq_loopNumber]

/-- **The Feynman integral as an integral over loop momenta.** For every spanning forest, it is the
Lebesgue integral over the loop momenta outside the forest, divided by `π ^ (d / 2)` for each
loop. -/
theorem euclideanLIntegral_eq_lintegral_loopRouting (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    euclideanLIntegral o a p m ν =
      ENNReal.ofReal (π ^ (-(G.loopNumber * finrank ℝ M : ℝ) / 2)) *
        ∫⁻ ℓ, euclideanLIntegrand m ν (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) := by
  rw [euclideanLIntegral_def, lintegral_routingMeasure_eq hT h,
    pi_loopMeasure_of_isSpanningForest hT, lintegral_smul_measure, smul_eq_mul]

/-- The Bochner form of `euclideanLIntegral_eq_lintegral_loopRouting`. -/
theorem euclideanIntegral_eq_integral_loopRouting (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    euclideanIntegral o a p m ν = π ^ (-(G.loopNumber * finrank ℝ M : ℝ) / 2) *
      ∫ ℓ, euclideanIntegrand m ν (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) := by
  rw [euclideanIntegral_def, integral_routingMeasure_eq hT h,
    pi_loopMeasure_of_isSpanningForest hT, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end LoopMomenta

section Convergence

/-- The integrand is almost everywhere finite if every massless edge almost always carries
momentum. -/
private theorem ae_euclideanLIntegrand_ne_top
    (h : ∀ e : E(G), 0 < ν e → m e = 0 →
      ∀ᵐ k ∂routingMeasure (loopMeasure M) o a p, k e ≠ 0) :
    ∀ᵐ k ∂routingMeasure (loopMeasure M) o a p, euclideanLIntegrand m ν k ≠ ∞ := by
  simp only [← ae_all_iff] at h
  exact h.mono fun k hk => euclideanLIntegrand_ne_top hk

/-- **The two forms of the Feynman integral agree**: the Bochner integral is `ENNReal.toReal` of the
integral in `ℝ≥0∞`. In particular it is zero when the Feynman integral diverges. -/
theorem euclideanIntegral_eq_toReal :
    euclideanIntegral o a p m ν = (euclideanLIntegral o a p m ν).toReal := by
  by_cases h : ∀ e : E(G), 0 < ν e → m e = 0 →
      ¬ ∀ᵐ k ∂routingMeasure (loopMeasure M) o a p, k e = 0
  · simp only [euclideanIntegral_def, euclideanLIntegral_def, ← toReal_euclideanLIntegrand]
    exact integral_toReal (by fun_prop)
      ((ae_euclideanLIntegrand_ne_top fun e hν hm =>
        (ae_apply_ne_or_ae_apply_eq e 0).resolve_right (h e hν hm)).mono fun k hk => hk.lt_top)
  · -- A massless edge with positive power and no momentum makes the real integral vanish. This
    -- matches `toReal` whether or not the integral in `ℝ≥0∞` is finite.
    push Not at h
    obtain ⟨e, hν, hm, he⟩ := h
    have h₀ : euclideanIntegral o a p m ν = 0 := by
      rw [euclideanIntegral_def]
      refine integral_eq_zero_of_ae (he.mono fun k hk => ?_)
      rw [euclideanIntegrand_def]
      exact prod_eq_zero (mem_univ e) (by simp [hk, hm, Real.zero_rpow (neg_ne_zero.mpr hν.ne')])
    by_cases htop : euclideanLIntegral o a p m ν = ∞
    · rw [h₀, htop, ENNReal.toReal_top]
    · rw [euclideanLIntegral_def] at htop
      rw [euclideanIntegral_def, euclideanLIntegral_def, ← integral_toReal (by fun_prop)
        (ae_lt_top (measurable_euclideanLIntegrand m ν) htop)]
      simp

/-- The integrand is integrable when the integral in `ℝ≥0∞` is finite. -/
theorem integrable_euclideanIntegrand (h : euclideanLIntegral o a p m ν ≠ ∞) :
    Integrable (euclideanIntegrand m ν) (routingMeasure (loopMeasure M) o a p) := by
  rw [euclideanLIntegral_def] at h
  simpa using integrable_toReal_of_lintegral_ne_top
    (measurable_euclideanLIntegrand m ν).aemeasurable h

/-- **Convergence of the Feynman integral.** If the space of momenta has positive dimension and
every massless bridge with positive power carries a nonzero momentum, the integrand is integrable if
and only if the integral in `ℝ≥0∞` is finite. The condition on bridges cannot be dropped: if such a
bridge carries no momentum, the real integrand vanishes on all routings and is integrable, while the
integral in `ℝ≥0∞` is infinite unless the other factors vanish almost everywhere. -/
theorem integrable_euclideanIntegrand_iff [Nontrivial M]
    (h : ∀ e : E(G), G.IsBridge e.val → 0 < ν e → m e = 0 →
      ∀ k ∈ momentumRoutings ℝ o a p, k e ≠ 0) :
    Integrable (euclideanIntegrand m ν) (routingMeasure (loopMeasure M) o a p) ↔
      euclideanLIntegral o a p m ν ≠ ∞ := by
  have hfin := ae_euclideanLIntegrand_ne_top (o := o) (a := a) (p := p) (m := m) (ν := ν)
    fun e hν hm => by
      by_cases he : G.IsBridge e.val
      · exact ae_mem_momentumRoutings.mono (h e he hν hm)
      · exact ae_apply_ne_of_not_isBridge he 0
  simpa [euclideanLIntegral_def] using
    integrable_toReal_iff (measurable_euclideanLIntegrand m ν).aemeasurable hfin

end Convergence

section Invariance

/-- **The Feynman integral does not depend on the orientation of the edges.** -/
theorem euclideanLIntegral_orientation_eq (o o' : G.Orientation) (a : L → V(G)) (p : L → M)
    (m ν : β → ℝ) : euclideanLIntegral o a p m ν = euclideanLIntegral o' a p m ν := by
  rw [← o.reverseOn_tail_ne_eq o', euclideanLIntegral_def, euclideanLIntegral_def,
    ← (measurePreserving_piSignChange_routingMeasure _).lintegral_comp
      (measurable_euclideanLIntegrand m ν)]
  refine lintegral_congr fun k => euclideanLIntegrand_congr_norm fun e => ?_
  rw [TauCeti.piSignChange_apply]
  split_ifs <;> simp

/-- The Bochner form of `euclideanLIntegral_orientation_eq`. -/
theorem euclideanIntegral_orientation_eq (o o' : G.Orientation) (a : L → V(G)) (p : L → M)
    (m ν : β → ℝ) : euclideanIntegral o a p m ν = euclideanIntegral o' a p m ν := by
  simp only [euclideanIntegral_eq_toReal, euclideanLIntegral_orientation_eq o o']

/-- **The Feynman integral is invariant under orthogonal transformations** applied to all external
momenta. -/
@[simp]
theorem euclideanLIntegral_comp_linearIsometryEquiv (φ : M ≃ₗᵢ[ℝ] M) :
    euclideanLIntegral o a (φ ∘ p) m ν = euclideanLIntegral o a p m ν := by
  have h := measurePreserving_comp_routingMeasure (φ := φ.toLinearEquiv) (o := o) (a := a) (p := p)
    φ.measurePreserving_loopMeasure
  rw [LinearIsometryEquiv.coe_toLinearEquiv] at h
  rw [euclideanLIntegral_def, euclideanLIntegral_def,
    ← h.lintegral_comp (measurable_euclideanLIntegrand m ν)]
  exact lintegral_congr fun k => euclideanLIntegrand_congr_norm fun e => φ.norm_map (k e)

/-- The Bochner form of `euclideanLIntegral_comp_linearIsometryEquiv`. -/
@[simp]
theorem euclideanIntegral_comp_linearIsometryEquiv (φ : M ≃ₗᵢ[ℝ] M) :
    euclideanIntegral o a (φ ∘ p) m ν = euclideanIntegral o a p m ν := by
  simp only [euclideanIntegral_eq_toReal, euclideanLIntegral_comp_linearIsometryEquiv]

/-- **The Feynman integral is a function of the Gram matrix of the external momenta.** -/
theorem euclideanLIntegral_eq_of_gram_eq {p' : L → M} (h : Matrix.gram ℝ p = Matrix.gram ℝ p') :
    euclideanLIntegral o a p m ν = euclideanLIntegral o a p' m ν := by
  obtain ⟨φ, hφ⟩ := TauCeti.gram_eq_iff_exists_linearIsometryEquiv.mp h
  rw [← funext hφ]
  exact (euclideanLIntegral_comp_linearIsometryEquiv φ).symm

/-- The Bochner form of `euclideanLIntegral_eq_of_gram_eq`. -/
theorem euclideanIntegral_eq_of_gram_eq {p' : L → M} (h : Matrix.gram ℝ p = Matrix.gram ℝ p') :
    euclideanIntegral o a p m ν = euclideanIntegral o a p' m ν := by
  simp only [euclideanIntegral_eq_toReal, euclideanLIntegral_eq_of_gram_eq h]

end Invariance

section Bridge

open Classical in
/-- **The propagator of a bridge factors out of the Feynman integral.** It is evaluated at the
external momentum flowing through the bridge, and the remaining factor is the integral with the
power of the bridge set to zero. -/
theorem euclideanLIntegral_eq_mul_of_isBridge {e : E(G)} (he : G.IsBridge e.val) :
    euclideanLIntegral o a p m ν =
      ENNReal.ofReal (‖∑ l with (G.deleteEdges {e.val}).Reachable (o.tail e) (a l), p l‖ ^ 2 +
        m e ^ 2) ^ (-ν e) * euclideanLIntegral o a p m (Function.update ν e.val 0) := by
  rw [euclideanLIntegral_def, euclideanLIntegral_def,
    ← lintegral_const_mul _ (measurable_euclideanLIntegrand m _)]
  refine lintegral_congr_ae ((ae_apply_eq_of_isBridge he).mono fun k hk => ?_)
  simp only [euclideanLIntegrand_def, ← mul_prod_erase univ _ (mem_univ e), hk, norm_neg,
    Function.update_self, neg_zero, ENNReal.rpow_zero, one_mul]
  refine congrArg _ (prod_congr rfl fun d hd => ?_)
  rw [Function.update_of_ne (Subtype.coe_ne_coe.mpr (ne_of_mem_erase hd))]

open Classical in
/-- The Bochner form of `euclideanLIntegral_eq_mul_of_isBridge`. -/
theorem euclideanIntegral_eq_mul_of_isBridge {e : E(G)} (he : G.IsBridge e.val) :
    euclideanIntegral o a p m ν =
      (‖∑ l with (G.deleteEdges {e.val}).Reachable (o.tail e) (a l), p l‖ ^ 2 + m e ^ 2) ^ (-ν e) *
        euclideanIntegral o a p m (Function.update ν e.val 0) := by
  rw [euclideanIntegral_eq_toReal, euclideanLIntegral_eq_mul_of_isBridge he, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), euclideanIntegral_eq_toReal]

end Bridge

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

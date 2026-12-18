/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Functions and integrals on the half-line

This module collects measurability and integrability facts for functions on the half-line
`(0, ∞)` and on intervals `(a, b]`. They supply the hypotheses that Mathlib's theorems on
`mellin` ask of a function on `(0, ∞)`. It also records `Lᵖ` membership and set integrals over
a half-line `(b, ∞)` of functions built piece by piece, as used for radial wave functions and
their moments.

## Main results

- `aestronglyMeasurable_of_integrableOn_cpow_smul`,
  `aestronglyMeasurable_of_integrableOn_rpow_smul`: if `x ^ c • g x` is integrable on a
  measurable `s ⊆ (0, ∞)`, then `g` is a.e.-strongly-measurable on `s`.
- `indicator_Ioc_eventuallyEq_zero_atTop`, `indicator_Ioc_eventuallyEq_nhdsGT`: the extension by
  zero from `(a, b]` vanishes near `+∞` and agrees with the function to the right of `a`. Hence
  `indicator_Ioc_isBigO_atTop`: it is `O` of anything near `+∞`, and
  `Asymptotics.IsBigO.indicator_Ioc_nhdsGT`: it inherits a bound of the function to the right of
  `a`.
- `eqOn_indicator_Ioc_Ioi_of_support_subset`: for a function vanishing to the right of `b`, the
  extension by zero from `(a, b]` agrees with it on all of `(a, ∞)`.
- `MeasureTheory.LocallyIntegrableOn.indicator_Ioc_Ioi`: the extension by zero of a function
  locally integrable on `(a, b]` is locally integrable on `(a, ∞)`.
- `MeasureTheory.LocallyIntegrableOn.intervalIntegrable_mul_testFunction`: a function locally
  integrable on `(a, b]` is integrable on `[a, b]` against every test function on `(a, ∞)`, even
  though it may fail to be integrable near `a`.
- `MeasureTheory.IntegrableOn.rpow_smul_Ioc_of_le`: on `(0, 1]` the power weight `x ^ σ` decreases
  as `σ` grows, so integrability of `x ^ σ₀ • g x` there gives that of `x ^ σ • g x` for
  `σ₀ ≤ σ`.
- `memLp_piecewise_Ioi_const`: the function equal to `v` on `(R, ∞)` and to a constant `a`
  elsewhere is in `Lᵖ` on `(b, ∞)`, for `b ≤ R`, when `v` is in `Lᵖ` on `(R, ∞)`.
- `setIntegral_piecewise_Ioi_const`: its integral over `(b, ∞)` is `(R - b) • a + ∫_R^∞ v`;
  `setIntegral_piecewise_Ioi_const_sq`: the integral of its square is
  `(R - b) * a ^ 2 + ∫_R^∞ v ^ 2`.
- `setIntegral_Ioi_pow_mul_exp_neg_pos`: `∫_a^∞ r ^ n * exp (-c * r) dr` is positive for
  `0 ≤ a` and `0 < c`.

Nothing in this file is physics-specific.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {s : Set ℝ}

/-- Dividing out a power weight: if `x ^ c • g x` is integrable on a measurable `s ⊆ (0, ∞)`, then
`g` is a.e.-strongly-measurable on `s`. -/
theorem aestronglyMeasurable_of_integrableOn_cpow_smul [NormedSpace ℂ E] (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi 0) {c : ℂ} (h : IntegrableOn (fun x : ℝ => (x : ℂ) ^ c • g x) s) :
    AEStronglyMeasurable g (volume.restrict s) :=
  (aestronglyMeasurable_smul_iff₀ (Complex.measurable_ofReal.pow_const c).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hs] with x hx h0 using
      (hs0 hx).ne' (Complex.ofReal_eq_zero.mp ((Complex.cpow_eq_zero_iff _ _).mp h0).1))).mp
    h.aestronglyMeasurable

/-- Dividing out a real power weight: if `x ^ σ • g x` is integrable on a measurable
`s ⊆ (0, ∞)`, then `g` is a.e.-strongly-measurable on `s`. -/
theorem aestronglyMeasurable_of_integrableOn_rpow_smul [NormedSpace ℝ E] (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi 0) {σ : ℝ} (h : IntegrableOn (fun x => x ^ σ • g x) s) :
    AEStronglyMeasurable g (volume.restrict s) :=
  (aestronglyMeasurable_smul_iff₀ (measurable_id.pow_const σ).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hs] with x hx using
      (Real.rpow_pos_of_pos (hs0 hx) σ).ne')).mp h.aestronglyMeasurable

/-- The extension by zero of a function from `(a, b]` vanishes near `+∞`. -/
theorem indicator_Ioc_eventuallyEq_zero_atTop {E : Type*} [Zero E] (a b : ℝ) (g : ℝ → E) :
    (Ioc a b).indicator g =ᶠ[atTop] 0 :=
  eqOn_indicator'.eventuallyEq_of_mem
    (mem_of_superset (Ioi_mem_atTop b) fun _ hx hmem => hx.not_ge hmem.2)

/-- The extension by zero of a function from `(a, b]` agrees with it to the right of `a`. -/
theorem indicator_Ioc_eventuallyEq_nhdsGT {E : Type*} [Zero E] {a b : ℝ} (hab : a < b)
    (g : ℝ → E) : (Ioc a b).indicator g =ᶠ[𝓝[>] a] g :=
  eqOn_indicator.eventuallyEq_of_mem (Ioc_mem_nhdsGT hab)

/-- For a function vanishing to the right of `b`, its extension by zero from `(a, b]` agrees with
it on `(a, ∞)`. -/
theorem eqOn_indicator_Ioc_Ioi_of_support_subset {E : Type*} [Zero E] {a b : ℝ} {g : ℝ → E}
    (hg : Function.support g ⊆ Iic b) : EqOn ((Ioc a b).indicator g) g (Ioi a) := fun x hx => by
  rcases le_or_gt x b with hxb | hxb
  · exact indicator_of_mem (mem_Ioc.mpr ⟨hx, hxb⟩) g
  · rw [indicator_of_notMem (fun h : x ∈ Ioc a b => hxb.not_ge h.2) g, eq_comm]
    exact Function.notMem_support.mp fun h => hxb.not_ge (hg h)

/-- The extension by zero of a function from `(a, b]` is `O` of any function near `+∞`. -/
theorem indicator_Ioc_isBigO_atTop {E F : Type*} [SeminormedAddCommGroup E] [Norm F] (a b : ℝ)
    (g : ℝ → E) (k : ℝ → F) : (Ioc a b).indicator g =O[atTop] k :=
  (indicator_Ioc_eventuallyEq_zero_atTop a b g).trans_isBigO (isBigO_zero k atTop)

/-- The function equal to `v` on `(R, ∞)` and to the constant `a` elsewhere is in `Lᵖ` on the
half-line `(b, ∞)`, for `b ≤ R`, when `v` is in `Lᵖ` on `(R, ∞)`. -/
theorem memLp_piecewise_Ioi_const {p : ENNReal} {b R : ℝ} (hbR : b ≤ R) (a : E)
    {v : ℝ → E} (hv : MemLp v p (volume.restrict (Ioi R))) :
    MemLp ((Ioi R).piecewise v fun _ => a) p (volume.restrict (Ioi b)) := by
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rwa [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hbR)]
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl, compl_Ioi, Iic_inter_Ioi]
    exact memLp_const a

/-- The integral over the half-line `(b, ∞)` of the function equal to `f` on `(R, ∞)` and to
the constant `a` elsewhere, for `b ≤ R`, is `(R - b) • a + ∫_R^∞ f`. -/
theorem setIntegral_piecewise_Ioi_const [NormedSpace ℝ E] [CompleteSpace E] {b R : ℝ}
    (hbR : b ≤ R) (a : E) {f : ℝ → E} (hf : IntegrableOn f (Ioi R)) :
    ∫ r in Ioi b, (Ioi R).piecewise f (fun _ => a) r = (R - b) • a + ∫ r in Ioi R, f r := by
  have hIoi : (volume.restrict (Ioi b)).restrict (Ioi R) = volume.restrict (Ioi R) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hbR)]
  have hIoc : (volume.restrict (Ioi b)).restrict (Ioi R)ᶜ = volume.restrict (Ioc b R) := by
    rw [Measure.restrict_restrict measurableSet_Ioi.compl, compl_Ioi, Iic_inter_Ioi]
  have hfb : IntegrableOn f (Ioi R) (volume.restrict (Ioi b)) := by
    rw [IntegrableOn, hIoi]
    exact hf
  have hab : IntegrableOn (fun _ => a) (Ioi R)ᶜ (volume.restrict (Ioi b)) := by
    rw [IntegrableOn, hIoc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  rw [integral_piecewise measurableSet_Ioi hfb hab, hIoi, hIoc, setIntegral_const,
    Real.volume_real_Ioc_of_le hbR, add_comm]

/-- The integral over the half-line `(b, ∞)` of the square of the function equal to `v` on
`(R, ∞)` and to the constant `a` elsewhere, for `b ≤ R`, is `(R - b) * a ^ 2 + ∫_R^∞ v ^ 2`. -/
theorem setIntegral_piecewise_Ioi_const_sq {b R : ℝ} (hbR : b ≤ R) (a : ℝ) {v : ℝ → ℝ}
    (hv : IntegrableOn (fun r => v r ^ 2) (Ioi R)) :
    ∫ r in Ioi b, (Ioi R).piecewise v (fun _ => a) r ^ 2 =
      (R - b) * a ^ 2 + ∫ r in Ioi R, v r ^ 2 := by
  rw [← smul_eq_mul, ← setIntegral_piecewise_Ioi_const hbR (a ^ 2) hv]
  exact integral_congr_ae (ae_of_all _ fun _ =>
    apply_piecewise (Ioi R) v (fun _ => a) fun _ x => x ^ 2)

/-- The integral `∫_a^∞ r ^ n * exp (-c * r) dr` is positive for `0 ≤ a` and `0 < c`. -/
theorem setIntegral_Ioi_pow_mul_exp_neg_pos (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    0 < ∫ r in Ioi a, r ^ n * Real.exp (-c * r) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-c * r)) (Ioi a) := by
    simpa only [neg_mul] using
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hc).mono_set (Ioi_subset_Ioi ha)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : a < r)
    have := ha.trans_lt hr
    positivity
  · have hsub : Ioi a ⊆ Function.support (fun r : ℝ => r ^ n * Real.exp (-c * r)) ∩ Ioi a :=
      fun r (hr : a < r) => ⟨Function.mem_support.2
        (mul_pos (pow_pos (ha.trans_lt hr) n) (Real.exp_pos _)).ne', hr⟩
    calc (0 : ENNReal) < volume (Ioi a) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      _ ≤ _ := measure_mono hsub

end EpsilonEridani

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}

/-- The extension by zero of a function locally integrable on `(a, b]` is locally integrable on
`(a, ∞)`. -/
theorem LocallyIntegrableOn.indicator_Ioc_Ioi {a b : ℝ} (hg : LocallyIntegrableOn g (Ioc a b)) :
    LocallyIntegrableOn ((Ioc a b).indicator g) (Ioi a) := by
  -- A compact `k ⊆ (a, ∞)` meets `(a, b]` inside the compact interval `[inf k, b] ⊆ (a, b]`, on
  -- which `g` is integrable.
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkc
  rcases k.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  have hpos : a < sInf k := hk (hkc.sInf_mem hne)
  have hIcc : IntegrableOn g (Icc (sInf k) b) :=
    hg.integrableOn_compact_subset (fun x hx => ⟨hpos.trans_le hx.1, hx.2⟩) isCompact_Icc
  rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
  exact hIcc.mono_set fun x hx => ⟨csInf_le hkc.bddBelow hx.2, hx.1.2⟩

open TopologicalSpace in
open scoped Distributions in
/-- A function locally integrable on `(a, b]` is integrable on `[a, b]` against every test function
on `(a, ∞)`: the test function vanishes near `a`, where the function may fail to be integrable. -/
theorem LocallyIntegrableOn.intervalIntegrable_mul_testFunction {r : ℝ → ℝ} {a b : ℝ}
    (hr : LocallyIntegrableOn r (Ioc a b)) (ψ : 𝓓((⟨Ioi a, isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    IntervalIntegrable (fun z => r z * ψ z) volume a b := by
  rw [intervalIntegrable_iff]
  refine (ψ.integrable_smul hr.indicator_Ioc_Ioi).integrableOn.congr_fun (fun z hz => ?_)
    measurableSet_uIoc
  by_cases hab : z ∈ Ioc a b
  · simp [indicator_of_mem hab, mul_comm]
  -- Off `(a, b]`, the point `z` of `Ι a b` lies at or below `a`, outside the support of `ψ`.
  have hza : z ∉ Ioi a := fun h =>
    hab ⟨h, (le_max_iff.1 hz.2).resolve_left (not_le.2 h)⟩
  have hψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hza (ψ.tsupport_subset h)
  simp [indicator_of_notMem hab, hψ]

/-- On `(0, 1]` the power weight `x ^ σ` decreases as `σ` grows: integrability of `x ^ σ₀ • g x`
on `(0, 1]` gives that of `x ^ σ • g x` for every `σ ≥ σ₀`. -/
theorem IntegrableOn.rpow_smul_Ioc_of_le [NormedSpace ℝ E] {σ₀ σ : ℝ}
    (h : IntegrableOn (fun x => x ^ σ₀ • g x) (Ioc 0 1)) (hσ : σ₀ ≤ σ) :
    IntegrableOn (fun x => x ^ σ • g x) (Ioc 0 1) := by
  have hg := EpsilonEridani.aestronglyMeasurable_of_integrableOn_rpow_smul measurableSet_Ioc
    Ioc_subset_Ioi_self h
  refine Integrable.mono' h.norm ((measurable_id.pow_const σ).aestronglyMeasurable.smul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx.1 _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hx.1 _).le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hσ) (norm_nonneg _)

end MeasureTheory

namespace Asymptotics

/-- A bound to the right of `a` on a function passes to its extension by zero from `(a, b]`. -/
theorem IsBigO.indicator_Ioc_nhdsGT {E F : Type*} [Zero E] [Norm E] [Norm F] {a b : ℝ}
    {g : ℝ → E} {k : ℝ → F} (h : g =O[𝓝[>] a] k) (hab : a < b) :
    (Ioc a b).indicator g =O[𝓝[>] a] k :=
  (EpsilonEridani.indicator_Ioc_eventuallyEq_nhdsGT hab g).trans_isBigO h

end Asymptotics

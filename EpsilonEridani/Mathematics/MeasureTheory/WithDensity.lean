/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Measures with a density

A density `g` against `μ` defines a probability measure `μ.withDensity g` exactly when its lower
integral is `1` (`isProbabilityMeasure_withDensity_iff`). Mathlib has the finite-measure version
(`MeasureTheory.isFiniteMeasure_withDensity`) but not the normalised one.

A measure is σ-finite when it becomes σ-finite after weighting by a density that is nonzero almost
everywhere (`sigmaFinite_of_sigmaFinite_withDensity`). This is a converse of Mathlib's
`MeasureTheory.SigmaFinite.withDensity_of_ne_top`.

The signed measure `μ.withDensityᵥ f` of a non-integrable `f` is `0`
(`withDensityᵥ_eq_zero_of_not_integrable`); Mathlib states this only through the definition.

`exists_integrable_exp_mul_abs_of_subset_Icc` supplies the exponential moment hypothesis
for polynomial bases on bounded real intervals with constant weight `1`.

The reciprocal pushforward of an absolutely continuous real measure with a Lebesgue decomposition
has a density given by the reciprocal change of variables, using TauCeti's
`map_withDensity_abs_deriv_mul`. For a measure with a singular part,
`map_inv_decomposition_restrict` transports the singular and absolutely continuous parts
separately, and `rnDeriv_map_inv_restrict` gives the resulting density.
`quasiMeasurePreserving_inv_volume` shows that taking reciprocals preserves Lebesgue-null sets
under preimages.
For a measure concentrated on `[1, ∞)`, the formula restricts to `(0, 1]`.

The pushforward of a density `d (y, a)` on `ℝ × α` under a fibrewise rescaling `(y, a) ↦ c a * y`
is again given by a density, `map_mul_withDensity_prod`. This is the multiplicative convolution that
relates a density in a momentum fraction to a density in a fraction of that fraction.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The reciprocal pushforward of weighted Lebesgue measure has the original weight evaluated
at the reciprocal, multiplied by the inverse-square Jacobian. -/
theorem map_inv_volume_withDensity (f : ℝ → ℝ≥0∞) :
    (volume.withDensity f).map Inv.inv = volume.withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * f z⁻¹) := by
  have himage : (fun z : ℝ => z⁻¹) '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
    rw [inv_involutive.image_eq_preimage_symm]
    ext z
    simp
  -- Push the proposed density back to the original measure, then invert again.
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := f) (measurableSet_singleton (0 : ℝ)).compl
    (fun z hz => (hasDerivAt_inv (by simpa using hz : z ≠ 0)).hasDerivWithinAt)
    inv_injective.injOn
  rw [himage, restrict_compl_singleton] at hmap
  simpa only [← Measure.inv_def, Measure.inv_inv, abs_neg, abs_inv, abs_sq] using
    (congrArg (Measure.map (Inv.inv : ℝ → ℝ)) hmap).symm

/-- For an absolutely continuous real measure with a Lebesgue decomposition, the reciprocal
pushforward has density given by evaluating the original density at the reciprocal and weighting
by the inverse square. -/
theorem map_inv_eq_withDensity {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    (hac : ν ≪ volume) :
    ν.map (fun ω : ℝ => ω⁻¹) = volume.withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  convert map_inv_volume_withDensity (ν.rnDeriv volume) using 2
  exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm

/-- The reciprocal pushforward of Lebesgue measure has the inverse-square Jacobian. -/
theorem map_inv_volume_eq_withDensity :
    (volume : Measure ℝ).map Inv.inv =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal (z ^ 2)⁻¹) := by
  simpa only [Pi.one_apply, withDensity_one, mul_one] using
    map_inv_volume_withDensity (1 : ℝ → ℝ≥0∞)

/-- Taking reciprocals is quasi-measure-preserving for Lebesgue measure on `ℝ`. -/
theorem quasiMeasurePreserving_inv_volume :
    QuasiMeasurePreserving (fun ω : ℝ => ω⁻¹) volume volume :=
  Measure.quasiMeasurePreserving_of_map_eq_withDensity measurable_inv.aemeasurable
    map_inv_volume_eq_withDensity

/-- The singular component relative to restricted Lebesgue measure consists of the transported
singular part and the transported density outside the restriction set. The remaining density
is the reciprocal change-of-variables weight on the restriction set. -/
theorem map_inv_decomposition_restrict (ν : Measure ℝ)
    [ν.HaveLebesgueDecomposition volume] {s : Set ℝ} (hs : MeasurableSet s) :
    let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹
    let σ := (ν.singularPart volume).map (Inv.inv : ℝ → ℝ) +
      (volume.withDensity f).restrict sᶜ
    σ ⟂ₘ volume.restrict s ∧ ν.map Inv.inv = σ + (volume.restrict s).withDensity f := by
  dsimp only
  let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹
  let σ := (ν.singularPart volume).map (Inv.inv : ℝ → ℝ)
  change (σ + (volume.withDensity f).restrict sᶜ) ⟂ₘ volume.restrict s ∧
    ν.map Inv.inv = (σ + (volume.withDensity f).restrict sᶜ) + (volume.restrict s).withDensity f
  have hmap : ν.map Inv.inv = σ + volume.withDensity f := by
    conv_lhs => rw [ν.haveLebesgueDecomposition_add volume]
    rw [Measure.map_add _ _ measurable_inv, map_inv_volume_withDensity]
  have hac : (volume : Measure ℝ) ≪ (volume : Measure ℝ).map Inv.inv := by
    simpa only [← Measure.inv_def, Measure.inv_inv] using
      quasiMeasurePreserving_inv_volume.absolutelyContinuous.map measurable_inv
  have hσ : σ ⟂ₘ volume.restrict s :=
    ((MeasurableEquiv.inv ℝ).measurableEmbedding.mutuallySingular_map
      (ν.mutuallySingular_singularPart volume)).mono_ac Measure.AbsolutelyContinuous.rfl
      (Measure.restrict_le_self.absolutelyContinuous.trans hac)
  have hcompl : (volume.withDensity f).restrict sᶜ ⟂ₘ volume.restrict s :=
    ⟨s, hs, by simp [Measure.restrict_apply, hs], by simp [Measure.restrict_apply, hs]⟩
  refine ⟨hσ.add_left hcompl, ?_⟩
  rw [← restrict_withDensity hs, add_assoc, Measure.restrict_compl_add_restrict hs, hmap]

/-- The reciprocal pushforward of a decomposable measure remains decomposable relative to
Lebesgue measure restricted to any measurable set. -/
theorem haveLebesgueDecomposition_map_inv_restrict {ν : Measure ℝ}
    [ν.HaveLebesgueDecomposition volume] {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.map Inv.inv).HaveLebesgueDecomposition (volume.restrict s) := by
  obtain ⟨hσ, hmap⟩ := map_inv_decomposition_restrict ν hs
  exact ⟨⟨⟨_, _⟩, by fun_prop, hσ, hmap⟩⟩

/-- Almost everywhere for Lebesgue measure on a measurable set, the derivative of the reciprocal
pushforward is the original derivative evaluated at the reciprocal, weighted by the inverse square.
The original measure may have a singular part. -/
theorem rnDeriv_map_inv_restrict {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.map Inv.inv).rnDeriv (volume.restrict s) =ᵐ[volume.restrict s]
      fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹ := by
  obtain ⟨hσ, hmap⟩ := map_inv_decomposition_restrict ν hs
  exact (Measure.eq_rnDeriv (by fun_prop) hσ hmap).symm

/-- The reciprocal pushforward of a measure concentrated on `[1, ∞)` lies almost everywhere
in `(0, 1]`. -/
theorem ae_mem_Ioc_map_inv_of_ae_one_le {ν : Measure ℝ}
    (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ∀ᵐ z ∂ν.map (fun ω : ℝ => ω⁻¹), z ∈ Ioc (0 : ℝ) 1 :=
  (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioc).mpr <|
    hν.mono fun ω hω => one_le_inv_iff₀.mp (by simpa using hω : 1 ≤ (ω⁻¹)⁻¹)

/-- An absolutely continuous real measure concentrated on `[1, ∞)` pushes forward under
reciprocation to a measure absolutely continuous with respect to Lebesgue measure on `(0, 1]`. -/
theorem map_inv_absolutelyContinuous_restrict_Ioc {ν : Measure ℝ}
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map Inv.inv ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  have h := ((hac.map measurable_inv).trans
    quasiMeasurePreserving_inv_volume.absolutelyContinuous).restrict (Ioc (0 : ℝ) 1)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_one_le hν)] at h

/-- For an absolutely continuous measure with a Lebesgue decomposition concentrated on
`[1, ∞)`, the reciprocal pushforward has the reciprocal change-of-variables density on `(0, 1]`. -/
theorem map_inv_eq_withDensity_of_ae_one_le {ν : Measure ℝ} [ν.HaveLebesgueDecomposition volume]
    (hac : ν ≪ volume) (hν : ∀ᵐ ω ∂ν, 1 ≤ ω) :
    ν.map (fun ω : ℝ => ω⁻¹) = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * ν.rnDeriv volume z⁻¹) := by
  rw [← restrict_withDensity measurableSet_Ioc, ← map_inv_eq_withDensity hac,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_one_le hν)]

/-- The pushforward of a measure with density `d` on `ℝ × α` under the fibrewise rescaling
`(y, a) ↦ c a * y`, with `c a ≠ 0` almost everywhere, has the density
`x ↦ ∫⁻ a, |(c a)⁻¹| d (x / c a, a)`. -/
theorem map_mul_withDensity_prod [SFinite μ] {c : α → ℝ} (hc : Measurable c)
    (hc0 : ∀ᵐ a ∂μ, c a ≠ 0) {d : ℝ × α → ℝ≥0∞} (hd : Measurable d) :
    ((volume.prod μ).withDensity d).map (fun p => c p.2 * p.1) =
      volume.withDensity (fun x => ∫⁻ a, ENNReal.ofReal |(c a)⁻¹| * d (x / c a, a) ∂μ) := by
  have hm : Measurable fun p : ℝ × α => c p.2 * p.1 := by fun_prop
  ext B hB
  let F : ℝ → α → ℝ≥0∞ := fun x a => B.indicator (fun _ => ENNReal.ofReal |(c a)⁻¹| *
    d (x / c a, a)) x
  have hF : Measurable (Function.uncurry F) :=
    Measurable.indicator (f := fun p : ℝ × α => ENNReal.ofReal |(c p.2)⁻¹| * d (p.1 / c p.2, p.2))
      (s := Prod.fst ⁻¹' B) (by fun_prop) (measurable_fst hB)
  -- On each fibre, substitute `x = c a * y`.
  have hfibre : ∀ᵐ a ∂μ, ∫⁻ y, ((fun p : ℝ × α => c p.2 * p.1) ⁻¹' B).indicator d (y, a) =
      ∫⁻ x, F x a := by
    filter_upwards [hc0] with a ha
    calc
      _ = ∫⁻ y, B.indicator (fun x => d (x / c a, a)) (c a * y) :=
        lintegral_congr fun y => by
          by_cases hy : c a * y ∈ B <;> simp [hy, mul_div_cancel_left₀ _ ha]
      _ = ENNReal.ofReal |(c a)⁻¹| * ∫⁻ x, B.indicator (fun x => d (x / c a, a)) x := by
        simpa only [add_zero] using
          Measure.lintegral_comp_mul_add volume (B.indicator fun x => d (x / c a, a)) ha 0
      _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x => by simp [F, indicator]
  rw [Measure.map_apply hm hB, withDensity_apply _ (hm hB), withDensity_apply _ hB,
    ← lintegral_indicator (hm hB), lintegral_prod_symm' _ (hd.indicator (hm hB)),
    lintegral_congr_ae hfibre,
    lintegral_lintegral_swap (f := fun a x => F x a) (hF.comp measurable_swap).aemeasurable,
    ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ B <;> simp [F, hx]

/-- A density defines a probability measure exactly when its lower integral is `1`. -/
theorem isProbabilityMeasure_withDensity_iff {g : α → ℝ≥0∞} :
    IsProbabilityMeasure (μ.withDensity g) ↔ ∫⁻ x, g x ∂μ = 1 := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- A measure is σ-finite if weighting it by a density that is nonzero almost everywhere gives a
σ-finite measure. -/
theorem sigmaFinite_of_sigmaFinite_withDensity {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) [SigmaFinite (μ.withDensity w)] : SigmaFinite μ := by
  have hwtop : ∀ᵐ x ∂μ, w x ≠ ∞ :=
    ae_of_forall_lintegral_ne_top_ae_restrict (w := w) fun _ _ hs =>
      (ae_lt_top' hw.restrict hs).mono fun _ hx => hx.ne
  rw [← withDensity_inv_same₀ hw hw0 hwtop]
  exact SigmaFinite.withDensity_of_ne_top
    ((withDensity_absolutelyContinuous _ _).ae_le (hw0.mono fun _ hx => ENNReal.inv_ne_top.2 hx))

/-- The signed measure with a non-integrable density is `0`. -/
theorem withDensityᵥ_eq_zero_of_not_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → E} (hf : ¬Integrable f μ) : μ.withDensityᵥ f = 0 := by
  -- `Measure.withDensityᵥ` is a `dite` on integrability whose `else` branch is `0`.
  rw [Measure.withDensityᵥ]
  exact dite_eq_right hf

/-- Lebesgue measure restricted to a subset of a bounded interval, with constant density `1`,
has a finite exponential moment. -/
theorem exists_integrable_exp_mul_abs_of_subset_Icc {s : Set ℝ} {a b : ℝ} (hs : s ⊆ Set.Icc a b) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|))
      ((volume.restrict s).withDensity fun _ => ENNReal.ofReal 1) := by
  refine ⟨1, one_pos, ?_⟩
  rw [ENNReal.ofReal_one, ← Pi.one_def, withDensity_one]
  exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (1 * |x|)).integrableOn_Icc).mono_set hs

end EpsilonEridani

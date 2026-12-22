/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Subtype
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Polar coordinates in Lebesgue spaces

Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd` induces a linear isometric
equivalence between the ambient `Lᵖ` space and `Lᵖ` of the product of the unit sphere and
positive half-line with radial measure `r^(dim E - 1) dr`.
For `L²`, TauCeti's `weightL2Isometry` also
absorbs the radial density into the function, giving an isometry to the space with measure `dr`.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped ENNReal

namespace EpsilonEridani

local notation "R" => Set.Ioi (0 : ℝ)
local notation "dr" => (volume.comap ((↑) : R → ℝ))

section Polar

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "P" => μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))

variable (𝕜)

/-- Polar coordinates send a Cartesian function `f` to `(ω, r) ↦ f (r • ω)` isometrically
in `Lᵖ` of the sphere and positive half-line with the radial Haar density. -/
noncomputable def polarLpEquiv :
    Lp F p μ ≃ₗᵢ[𝕜] Lp F p P :=
  let hpres : MeasurePreserving (homeomorphUnitSphereProd E).toMeasurableEquiv
      (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) P :=
    μ.measurePreserving_homeomorphUnitSphereProd
  ((TauCeti.castLpₗᵢ (restrict_compl_singleton (μ := μ) (0 : E)).symm).trans
    (comapSubtypeEquivₗᵢ 𝕜 μ (measurableSet_singleton (0 : E)).compl)).trans
    (compMeasurePreservingₗᵢEquiv 𝕜
      (hpres.symm (homeomorphUnitSphereProd E).toMeasurableEquiv)
      hpres (by simp))

/-- The polar change of coordinates acts on representatives by evaluating at `r • ω`. -/
theorem coeFn_polarLpEquiv (f : Lp F p μ) :
    polarLpEquiv 𝕜 μ f =ᵐ[P]
      fun q : Metric.sphere (0 : E) 1 × R ↦ f (q.2.val • q.1.val) := by
  simp only [polarLpEquiv, LinearIsometryEquiv.trans_apply]
  refine (coeFn_compMeasurePreservingₗᵢEquiv _ _ _ _ _).trans ?_
  have hpolar : MeasurePreserving (homeomorphUnitSphereProd E).toMeasurableEquiv
      (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) P :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hpres := hpolar.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
  have h := hpres.quasiMeasurePreserving.ae_eq_comp
    (coeFn_comapSubtypeEquivₗᵢ (𝕜 := 𝕜) (measurableSet_singleton (0 : E)).compl
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (restrict_compl_singleton (μ := μ) (0 : E)).symm f))
  filter_upwards [h] with q hq
  simpa [Function.comp_def] using hq

/-- An almost-everywhere representative of a polar function gives a representative of its
inverse image by evaluation at the polar coordinates of nonzero points. -/
theorem coeFn_polarLpEquiv_symm_of_ae_eq (g : Lp F p P)
    {g' : Metric.sphere (0 : E) 1 × R → F} (hg : g =ᵐ[P] g') :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ ({0}ᶜ : Set E),
      (polarLpEquiv 𝕜 μ).symm g x = g' (homeomorphUnitSphereProd E ⟨x, hx⟩) := by
  -- Restrict only the almost-everywhere filter, leaving the measure of the Lp spaces intact.
  have hae : ae μ = ae (μ.restrict ({0}ᶜ : Set E)) :=
    congrArg ae (restrict_compl_singleton (μ := μ) (0 : E)).symm
  rw [hae, ae_restrict_iff_subtype (measurableSet_singleton (0 : E)).compl]
  have h := coeFn_polarLpEquiv 𝕜 μ ((polarLpEquiv 𝕜 μ).symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [μ.measurePreserving_homeomorphUnitSphereProd.quasiMeasurePreserving.ae_eq_comp
    (h.symm.trans hg)] with x hx hx'
  simpa [Function.comp_def, ← homeomorphUnitSphereProd_symm_apply_coe] using hx

/-- The inverse polar change of coordinates evaluates at the polar coordinates of a nonzero
point, almost everywhere in the ambient space. -/
theorem coeFn_polarLpEquiv_symm (g : Lp F p P) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ ({0}ᶜ : Set E),
      (polarLpEquiv 𝕜 μ).symm g x = g (homeomorphUnitSphereProd E ⟨x, hx⟩) :=
  coeFn_polarLpEquiv_symm_of_ae_eq 𝕜 μ g Filter.EventuallyEq.rfl

end Polar

section Weight

variable {F 𝕜 : Type*} [NormedAddCommGroup F] [NormedRing 𝕜] [NormedSpace ℝ F]
  [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [SMulCommClass ℝ 𝕜 F]

private theorem volumeIoiPow_eq_withDensity (n : ℕ) :
    Measure.volumeIoiPow n = (dr).withDensity (fun r : R ↦ ENNReal.ofReal (r.val ^ n)) :=
  rfl

private theorem ae_pos_radialWeight (n : ℕ) : ∀ᵐ r : R ∂dr, 0 < r.val ^ n :=
  ae_of_all _ fun r ↦ pow_pos r.property n

private theorem aemeasurable_radialWeight (n : ℕ) :
    AEMeasurable (fun r : R ↦ r.val ^ n) dr := by fun_prop

variable (𝕜)

/-- Multiplication by the square root of the radial density `r^n`, i.e. by `r^(n/2)`,
is an isometry from `L²(r^n dr)` onto `L²(dr)` on the positive half-line. -/
noncomputable def volumeIoiPowL2Equiv (n : ℕ) :
    Lp F 2 (Measure.volumeIoiPow n) ≃ₗᵢ[𝕜] Lp F 2 dr :=
  (TauCeti.castLpₗᵢ (volumeIoiPow_eq_withDensity n)).trans
    (TauCeti.weightL2Isometry 𝕜 dr (fun r : R ↦ r.val ^ n)
      (ae_pos_radialWeight n) (aemeasurable_radialWeight n))

/-- The radial isometry multiplies by the square root of the radial density. -/
theorem coeFn_volumeIoiPowL2Equiv (n : ℕ) (f : Lp F 2 (Measure.volumeIoiPow n)) :
    volumeIoiPowL2Equiv 𝕜 n f =ᵐ[dr] fun r : R ↦ √(r.val ^ n) • f r := by
  simp only [volumeIoiPowL2Equiv, LinearIsometryEquiv.trans_apply]
  simpa only [TauCeti.coeFn_castLpₗᵢ] using
    TauCeti.coeFn_weightL2Isometry 𝕜 dr (fun r : R ↦ r.val ^ n)
      (ae_pos_radialWeight n) (aemeasurable_radialWeight n)
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (volumeIoiPow_eq_withDensity n) f)

/-- The inverse radial isometry divides by the square root of the radial density. -/
theorem coeFn_volumeIoiPowL2Equiv_symm (n : ℕ) (f : Lp F 2 dr) :
    (volumeIoiPowL2Equiv 𝕜 n).symm f =ᵐ[Measure.volumeIoiPow n]
      fun r : R ↦ (√(r.val ^ n))⁻¹ • f r := by
  have hac : Measure.volumeIoiPow n ≪ dr := by
    rw [volumeIoiPow_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have h := (TauCeti.coeFn_weightL2Isometry_symm 𝕜 dr (fun r : R ↦ r.val ^ n)
    (ae_pos_radialWeight n) (aemeasurable_radialWeight n) f).filter_mono hac.ae_le
  filter_upwards [h] with r hr
  simpa only [volumeIoiPowL2Equiv, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ] using hr

end Weight

end EpsilonEridani

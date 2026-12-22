/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Function.Lp.Subtype
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar coordinates in Lebesgue spaces

Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd` induces a linear isometric
equivalence between the ambient `Lᵖ` space and `Lᵖ` of the product of the unit sphere and
positive half-line with radial measure `r^(dim E - 1) dr`.
For `L²`, TauCeti's `weightL2Isometry` also
absorbs the radial density into the function, giving an isometry to the space with measure `dr`.
On `L^∞`, TauCeti's `compQuasiMeasurePreservingTop` lifts an essentially bounded radial
profile to an ambient function that depends only on the radius.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped ENNReal

namespace EpsilonEridani

local notation "R" => Set.Ioi (0 : ℝ)
local notation "dr" => (volume.comap ((↑) : R → ℝ))

/-- Projection to the radial coordinate of a polar product measure is quasi-measure-preserving
with respect to Lebesgue measure on the positive half-line. -/
theorem quasiMeasurePreserving_snd_volumeIoiPow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (n : ℕ) :
    QuasiMeasurePreserving (Prod.snd : α × R → R) (ν.prod (Measure.volumeIoiPow n)) dr :=
  Measure.quasiMeasurePreserving_snd.mono_right (by
    rw [Measure.volumeIoiPow]
    exact withDensity_absolutelyContinuous _ _)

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

section RadialSymbol

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜]
  (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "radialPower" => (Module.finrank ℝ E - 1)
local notation "P" => μ.toSphere.prod (Measure.volumeIoiPow radialPower)

/-- The symbol on ambient space of a bounded central potential, with the radial
profile given as an essentially bounded function on the positive half-line. -/
noncomputable def radialSymbol : Lp 𝕜 ∞ dr →L[𝕜] Lp 𝕜 ∞ μ :=
  (polarLpEquiv 𝕜 μ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (compQuasiMeasurePreservingTop 𝕜
      (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower))

/-- Central symbols have essential supremum bounded by that of their radial profiles. -/
theorem norm_radialSymbol_le (a : Lp 𝕜 ∞ dr) :
    ‖radialSymbol μ a‖ ≤ ‖a‖ := by
  simpa [radialSymbol] using
    norm_compQuasiMeasurePreservingTop_le (𝕜 := 𝕜)
      (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower) a

/-- In polar coordinates the central symbol is the radial profile, independent of direction. -/
theorem coeFn_polarLpEquiv_radialSymbol (a : Lp 𝕜 ∞ dr) :
    polarLpEquiv 𝕜 μ (radialSymbol μ a) =ᵐ[P]
      fun q : Metric.sphere (0 : E) 1 × R ↦ a q.2 := by
  simpa [radialSymbol, Function.comp_def] using
    coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜)
      (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower) a

/-- At the ambient point corresponding to a polar coordinate pair, the central symbol is
the radial profile almost everywhere for the polar product measure. -/
theorem coeFn_radialSymbol_apply_smul (a : Lp 𝕜 ∞ dr) :
    ∀ᵐ q : Metric.sphere (0 : E) 1 × R ∂P,
      radialSymbol μ a (q.2.val • q.1.val) = a q.2 :=
  (coeFn_polarLpEquiv 𝕜 μ (radialSymbol μ a)).symm.trans
    (coeFn_polarLpEquiv_radialSymbol μ a)

/-- Away from the origin, the central symbol is evaluated at the positive radius. -/
theorem coeFn_radialSymbol (a : Lp 𝕜 ∞ dr) :
    ∀ᵐ x ∂μ, ∀ hx : x ≠ 0, radialSymbol μ a x = a ⟨‖x‖, norm_pos_iff.mpr hx⟩ := by
  have h := coeFn_polarLpEquiv_symm_of_ae_eq 𝕜 μ
    (polarLpEquiv 𝕜 μ (radialSymbol μ a)) (coeFn_polarLpEquiv_radialSymbol μ a)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  filter_upwards [h] with x hx hx'
  exact (hx (Set.mem_compl_singleton_iff.mpr hx')).trans
    (congrArg a (Subtype.ext (homeomorphUnitSphereProd_apply_snd_coe E _)))

/-- Lifting a radial symbol preserves conjugation. -/
@[simp]
theorem radialSymbol_star (a : Lp 𝕜 ∞ dr) :
    radialSymbol μ (star a) = star (radialSymbol μ a) := by
  apply (polarLpEquiv 𝕜 μ).injective
  apply Lp.ext
  filter_upwards [coeFn_polarLpEquiv_radialSymbol μ (star a),
    coeFn_polarLpEquiv 𝕜 μ (star (radialSymbol μ a)),
    coeFn_radialSymbol_apply_smul μ a,
    μ.ae_toSphere_prod_volumeIoiPow_of_ae (Lp.coeFn_star (radialSymbol μ a)),
    (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower).ae_eq_comp (Lp.coeFn_star a)]
    with q ha hs hb hd he
  simp only [Function.comp_apply, Pi.star_apply] at hd he
  rw [ha, hs, hd, hb, he]

/-- Lifting radial symbols preserves products. -/
@[simp]
theorem radialSymbol_mul (a b : Lp 𝕜 ∞ dr) :
    radialSymbol μ (a * b) = radialSymbol μ a * radialSymbol μ b := by
  apply (polarLpEquiv 𝕜 μ).injective
  apply Lp.ext
  filter_upwards [coeFn_polarLpEquiv_radialSymbol μ (a * b),
    coeFn_polarLpEquiv 𝕜 μ (radialSymbol μ a * radialSymbol μ b),
    coeFn_radialSymbol_apply_smul μ a, coeFn_radialSymbol_apply_smul μ b,
    μ.ae_toSphere_prod_volumeIoiPow_of_ae (Lp.coeFn_mul (radialSymbol μ a) (radialSymbol μ b)),
    (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower).ae_eq_comp (Lp.coeFn_mul a b)]
    with q hab hpolar ha hb hmul hrad
  simp only [Function.comp_apply, Pi.mul_apply] at hmul hrad
  rw [hab, hpolar, hmul, ha, hb, hrad]

/-- The constant unit radial profile lifts to the constant unit ambient symbol. -/
@[simp]
theorem radialSymbol_one : radialSymbol μ (1 : Lp 𝕜 ∞ dr) = 1 := by
  apply (polarLpEquiv 𝕜 μ).injective
  apply Lp.ext
  filter_upwards [coeFn_polarLpEquiv_radialSymbol μ (1 : Lp 𝕜 ∞ dr),
    coeFn_polarLpEquiv 𝕜 μ (1 : Lp 𝕜 ∞ μ),
    μ.ae_toSphere_prod_volumeIoiPow_of_ae (Lp.coeFn_one (E := 𝕜) (μ := μ)),
    (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower).ae_eq_comp
      (Lp.coeFn_one (E := 𝕜) (μ := dr))]
    with q ha hs hμ hdr
  simp only [Function.comp_apply, Pi.one_apply] at hμ hdr
  rw [ha, hs, hμ, hdr]

end RadialSymbol

section Weight

variable {F 𝕜 : Type*} [NormedAddCommGroup F] [NormedRing 𝕜] [NormedSpace ℝ F]
  [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [SMulCommClass ℝ 𝕜 F]

private theorem ae_pos_radialWeight (n : ℕ) : ∀ᵐ r : R ∂dr, 0 < r.val ^ n :=
  ae_of_all _ fun r ↦ pow_pos r.property n

private theorem aemeasurable_radialWeight (n : ℕ) :
    AEMeasurable (fun r : R ↦ r.val ^ n) dr := by fun_prop

variable (𝕜)

/-- Multiplication by the square root `√(r^n)` of the radial density is an isometry from
`L²(r^n dr)` onto `L²(dr)` on the positive half-line. -/
noncomputable def volumeIoiPowL2Equiv (n : ℕ) :
    Lp F 2 (Measure.volumeIoiPow n) ≃ₗᵢ[𝕜] Lp F 2 dr :=
  TauCeti.weightL2Isometry 𝕜 dr (fun r : R ↦ r.val ^ n)
    (ae_pos_radialWeight n) (aemeasurable_radialWeight n)

/-- The radial isometry multiplies by the square root of the radial density. -/
theorem coeFn_volumeIoiPowL2Equiv (n : ℕ) (f : Lp F 2 (Measure.volumeIoiPow n)) :
    volumeIoiPowL2Equiv 𝕜 n f =ᵐ[dr] fun r : R ↦ √(r.val ^ n) • f r :=
  TauCeti.coeFn_weightL2Isometry 𝕜 dr (fun r : R ↦ r.val ^ n)
    (ae_pos_radialWeight n) (aemeasurable_radialWeight n) f

/-- The inverse radial isometry divides by the square root of the radial density. -/
theorem coeFn_volumeIoiPowL2Equiv_symm (n : ℕ) (f : Lp F 2 dr) :
    (volumeIoiPowL2Equiv 𝕜 n).symm f =ᵐ[Measure.volumeIoiPow n]
      fun r : R ↦ (√(r.val ^ n))⁻¹ • f r := by
  have hac : Measure.volumeIoiPow n ≪ dr := by
    rw [Measure.volumeIoiPow]
    exact withDensity_absolutelyContinuous _ _
  exact (TauCeti.coeFn_weightL2Isometry_symm 𝕜 dr (fun r : R ↦ r.val ^ n)
    (ae_pos_radialWeight n) (aemeasurable_radialWeight n) f).filter_mono hac.ae_le

end Weight

end EpsilonEridani

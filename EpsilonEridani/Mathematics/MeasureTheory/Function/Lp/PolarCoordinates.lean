/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions
public import EpsilonEridani.Mathematics.MeasureTheory.Function.Lp.PrecompositionExtensions
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Subtype
public import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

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

section PolarAlgebra

variable {E A 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedField 𝕜]
  (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "P" => μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))

private theorem polarLpEquiv_apply_eq_compQuasiMeasurePreservingTop
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] (a : Lp A ∞ μ) :
    polarLpEquiv 𝕜 μ a =
      compQuasiMeasurePreservingTop 𝕜 μ.quasiMeasurePreserving_smul_toSphere_prod_volumeIoiPow a :=
  Lp.ext ((coeFn_polarLpEquiv 𝕜 μ a).trans
    (coeFn_compQuasiMeasurePreservingTop μ.quasiMeasurePreserving_smul_toSphere_prod_volumeIoiPow
      a).symm)

/-- The polar change of coordinates on `L∞` preserves the pointwise star operation. -/
@[simp]
theorem polarLpEquiv_star [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [StarAddMonoid A] [NormedStarGroup A] (a : Lp A ∞ μ) :
    polarLpEquiv 𝕜 μ (star a) = star (polarLpEquiv 𝕜 μ a) := by
  simp only [polarLpEquiv_apply_eq_compQuasiMeasurePreservingTop,
    compQuasiMeasurePreservingTop_star]

variable [NormedRing A] [NormedSpace 𝕜 A]

/-- The polar change of coordinates on `L∞` preserves pointwise products. -/
@[simp]
theorem polarLpEquiv_mul (a b : Lp A ∞ μ) :
    polarLpEquiv 𝕜 μ (a * b) = polarLpEquiv 𝕜 μ a * polarLpEquiv 𝕜 μ b := by
  simp only [polarLpEquiv_apply_eq_compQuasiMeasurePreservingTop, compQuasiMeasurePreservingTop_mul]

/-- The polar change of coordinates on `L∞` preserves the constant unit function. -/
@[simp]
theorem polarLpEquiv_one : polarLpEquiv 𝕜 μ (1 : Lp A ∞ μ) = 1 := by
  simp only [polarLpEquiv_apply_eq_compQuasiMeasurePreservingTop, compQuasiMeasurePreservingTop_one]

end PolarAlgebra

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
      (μ.toSphere.quasiMeasurePreserving_snd_volumeIoiPow radialPower))

/-- Central symbols have the same essential supremum as their radial profiles. -/
@[simp]
theorem norm_radialSymbol (a : Lp 𝕜 ∞ dr) : ‖radialSymbol μ a‖ = ‖a‖ := by
  have hν : dr ≪ (P).map Prod.snd := by
    rw [Measure.map_snd_prod]
    refine Measure.AbsolutelyContinuous.smul_right ?_ (Measure.measure_univ_ne_zero.mpr
      μ.toSphere_ne_zero)
    rw [Measure.volumeIoiPow]
    exact absolutelyContinuous_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun r : R ↦ pow_pos r.property _)
  simpa [radialSymbol] using
    norm_compQuasiMeasurePreservingTop_of_absolutelyContinuous
      (𝕜 := 𝕜) (μ.toSphere.quasiMeasurePreserving_snd_volumeIoiPow radialPower) hν a

/-- The ambient central symbol uniquely determines its radial profile. -/
theorem radialSymbol_injective : Function.Injective (radialSymbol (𝕜 := 𝕜) μ) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_radialSymbol μ)).injective

/-- The polar change of coordinates of the central lift is the pullback along the radial
projection. -/
@[simp]
theorem polarLpEquiv_radialSymbol (a : Lp 𝕜 ∞ dr) :
    polarLpEquiv 𝕜 μ (radialSymbol μ a) =
      compQuasiMeasurePreservingTop 𝕜
        (μ.toSphere.quasiMeasurePreserving_snd_volumeIoiPow radialPower) a := by
  simp [radialSymbol]

/-- In polar coordinates the central symbol is the radial profile, independent of direction. -/
theorem coeFn_polarLpEquiv_radialSymbol (a : Lp 𝕜 ∞ dr) :
    polarLpEquiv 𝕜 μ (radialSymbol μ a) =ᵐ[P]
      fun q : Metric.sphere (0 : E) 1 × R ↦ a q.2 := by
  simpa [polarLpEquiv_radialSymbol, Function.comp_def] using
    coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜)
      (μ.toSphere.quasiMeasurePreserving_snd_volumeIoiPow radialPower) a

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

/-- A representative of a bounded radial profile on positive radii gives a representative of its
central lift by evaluating it at the norm. The value at the origin is irrelevant
almost everywhere. -/
theorem coeFn_radialSymbol_of_ae_eq (a : Lp 𝕜 ∞ dr) {f : ℝ → 𝕜}
    (hf : a =ᵐ[dr] fun r : R ↦ f r) :
    radialSymbol μ a =ᵐ[μ] fun x ↦ f ‖x‖ := by
  have hp := (coeFn_polarLpEquiv_radialSymbol μ a).trans
    ((μ.toSphere.quasiMeasurePreserving_snd_volumeIoiPow radialPower).ae_eq_comp hf)
  have h := coeFn_polarLpEquiv_symm_of_ae_eq 𝕜 μ
    (polarLpEquiv 𝕜 μ (radialSymbol μ a)) hp
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  filter_upwards [h, μ.ae_ne (0 : E)] with x hx hne
  simpa only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe] using
    hx (Set.mem_compl_singleton_iff.mpr hne)

/-- A symbol that agrees almost everywhere away from the origin with a radial profile is
its central lift. -/
theorem eq_radialSymbol_of_ae (g : Lp 𝕜 ∞ μ) (a : Lp 𝕜 ∞ dr)
    (h : ∀ᵐ x ∂μ, ∀ hx : x ≠ 0, g x = a ⟨‖x‖, norm_pos_iff.mpr hx⟩) :
    g = radialSymbol μ a := by
  apply Lp.ext
  filter_upwards [h, coeFn_radialSymbol μ a, μ.ae_ne (0 : E)] with x hx ha hne
  exact (hx hne).trans (ha hne).symm

/-- Lifting a radial symbol preserves conjugation. -/
@[simp]
theorem radialSymbol_star (a : Lp 𝕜 ∞ dr) :
    radialSymbol μ (star a) = star (radialSymbol μ a) :=
  (polarLpEquiv 𝕜 μ).injective (by simp)

/-- Lifting radial symbols preserves products. -/
@[simp]
theorem radialSymbol_mul (a b : Lp 𝕜 ∞ dr) :
    radialSymbol μ (a * b) = radialSymbol μ a * radialSymbol μ b :=
  (polarLpEquiv 𝕜 μ).injective (by simp)

/-- The constant unit radial profile lifts to the constant unit ambient symbol. -/
@[simp]
theorem radialSymbol_one : radialSymbol μ (1 : Lp 𝕜 ∞ dr) = 1 :=
  (polarLpEquiv 𝕜 μ).injective (by simp)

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

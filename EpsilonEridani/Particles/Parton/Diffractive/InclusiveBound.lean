/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator

/-!
# The inclusive bound for diffractive parton densities

In the final-state sum, a target tag keeps only the squared matrix elements of the selected
states. After mapping the diffractive spectrum to the inclusive fraction `x = ξ β`, its
contribution and the spectrum of the unselected states sum to the inclusive spectrum on `(0, 1]`.
The complementary contribution is a nonnegative measure even if the unselected states have
no target-like system.

If the inclusive spectrum on `(0, 1]` is σ-finite, this bounds
`∫ D(x / ξ, ξ, t) dξ dt / ξ` by the inclusive quark density for almost every `x`.
The densities describe the absolutely continuous parts of the spectra in the physical scheme.
The factor `1 / ξ` is the Jacobian for converting a density in `β` to a density in `x`.

The restricted final-state construction follows Berera and Soper,
*Phys. Rev. D* **53** (1996) 6162, as formalized in `Diffractive.Correlator`.
-/

public section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory Lorentz.Vector Set PDF
open scoped ENNReal InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  {P n : Lorentz.Vector} {maxSqMass : ℝ} {μ : Measure Ω}
  {p : Ω → Lorentz.Vector} {a : Ω → E} {T : TargetSelection P maxSqMass μ p}

/-- On `0 < x ≤ 1`, the inclusive quark spectrum is the sum of the diffractive contribution
at `x = ξ β` and the spectrum of the final states outside the target selection. -/
theorem map_restrict_diffractiveSpectrum_add_map_restrict_compl
    (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map (fun q => q.2.1 * q.1) +
      (((finalStateMeasure μ a).restrict T.statesᶜ).map
        fun ω => lightConeFractionLost P n (p ω)).restrict (Ioc 0 1) =
      (partonSpectrum P n μ p a).restrict (Ioc 0 1) := by
  have hx' := hx.mono_ac (finalStateMeasure_absolutelyContinuous μ a)
  rw [map_restrict_diffractiveSpectrum hn hP hv hx.restrict, ← Measure.restrict_add,
    ← AEMeasurable.map_add₀ hx'.restrict hx'.restrict,
    Measure.restrict_add_restrict_compl T.measurableSet_states, partonSpectrum_def]

/-- At the same inclusive fraction `x = ξ β`, the target-tagged quark spectrum is dominated
by the inclusive quark spectrum. -/
theorem map_restrict_diffractiveSpectrum_le_restrict_partonSpectrum
    (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map (fun q => q.2.1 * q.1) ≤
      (partonSpectrum P n μ p a).restrict (Ioc 0 1) :=
  (Measure.le_add_right le_rfl).trans_eq
    (map_restrict_diffractiveSpectrum_add_map_restrict_compl hn hP hv hx)

private theorem withDensity_ofReal_realDensityOn_eq_rnDeriv
    {α : Type*} [MeasurableSpace α] {ν ρ : Measure α} [SigmaFinite ρ]
    {s : Set α} (hs : MeasurableSet s) [SigmaFinite (ν.restrict s)] :
    ρ.withDensity (fun x => ENNReal.ofReal (ν.realDensityOn ρ s x)) =
      ρ.withDensity ((ν.restrict s).rnDeriv ρ) := by
  have h := (ν.restrict s).rnDeriv_restrict ρ hs
  rw [Measure.restrict_restrict hs, inter_self] at h
  apply withDensity_congr_ae
  filter_upwards [h, (ν.restrict s).rnDeriv_lt_top ρ] with x hx hfin
  by_cases hxs : x ∈ s
  · simp [Measure.realDensityOn_def, hxs, hfin.ne]
  · simpa [Measure.realDensityOn_def, hxs] using hx.symm

/-- **The inclusive bound in the physical scheme.** If the inclusive spectrum on `(0, 1]` is
σ-finite, then for almost every inclusive fraction `x` the diffractive density at `β = x / ξ`,
weighted by `1 / ξ`, is integrable in `(ξ, t)` and its integral is at most the inclusive quark
density. Both densities describe the absolutely continuous parts of their spectra. -/
theorem ae_integrable_and_integral_diffractiveDensity_le_quarkDensity
    (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      (μ.restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) μ)
    [SigmaFinite ((partonSpectrum P n μ p a).restrict (Ioc 0 1))] :
    ∀ᵐ x, Integrable (fun q : ℝ × ℝ => q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) ∧
      (∫ q : ℝ × ℝ, q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) ≤
        quarkDensity P n μ p a x := by
  let inclusive := (partonSpectrum P n μ p a).restrict (Ioc 0 1)
  let marginal := fun x => ∫⁻ q : ℝ × ℝ,
    ENNReal.ofReal (q.1⁻¹ * diffractiveDensity n a T (x / q.1, q))
  have hmap : Measurable (fun q : ℝ × ℝ × ℝ => q.2.1 * q.1) := by fun_prop
  have hle := map_restrict_diffractiveSpectrum_le_restrict_partonSpectrum (a := a) hn hP hv hx
  have : SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion) :=
    SigmaFinite.of_map _ hmap.aemeasurable (Measure.sigmaFinite_of_le _ hle)
  have hleMarginal : volume.withDensity marginal ≤ inclusive := by
    rw [← map_withDensity_diffractiveDensity, diffractiveDensity_def,
      withDensity_ofReal_realDensityOn_eq_rnDeriv measurableSet_diffractiveRegion]
    exact (Measure.map_mono (Measure.withDensity_rnDeriv_le _ _) hmap).trans hle
  -- Restrict domination to the complement of the inclusive singular part's null support.
  obtain ⟨s, _, hsing, hnull⟩ := inclusive.mutuallySingular_singularPart volume
  have hmarginal : (volume.withDensity marginal).restrict s = volume.withDensity marginal :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (withDensity_absolutelyContinuous volume marginal hnull))
  have hleDensity := Measure.restrict_mono_measure hleMarginal s
  rw [hmarginal, ← inclusive.singularPart_add_rnDeriv volume, Measure.restrict_add,
    Measure.restrict_eq_zero.mpr hsing, zero_add] at hleDensity
  have hMarginal : ∀ᵐ x, marginal x ≤ ENNReal.ofReal (quarkDensity P n μ p a x) := by
    have hle' : volume.withDensity marginal ≤
        volume.withDensity (fun x => ENNReal.ofReal (quarkDensity P n μ p a x)) := by
      rw [quarkDensity_def, withDensity_ofReal_realDensityOn_eq_rnDeriv measurableSet_Ioc]
      exact hleDensity.trans Measure.restrict_le_self
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measurable.lintegral_prod_right' (f := fun r : ℝ × ℝ × ℝ => ENNReal.ofReal
        (r.2.1⁻¹ * diffractiveDensity n a T (r.1 / r.2.1, r.2))) (by fun_prop)) ?_
    intro s hs _
    simpa only [withDensity_apply _ hs] using hle' s
  filter_upwards [hMarginal] with x hxle
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ => q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) := by fun_prop
  have hnonneg : ∀ᵐ q : ℝ × ℝ, 0 ≤ q.1⁻¹ * diffractiveDensity n a T (x / q.1, q) :=
    Filter.Eventually.of_forall (inv_mul_diffractiveDensity_nonneg n a T x)
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxle),
    (integral_eq_lintegral_of_nonneg_ae hnonneg hmeas).trans_le
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hxle).trans_eq
        (ENNReal.toReal_ofReal (quarkDensity_nonneg P n μ p a x)))⟩

end EpsilonEridani.Particles.Parton.Diffractive

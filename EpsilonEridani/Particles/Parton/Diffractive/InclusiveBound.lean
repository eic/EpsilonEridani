/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity

/-!
# The inclusive bound for diffractive parton densities

In the shared parton-model final-state sum, a target tag keeps only the squared matrix elements
of the selected states. With a future-directed causal vector `n` satisfying `P · n > 0`,
the tagged contribution at `x = ξ β` and the unselected contribution sum to the inclusive
spectrum on `(0, 1]`.

For domination it suffices to map the physical diffractive region to `x = ξ β ∈ (0, 1]`.
The two maps must be almost everywhere measurable for the amplitude-weighted measures on the
selected and inclusive final states, respectively. If the inclusive spectrum on `(0, 1]` is also
σ-finite, the resulting parton-model bound controls `∫ D(x / ξ, ξ, t) dξ dt / ξ` by the inclusive
quark density for almost every `x`. Both densities describe the absolutely continuous parts of
their spectra in the physical scheme. The factor `1 / ξ` converts a density in `β` to one in `x`.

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
theorem map_restrict_diffractiveSpectrum_add_restrict_map_restrict_compl
    (hn : causallyFollows 0 n) (hP : 0 < ⟪P, n⟫ₘ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ a).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) (finalStateMeasure μ a)) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map (fun q => q.2.1 * q.1) +
      (((finalStateMeasure μ a).restrict T.statesᶜ).map
        fun ω => lightConeFractionLost P n (p ω)).restrict (Ioc 0 1) =
      (partonSpectrum P n μ p a).restrict (Ioc 0 1) := by
  have hadd := congrArg
    (fun m : Measure Ω => (m.map fun ω => lightConeFractionLost P n (p ω)).restrict (Ioc 0 1))
    (Measure.restrict_add_restrict_compl (μ := finalStateMeasure μ a) T.measurableSet_states)
  simpa only [map_restrict_diffractiveSpectrum hn hP hv hx.restrict, partonSpectrum_def,
    AEMeasurable.map_add₀ hx.restrict hx.restrict, Measure.restrict_add] using hadd

/-- The physical-region diffractive spectrum pushed forward to `x = ξ β` is dominated by
the inclusive quark spectrum restricted to `(0, 1]`. -/
theorem map_restrict_diffractiveSpectrum_le_restrict_partonSpectrum
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ a).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) (finalStateMeasure μ a)) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map (fun q => q.2.1 * q.1) ≤
      (partonSpectrum P n μ p a).restrict (Ioc 0 1) := by
  rw [map_restrict_diffractiveSpectrum_eq_map_restrict_preimage hv, partonSpectrum_def,
    Measure.restrict_map_of_aemeasurable hx measurableSet_Ioc]
  apply Measure.map_mono_of_aemeasurable _ hx.restrict
  refine Measure.restrict_mono ?_ Measure.restrict_le_self
  intro ω hω
  simp only [mem_preimage, diffractiveVariables_def] at hω
  have h := (div_mem_diffractiveRegion_iff (mem_diffractiveRegion_iff.1 hω).2.1.1 _).1 hω
  exact ⟨h.1, h.2.1.trans h.2.2.1⟩

/-- **The parton-model inclusive bound in the physical scheme.** For the shared final-state
construction, assume almost-everywhere measurability of the diffractive and inclusive kinematic
maps with respect to the corresponding amplitude-weighted measures, and σ-finiteness of the
inclusive spectrum on `(0, 1]`. For Lebesgue-almost every `x`, the diffractive density at
`β = x / ξ` weighted by `1 / ξ` is integrable in `(ξ, t)`, with integral at most the inclusive
quark density. Both densities describe the absolutely continuous parts of their spectra.
The comparison uses `Measure.rnDeriv_le_rnDeriv_of_le` from
`TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv`. -/
theorem ae_integrable_and_integral_diffractiveDensity_le_quarkDensity
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ a).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) (finalStateMeasure μ a))
    [SigmaFinite ((partonSpectrum P n μ p a).restrict (Ioc 0 1))] :
    ∀ᵐ x, Integrable (fun q : ℝ × ℝ => q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) ∧
      (∫ q : ℝ × ℝ, q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) ≤
        quarkDensity P n μ p a x := by
  have hmap : Measurable (fun q : ℝ × ℝ × ℝ => q.2.1 * q.1) := by fun_prop
  have hle := map_restrict_diffractiveSpectrum_le_restrict_partonSpectrum hv hx
  have : SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion) :=
    SigmaFinite.of_map _ hmap.aemeasurable (Measure.sigmaFinite_of_le _ hle)
  have hleMarginal : volume.withDensity (diffractiveDensityMarginal n a T) ≤
      (partonSpectrum P n μ p a).restrict (Ioc 0 1) := by
    rw [← map_withDensity_diffractiveDensity, diffractiveDensity_def,
      withDensity_ofReal_realDensityOn_eq_withDensity_rnDeriv measurableSet_diffractiveRegion]
    exact (Measure.map_mono (Measure.withDensity_rnDeriv_le _ _) hmap).trans hle
  have hMarginal : ∀ᵐ x, diffractiveDensityMarginal n a T x ≤
      ENNReal.ofReal (quarkDensity P n μ p a x) := calc
    diffractiveDensityMarginal n a T
      =ᵐ[volume] (volume.withDensity (diffractiveDensityMarginal n a T)).rnDeriv volume :=
        (Measure.rnDeriv_withDensity volume measurable_diffractiveDensityMarginal).symm
    _ ≤ᵐ[volume] ((partonSpectrum P n μ p a).restrict (Ioc 0 1)).rnDeriv volume :=
        Measure.rnDeriv_le_rnDeriv_of_le hleMarginal
    _ =ᵐ[volume] (fun x => ENNReal.ofReal (quarkDensity P n μ p a x)) := by
      rw [quarkDensity_def]
      exact (ofReal_realDensityOn_ae_eq_rnDeriv measurableSet_Ioc).symm
  filter_upwards [hMarginal] with x hxle
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ => q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) := by fun_prop
  have hnonneg : ∀ᵐ q : ℝ × ℝ, 0 ≤ q.1⁻¹ * diffractiveDensity n a T (x / q.1, q) :=
    Filter.Eventually.of_forall (inv_mul_diffractiveDensity_nonneg n a T x)
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxle
  rw [diffractiveDensityMarginal_def] at hne
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).1 hne,
    (integral_inv_mul_diffractiveDensity_eq_toReal_diffractiveDensityMarginal x).trans_le
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hxle).trans_eq
        (ENNReal.toReal_ofReal (quarkDensity_nonneg P n μ p a x)))⟩

namespace DiffractivePartonDistributions

/-- The parton-model inclusive bound for any version of the physical-scheme distributions
constructed by `ofFinalStates`. For each fixed version, flavour and scale, both integrability
and the integral over `(ξ, t)` agree with the canonical density for almost every `x`. -/
theorem ae_integrable_and_integral_ofFinalStates_physical_le_quarkDensity
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]
    {A : Flavor → ℝ → Ω → E} (D : DiffractiveDensityVersion n T A) (f : Flavor) (μ2 : ℝ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ (A f μ2)).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω))
      (finalStateMeasure μ (A f μ2)))
    [SigmaFinite ((partonSpectrum P n μ p (A f μ2)).restrict (Ioc 0 1))] :
    let F := ofFinalStates D (.physical Flavor) D.slice_mem_domain_physical
    ∀ᵐ x, Integrable (fun q : ℝ × ℝ => q.1⁻¹ * F.val f (x / q.1) μ2 q.1 q.2) ∧
      (∫ q : ℝ × ℝ, q.1⁻¹ * F.val f (x / q.1) μ2 q.1 q.2) ≤
        quarkDensity P n μ p (A f μ2) x := by
  simp only [val_ofFinalStates_physical]
  have hξ : ∀ᵐ q : ℝ × ℝ, q.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  have hprod := D.ae_eq f μ2
  rw [Measure.volume_eq_prod] at hprod
  have hscaled := (quasiMeasurePreserving_div_prod measurable_fst hξ).ae_eq_comp hprod
  filter_upwards [ae_integrable_and_integral_diffractiveDensity_le_quarkDensity hv hx,
    Measure.ae_ae_of_ae_prod hscaled] with x hx hxeq
  have heq : (fun q : ℝ × ℝ => q.1⁻¹ * D.val f μ2 (x / q.1, q)) =ᵐ[volume]
      (fun q : ℝ × ℝ => q.1⁻¹ * diffractiveDensity n (A f μ2) T (x / q.1, q)) := by
    filter_upwards [hxeq] with q hq
    exact congrArg (q.1⁻¹ * ·) hq
  exact ⟨hx.1.congr heq.symm, (integral_congr_ae heq).trans_le hx.2⟩

end DiffractivePartonDistributions

end EpsilonEridani.Particles.Parton.Diffractive

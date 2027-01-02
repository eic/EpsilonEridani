/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
import EpsilonEridani.Mathematics.MeasureTheory.Measure.ProdExtensions
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The inclusive bound for diffractive parton densities

In the shared parton-model final-state sum, a target tag keeps only the squared matrix elements
of the selected states. The map `diffractiveVariables` must be almost everywhere measurable for
the amplitude-weighted measure on the selected states, and `lightConeFractionLost` for the full
weighted measure. Under these hypotheses, with a future-directed causal vector `n` satisfying
`P · n > 0`, the tagged contribution at `x = ξ β` and the unselected contribution sum to the
inclusive spectrum on `(0, 1]`.

Under the same measurability hypotheses, mapping the physical diffractive region to
`x = ξ β ∈ (0, 1]` gives a measure dominated by the inclusive spectrum on `(0, 1]`.
If the inclusive spectrum restricted to `(0, 1]` admits a Lebesgue decomposition with an almost
everywhere finite density, the parton-model bound controls `∫ D(x / ξ, ξ, t) dξ dt / ξ` by the
inclusive quark density for almost every `x`. Both densities are the real Radon–Nikodym densities
of the spectra restricted to their physical regions, extended by zero outside those regions.
The factor `1 / ξ` converts a density in `β` to one in `x`. The density bound can omit tagged
mass, including any component singular with respect to Lebesgue measure in `(β, ξ, t)`.
If the diffractive spectrum restricted to `diffractiveRegion` is σ-finite and absolutely
continuous with respect to Lebesgue measure, the marginal represents the full tagged
pushforward from that region.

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
at `x = ξ β` and the spectrum of the final states outside the target selection. Assume `n` is
future-directed causal and `P · n > 0`. The diffractive kinematic map must be almost everywhere
measurable for the amplitude-weighted measure on the selected states, and the missing-fraction
map for the full weighted measure. -/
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
the inclusive quark spectrum restricted to `(0, 1]`. The diffractive kinematic map must be
almost everywhere measurable for the amplitude-weighted measure on the selected states, and
the missing-fraction map for the full weighted measure. -/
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
  exact mem_Ioc_of_div_mem_diffractiveRegion hω

/-- For the shared parton-model final-state construction in the physical scheme, the
Jacobian-weighted extended diffractive marginal is bounded by the embedded inclusive quark density
Lebesgue-almost everywhere. The diffractive kinematic map must be almost everywhere measurable for
the amplitude-weighted measure on the selected states, and the missing-fraction map for the full
weighted measure. The inclusive spectrum restricted to `(0, 1]` must admit a Lebesgue decomposition
with respect to Lebesgue measure, with an almost everywhere finite Radon–Nikodym derivative. -/
theorem ae_diffractiveDensityMarginal_le_ofReal_quarkDensity
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ a).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) (finalStateMeasure μ a))
    [((partonSpectrum P n μ p a).restrict (Ioc 0 1)).HaveLebesgueDecomposition volume]
    (hfin : ∀ᵐ x, ((partonSpectrum P n μ p a).restrict (Ioc 0 1)).rnDeriv volume x < ∞) :
    ∀ᵐ x, diffractiveDensityMarginal n a T x ≤ ENNReal.ofReal (quarkDensity P n μ p a x) := by
  let I := (partonSpectrum P n μ p a).restrict (Ioc 0 1)
  have htag : volume.withDensity (fun q => ENNReal.ofReal (diffractiveDensity n a T q)) ≤
      (diffractiveSpectrum n a T).restrict diffractiveRegion := by
    rw [diffractiveDensity_def]
    exact Measure.withDensity_ofReal_realDensityOn_le
  have hleMarginal : volume.withDensity (diffractiveDensityMarginal n a T) ≤ I := by
    rw [← map_withDensity_diffractiveDensity]
    exact (Measure.map_mono htag (by fun_prop)).trans
      (map_restrict_diffractiveSpectrum_le_restrict_partonSpectrum hv hx)
  have hleAC := Measure.le_withDensity_rnDeriv_of_le_of_absolutelyContinuous hleMarginal
    (withDensity_absolutelyContinuous volume (diffractiveDensityMarginal n a T))
  -- Compare the densities using `withDensity_le_withDensity_iff` from TauCeti.
  calc
    diffractiveDensityMarginal n a T ≤ᵐ[volume] I.rnDeriv volume :=
      (withDensity_le_withDensity_iff
        measurable_diffractiveDensityMarginal.aestronglyMeasurable.aefinStronglyMeasurable).mp hleAC
    _ =ᵐ[volume] (fun x => ENNReal.ofReal (quarkDensity P n μ p a x)) := by
      rw [quarkDensity_def]
      exact (Measure.ofReal_realDensityOn_ae_eq_rnDeriv
        measurableSet_Ioc.nullMeasurableSet hfin).symm

/-- **The parton-model inclusive bound in the physical scheme.** Under the kinematic measurability,
inclusive Lebesgue decomposition, and almost-everywhere finiteness hypotheses of
`ae_diffractiveDensityMarginal_le_ofReal_quarkDensity`, take any real density `d` that agrees
Lebesgue-almost everywhere with `diffractiveDensity n a T`. For Lebesgue-almost every `x`, `d`
evaluated at `β = x / ξ` and weighted by `1 / ξ` is integrable in `(ξ, t)`, with integral at most
the inclusive quark density. -/
theorem ae_integrable_and_integral_diffractiveDensity_le_quarkDensity
    (d : ℝ × ℝ × ℝ → ℝ) (hd : d =ᵐ[volume] diffractiveDensity n a T)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ a).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω)) (finalStateMeasure μ a))
    [((partonSpectrum P n μ p a).restrict (Ioc 0 1)).HaveLebesgueDecomposition volume]
    (hfin : ∀ᵐ x, ((partonSpectrum P n μ p a).restrict (Ioc 0 1)).rnDeriv volume x < ∞) :
    ∀ᵐ x, Integrable (fun q : ℝ × ℝ => q.1⁻¹ * d (x / q.1, q)) ∧
      (∫ q : ℝ × ℝ, q.1⁻¹ * d (x / q.1, q)) ≤ quarkDensity P n μ p a x := by
  rw [Measure.volume_eq_prod] at hd
  have hscaled := ae_ae_eq_comp_div_prod measurable_fst.aemeasurable
    (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))) hd
  filter_upwards [ae_diffractiveDensityMarginal_le_ofReal_quarkDensity hv hx hfin,
    hscaled] with x hxle heq
  rw [← Measure.volume_eq_prod] at heq
  have hweighted : (fun q : ℝ × ℝ => q.1⁻¹ * d (x / q.1, q)) =ᵐ[volume]
      (fun q => q.1⁻¹ * diffractiveDensity n a T (x / q.1, q)) :=
    heq.mono fun q hq => congrArg (q.1⁻¹ * ·) hq
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxle
  refine ⟨((integrable_inv_mul_diffractiveDensity_iff x).2 hfinite).congr hweighted.symm, ?_⟩
  rw [integral_congr_ae hweighted,
    integral_inv_mul_diffractiveDensity_eq_toReal_diffractiveDensityMarginal]
  simpa only [ENNReal.toReal_ofReal (quarkDensity_nonneg P n μ p a x)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hxle

namespace DiffractivePartonDistributions

/-- The parton-model inclusive bound for any version of the physical-scheme distributions
constructed by `ofFinalStates`. For the chosen flavour and scale, assume the kinematic
measurability and inclusive Lebesgue decomposition hypotheses of
`ae_diffractiveDensityMarginal_le_ofReal_quarkDensity`, including an almost everywhere finite
inclusive Radon–Nikodym derivative. Then the Jacobian-weighted density is integrable over
`(ξ, t)` with integral at most the inclusive quark density for Lebesgue-almost every `x`. -/
theorem ae_integrable_and_integral_ofFinalStates_physical_le_quarkDensity
    {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]
    {A : Flavor → ℝ → Ω → E} (D : DiffractiveDensityVersion n T A) (f : Flavor) (μ2 : ℝ)
    (hv : AEMeasurable (fun ω => diffractiveVariables P n (T.momentum ω) (p ω))
      ((finalStateMeasure μ (A f μ2)).restrict T.states))
    (hx : AEMeasurable (fun ω => lightConeFractionLost P n (p ω))
      (finalStateMeasure μ (A f μ2)))
    [((partonSpectrum P n μ p (A f μ2)).restrict (Ioc 0 1)).HaveLebesgueDecomposition volume]
    (hfin : ∀ᵐ x, ((partonSpectrum P n μ p (A f μ2)).restrict (Ioc 0 1)).rnDeriv volume x < ∞) :
    let F := ofFinalStates D (.physical Flavor) D.slice_mem_domain_physical
    ∀ᵐ x, Integrable (fun q : ℝ × ℝ => q.1⁻¹ * F.val f (x / q.1) μ2 q.1 q.2) ∧
      (∫ q : ℝ × ℝ, q.1⁻¹ * F.val f (x / q.1) μ2 q.1 q.2) ≤
        quarkDensity P n μ p (A f μ2) x := by
  simp only [val_ofFinalStates_physical]
  exact ae_integrable_and_integral_diffractiveDensity_le_quarkDensity
    (D.val f μ2) (D.ae_eq f μ2) hv hx hfin

end DiffractivePartonDistributions

end EpsilonEridani.Particles.Parton.Diffractive

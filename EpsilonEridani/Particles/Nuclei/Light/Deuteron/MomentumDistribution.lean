/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.FinalStateMeasure
public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.OrbitalSpin
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import EpsilonEridani.Mathematics.Analysis.Fourier.LpSpaceExtensions
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The momentum distribution of the nucleons in the deuteron

The deuteron wave function `ψ_χ(r)` of the relative position `r` of the two nucleons, with
polarisation `χ` in the spin triplet, is square integrable on `ℝ³` with norm `‖χ‖`. Its Fourier
transform `ψ̂_χ` (`DeuteronWave.momentumWave`) is the wave function in the relative momentum. The
Fourier transform on `L²` is Mathlib's, with the kernel `exp (-2 π i ⟪r, ξ⟫)`, so the relative
momentum at the frequency `ξ` is `k = 2 π ξ`, in units with `ħ = c = 1`: when `r` is measured in
the inverse of a mass unit, `k` is measured in that unit.

The *momentum distribution* `DeuteronWave.momentumDistribution ψ χ` is the law of `k`: the measure
`‖ψ̂_χ(ξ)‖² dξ`, summed over the nucleon spins, carried to the variable `k = 2 π ξ`. By
Plancherel's theorem it has total mass `‖χ‖²` for `χ` in the spin triplet
(`DeuteronWave.momentumDistribution_univ`), so it is a probability measure for a normalised
polarisation. In the deuteron rest frame one nucleon has momentum `k` and the other `-k`; the
distribution is invariant under `k ↦ -k`, because the wave function is even in `r`.

## Main definitions

* `DeuteronWave.momentumWave`: the deuteron wave function in momentum space, in `L²(ℝ³)`.
* `DeuteronWave.momentumDistribution`: the measure of the relative momentum.

## Main statements

* `DeuteronWave.norm_momentumWave`: the momentum-space wave function has norm `‖χ‖`.
* `DeuteronWave.momentumDistribution_univ`,
  `DeuteronWave.isProbabilityMeasure_momentumDistribution`: the normalisation.
* The instance `Measure.IsNegInvariant (ψ.momentumDistribution χ)`: invariance under `k ↦ -k`.

## References

* T. E. O. Ericson and W. Weise, *Pions and Nuclei*, Clarendon Press (1988), Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Real TensorProduct
open scoped ENNReal FourierTransform

namespace EpsilonEridani.Particles.Nuclei.DeuteronWave

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable (ψ : DeuteronWave) (χ : ℂ² ⊗[ℂ] ℂ²)

/-- The deuteron wave function in momentum space: the Fourier transform in `L²(ℝ³)` of the wave
function `ψ_χ` of the relative position, with Mathlib's kernel `exp (-2 π i ⟪r, ξ⟫)`. Its argument
is the frequency `ξ`, and the relative momentum is `2 π ξ`. -/
def momentumWave : Lp (ℂ² ⊗[ℂ] ℂ²) 2 (volume : Measure ℝ³) :=
  𝓕 ((ψ.memLp_orbitalSpinWave volume χ).toLp (ψ.orbitalSpinWave χ))

theorem momentumWave_def : ψ.momentumWave χ =
    𝓕 ((ψ.memLp_orbitalSpinWave volume χ).toLp (ψ.orbitalSpinWave χ)) := (rfl)

/-- The momentum-space wave function is additive in the polarisation. -/
@[simp]
theorem momentumWave_add_right (χ' : ℂ² ⊗[ℂ] ℂ²) :
    ψ.momentumWave (χ + χ') = ψ.momentumWave χ + ψ.momentumWave χ' := by
  simp only [momentumWave_def]
  rw [← FourierTransform.fourier_add, ← MemLp.toLp_add]
  simp only [orbitalSpinWave_add_right]

/-- The momentum-space wave function is `ℂ`-homogeneous in the polarisation. -/
@[simp]
theorem momentumWave_smul_right (c : ℂ) :
    ψ.momentumWave (c • χ) = c • ψ.momentumWave χ := by
  simp only [momentumWave_def]
  rw [← FourierTransform.fourier_smul, ← MemLp.toLp_const_smul]
  simp only [orbitalSpinWave_smul_right]

/-- For a polarisation `χ` in the spin triplet, the momentum-space wave function has norm `‖χ‖`. -/
theorem norm_momentumWave {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ‖ψ.momentumWave χ‖ = ‖χ‖ := by
  rw [momentumWave_def, Lp.norm_fourier_eq, Lp.norm_toLp,
    MemLp.eLpNorm_two_eq_ofReal_sqrt_integral (ψ.memLp_orbitalSpinWave volume χ),
    ψ.integral_norm_sq_orbitalSpinWave hχ, Real.sqrt_sq (norm_nonneg χ),
    ENNReal.toReal_ofReal (norm_nonneg χ)]

/-- The momentum-space wave function is even almost everywhere, since the wave function is even in
the relative position. -/
theorem momentumWave_comp_neg_ae_eq :
    (fun ξ ↦ ψ.momentumWave χ (-ξ)) =ᵐ[volume] ψ.momentumWave χ := by
  have h := (ψ.memLp_orbitalSpinWave volume χ).coeFn_toLp
  refine Lp.fourier_comp_neg_ae_eq (Filter.EventuallyEq.trans ?_ h.symm)
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h] with x hx
  rw [hx, orbitalSpinWave_apply_neg]

/-- The momentum distribution of the deuteron with polarisation `χ`: the measure of the relative
momentum `k = 2 π ξ` of the two nucleons with density `‖ψ̂_χ(ξ)‖²` in the frequency `ξ`, summed
over the nucleon spins. -/
def momentumDistribution : Measure ℝ³ :=
  (finalStateMeasure volume (ψ.momentumWave χ)).map ((2 * π) • ·)

theorem momentumDistribution_def : ψ.momentumDistribution χ =
    (finalStateMeasure volume (ψ.momentumWave χ)).map ((2 * π) • ·) := (rfl)

/-- The integral of a function of the relative momentum over the momentum distribution. -/
theorem integral_momentumDistribution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → F} (hf : AEStronglyMeasurable f (ψ.momentumDistribution χ)) :
    ∫ k, f k ∂ψ.momentumDistribution χ =
      ∫ ξ, ‖ψ.momentumWave χ ξ‖ ^ 2 • f ((2 * π) • ξ) := by
  rw [momentumDistribution_def] at hf ⊢
  exact integral_map_finalStateMeasure (by fun_prop)
    (Lp.aestronglyMeasurable (ψ.momentumWave χ)).eNorm hf

/-- The total mass of the momentum distribution is the squared norm of the momentum-space wave
function. -/
private theorem momentumDistribution_univ_eq_eNorm_momentumWave :
    ψ.momentumDistribution χ Set.univ = ‖ψ.momentumWave χ‖ₑ ^ 2 := by
  rw [momentumDistribution_def, map_finalStateMeasure_apply (by fun_prop) .univ, Set.preimage_univ,
    Measure.restrict_univ, Lp.eNorm_def]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
    (Lp.aestronglyMeasurable (ψ.momentumWave χ))).symm

instance : IsFiniteMeasure (ψ.momentumDistribution χ) :=
  ⟨by
    rw [momentumDistribution_univ_eq_eNorm_momentumWave]
    exact ENNReal.pow_lt_top eNorm_lt_top⟩

/-- For a polarisation `χ` in the spin triplet, the momentum distribution has total mass
`‖χ‖²`. -/
theorem momentumDistribution_univ {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ψ.momentumDistribution χ Set.univ = ‖χ‖ₑ ^ 2 := by
  rw [momentumDistribution_univ_eq_eNorm_momentumWave, ← ofReal_norm, ψ.norm_momentumWave hχ,
    ofReal_norm]

/-- For a normalised polarisation in the spin triplet, the momentum distribution is a probability
measure. -/
theorem isProbabilityMeasure_momentumDistribution {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h1 : ‖χ‖ = 1) :
    IsProbabilityMeasure (ψ.momentumDistribution χ) :=
  ⟨by rw [ψ.momentumDistribution_univ hχ, ← ofReal_norm, h1, ENNReal.ofReal_one, one_pow]⟩

/-- The momentum distribution is quadratic in the polarisation; in particular it does not depend
on its phase. -/
@[simp]
theorem momentumDistribution_smul_right (c : ℂ) :
    ψ.momentumDistribution (c • χ) = ‖c‖ₑ ^ 2 • ψ.momentumDistribution χ := by
  have h : (fun ξ ↦ ‖ψ.momentumWave (c • χ) ξ‖ₑ ^ 2) =ᵐ[volume]
      ‖c‖ₑ ^ 2 • fun ξ ↦ ‖ψ.momentumWave χ ξ‖ₑ ^ 2 := by
    rw [momentumWave_smul_right]
    filter_upwards [Lp.coeFn_smul c (ψ.momentumWave χ)] with ξ hξ
    simp [hξ, eNorm_smul, mul_pow]
  rw [momentumDistribution_def, momentumDistribution_def, finalStateMeasure_def,
    finalStateMeasure_def, withDensity_congr_ae h,
    withDensity_smul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), Measure.map_smul _ (by fun_prop)]

/-- The momentum distribution is invariant under `k ↦ -k`, the exchange of the momenta of the two
nucleons in the deuteron rest frame. -/
instance : Measure.IsNegInvariant (ψ.momentumDistribution χ) where
  neg_eq_self := by
    have hρ : (finalStateMeasure volume (ψ.momentumWave χ)).map (fun ξ : ℝ³ ↦ -ξ) =
        finalStateMeasure volume (ψ.momentumWave χ) := by
      ext s hs
      rw [map_finalStateMeasure_apply (by fun_prop) hs, finalStateMeasure_def,
        withDensity_apply _ hs,
        ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.neg ℝ³).measurableEmbedding _ s]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ψ.momentumWave_comp_neg_ae_eq χ] with ξ hξ
      rw [hξ]
    rw [Measure.neg_def, momentumDistribution_def, Measure.map_map (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← hρ, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext ξ : 1
    simp

end EpsilonEridani.Particles.Nuclei.DeuteronWave

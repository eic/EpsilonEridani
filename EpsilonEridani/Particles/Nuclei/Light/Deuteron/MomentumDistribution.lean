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
import TauCeti.MeasureTheory.Group.Measure

/-!
# The momentum distribution of the nucleons in the deuteron

The deuteron wave function `ψ_χ(r)` of the relative position `r` of the two nucleons, with
polarisation `χ` in the spin triplet, is square integrable on `ℝ³` with norm `‖χ‖`. Its Fourier
transform `ψ̂_χ` (`DeuteronWave.momentumWave`) is the wave function in the relative momentum. The
Fourier transform on `L²` is Mathlib's, with the kernel `exp (-2 π i ⟪r, ξ⟫)`, so the relative
momentum at the frequency `ξ` is `k = 2 π ξ`, in units with `ℏ = c = 1`: when `r` is measured in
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
* `DeuteronWave.momentumDistribution_univ_eq_eNorm_momentumWave_sq`: the total mass for every
  polarisation.
* `DeuteronWave.momentumDistribution_univ`,
  `DeuteronWave.isProbabilityMeasure_momentumDistribution`: the normalisation.
* `DeuteronWave.momentumDistribution_absolutelyContinuous`: absolute continuity.
* `DeuteronWave.momentumDistribution_eq_of_dStateProbability_eq_zero`: without a d-wave the
  distribution depends on the polarisation only through its norm.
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

/-- The momentum-space wave function of the zero polarisation vanishes. -/
@[simp]
theorem momentumWave_zero_right : ψ.momentumWave 0 = 0 := by
  simpa using ψ.momentumWave_smul_right 0 0

/-- The momentum-space wave function is odd in the polarisation. -/
@[simp]
theorem momentumWave_neg_right : ψ.momentumWave (-χ) = -ψ.momentumWave χ := by
  simpa using ψ.momentumWave_smul_right χ (-1)

/-- The momentum-space wave function is subtractive in the polarisation. -/
@[simp]
theorem momentumWave_sub_right (χ' : ℂ² ⊗[ℂ] ℂ²) :
    ψ.momentumWave (χ - χ') = ψ.momentumWave χ - ψ.momentumWave χ' := by
  simp only [sub_eq_add_neg, momentumWave_add_right, momentumWave_neg_right]

/-- For a polarisation `χ` in the spin triplet, the momentum-space wave function has norm `‖χ‖`. -/
theorem norm_momentumWave {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ‖ψ.momentumWave χ‖ = ‖χ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [momentumWave_def, Lp.norm_fourier_eq, MemLp.norm_toLp_sq,
    ψ.integral_norm_sq_orbitalSpinWave hχ]

/-- The momentum-space wave function is even almost everywhere, since the wave function is even in
the relative position. -/
theorem momentumWave_comp_neg_ae_eq :
    (fun ξ ↦ ψ.momentumWave χ (-ξ)) =ᵐ[volume] ψ.momentumWave χ := by
  have h := (ψ.memLp_orbitalSpinWave volume χ).coeFn_toLp
  refine Lp.fourier_apply_neg_ae_eq_of_even (Filter.EventuallyEq.trans ?_ h.symm)
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h] with x hx
  rw [hx, orbitalSpinWave_apply_neg]

/-- The momentum distribution of the deuteron with polarisation `χ`: the measure of the relative
momentum `k = 2 π ξ` of the two nucleons with density `‖ψ̂_χ(ξ)‖²` in the frequency `ξ`, summed
over the nucleon spins. -/
def momentumDistribution : Measure ℝ³ :=
  (finalStateMeasure volume (ψ.momentumWave χ)).map ((2 * π) • ·)

theorem momentumDistribution_def : ψ.momentumDistribution χ =
    (finalStateMeasure volume (ψ.momentumWave χ)).map ((2 * π) • ·) := (rfl)

/-- The momentum distribution is absolutely continuous: a set of relative momenta of volume zero
has probability zero. -/
theorem momentumDistribution_absolutelyContinuous : ψ.momentumDistribution χ ≪ volume := by
  rw [momentumDistribution_def]
  exact ((finalStateMeasure_absolutelyContinuous _ _).map (by fun_prop)).trans
    (Measure.quasiMeasurePreserving_smul volume (by positivity)).absolutelyContinuous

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
theorem momentumDistribution_univ_eq_eNorm_momentumWave_sq :
    ψ.momentumDistribution χ Set.univ = ‖ψ.momentumWave χ‖ₑ ^ 2 := by
  rw [momentumDistribution_def, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ,
    finalStateMeasure_univ (Lp.aestronglyMeasurable _), Lp.eNorm_def]

/-- The total mass of the momentum distribution, as a real number. -/
theorem measureReal_univ_momentumDistribution :
    (ψ.momentumDistribution χ).real Set.univ = ‖ψ.momentumWave χ‖ ^ 2 := by
  rw [measureReal_def, momentumDistribution_univ_eq_eNorm_momentumWave_sq, ENNReal.toReal_pow,
    toReal_eNorm]

instance : IsFiniteMeasure (ψ.momentumDistribution χ) :=
  ⟨by
    rw [momentumDistribution_univ_eq_eNorm_momentumWave_sq]
    exact ENNReal.pow_lt_top eNorm_lt_top⟩

/-- For a polarisation `χ` in the spin triplet, the momentum distribution has total mass
`‖χ‖²`. -/
theorem momentumDistribution_univ {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ψ.momentumDistribution χ Set.univ = ‖χ‖ₑ ^ 2 := by
  rw [momentumDistribution_univ_eq_eNorm_momentumWave_sq, ← ofReal_norm, ψ.norm_momentumWave hχ,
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
  rw [momentumDistribution_def, momentumDistribution_def, momentumWave_smul_right,
    finalStateMeasure_congr_ae (Lp.coeFn_smul c (ψ.momentumWave χ)), finalStateMeasure_const_smul,
    Measure.map_smul _ (by fun_prop)]

/-- The momentum distribution of the zero polarisation vanishes. -/
@[simp]
theorem momentumDistribution_zero_right : ψ.momentumDistribution 0 = 0 := by
  simpa using ψ.momentumDistribution_smul_right 0 0

/-- Opposite polarisations have the same momentum distribution. -/
@[simp]
theorem momentumDistribution_neg_right :
    ψ.momentumDistribution (-χ) = ψ.momentumDistribution χ := by
  simpa using ψ.momentumDistribution_smul_right χ (-1)

/-- The momentum distribution is invariant under `k ↦ -k`, the exchange of the momenta of the two
nucleons in the deuteron rest frame. -/
instance : Measure.IsNegInvariant (ψ.momentumDistribution χ) := by
  have := isNegInvariant_finalStateMeasure (ψ.momentumWave_comp_neg_ae_eq χ)
  have hcoe : ((2 * π) • ·) = ⇑(DistribSMul.toAddMonoidHom ℝ³ (2 * π)) :=
    funext fun _ ↦ (DistribSMul.toAddMonoidHom_apply _ _ _).symm
  rw [momentumDistribution_def, hcoe]
  exact Measure.isNegInvariant_map _ (hcoe ▸ (measurable_const_smul (2 * π)).aemeasurable)

/-! ### Dependence on the polarisation without a d-wave -/

variable {ψ χ}

/-- A continuous linear map of the spin space that carries `χ` to `χ'` carries the momentum-space
wave function of polarisation `χ` to that of polarisation `χ'` when there is no d-wave. -/
theorem compLpL_momentumWave_of_dStateProbability_eq_zero (h : ψ.dStateProbability = 0)
    (L : ℂ² ⊗[ℂ] ℂ² →L[ℂ] ℂ² ⊗[ℂ] ℂ²) (χ : ℂ² ⊗[ℂ] ℂ²) :
    L.compLpL 2 volume (ψ.momentumWave χ) = ψ.momentumWave (L χ) := by
  rw [momentumWave_def, momentumWave_def, ← Lp.fourier_compLpL]
  congr 1
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL ((ψ.memLp_orbitalSpinWave volume χ).toLp _),
    (ψ.memLp_orbitalSpinWave volume χ).coeFn_toLp,
    (ψ.memLp_orbitalSpinWave volume (L χ)).coeFn_toLp,
    orbitalSpinWave_ae_eq_of_dStateProbability_eq_zero volume h χ,
    orbitalSpinWave_ae_eq_of_dStateProbability_eq_zero volume h (L χ)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅, tripletS1Wave_apply, tripletS1Wave_apply, map_smul]

private theorem norm_momentumWave_apply_le (h : ψ.dStateProbability = 0) {χ χ' : ℂ² ⊗[ℂ] ℂ²}
    (hχ : ‖χ‖ = ‖χ'‖) : ∀ᵐ ξ, ‖ψ.momentumWave χ' ξ‖ ≤ ‖ψ.momentumWave χ ξ‖ := by
  -- The contraction `y ↦ ‖χ‖⁻² ⟪χ, y⟫ χ'` carries `χ` to `χ'`.
  let L : ℂ² ⊗[ℂ] ℂ² →L[ℂ] ℂ² ⊗[ℂ] ℂ² := (((‖χ‖ : ℂ) ^ 2)⁻¹ • innerSL ℂ χ).smulRight χ'
  have hL (y : ℂ² ⊗[ℂ] ℂ²) : L y = (((‖χ‖ : ℂ) ^ 2)⁻¹ * inner ℂ χ y) • χ' := by simp [L]
  have hLχ : L χ = χ' := by
    rcases eq_or_ne χ 0 with rfl | h0
    · rw [map_zero, eq_comm, ← norm_eq_zero, ← hχ, norm_zero]
    · have hχχ : inner ℂ χ χ = (‖χ‖ : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := ℂ² ⊗[ℂ] ℂ²) χ
      have hn : (‖χ‖ : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
      rw [hL, hχχ, inv_mul_cancel₀ hn, one_smul]
  filter_upwards [L.coeFn_compLpL (ψ.momentumWave χ)] with ξ hξ
  rw [← hLχ, ← compLpL_momentumWave_of_dStateProbability_eq_zero h, hξ, hL, norm_smul, norm_mul,
    ← hχ, norm_inv, norm_pow, Complex.norm_real, norm_norm]
  calc (‖χ‖ ^ 2)⁻¹ * ‖inner ℂ χ (ψ.momentumWave χ ξ)‖ * ‖χ‖
      ≤ (‖χ‖ ^ 2)⁻¹ * (‖χ‖ * ‖ψ.momentumWave χ ξ‖) * ‖χ‖ := by
        gcongr
        exact norm_inner_le_norm (𝕜 := ℂ) (E := ℂ² ⊗[ℂ] ℂ²) _ _
    _ = (‖χ‖ ^ 2)⁻¹ * ‖χ‖ ^ 2 * ‖ψ.momentumWave χ ξ‖ := by ring
    _ ≤ ‖ψ.momentumWave χ ξ‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (inv_mul_le_one_of_le₀ le_rfl (by positivity))

/-- **Without a d-wave the momentum distribution does not see the spin.** For a vanishing d-state
probability, polarisations of the same norm have the same momentum distribution. -/
theorem momentumDistribution_eq_of_dStateProbability_eq_zero (h : ψ.dStateProbability = 0)
    {χ χ' : ℂ² ⊗[ℂ] ℂ²} (hχ : ‖χ‖ = ‖χ'‖) :
    ψ.momentumDistribution χ = ψ.momentumDistribution χ' := by
  rw [momentumDistribution_def, momentumDistribution_def, finalStateMeasure_def,
    finalStateMeasure_def]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [norm_momentumWave_apply_le h hχ, norm_momentumWave_apply_le h hχ.symm]
    with ξ h₁ h₂
  rw [← ofReal_norm, ← ofReal_norm, h₂.antisymm h₁]

end EpsilonEridani.Particles.Nuclei.DeuteronWave

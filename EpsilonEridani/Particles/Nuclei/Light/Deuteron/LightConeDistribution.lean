/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.Basic
public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.MomentumDistribution
public import EpsilonEridani.QFT.Scattering.Kinematics.LightConeFraction

/-!
# The light-cone momentum distributions of the nucleons in the deuteron

In the deuteron rest frame the proton has momentum `k` and the neutron `-k`. Along a direction
`n`, with the light-cone momentum of `(E, p)` being `E + n · p`, the two on-shell nucleons carry
the light-cone fractions, relative to an equal share of the light-cone momentum of the pair,

`α_p(k) = 2 (E_p + n · k) / (E_p + E_n)`, `α_n(k) = 2 (E_n - n · k) / (E_p + E_n)`,

with `E_p = √(m_p² + |k|²)` and `E_n = √(m_n² + |k|²)`. Both lie strictly between `0` and the mass
number `2`, a nucleon carrying half of the light-cone momentum has `α = 1`, and `α_p + α_n = 2`.
For equal masses `m` this is the standard relation `α = 1 + n · k / √(m² + |k|²)` between the
relative momentum of the deuteron wave function and the light-cone fraction.

The *light-cone momentum distribution* of the proton
(`Deuteron.protonLightConeDistribution d n χ`) is the law of `α_p` when `k` follows the momentum
distribution of the deuteron with polarisation `χ`, an instance of the general
`EpsilonEridani.QFT.Scattering.Kinematics.twoBodyLightConeDistribution`: the transverse momentum
is integrated out, and the spectator is fixed by momentum conservation. That of the neutron
(`Deuteron.neutronLightConeDistribution d n χ`) is the law of `α_n`. Both are measures on `ℝ`, and
they depend on `χ`: the dependence on the spin projection along `n` is what the tensor-polarised
structure functions see. The light-cone momentum of the deuteron is taken to be that of the pair
of on-shell nucleons, as in light-front dynamics, where the interaction does not change it; the
deuteron mass does not enter.

The distributions are defined as measures, with no claim about a Lebesgue density. The nucleon
convolution model of nuclear parton densities
(`EpsilonEridani.Particles.Parton.PDF.NucleonMomentumDistribution`) takes a density on `(0, A]` in
the same variable `α`.

For `χ` in the spin triplet each distribution has total mass `‖χ‖²`, one for a normalised
polarisation: the deuteron contains one proton and one neutron. The first moments add up to
`2 ‖χ‖²`: the nucleons carry all of the light-cone momentum
(`Deuteron.integral_id_protonLightConeDistribution_add_neutronLightConeDistribution_of_mem`). The
share of each is its average share of the energy of the pair
(`Deuteron.integral_id_protonLightConeDistribution`,
`Deuteron.integral_id_neutronLightConeDistribution`), and for equal nucleon masses each carries
half.

## Main definitions

* `Deuteron.protonLightConeDistribution`, `Deuteron.neutronLightConeDistribution`: the light-cone
  momentum distributions of the two nucleons.

## Main statements

* `Deuteron.ae_protonLightConeDistribution_mem_Ioo`,
  `Deuteron.ae_neutronLightConeDistribution_mem_Ioo`: the distributions are carried by `(0, 2)`.
* `Deuteron.map_two_sub_protonLightConeDistribution`: the neutron distribution is the reflection
  `α ↦ 2 - α` of the proton distribution, since each nucleon is the spectator of the other.
* `Deuteron.protonLightConeDistribution_univ`, `Deuteron.neutronLightConeDistribution_univ`: the
  normalisation to the number of nucleons.
* `Deuteron.integral_id_protonLightConeDistribution_add_neutronLightConeDistribution`,
  `Deuteron.integral_id_protonLightConeDistribution_add_neutronLightConeDistribution_of_mem`: the
  momentum sum rule, for every polarisation and for one in the spin triplet.
* `protonLightConeDistribution_eq_neutronLightConeDistribution_of_protonMass_eq_neutronMass`,
  `Deuteron.integral_id_protonLightConeDistribution_of_protonMass_eq_neutronMass`,
  `Deuteron.integral_id_neutronLightConeDistribution_of_protonMass_eq_neutronMass`: for equal
  nucleon masses the two distributions agree and each carries half of the first moment.

## References

* L. L. Frankfurt and M. I. Strikman, *High-energy phenomena, short-range nuclear structure and
  QCD*, Phys. Rept. **76** (1981) 215.
* L. L. Frankfurt and M. I. Strikman, *Hard nuclear processes and microscopic nuclear structure*,
  Phys. Rept. **160** (1988) 235.
-/

public section

noncomputable section

open MeasureTheory Metric Set TensorProduct
open EpsilonEridani.QFT.Scattering.Kinematics

namespace EpsilonEridani.Particles.Nuclei.Deuteron

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable (d : Deuteron) (n : sphere (0 : ℝ³) 1) (χ : ℂ² ⊗[ℂ] ℂ²)

/-- The light-cone momentum distribution of the proton in the deuteron with polarisation `χ`: the
law of the proton's light-cone fraction `α_p(k) = 2 (E_p + n · k) / (E_p + E_n)` along the
direction `n`, relative to an equal share of the momentum, when the proton momentum `k` follows
the momentum distribution of the deuteron. -/
def protonLightConeDistribution : Measure ℝ :=
  twoBodyLightConeDistribution d.protonMass d.neutronMass n (d.wave.momentumDistribution χ)

/-- The light-cone momentum distribution of the neutron in the deuteron with polarisation `χ`: the
law of the neutron's light-cone fraction `α_n = 2 (E_n + n · k) / (E_p + E_n)` along the direction
`n`, relative to an equal share of the momentum, when the neutron momentum `k` follows the
momentum distribution of the deuteron. That distribution is invariant under `k ↦ -k`, so it is
also the law of `α_n` when the proton has momentum `k` and the neutron `-k`
(`neutronLightConeDistribution_eq_map`). -/
def neutronLightConeDistribution : Measure ℝ :=
  twoBodyLightConeDistribution d.neutronMass d.protonMass n (d.wave.momentumDistribution χ)

theorem protonLightConeDistribution_def : d.protonLightConeDistribution n χ =
    twoBodyLightConeDistribution d.protonMass d.neutronMass n (d.wave.momentumDistribution χ) :=
  (rfl)

theorem neutronLightConeDistribution_def : d.neutronLightConeDistribution n χ =
    twoBodyLightConeDistribution d.neutronMass d.protonMass n (d.wave.momentumDistribution χ) :=
  (rfl)

/-- The neutron distribution is the law of the neutron's light-cone fraction
`α_n(k) = 2 (E_n - n · k) / (E_p + E_n)` when the proton has momentum `k` and the neutron `-k`. -/
theorem neutronLightConeDistribution_eq_map : d.neutronLightConeDistribution n χ =
    (d.wave.momentumDistribution χ).map
      fun k ↦ 2 * twoBodyLightConeFraction d.neutronMass d.protonMass n (-k) := by
  rw [neutronLightConeDistribution_def, map_twoBodyLightConeFraction_neg_right]

/-- The integral of a function of the proton's light-cone fraction, as an average over the relative
momentum. -/
theorem integral_protonLightConeDistribution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : AEStronglyMeasurable f (d.protonLightConeDistribution n χ)) :
    ∫ α, f α ∂d.protonLightConeDistribution n χ =
      ∫ k, f (2 * twoBodyLightConeFraction d.protonMass d.neutronMass n k)
        ∂d.wave.momentumDistribution χ :=
  integral_twoBodyLightConeDistribution _ _ _ _ hf

/-- The integral of a function of the neutron's light-cone fraction, as an average over the
neutron momentum. -/
theorem integral_neutronLightConeDistribution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : AEStronglyMeasurable f (d.neutronLightConeDistribution n χ)) :
    ∫ α, f α ∂d.neutronLightConeDistribution n χ =
      ∫ k, f (2 * twoBodyLightConeFraction d.neutronMass d.protonMass n k)
        ∂d.wave.momentumDistribution χ :=
  integral_twoBodyLightConeDistribution _ _ _ _ hf

/-! ### The two nucleons as spectators of each other -/

/-- The neutron distribution is the reflection `α ↦ 2 - α` of the proton distribution: the neutron
carries the light-cone momentum that the proton leaves. -/
theorem map_two_sub_protonLightConeDistribution :
    (d.protonLightConeDistribution n χ).map (2 - ·) = d.neutronLightConeDistribution n χ :=
  map_two_sub_twoBodyLightConeDistribution _ _ _ d.protonMass_pos.ne'

/-- The proton distribution is the reflection `α ↦ 2 - α` of the neutron distribution. -/
theorem map_two_sub_neutronLightConeDistribution :
    (d.neutronLightConeDistribution n χ).map (2 - ·) = d.protonLightConeDistribution n χ :=
  map_two_sub_twoBodyLightConeDistribution _ _ _ d.neutronMass_pos.ne'

/-- For equal nucleon masses the proton and the neutron have the same light-cone momentum
distribution. -/
theorem protonLightConeDistribution_eq_neutronLightConeDistribution_of_protonMass_eq_neutronMass
    (h : d.protonMass = d.neutronMass) :
    d.protonLightConeDistribution n χ = d.neutronLightConeDistribution n χ := by
  rw [protonLightConeDistribution_def, neutronLightConeDistribution_def, h]

/-! ### Dependence on the polarisation and on the direction -/

/-- The proton distribution is quadratic in the polarisation; in particular it does not depend on
its phase. -/
@[simp]
theorem protonLightConeDistribution_smul_right (c : ℂ) :
    d.protonLightConeDistribution n (c • χ) = ‖c‖ₑ ^ 2 • d.protonLightConeDistribution n χ := by
  simp only [protonLightConeDistribution_def, DeuteronWave.momentumDistribution_smul_right,
    twoBodyLightConeDistribution_smul_right]

/-- The proton distribution of the zero polarisation vanishes. -/
@[simp]
theorem protonLightConeDistribution_zero_right : d.protonLightConeDistribution n 0 = 0 := by
  simpa using d.protonLightConeDistribution_smul_right n 0 0

/-- Opposite polarisations have the same proton distribution. -/
@[simp]
theorem protonLightConeDistribution_neg_right :
    d.protonLightConeDistribution n (-χ) = d.protonLightConeDistribution n χ := by
  simpa using d.protonLightConeDistribution_smul_right n χ (-1)

/-- The proton distribution does not depend on the sign of the light-cone direction. -/
@[simp]
theorem protonLightConeDistribution_neg_left :
    d.protonLightConeDistribution (-n) χ = d.protonLightConeDistribution n χ :=
  twoBodyLightConeDistribution_neg_left _ _ _ _

/-- The neutron distribution is quadratic in the polarisation; in particular it does not depend on
its phase. -/
@[simp]
theorem neutronLightConeDistribution_smul_right (c : ℂ) :
    d.neutronLightConeDistribution n (c • χ) = ‖c‖ₑ ^ 2 • d.neutronLightConeDistribution n χ := by
  simp only [neutronLightConeDistribution_def, DeuteronWave.momentumDistribution_smul_right,
    twoBodyLightConeDistribution_smul_right]

/-- The neutron distribution of the zero polarisation vanishes. -/
@[simp]
theorem neutronLightConeDistribution_zero_right : d.neutronLightConeDistribution n 0 = 0 := by
  simpa using d.neutronLightConeDistribution_smul_right n 0 0

/-- Opposite polarisations have the same neutron distribution. -/
@[simp]
theorem neutronLightConeDistribution_neg_right :
    d.neutronLightConeDistribution n (-χ) = d.neutronLightConeDistribution n χ := by
  simpa using d.neutronLightConeDistribution_smul_right n χ (-1)

/-- The neutron distribution does not depend on the sign of the light-cone direction. -/
@[simp]
theorem neutronLightConeDistribution_neg_left :
    d.neutronLightConeDistribution (-n) χ = d.neutronLightConeDistribution n χ :=
  twoBodyLightConeDistribution_neg_left _ _ _ _

/-! ### Support and normalisation -/

/-- The proton distribution is carried by the open interval from zero to the mass number. -/
theorem ae_protonLightConeDistribution_mem_Ioo :
    ∀ᵐ α ∂d.protonLightConeDistribution n χ, α ∈ Ioo (0 : ℝ) 2 :=
  ae_twoBodyLightConeDistribution_mem_Ioo _ d.protonMass_pos.ne' d.neutronMass_pos.ne'
    (norm_eq_of_mem_sphere n).le

/-- The neutron distribution is carried by the open interval from zero to the mass number. -/
theorem ae_neutronLightConeDistribution_mem_Ioo :
    ∀ᵐ α ∂d.neutronLightConeDistribution n χ, α ∈ Ioo (0 : ℝ) 2 :=
  ae_twoBodyLightConeDistribution_mem_Ioo _ d.neutronMass_pos.ne' d.protonMass_pos.ne'
    (norm_eq_of_mem_sphere n).le

instance : IsFiniteMeasure (d.protonLightConeDistribution n χ) := by
  rw [protonLightConeDistribution_def]
  infer_instance

instance : IsFiniteMeasure (d.neutronLightConeDistribution n χ) := by
  rw [neutronLightConeDistribution_def]
  infer_instance

variable {χ}

/-- For a polarisation `χ` in the spin triplet, the proton distribution has total mass `‖χ‖²`. -/
theorem protonLightConeDistribution_univ (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    d.protonLightConeDistribution n χ univ = ‖χ‖ₑ ^ 2 := by
  rw [protonLightConeDistribution_def, twoBodyLightConeDistribution_univ,
    d.wave.momentumDistribution_univ hχ]

/-- For a polarisation `χ` in the spin triplet, the neutron distribution has total mass `‖χ‖²`. -/
theorem neutronLightConeDistribution_univ (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    d.neutronLightConeDistribution n χ univ = ‖χ‖ₑ ^ 2 := by
  rw [neutronLightConeDistribution_def, twoBodyLightConeDistribution_univ,
    d.wave.momentumDistribution_univ hχ]

/-- For a normalised polarisation in the spin triplet, the proton distribution is a probability
measure: the deuteron contains one proton. -/
theorem isProbabilityMeasure_protonLightConeDistribution
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h1 : ‖χ‖ = 1) :
    IsProbabilityMeasure (d.protonLightConeDistribution n χ) :=
  have := d.wave.isProbabilityMeasure_momentumDistribution hχ h1
  d.protonLightConeDistribution_def n χ ▸ inferInstance

/-- For a normalised polarisation in the spin triplet, the neutron distribution is a probability
measure: the deuteron contains one neutron. -/
theorem isProbabilityMeasure_neutronLightConeDistribution
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h1 : ‖χ‖ = 1) :
    IsProbabilityMeasure (d.neutronLightConeDistribution n χ) :=
  have := d.wave.isProbabilityMeasure_momentumDistribution hχ h1
  d.neutronLightConeDistribution_def n χ ▸ inferInstance

/-! ### The momentum sum rule -/

variable (χ)

/-- The light-cone fraction is integrable over the proton distribution. -/
theorem integrable_id_protonLightConeDistribution :
    Integrable (fun α ↦ α) (d.protonLightConeDistribution n χ) :=
  integrable_id_twoBodyLightConeDistribution _ _ _ _

/-- The light-cone fraction is integrable over the neutron distribution. -/
theorem integrable_id_neutronLightConeDistribution :
    Integrable (fun α ↦ α) (d.neutronLightConeDistribution n χ) :=
  integrable_id_twoBodyLightConeDistribution _ _ _ _

/-- The first moment of the proton distribution is twice the average share `E_p / (E_p + E_n)` of
the proton in the energy of the pair: the terms odd in the momentum average to zero. -/
theorem integral_id_protonLightConeDistribution :
    ∫ α, α ∂d.protonLightConeDistribution n χ =
      2 * ∫ k, onShellEnergy d.protonMass k /
        (onShellEnergy d.protonMass k + onShellEnergy d.neutronMass k)
          ∂d.wave.momentumDistribution χ :=
  integral_id_twoBodyLightConeDistribution _ _ _ _

/-- The first moment of the neutron distribution is twice the average share `E_n / (E_n + E_p)` of
the neutron in the energy of the pair: the terms odd in the momentum average to zero. -/
theorem integral_id_neutronLightConeDistribution :
    ∫ α, α ∂d.neutronLightConeDistribution n χ =
      2 * ∫ k, onShellEnergy d.neutronMass k /
        (onShellEnergy d.neutronMass k + onShellEnergy d.protonMass k)
          ∂d.wave.momentumDistribution χ :=
  integral_id_twoBodyLightConeDistribution _ _ _ _

/-- The first moments of the proton and neutron light-cone momentum distributions add up to the
mass number times the squared norm of the momentum-space wave function, for every polarisation. -/
theorem integral_id_protonLightConeDistribution_add_neutronLightConeDistribution :
    ∫ α, α ∂d.protonLightConeDistribution n χ + ∫ α, α ∂d.neutronLightConeDistribution n χ =
      2 * ‖d.wave.momentumWave χ‖ ^ 2 := by
  rw [← DeuteronWave.measureReal_univ_momentumDistribution]
  exact integral_id_twoBodyLightConeDistribution_add_swap _ _ _ d.protonMass_pos.ne'

/-- **The momentum sum rule of the deuteron.** For a polarisation `χ` in the spin triplet, the
first moments of the proton and neutron light-cone momentum distributions add up to `2 ‖χ‖²`, the
mass number times the squared norm of the state: for a normalised polarisation the shares `α / 2`
of the two nucleons in the light-cone momentum add up to one on average. -/
theorem integral_id_protonLightConeDistribution_add_neutronLightConeDistribution_of_mem
    {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ∫ α, α ∂d.protonLightConeDistribution n χ + ∫ α, α ∂d.neutronLightConeDistribution n χ =
      2 * ‖χ‖ ^ 2 := by
  rw [integral_id_protonLightConeDistribution_add_neutronLightConeDistribution,
    d.wave.norm_momentumWave hχ]

/-- For equal nucleon masses, the first moment of the proton distribution is the squared norm of
the momentum-space wave function, which is `‖χ‖²` for `χ` in the spin triplet
(`DeuteronWave.norm_momentumWave`): for a normalised polarisation the average light-cone fraction
is `1`, so the proton carries half of the light-cone momentum. -/
theorem integral_id_protonLightConeDistribution_of_protonMass_eq_neutronMass
    (h : d.protonMass = d.neutronMass) :
    ∫ α, α ∂d.protonLightConeDistribution n χ = ‖d.wave.momentumWave χ‖ ^ 2 := by
  have hsum := d.integral_id_protonLightConeDistribution_add_neutronLightConeDistribution n χ
  rw [← d.protonLightConeDistribution_eq_neutronLightConeDistribution_of_protonMass_eq_neutronMass
    n χ h] at hsum
  linarith

/-- For equal nucleon masses, the first moment of the neutron distribution is the squared norm of
the momentum-space wave function: the neutron carries half of the light-cone momentum. -/
theorem integral_id_neutronLightConeDistribution_of_protonMass_eq_neutronMass
    (h : d.protonMass = d.neutronMass) :
    ∫ α, α ∂d.neutronLightConeDistribution n χ = ‖d.wave.momentumWave χ‖ ^ 2 := by
  rw [← d.protonLightConeDistribution_eq_neutronLightConeDistribution_of_protonMass_eq_neutronMass
    n χ h, d.integral_id_protonLightConeDistribution_of_protonMass_eq_neutronMass n χ h]

end EpsilonEridani.Particles.Nuclei.Deuteron

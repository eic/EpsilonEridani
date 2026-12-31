/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.LightConeDistribution
public import EpsilonEridani.Particles.Nuclei.Light.Fold
public import EpsilonEridani.QFT.Scattering.Kinematics.OffShell

/-!
# The structure function of the deuteron in the convolution picture

A hard probe scatters off the deuteron through its proton or its neutron, while the other nucleon,
the spectator, is left on its mass shell. The structure function `F₂` of the deuteron, at a fixed
hard scale, is then the sum over the two nucleons of the light-cone fold (`lightConeFold`)

`F₂^D(x) = ∫ F_p(x / α, v) dρ_p(α, v) + ∫ F_n(x / α, v) dρ_n(α, v)`

(`Deuteron.convolutionF2`). Here `ρ_p` is the joint distribution of the light-cone fraction `α` of
the proton and of its invariant mass squared `v = p²`, obtained from the momentum distribution of
the deuteron wave function (`Deuteron.protonOffShellDistribution`), and likewise for the neutron.
The nucleon structure functions `F_p z v` and `F_n z v` are data, off-shell dependence included.

The light-cone direction `n` is opposite to the momentum of the virtual photon in the deuteron rest
frame: in the Bjorken limit `p·q` is then proportional to the light-cone momentum `E + n · p` of
the struck nucleon. The variable `x` is twice the Bjorken variable `Q² / (2 P_D·q)` of the
deuteron, so it ranges up to the mass number `2`. The Bjorken variable `x_N = Q² / (2 m ν)`
normalised to a nucleon mass `m` is `x_N = x M / (2 m)`, with `M` the deuteron mass and `ν` the
energy transfer in the deuteron rest frame.

* The binding of the deuteron keeps both nucleons strictly below their mass shells
  (`Deuteron.ae_protonOffShellDistribution_mem`, `Deuteron.ae_neutronOffShellDistribution_mem`).
  The structure functions `F_p` and `F_n` are therefore never evaluated on the mass shell.
* If `F_p` and `F_n` vanish outside `(0, 1]`, then `F₂^D` vanishes for `x` outside `(0, 2)`
  (`Deuteron.convolutionF2_eq_zero_of_notMem`).
* Let `F_p` and `F_n` be nonnegative and positive exactly on `(0, 1)`, and let the folds converge at
  the values of `x` concerned (`integrable_lightConeFold_integrand` is a sufficient condition).
  Then `F₂^D` is positive at `x > 0` exactly when one of the nucleons has light-cone fractions
  `α > x` with positive probability (`Deuteron.convolutionF2_pos_iff`).
* For every nonzero spin-triplet polarisation it extends above `x = 1`, the limit for a nucleon with
  an equal share of the momentum (`Deuteron.exists_one_lt_convolutionF2_pos`), if `F_p` and `F_n`
  are nonnegative and positive on `(0, 1)` and the folds converge at every `x > 1`.
* Under the hypotheses of the equivalence above, it extends above `x_N = 1`, the limit for a free
  nucleon at rest, exactly when a nucleon has light-cone fractions `α > 2 m / M` with positive
  probability (`Deuteron.exists_one_lt_convolutionF2_mul_pos_iff`). For the physical masses
  `2 m / M` slightly exceeds one, so this is a condition on the wave function and does not follow
  from the previous statement: the relative motion has to outweigh the binding.
* If the nucleon structure functions do not depend on the invariant mass, only the light-cone
  momentum distributions of the nucleons enter
  (`Deuteron.convolutionF2_eq_integral_lightConeDistribution`).
* Without a d-wave, `F₂^D` is the same for all polarisations of the same norm
  (`Deuteron.convolutionF2_eq_of_dStateProbability_eq_zero`).

The transverse structure function `F₁` of the deuteron is likewise the sum over the two nucleons of
the folds `∫ (2 / α) F₁(x / α, v) dρ(α, v)` (`Deuteron.convolutionF1`, `lightConeFoldF1`).

* If the nucleon structure functions satisfy the Callan–Gross relation `F₂ = 2 z F₁`, those of the
  deuteron satisfy it at the Bjorken variable `x / 2`: `F₂^D(x) = x F₁^D(x)`
  (`Deuteron.mul_convolutionF1`).
* Without a d-wave, `F₁^D` is the same for all polarisations of the same norm
  (`Deuteron.convolutionF1_eq_of_dStateProbability_eq_zero`).
* Let the nucleon structure functions be integrable over `z > 0`, uniformly in the invariant mass,
  with integrals `I_p` and `I_n` that do not depend on it. Then for `χ` in the spin triplet
  `∫₀^∞ F₁^D dx = 2 (I_p + I_n) ‖χ‖²` (`Deuteron.setIntegral_Ioi_convolutionF1`).
* If the nucleon structure functions do not depend on the invariant mass, only the light-cone
  momentum distributions of the nucleons enter
  (`Deuteron.convolutionF1_eq_integral_lightConeDistribution`).

## References

* L. L. Frankfurt and M. I. Strikman, *High-energy phenomena, short-range nuclear structure and
  QCD*, Phys. Rept. **76** (1981) 215.
* W. Melnitchouk, A. W. Schreiber and A. W. Thomas, *Relativistic deuteron structure function*,
  Phys. Lett. B **335** (1994) 11 (the off-shell dependence).
-/

public section

noncomputable section

open MeasureTheory Metric Set TensorProduct
open EpsilonEridani.QFT.Scattering.Kinematics

namespace EpsilonEridani.Particles.Nuclei.Deuteron

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable (d : Deuteron) (n : sphere (0 : ℝ³) 1) (χ : ℂ² ⊗[ℂ] ℂ²)

/-! ### The light-cone fraction and the off-shell mass of the struck nucleon -/

/-- The joint distribution of the light-cone fraction and of the invariant mass squared of the
proton in the deuteron with polarisation `χ`, with the neutron on its mass shell. -/
def protonOffShellDistribution : Measure (ℝ × ℝ) :=
  twoBodyOffShellDistribution d.mass d.protonMass d.neutronMass n (d.wave.momentumDistribution χ)

/-- The joint distribution of the light-cone fraction and of the invariant mass squared of the
neutron in the deuteron with polarisation `χ`, with the proton on its mass shell. -/
def neutronOffShellDistribution : Measure (ℝ × ℝ) :=
  twoBodyOffShellDistribution d.mass d.neutronMass d.protonMass n (d.wave.momentumDistribution χ)

theorem protonOffShellDistribution_def : d.protonOffShellDistribution n χ =
    twoBodyOffShellDistribution d.mass d.protonMass d.neutronMass n
      (d.wave.momentumDistribution χ) := (rfl)

theorem neutronOffShellDistribution_def : d.neutronOffShellDistribution n χ =
    twoBodyOffShellDistribution d.mass d.neutronMass d.protonMass n
      (d.wave.momentumDistribution χ) := (rfl)

/-- The marginal in the light-cone fraction is the light-cone momentum distribution of the
proton. -/
@[simp]
theorem fst_protonOffShellDistribution :
    (d.protonOffShellDistribution n χ).fst = d.protonLightConeDistribution n χ := by
  rw [protonOffShellDistribution_def, fst_twoBodyOffShellDistribution,
    protonLightConeDistribution_def]

/-- The marginal in the light-cone fraction is the light-cone momentum distribution of the
neutron. -/
@[simp]
theorem fst_neutronOffShellDistribution :
    (d.neutronOffShellDistribution n χ).fst = d.neutronLightConeDistribution n χ := by
  rw [neutronOffShellDistribution_def, fst_twoBodyOffShellDistribution,
    neutronLightConeDistribution_def]

/-- For a polarisation `χ` in the spin triplet, the joint distribution of the proton has total mass
`‖χ‖²`. -/
theorem protonOffShellDistribution_univ {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    d.protonOffShellDistribution n χ univ = ‖χ‖ₑ ^ 2 := by
  rw [protonOffShellDistribution_def, twoBodyOffShellDistribution_univ,
    d.wave.momentumDistribution_univ hχ]

/-- For a polarisation `χ` in the spin triplet, the joint distribution of the neutron has total mass
`‖χ‖²`. -/
theorem neutronOffShellDistribution_univ {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    d.neutronOffShellDistribution n χ univ = ‖χ‖ₑ ^ 2 := by
  rw [neutronOffShellDistribution_def, twoBodyOffShellDistribution_univ,
    d.wave.momentumDistribution_univ hχ]

/-- For a normalised polarisation in the spin triplet, the joint distribution of the proton is a
probability measure. -/
theorem isProbabilityMeasure_protonOffShellDistribution {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h1 : ‖χ‖ = 1) :
    IsProbabilityMeasure (d.protonOffShellDistribution n χ) :=
  have := d.wave.isProbabilityMeasure_momentumDistribution hχ h1
  d.protonOffShellDistribution_def n χ ▸ inferInstance

/-- For a normalised polarisation in the spin triplet, the joint distribution of the neutron is a
probability measure. -/
theorem isProbabilityMeasure_neutronOffShellDistribution {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h1 : ‖χ‖ = 1) :
    IsProbabilityMeasure (d.neutronOffShellDistribution n χ) :=
  have := d.wave.isProbabilityMeasure_momentumDistribution hχ h1
  d.neutronOffShellDistribution_def n χ ▸ inferInstance

instance : IsFiniteMeasure (d.protonOffShellDistribution n χ) := by
  rw [protonOffShellDistribution_def]
  infer_instance

instance : IsFiniteMeasure (d.neutronOffShellDistribution n χ) := by
  rw [neutronOffShellDistribution_def]
  infer_instance

/-- The joint distribution of the proton is quadratic in the polarisation. -/
@[simp]
theorem protonOffShellDistribution_smul_right (c : ℂ) :
    d.protonOffShellDistribution n (c • χ) = ‖c‖ₑ ^ 2 • d.protonOffShellDistribution n χ := by
  simp only [protonOffShellDistribution_def, DeuteronWave.momentumDistribution_smul_right,
    twoBodyOffShellDistribution_smul_right]

/-- The joint distribution of the proton vanishes for the zero polarisation. -/
@[simp]
theorem protonOffShellDistribution_zero_right : d.protonOffShellDistribution n 0 = 0 := by
  simpa using d.protonOffShellDistribution_smul_right n 0 0

/-- Opposite polarisations have the same joint distribution of the proton. -/
@[simp]
theorem protonOffShellDistribution_neg_right :
    d.protonOffShellDistribution n (-χ) = d.protonOffShellDistribution n χ := by
  simpa using d.protonOffShellDistribution_smul_right n χ (-1)

/-- The joint distribution of the proton does not depend on the sign of the light-cone direction. -/
@[simp]
theorem protonOffShellDistribution_neg_left :
    d.protonOffShellDistribution (-n) χ = d.protonOffShellDistribution n χ :=
  twoBodyOffShellDistribution_neg_left _ _ _ _ _

/-- The joint distribution of the neutron is quadratic in the polarisation. -/
@[simp]
theorem neutronOffShellDistribution_smul_right (c : ℂ) :
    d.neutronOffShellDistribution n (c • χ) = ‖c‖ₑ ^ 2 • d.neutronOffShellDistribution n χ := by
  simp only [neutronOffShellDistribution_def, DeuteronWave.momentumDistribution_smul_right,
    twoBodyOffShellDistribution_smul_right]

/-- The joint distribution of the neutron vanishes for the zero polarisation. -/
@[simp]
theorem neutronOffShellDistribution_zero_right : d.neutronOffShellDistribution n 0 = 0 := by
  simpa using d.neutronOffShellDistribution_smul_right n 0 0

/-- Opposite polarisations have the same joint distribution of the neutron. -/
@[simp]
theorem neutronOffShellDistribution_neg_right :
    d.neutronOffShellDistribution n (-χ) = d.neutronOffShellDistribution n χ := by
  simpa using d.neutronOffShellDistribution_smul_right n χ (-1)

/-- The joint distribution of the neutron does not depend on the sign of the light-cone
direction. -/
@[simp]
theorem neutronOffShellDistribution_neg_left :
    d.neutronOffShellDistribution (-n) χ = d.neutronOffShellDistribution n χ :=
  twoBodyOffShellDistribution_neg_left _ _ _ _ _

/-- **The bound proton is off its mass shell.** Its light-cone fraction lies between zero and the
mass number, and its invariant mass strictly below the proton mass. -/
theorem ae_protonOffShellDistribution_mem :
    ∀ᵐ p ∂d.protonOffShellDistribution n χ, p ∈ Ioo (0 : ℝ) 2 ×ˢ Iio (d.protonMass ^ 2) := by
  refine ae_twoBodyOffShellDistribution_mem _ d.protonMass_pos.ne' d.neutronMass_pos.ne' ?_
    (norm_eq_of_mem_sphere n)
  rw [abs_of_pos d.mass_pos, abs_of_pos d.protonMass_pos, abs_of_pos d.neutronMass_pos]
  exact d.mass_lt_protonMass_add_neutronMass

/-- **The bound neutron is off its mass shell.** Its light-cone fraction lies between zero and the
mass number, and its invariant mass strictly below the neutron mass. -/
theorem ae_neutronOffShellDistribution_mem :
    ∀ᵐ p ∂d.neutronOffShellDistribution n χ, p ∈ Ioo (0 : ℝ) 2 ×ˢ Iio (d.neutronMass ^ 2) := by
  refine ae_twoBodyOffShellDistribution_mem _ d.neutronMass_pos.ne' d.protonMass_pos.ne' ?_
    (norm_eq_of_mem_sphere n)
  rw [abs_of_pos d.mass_pos, abs_of_pos d.protonMass_pos, abs_of_pos d.neutronMass_pos, add_comm]
  exact d.mass_lt_protonMass_add_neutronMass

/-! ### The structure function -/

/-- The structure function `F₂` of the deuteron with polarisation `χ` in the convolution picture,
at a fixed hard scale: the sum of the light-cone folds of the proton and neutron structure functions
`Fp z v` and `Fn z v`, functions of the Bjorken variable `z` and the invariant mass squared `v` of
the struck nucleon. The argument `x` is twice the Bjorken variable of the deuteron, and `n` is the
direction opposite to the virtual photon. A fold that does not converge contributes `0`, as
described at `lightConeFold`. -/
def convolutionF2 (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  lightConeFold (d.protonOffShellDistribution n χ) Fp x +
    lightConeFold (d.neutronOffShellDistribution n χ) Fn x

variable (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ)

theorem convolutionF2_def : d.convolutionF2 n χ Fp Fn x =
    lightConeFold (d.protonOffShellDistribution n χ) Fp x +
      lightConeFold (d.neutronOffShellDistribution n χ) Fn x := (rfl)

/-- The structure function is quadratic in the polarisation; in particular it does not depend on
its phase. -/
@[simp]
theorem convolutionF2_smul_polarization (c : ℂ) :
    d.convolutionF2 n (c • χ) Fp Fn x = ‖c‖ ^ 2 * d.convolutionF2 n χ Fp Fn x := by
  simp [convolutionF2_def, mul_add]

/-- The structure function vanishes for the zero polarisation. -/
@[simp]
theorem convolutionF2_zero_polarization : d.convolutionF2 n 0 Fp Fn x = 0 := by
  simp [convolutionF2_def]

/-- Opposite polarisations have the same structure function. -/
@[simp]
theorem convolutionF2_neg_polarization :
    d.convolutionF2 n (-χ) Fp Fn x = d.convolutionF2 n χ Fp Fn x := by
  simp [convolutionF2_def]

/-- The structure function does not depend on the sign of the light-cone direction. -/
@[simp]
theorem convolutionF2_neg_left : d.convolutionF2 (-n) χ Fp Fn x = d.convolutionF2 n χ Fp Fn x := by
  simp [convolutionF2_def]

/-- The structure function vanishes if those of the nucleons do. -/
@[simp]
theorem convolutionF2_zero : d.convolutionF2 n χ 0 0 x = 0 := by
  simp [convolutionF2_def]

/-- The structure function is homogeneous in the pair of nucleon structure functions. -/
@[simp]
theorem convolutionF2_smul (c : ℝ) :
    d.convolutionF2 n χ (c • Fp) (c • Fn) x = c * d.convolutionF2 n χ Fp Fn x := by
  simp [convolutionF2_def, mul_add]

variable {Fp Fn x}

/-- The structure function is additive in the pair of nucleon structure functions, provided the
folds converge. -/
theorem convolutionF2_add {Gp Gn : ℝ → ℝ → ℝ}
    (hFp : Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hGp : Integrable (fun p : ℝ × ℝ ↦ Gp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hFn : Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ))
    (hGn : Integrable (fun p : ℝ × ℝ ↦ Gn (x / p.1) p.2) (d.neutronOffShellDistribution n χ)) :
    d.convolutionF2 n χ (Fp + Gp) (Fn + Gn) x =
      d.convolutionF2 n χ Fp Fn x + d.convolutionF2 n χ Gp Gn x := by
  simp only [convolutionF2_def, lightConeFold]
  rw [weightedLightConeFold_add_right (w := fun _ ↦ 1) (by simpa only [one_mul] using hFp)
      (by simpa only [one_mul] using hGp),
    weightedLightConeFold_add_right (w := fun _ ↦ 1) (by simpa only [one_mul] using hFn)
      (by simpa only [one_mul] using hGn)]
  ring

/-- For nucleon structure functions that do not depend on the invariant mass, the deuteron
structure function is determined by the light-cone momentum distributions of the nucleons:
`F₂^D(x) = ∫ f_p(x / α) dρ_p(α) + ∫ f_n(x / α) dρ_n(α)`. -/
theorem convolutionF2_eq_integral_lightConeDistribution {fp fn : ℝ → ℝ}
    (hfp : Measurable fp) (hfn : Measurable fn) :
    d.convolutionF2 n χ (fun z _ ↦ fp z) (fun z _ ↦ fn z) x =
      ∫ α, fp (x / α) ∂d.protonLightConeDistribution n χ +
        ∫ α, fn (x / α) ∂d.neutronLightConeDistribution n χ := by
  have hdiv : Measurable fun α : ℝ ↦ x / α := measurable_const.div measurable_id
  simp only [convolutionF2_def, lightConeFold]
  rw [weightedLightConeFold_eq_integral_fst (f := fp) (.of_forall fun _ _ ↦ rfl)
      (measurable_const.mul (hfp.comp hdiv)).aestronglyMeasurable,
    weightedLightConeFold_eq_integral_fst (f := fn) (.of_forall fun _ _ ↦ rfl)
      (measurable_const.mul (hfn.comp hdiv)).aestronglyMeasurable,
    fst_protonOffShellDistribution, fst_neutronOffShellDistribution]
  simp only [one_mul]

/-- **The support of the deuteron structure function.** If the nucleon structure functions vanish
outside `(0, 1]`, that of the deuteron vanishes outside `(0, 2)`. -/
theorem convolutionF2_eq_zero_of_notMem
    (hFp : ∀ v < d.protonMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fp z v = 0)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fn z v = 0) (hx : x ∉ Ioo (0 : ℝ) 2) :
    d.convolutionF2 n χ Fp Fn x = 0 := by
  have hp := d.ae_protonOffShellDistribution_mem n χ
  have hn := d.ae_neutronOffShellDistribution_mem n χ
  rw [convolutionF2_def, lightConeFold, lightConeFold,
    weightedLightConeFold_eq_zero_of_notMem (hp.mono fun _ h ↦ h.1)
      (hp.mono fun _ h ↦ hFp _ h.2) hx,
    weightedLightConeFold_eq_zero_of_notMem (hn.mono fun _ h ↦ h.1)
      (hn.mono fun _ h ↦ hFn _ h.2) hx,
    add_zero]

/-- The deuteron structure function is nonnegative if those of the nucleons are. -/
theorem convolutionF2_nonneg (hFp : ∀ v < d.protonMass ^ 2, ∀ z, 0 ≤ Fp z v)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 ≤ Fn z v) : 0 ≤ d.convolutionF2 n χ Fp Fn x :=
  add_nonneg
    (weightedLightConeFold_nonneg (.of_forall fun _ ↦ zero_le_one)
      ((d.ae_protonOffShellDistribution_mem n χ).mono fun _ h ↦ hFp _ h.2))
    (weightedLightConeFold_nonneg (.of_forall fun _ ↦ zero_le_one)
      ((d.ae_neutronOffShellDistribution_mem n χ).mono fun _ h ↦ hFn _ h.2))

/-! ### The reach in the Bjorken variable -/

section Reach

variable
  (hFp : ∀ v < d.protonMass ^ 2, ∀ z, 0 ≤ Fp z v)
  (hFn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 ≤ Fn z v)

include hFp hFn

/-- For nonnegative nucleon structure functions, the deuteron structure function is positive exactly
when the contribution of one of the nucleons is. -/
theorem convolutionF2_pos_iff_lightConeFold_pos_or : 0 < d.convolutionF2 n χ Fp Fn x ↔
    0 < lightConeFold (d.protonOffShellDistribution n χ) Fp x ∨
      0 < lightConeFold (d.neutronOffShellDistribution n χ) Fn x := by
  have h0p : 0 ≤ lightConeFold (d.protonOffShellDistribution n χ) Fp x :=
    weightedLightConeFold_nonneg (.of_forall fun _ ↦ zero_le_one)
      ((d.ae_protonOffShellDistribution_mem n χ).mono fun _ h ↦ hFp _ h.2)
  have h0n : 0 ≤ lightConeFold (d.neutronOffShellDistribution n χ) Fn x :=
    weightedLightConeFold_nonneg (.of_forall fun _ ↦ zero_le_one)
      ((d.ae_neutronOffShellDistribution_mem n χ).mono fun _ h ↦ hFn _ h.2)
  rw [convolutionF2_def]
  grind

/-- **The deuteron structure function extends above `x = 1`.** For every nonzero polarisation in
the spin triplet, and nonnegative nucleon structure functions that are positive on `(0, 1)`, the
deuteron structure function is positive at some `x > 1`, provided the folds converge at every
`x > 1`: the relative motion of the nucleons takes one of them above an equal share of the
light-cone momentum. A sufficient condition for convergence is
`integrable_lightConeFold_integrand`. -/
theorem exists_one_lt_convolutionF2_pos
    (hp : ∀ v < d.protonMass ^ 2, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < Fp z v)
    (hn : ∀ v < d.neutronMass ^ 2, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < Fn z v)
    (hip : ∀ x, 1 < x →
      Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hin : ∀ x, 1 < x →
      Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ))
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h0 : χ ≠ 0) :
    ∃ x, 1 < x ∧ 0 < d.convolutionF2 n χ Fp Fn x := by
  have hmp := d.ae_protonOffShellDistribution_mem n χ
  have hmn := d.ae_neutronOffShellDistribution_mem n χ
  have hρ : d.wave.momentumDistribution χ ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero, d.wave.momentumDistribution_univ hχ]
    simpa using h0
  have h := twoBodyLightConeDistribution_add_swap_Ioi_one_ne_zero d.neutronMass _
    d.protonMass_pos.ne' (ne_zero_of_mem_unit_sphere n)
    (d.wave.momentumDistribution_absolutelyContinuous χ) hρ
  rw [← protonLightConeDistribution_def, ← neutronLightConeDistribution_def, add_apply, ne_eq,
    add_eq_zero, not_and_or, ← fst_protonOffShellDistribution,
    ← fst_neutronOffShellDistribution] at h
  simp only [d.convolutionF2_pos_iff_lightConeFold_pos_or n χ hFp hFn, and_or_left, exists_or]
  exact h.imp
    (exists_lt_lightConeFold_pos zero_le_one (hmp.mono fun _ h ↦ hFp _ h.2)
      (hmp.mono fun _ h ↦ hp _ h.2) hip)
    (exists_lt_lightConeFold_pos zero_le_one (hmn.mono fun _ h ↦ hFn _ h.2)
      (hmn.mono fun _ h ↦ hn _ h.2) hin)

variable
  (hp : ∀ v < d.protonMass ^ 2, ∀ z, 0 < Fp z v ↔ z ∈ Ioo 0 1)
  (hn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 < Fn z v ↔ z ∈ Ioo 0 1)

include hp hn

/-- **The reach of the deuteron structure function.** For nonnegative nucleon structure functions
that are positive exactly on `(0, 1)`, and provided the folds converge at `x > 0`, the deuteron
structure function is positive there exactly when one of the nucleons has light-cone fractions
`α > x` with positive probability. A sufficient condition for convergence is
`integrable_lightConeFold_integrand`. -/
theorem convolutionF2_pos_iff (hx : 0 < x)
    (hip : Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hin : Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ)) :
    0 < d.convolutionF2 n χ Fp Fn x ↔
      (d.protonLightConeDistribution n χ + d.neutronLightConeDistribution n χ) (Ioi x) ≠ 0 := by
  have hmp := d.ae_protonOffShellDistribution_mem n χ
  have hmn := d.ae_neutronOffShellDistribution_mem n χ
  rw [d.convolutionF2_pos_iff_lightConeFold_pos_or n χ hFp hFn,
    lightConeFold_pos_iff hx (hmp.mono fun _ h ↦ hFp _ h.2)
      (hmp.mono fun _ h ↦ hp _ h.2) hip,
    lightConeFold_pos_iff hx (hmn.mono fun _ h ↦ hFn _ h.2)
      (hmn.mono fun _ h ↦ hn _ h.2) hin]
  simp [add_eq_zero, imp_iff_not_or]

/-- For nonnegative nucleon structure functions that are positive exactly on `(0, 1)`, and provided
the folds converge at every `x > a`, the deuteron structure function is positive at some `x > a`
exactly when one of the nucleons has light-cone fractions `α > a` with positive probability. A
sufficient condition for convergence is `integrable_lightConeFold_integrand`. -/
theorem exists_lt_convolutionF2_pos_iff {a : ℝ} (ha : 0 ≤ a)
    (hip : ∀ x, a < x →
      Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hin : ∀ x, a < x →
      Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ)) :
    (∃ x, a < x ∧ 0 < d.convolutionF2 n χ Fp Fn x) ↔
      (d.protonLightConeDistribution n χ + d.neutronLightConeDistribution n χ) (Ioi a) ≠ 0 := by
  have hmp := d.ae_protonOffShellDistribution_mem n χ
  have hmn := d.ae_neutronOffShellDistribution_mem n χ
  simp only [d.convolutionF2_pos_iff_lightConeFold_pos_or n χ hFp hFn, and_or_left, exists_or]
  rw [exists_lt_lightConeFold_pos_iff ha (hmp.mono fun _ h ↦ hFp _ h.2)
      (hmp.mono fun _ h ↦ hp _ h.2) hip,
    exists_lt_lightConeFold_pos_iff ha (hmn.mono fun _ h ↦ hFn _ h.2)
      (hmn.mono fun _ h ↦ hn _ h.2) hin]
  simp [add_eq_zero, imp_iff_not_or]

/-- For nonnegative nucleon structure functions that are positive exactly on `(0, 1)`, and provided
the folds converge at every `x > 2 m / M`, the deuteron structure function extends above one in the
Bjorken variable `x_N = x M / (2 m)` normalised to a nucleon mass `m`, the region closed to a free
nucleon, exactly when one of the nucleons has light-cone fractions `α > 2 m / M` with positive
probability. A sufficient condition for convergence is `integrable_lightConeFold_integrand`. -/
theorem exists_one_lt_convolutionF2_mul_pos_iff {m : ℝ} (hm : 0 < m)
    (hip : ∀ x, 2 * m / d.mass < x →
      Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hin : ∀ x, 2 * m / d.mass < x →
      Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ)) :
    (∃ xN, 1 < xN ∧ 0 < d.convolutionF2 n χ Fp Fn (2 * m / d.mass * xN)) ↔
      (d.protonLightConeDistribution n χ + d.neutronLightConeDistribution n χ)
        (Ioi (2 * m / d.mass)) ≠ 0 := by
  have hr : 0 < 2 * m / d.mass := div_pos (by positivity) d.mass_pos
  rw [← d.exists_lt_convolutionF2_pos_iff n χ hFp hFn hp hn hr.le hip hin]
  constructor
  · rintro ⟨xN, h1, hpos⟩
    exact ⟨_, lt_mul_of_one_lt_right hr h1, hpos⟩
  · rintro ⟨x, h1, hpos⟩
    exact ⟨x / (2 * m / d.mass), (one_lt_div hr).2 h1, by rwa [mul_div_cancel₀ _ hr.ne']⟩

end Reach

/-! ### Dependence on the polarisation without a d-wave -/

/-- For a vanishing d-state probability, polarisations of the same norm have the same joint
distribution of the proton. -/
theorem protonOffShellDistribution_eq_of_dStateProbability_eq_zero
    (h : d.wave.dStateProbability = 0) {χ χ' : ℂ² ⊗[ℂ] ℂ²} (hχ : ‖χ‖ = ‖χ'‖) :
    d.protonOffShellDistribution n χ = d.protonOffShellDistribution n χ' := by
  rw [protonOffShellDistribution_def, protonOffShellDistribution_def,
    DeuteronWave.momentumDistribution_eq_of_dStateProbability_eq_zero h hχ]

/-- For a vanishing d-state probability, polarisations of the same norm have the same joint
distribution of the neutron. -/
theorem neutronOffShellDistribution_eq_of_dStateProbability_eq_zero
    (h : d.wave.dStateProbability = 0) {χ χ' : ℂ² ⊗[ℂ] ℂ²} (hχ : ‖χ‖ = ‖χ'‖) :
    d.neutronOffShellDistribution n χ = d.neutronOffShellDistribution n χ' := by
  rw [neutronOffShellDistribution_def, neutronOffShellDistribution_def,
    DeuteronWave.momentumDistribution_eq_of_dStateProbability_eq_zero h hχ]

/-- For a vanishing d-state probability, polarisations of the same norm have the same structure
function `F₂`. -/
theorem convolutionF2_eq_of_dStateProbability_eq_zero (h : d.wave.dStateProbability = 0)
    {χ χ' : ℂ² ⊗[ℂ] ℂ²} (hχ : ‖χ‖ = ‖χ'‖) (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) :
    d.convolutionF2 n χ Fp Fn x = d.convolutionF2 n χ' Fp Fn x := by
  rw [convolutionF2_def, convolutionF2_def,
    d.protonOffShellDistribution_eq_of_dStateProbability_eq_zero n h hχ,
    d.neutronOffShellDistribution_eq_of_dStateProbability_eq_zero n h hχ]

/-! ### The transverse structure function -/

/-- The transverse structure function `F₁` of the deuteron with polarisation `χ` in the convolution
picture, at a fixed hard scale: the sum of the folds `∫ (2 / α) F₁(x / α, v) dρ(α, v)` of the
transverse structure functions `Fp z v` and `Fn z v` of the proton and the neutron, functions of the
Bjorken variable `z` and the invariant mass squared `v` of the struck nucleon. The arguments `n` and
`x` are those of `convolutionF2`. A fold that does not converge contributes `0`, as described at
`lightConeFoldF1`; `integrable_lightConeFoldF1_integrand` is a sufficient condition for convergence
at `x > 0`. -/
def convolutionF1 (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  lightConeFoldF1 2 (d.protonOffShellDistribution n χ) Fp x +
    lightConeFoldF1 2 (d.neutronOffShellDistribution n χ) Fn x

theorem convolutionF1_def (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) : d.convolutionF1 n χ Fp Fn x =
    lightConeFoldF1 2 (d.protonOffShellDistribution n χ) Fp x +
      lightConeFoldF1 2 (d.neutronOffShellDistribution n χ) Fn x := (rfl)

/-- The transverse structure function is quadratic in the polarisation; in particular it does not
depend on its phase. -/
@[simp]
theorem convolutionF1_smul_polarization (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) (c : ℂ) :
    d.convolutionF1 n (c • χ) Fp Fn x = ‖c‖ ^ 2 * d.convolutionF1 n χ Fp Fn x := by
  simp [convolutionF1_def, mul_add]

/-- The transverse structure function vanishes for the zero polarisation. -/
@[simp]
theorem convolutionF1_zero_polarization (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) :
    d.convolutionF1 n 0 Fp Fn x = 0 := by
  simpa using d.convolutionF1_smul_polarization n 0 Fp Fn x 0

/-- Opposite polarisations have the same transverse structure function. -/
@[simp]
theorem convolutionF1_neg_polarization (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) :
    d.convolutionF1 n (-χ) Fp Fn x = d.convolutionF1 n χ Fp Fn x := by
  simp [convolutionF1_def]

/-- The transverse structure function does not depend on the sign of the light-cone direction. -/
@[simp]
theorem convolutionF1_neg_left (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) :
    d.convolutionF1 (-n) χ Fp Fn x = d.convolutionF1 n χ Fp Fn x := by
  simp [convolutionF1_def]

/-- The transverse structure function vanishes if those of the nucleons do. -/
@[simp]
theorem convolutionF1_zero (x : ℝ) : d.convolutionF1 n χ 0 0 x = 0 := by
  simp [convolutionF1_def]

/-- The transverse structure function is homogeneous in the pair of nucleon structure functions. -/
@[simp]
theorem convolutionF1_smul (Fp Fn : ℝ → ℝ → ℝ) (x c : ℝ) :
    d.convolutionF1 n χ (c • Fp) (c • Fn) x = c * d.convolutionF1 n χ Fp Fn x := by
  simp [convolutionF1_def, mul_add]

/-- The transverse structure function is additive in the pair of nucleon structure functions,
provided the folds converge. -/
theorem convolutionF1_add {Gp Gn : ℝ → ℝ → ℝ}
    (hFp : Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Fp (x / p.1) p.2)
      (d.protonOffShellDistribution n χ))
    (hGp : Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Gp (x / p.1) p.2)
      (d.protonOffShellDistribution n χ))
    (hFn : Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Fn (x / p.1) p.2)
      (d.neutronOffShellDistribution n χ))
    (hGn : Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Gn (x / p.1) p.2)
      (d.neutronOffShellDistribution n χ)) :
    d.convolutionF1 n χ (Fp + Gp) (Fn + Gn) x =
      d.convolutionF1 n χ Fp Fn x + d.convolutionF1 n χ Gp Gn x := by
  simp only [convolutionF1_def, weightedLightConeFold_add_right hFp hGp,
    weightedLightConeFold_add_right hFn hGn]
  ring

/-- For nucleon structure functions that do not depend on the invariant mass, the transverse
structure function of the deuteron is determined by the light-cone momentum distributions of the
nucleons: `F₁^D(x) = ∫ (2 / α) f_p(x / α) dρ_p(α) + ∫ (2 / α) f_n(x / α) dρ_n(α)`. -/
theorem convolutionF1_eq_integral_lightConeDistribution {fp fn : ℝ → ℝ}
    (hfp : Measurable fp) (hfn : Measurable fn) :
    d.convolutionF1 n χ (fun z _ ↦ fp z) (fun z _ ↦ fn z) x =
      ∫ α, 2 / α * fp (x / α) ∂d.protonLightConeDistribution n χ +
        ∫ α, 2 / α * fn (x / α) ∂d.neutronLightConeDistribution n χ := by
  have hdiv : Measurable fun α : ℝ ↦ x / α := measurable_const.div measurable_id
  have hmul : Measurable fun α : ℝ ↦ 2 / α := measurable_const.div measurable_id
  rw [convolutionF1_def, lightConeFoldF1, lightConeFoldF1,
    weightedLightConeFold_eq_integral_fst (f := fp) (.of_forall fun _ _ ↦ rfl)
      ((hmul.mul (hfp.comp hdiv)).aestronglyMeasurable),
    weightedLightConeFold_eq_integral_fst (f := fn) (.of_forall fun _ _ ↦ rfl)
      ((hmul.mul (hfn.comp hdiv)).aestronglyMeasurable),
    fst_protonOffShellDistribution, fst_neutronOffShellDistribution]

/-- **The Callan–Gross relation of the deuteron.** If the structure functions of the nucleons are
related by `F₂ = 2 z F₁`, those of the deuteron are related by the same formula at its Bjorken
variable `x / 2`, that is `F₂(x) = x F₁(x)`. -/
theorem mul_convolutionF1 (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) : x * d.convolutionF1 n χ Fp Fn x =
    d.convolutionF2 n χ (fun z v ↦ 2 * z * Fp z v) (fun z v ↦ 2 * z * Fn z v) x := by
  rw [convolutionF1_def, convolutionF2_def, ← two_mul_div_mul_lightConeFoldF1 two_ne_zero,
    ← two_mul_div_mul_lightConeFoldF1 two_ne_zero]
  ring

/-- If the nucleon structure functions vanish outside `(0, 1]`, the transverse structure function of
the deuteron vanishes outside `(0, 2)`. -/
theorem convolutionF1_eq_zero_of_notMem {Fp Fn : ℝ → ℝ → ℝ} {x : ℝ}
    (hFp : ∀ v < d.protonMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fp z v = 0)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fn z v = 0) (hx : x ∉ Ioo (0 : ℝ) 2) :
    d.convolutionF1 n χ Fp Fn x = 0 := by
  have hp := d.ae_protonOffShellDistribution_mem n χ
  have hn := d.ae_neutronOffShellDistribution_mem n χ
  rw [convolutionF1_def, lightConeFoldF1, lightConeFoldF1,
    weightedLightConeFold_eq_zero_of_notMem (hp.mono fun _ h ↦ h.1)
      (hp.mono fun _ h ↦ hFp _ h.2) hx,
    weightedLightConeFold_eq_zero_of_notMem (hn.mono fun _ h ↦ h.1)
      (hn.mono fun _ h ↦ hFn _ h.2) hx,
    add_zero]

/-- The deuteron transverse structure function is nonnegative if those of the nucleons are. -/
theorem convolutionF1_nonneg (hFp : ∀ v < d.protonMass ^ 2, ∀ z, 0 ≤ Fp z v)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 ≤ Fn z v) : 0 ≤ d.convolutionF1 n χ Fp Fn x :=
  add_nonneg
    (weightedLightConeFold_nonneg
      ((d.ae_protonOffShellDistribution_mem n χ).mono fun _ h ↦ div_nonneg zero_le_two h.1.1.le)
      ((d.ae_protonOffShellDistribution_mem n χ).mono fun _ h ↦ hFp _ h.2))
    (weightedLightConeFold_nonneg
      ((d.ae_neutronOffShellDistribution_mem n χ).mono fun _ h ↦ div_nonneg zero_le_two h.1.1.le)
      ((d.ae_neutronOffShellDistribution_mem n χ).mono fun _ h ↦ hFn _ h.2))

/-- For a vanishing d-state probability, polarisations of the same norm have the same transverse
structure function. -/
theorem convolutionF1_eq_of_dStateProbability_eq_zero (h : d.wave.dStateProbability = 0)
    {χ χ' : ℂ² ⊗[ℂ] ℂ²} (hχ : ‖χ‖ = ‖χ'‖) (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ) :
    d.convolutionF1 n χ Fp Fn x = d.convolutionF1 n χ' Fp Fn x := by
  rw [convolutionF1_def, convolutionF1_def,
    d.protonOffShellDistribution_eq_of_dStateProbability_eq_zero n h hχ,
    d.neutronOffShellDistribution_eq_of_dStateProbability_eq_zero n h hχ]

section Moment

variable {Fp Fn : ℝ → ℝ → ℝ} {Cp Cn : ℝ}
  (hFp : Measurable (Function.uncurry Fp)) (hFn : Measurable (Function.uncurry Fn))
  (hip : ∀ v < d.protonMass ^ 2, IntegrableOn (Fp · v) (Ioi 0))
  (hin : ∀ v < d.neutronMass ^ 2, IntegrableOn (Fn · v) (Ioi 0))
  (hCp : ∀ v < d.protonMass ^ 2, ∫ z in Ioi 0, |Fp z v| ≤ Cp)
  (hCn : ∀ v < d.neutronMass ^ 2, ∫ z in Ioi 0, |Fn z v| ≤ Cn)

include hFp hFn hip hin hCp hCn

/-- The transverse structure function of the deuteron is integrable over `x > 0` if those of the
nucleons are integrable over `z > 0`, uniformly in the invariant mass. -/
theorem integrableOn_convolutionF1 : IntegrableOn (d.convolutionF1 n χ Fp Fn) (Ioi 0) := by
  have hp := d.ae_protonOffShellDistribution_mem n χ
  have hn := d.ae_neutronOffShellDistribution_mem n χ
  exact (integrableOn_lightConeFoldF1 (hp.mono fun _ h ↦ h.1.1) hFp (hp.mono fun _ h ↦ hip _ h.2)
    (integrable_setIntegral_Ioi_abs hFp (hp.mono fun _ h ↦ hCp _ h.2)) 2).add
      (integrableOn_lightConeFoldF1 (hn.mono fun _ h ↦ h.1.1) hFn (hn.mono fun _ h ↦ hin _ h.2)
        (integrable_setIntegral_Ioi_abs hFn (hn.mono fun _ h ↦ hCn _ h.2)) 2)

/-- **The first moment of the transverse structure function.** Let the nucleon structure functions
be integrable over `z > 0`, uniformly in the invariant mass, with integrals `Ip` and `In` that do
not depend on it. Then for a polarisation `χ` in the spin triplet the integral of the transverse
structure function of the deuteron over `x > 0` is `2 (Ip + In) ‖χ‖²`: it depends on the
polarisation only through its norm. -/
theorem setIntegral_Ioi_convolutionF1 {Ip In : ℝ}
    (hIp : ∀ v < d.protonMass ^ 2, ∫ z in Ioi 0, Fp z v = Ip)
    (hIn : ∀ v < d.neutronMass ^ 2, ∫ z in Ioi 0, Fn z v = In)
    {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ∫ x in Ioi 0, d.convolutionF1 n χ Fp Fn x = 2 * (Ip + In) * ‖χ‖ ^ 2 := by
  have hp := d.ae_protonOffShellDistribution_mem n χ
  have hn := d.ae_neutronOffShellDistribution_mem n χ
  have hp0 : ∀ᵐ p ∂d.protonOffShellDistribution n χ, 0 < p.1 := hp.mono fun _ h ↦ h.1.1
  have hn0 : ∀ᵐ p ∂d.neutronOffShellDistribution n χ, 0 < p.1 := hn.mono fun _ h ↦ h.1.1
  have hp1 := integrable_setIntegral_Ioi_abs hFp (hp.mono fun _ h ↦ hCp _ h.2)
  have hn1 := integrable_setIntegral_Ioi_abs hFn (hn.mono fun _ h ↦ hCn _ h.2)
  have hpi := hp.mono fun _ h ↦ hip _ h.2
  have hni := hn.mono fun _ h ↦ hin _ h.2
  simp only [convolutionF1_def]
  rw [integral_add (integrableOn_lightConeFoldF1 hp0 hFp hpi hp1 2)
      (integrableOn_lightConeFoldF1 hn0 hFn hni hn1 2),
    setIntegral_Ioi_lightConeFoldF1 hp0 hFp hpi hp1,
    setIntegral_Ioi_lightConeFoldF1 hn0 hFn hni hn1,
    integral_congr_ae (hp.mono fun _ h ↦ hIp _ h.2),
    integral_congr_ae (hn.mono fun _ h ↦ hIn _ h.2)]
  simp only [integral_const, measureReal_def, d.protonOffShellDistribution_univ n hχ,
    d.neutronOffShellDistribution_univ n hχ, ENNReal.toReal_pow, toReal_eNorm, smul_eq_mul]
  ring

end Moment

end EpsilonEridani.Particles.Nuclei.Deuteron

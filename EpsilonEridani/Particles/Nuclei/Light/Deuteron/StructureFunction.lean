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
* `F₂^D` vanishes for `x` outside `(0, 2)` (`Deuteron.convolutionF2_eq_zero_of_notMem`).
* It is positive at `x > 0` exactly when one of the nucleons has light-cone fractions `α > x` with
  positive probability (`Deuteron.convolutionF2_pos_iff`), and for every spin-triplet
  polarisation it extends above `x = 1`, the limit for a nucleon with an equal share of the
  momentum (`Deuteron.exists_one_lt_convolutionF2_pos`).
* It extends above `x_N = 1`, the limit for a free nucleon at rest, exactly when a nucleon has
  light-cone fractions `α > 2 m / M` with positive probability
  (`Deuteron.exists_one_lt_convolutionF2_mul_pos_iff`). For the physical masses `2 m / M` slightly
  exceeds one, so this is a condition on the wave function and does not follow from the previous
  statement: the relative motion has to outweigh the binding.
* If the nucleon structure functions do not depend on the invariant mass, only the light-cone
  momentum distributions of the nucleons enter
  (`Deuteron.convolutionF2_eq_integral_lightConeDistribution`).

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

/-- The joint distribution of the neutron is quadratic in the polarisation. -/
@[simp]
theorem neutronOffShellDistribution_smul_right (c : ℂ) :
    d.neutronOffShellDistribution n (c • χ) = ‖c‖ₑ ^ 2 • d.neutronOffShellDistribution n χ := by
  simp only [neutronOffShellDistribution_def, DeuteronWave.momentumDistribution_smul_right,
    twoBodyOffShellDistribution_smul_right]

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
direction opposite to the virtual photon. -/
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
theorem convolutionF2_smul_right (c : ℂ) :
    d.convolutionF2 n (c • χ) Fp Fn x = ‖c‖ ^ 2 * d.convolutionF2 n χ Fp Fn x := by
  simp [convolutionF2_def, mul_add]

variable {Fp Fn x}

/-- For nucleon structure functions that do not depend on the invariant mass, the deuteron
structure function is determined by the light-cone momentum distributions of the nucleons:
`F₂^D(x) = ∫ f_p(x / α) dρ_p(α) + ∫ f_n(x / α) dρ_n(α)`. -/
theorem convolutionF2_eq_integral_lightConeDistribution {fp fn : ℝ → ℝ}
    (hfp : Measurable fp) (hfn : Measurable fn) :
    d.convolutionF2 n χ (fun z _ ↦ fp z) (fun z _ ↦ fn z) x =
      ∫ α, fp (x / α) ∂d.protonLightConeDistribution n χ +
        ∫ α, fn (x / α) ∂d.neutronLightConeDistribution n χ := by
  have hdiv : Measurable fun α : ℝ ↦ x / α := measurable_const.div measurable_id
  rw [convolutionF2_def,
    lightConeFold_eq_integral_fst (f := fp) (.of_forall fun _ _ ↦ rfl)
      (hfp.comp hdiv).aestronglyMeasurable,
    lightConeFold_eq_integral_fst (f := fn) (.of_forall fun _ _ ↦ rfl)
      (hfn.comp hdiv).aestronglyMeasurable,
    fst_protonOffShellDistribution, fst_neutronOffShellDistribution]

/-- **The support of the deuteron structure function.** If the nucleon structure functions vanish
outside `(0, 1]`, that of the deuteron vanishes outside `(0, 2)`. -/
theorem convolutionF2_eq_zero_of_notMem
    (hFp : ∀ v < d.protonMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fp z v = 0)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fn z v = 0) (hx : x ∉ Ioo (0 : ℝ) 2) :
    d.convolutionF2 n χ Fp Fn x = 0 := by
  have hp := d.ae_protonOffShellDistribution_mem n χ
  have hn := d.ae_neutronOffShellDistribution_mem n χ
  rw [convolutionF2_def,
    lightConeFold_eq_zero_of_notMem (hp.mono fun _ h ↦ h.1) (hp.mono fun _ h ↦ hFp _ h.2) hx,
    lightConeFold_eq_zero_of_notMem (hn.mono fun _ h ↦ h.1) (hn.mono fun _ h ↦ hFn _ h.2) hx,
    add_zero]

/-- The deuteron structure function is nonnegative if those of the nucleons are. -/
theorem convolutionF2_nonneg (hFp : ∀ v < d.protonMass ^ 2, ∀ z, 0 ≤ Fp z v)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 ≤ Fn z v) : 0 ≤ d.convolutionF2 n χ Fp Fn x :=
  add_nonneg
    (lightConeFold_nonneg ((d.ae_protonOffShellDistribution_mem n χ).mono fun _ h ↦ hFp _ h.2))
    (lightConeFold_nonneg ((d.ae_neutronOffShellDistribution_mem n χ).mono fun _ h ↦ hFn _ h.2))

/-! ### The reach in the Bjorken variable -/

section Reach

variable
  (hFp : ∀ v < d.protonMass ^ 2, ∀ z, 0 ≤ Fp z v)
  (hFn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 ≤ Fn z v)
  (hp : ∀ v < d.protonMass ^ 2, ∀ z, 0 < Fp z v ↔ z ∈ Ioo 0 1)
  (hn : ∀ v < d.neutronMass ^ 2, ∀ z, 0 < Fn z v ↔ z ∈ Ioo 0 1)

include hFp hFn hp hn

/-- **The reach of the deuteron structure function.** For nonnegative nucleon structure functions
that are positive exactly on `(0, 1)`, the deuteron structure function is positive at `x > 0`
exactly when one of the nucleons has light-cone fractions `α > x` with positive probability. -/
theorem convolutionF2_pos_iff (hx : 0 < x)
    (hip : Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
    (hin : Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ)) :
    0 < d.convolutionF2 n χ Fp Fn x ↔
      (d.protonLightConeDistribution n χ + d.neutronLightConeDistribution n χ) (Ioi x) ≠ 0 := by
  have hmp := d.ae_protonOffShellDistribution_mem n χ
  have hmn := d.ae_neutronOffShellDistribution_mem n χ
  have h0p := lightConeFold_nonneg (x := x) (hmp.mono fun _ h ↦ hFp _ h.2)
  have h0n := lightConeFold_nonneg (x := x) (hmn.mono fun _ h ↦ hFn _ h.2)
  have hposp := lightConeFold_pos_iff hx (hmp.mono fun _ h ↦ h.1.1)
    (hmp.mono fun _ h ↦ hFp _ h.2) (hmp.mono fun _ h ↦ hp _ h.2) hip
  have hposn := lightConeFold_pos_iff hx (hmn.mono fun _ h ↦ h.1.1)
    (hmn.mono fun _ h ↦ hFn _ h.2) (hmn.mono fun _ h ↦ hn _ h.2) hin
  rw [fst_protonOffShellDistribution] at hposp
  rw [fst_neutronOffShellDistribution] at hposn
  rw [convolutionF2_def, (add_nonneg h0p h0n).lt_iff_ne', ne_eq,
    add_eq_zero_iff_of_nonneg h0p h0n, not_and_or, ← ne_eq, ← ne_eq, ← h0p.lt_iff_ne',
    ← h0n.lt_iff_ne', hposp, hposn, ← not_and_or, add_apply, ne_eq,
    add_eq_zero]

variable
  (hip : ∀ x, 0 < x →
    Integrable (fun p : ℝ × ℝ ↦ Fp (x / p.1) p.2) (d.protonOffShellDistribution n χ))
  (hin : ∀ x, 0 < x →
    Integrable (fun p : ℝ × ℝ ↦ Fn (x / p.1) p.2) (d.neutronOffShellDistribution n χ))

include hip hin

/-- For nonnegative nucleon structure functions that are positive exactly on `(0, 1)`, the deuteron
structure function extends above `x = a` exactly when one of the nucleons has light-cone fractions
`α > a` with positive probability. -/
theorem exists_lt_convolutionF2_pos_iff {a : ℝ} (ha : 0 ≤ a) :
    (∃ x, a < x ∧ 0 < d.convolutionF2 n χ Fp Fn x) ↔
      (d.protonLightConeDistribution n χ + d.neutronLightConeDistribution n χ) (Ioi a) ≠ 0 := by
  constructor
  · rintro ⟨x, hax, hx⟩
    have h0 := ha.trans_lt hax
    exact fun h ↦ (d.convolutionF2_pos_iff n χ hFp hFn hp hn h0 (hip x h0) (hin x h0)).1 hx
      (measure_mono_null (Ioi_subset_Ioi hax.le) h)
  · intro h
    -- `(a, ∞)` is the increasing union of the half-lines `(u i, ∞)` with `u i` decreasing to `a`.
    obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto a
    rw [← (isGLB_of_tendsto_atTop hanti.antitone hlim).iUnion_Ioi_eq, ne_eq,
      measure_iUnion_null_iff, not_forall] at h
    obtain ⟨i, hi⟩ := h
    have h0 := ha.trans_lt (hu i)
    exact ⟨u i, hu i,
      (d.convolutionF2_pos_iff n χ hFp hFn hp hn h0 (hip _ h0) (hin _ h0)).2 hi⟩

/-- The deuteron structure function extends above one in the Bjorken variable
`x_N = x M / (2 m)` normalised to a nucleon mass `m`, the region closed to a free nucleon, exactly
when one of the nucleons has light-cone fractions `α > 2 m / M` with positive probability. -/
theorem exists_one_lt_convolutionF2_mul_pos_iff {m : ℝ} (hm : 0 < m) :
    (∃ xN, 1 < xN ∧ 0 < d.convolutionF2 n χ Fp Fn (2 * m / d.mass * xN)) ↔
      (d.protonLightConeDistribution n χ + d.neutronLightConeDistribution n χ)
        (Ioi (2 * m / d.mass)) ≠ 0 := by
  have hr : 0 < 2 * m / d.mass := div_pos (by positivity) d.mass_pos
  rw [← d.exists_lt_convolutionF2_pos_iff n χ hFp hFn hp hn hip hin hr.le]
  constructor
  · rintro ⟨xN, h1, hpos⟩
    exact ⟨_, lt_mul_of_one_lt_right hr h1, hpos⟩
  · rintro ⟨x, h1, hpos⟩
    exact ⟨x / (2 * m / d.mass), (one_lt_div hr).2 h1, by rwa [mul_div_cancel₀ _ hr.ne']⟩

/-- **The deuteron structure function extends above `x = 1`.** For every nonzero polarisation in
the spin triplet, and nonnegative nucleon structure functions that are positive exactly on
`(0, 1)`, the deuteron structure function is positive at some `x > 1`: the relative motion of the
nucleons takes one of them above an equal share of the light-cone momentum. -/
theorem exists_one_lt_convolutionF2_pos (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) (h0 : χ ≠ 0) :
    ∃ x, 1 < x ∧ 0 < d.convolutionF2 n χ Fp Fn x := by
  rw [d.exists_lt_convolutionF2_pos_iff n χ hFp hFn hp hn hip hin zero_le_one,
    protonLightConeDistribution_def, neutronLightConeDistribution_def]
  refine twoBodyLightConeDistribution_add_swap_Ioi_one_ne_zero _ _ d.protonMass_pos.ne'
    (ne_zero_of_mem_unit_sphere n) (d.wave.momentumDistribution_absolutelyContinuous χ) fun h ↦ ?_
  have hnorm := d.wave.momentumDistribution_univ hχ
  rw [h, FunLike.coe_zero, Pi.zero_apply, eq_comm, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero]
    at hnorm
  exact h0 hnorm

end Reach

end EpsilonEridani.Particles.Nuclei.Deuteron

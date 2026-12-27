/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.Wave
public import EpsilonEridani.QFT.Scattering.Kinematics.TwoBody

/-!
# The deuteron as a two-nucleon bound state

A `Deuteron` is the bound state of a proton and a neutron: the proton mass `m_p`, the neutron mass
`m_n` and the deuteron mass `M` as explicit real parameters, together with a deuteron wave
function `DeuteronWave`, the pair of `r`-weighted radial amplitudes of the `³S₁` and `³D₁`
channels with total weight one. The masses are never replaced by a common nucleon mass and no
heavy-nucleus limit is taken: the binding energy is a small fraction of the mass, and it is the
whole effect.

The deuteron's quantum numbers, total angular momentum `1`, positive parity and isospin `0`, are
those of the channels of its wave function. The two-nucleon channels with `J = 1` and positive
parity are exactly `³S₁` and `³D₁` (`ChannelLabel.eq_tripletS1_or_eq_tripletD1_iff`), and they
are allowed by the Pauli principle exactly in isospin `0`; so the amplitude
`DeuteronWave.channelAmplitude` of the wave function vanishes in every channel without these
quantum numbers (`DeuteronWave.J_eq_one_and_orbitalParity_eq_one_of_channelAmplitude_ne_zero`,
`DeuteronWave.pauliAllowed_zero_of_channelAmplitude_ne_zero`,
`DeuteronWave.not_pauliAllowed_one_of_channelAmplitude_ne_zero`). Whether a given
nucleon-nucleon interaction has such a bound state, and only one, is a property of the
interaction, not of this structure.

The mass lies below the threshold `m_p + m_n`, and above each nucleon mass. The *binding energy*
is `B = m_p + m_n - M` (`Deuteron.bindingEnergy`), so `0 < B < min m_p m_n`.

The *binding momentum* `κ` (`Deuteron.bindingMomentum`) is the magnitude of the imaginary relative
momentum `i κ` of the two nucleons at the bound-state pole: in the rest frame of the deuteron, a
proton and a neutron on their mass shells with three-momenta `± i κ` have energies
`√(m_p ^ 2 - κ ^ 2)` and `√(m_n ^ 2 - κ ^ 2)`, and these add up to `M`
(`Deuteron.sqrt_add_sqrt_eq_mass`), with `κ` the only such momentum `k ≥ 0`
(`Deuteron.sqrt_add_sqrt_eq_mass_iff`). Explicitly
`κ ^ 2 = ((m_p + m_n) ^ 2 - M ^ 2) (M ^ 2 - (m_p - m_n) ^ 2) / (4 M ^ 2)`
(`Deuteron.bindingMomentum_sq_eq_mul_div`), minus the Källén function `λ(M ^ 2, m_p ^ 2, m_n ^ 2)`
(`QFT.Scattering.Kinematics.kallen`, negative here by `Deuteron.kallen_neg`) over `4 M ^ 2`
(`Deuteron.bindingMomentum_sq`). These are the general two-body bound-state kinematics of
`EpsilonEridani.QFT.Scattering.Kinematics.TwoBody` applied to the masses `(M, m_p, m_n)`: the
proton energy is `twoBodyEnergy M m_p m_n`, the neutron energy `twoBodyEnergy M m_n m_p`, and the
binding momentum and the reduced mass are `bindingMomentum M m_p m_n` and
`reducedMass m_p m_n`. This is the binding momentum at which the
asymptotic s-state normalisation `DeuteronWave.HasAsymptoticSStateNormalization` of the physical
deuteron is quoted; a non-relativistic potential model of reduced mass `μ` has the s-wave tail
`exp (-√(2 μ B) r)` instead.

The non-relativistic binding momentum `√(2 μ B)`, with the reduced mass `μ = m_p m_n / (m_p + m_n)`
(`Deuteron.reducedMass`), is an upper bound: `κ ^ 2 ≤ 2 μ B`
(`Deuteron.bindingMomentum_sq_le`), and for equal nucleon masses `m` the exact value is
`κ ^ 2 = m B - B ^ 2 / 4` (`Deuteron.bindingMomentum_sq_of_protonMass_eq_neutronMass`).

## Main definitions

* `Deuteron`: the proton, neutron and deuteron masses with `m_p, m_n < M < m_p + m_n`, and a
  deuteron wave function.
* `Deuteron.bindingEnergy`: `B = m_p + m_n - M`.
* `Deuteron.reducedMass`: `μ = m_p m_n / (m_p + m_n)`.
* `Deuteron.protonEnergy`, `Deuteron.neutronEnergy`: the energies
  `(M ^ 2 ± (m_p ^ 2 - m_n ^ 2)) / (2 M)` of the two nucleons in the deuteron rest frame at the
  bound-state pole.
* `Deuteron.bindingMomentum`: the binding momentum `κ`.

Each is the general two-body object of `EpsilonEridani.QFT.Scattering.Kinematics.TwoBody` at the
deuteron's masses.

## Main statements

* `Deuteron.bindingEnergy_pos`, `Deuteron.bindingEnergy_lt_protonMass`,
  `Deuteron.bindingEnergy_lt_neutronMass`: `0 < B < min m_p m_n`.
* `Deuteron.protonEnergy_add_neutronEnergy`: the two energies add up to `M`.
* `Deuteron.protonEnergy_sq_add_bindingMomentum_sq`,
  `Deuteron.neutronEnergy_sq_add_bindingMomentum_sq`: each nucleon is on its mass shell with
  relative momentum `i κ`, `E ^ 2 = m ^ 2 - κ ^ 2`.
* `Deuteron.sqrt_add_sqrt_eq_mass`, `Deuteron.sqrt_add_sqrt_eq_mass_iff`: the bound-state
  condition `√(m_p ^ 2 - κ ^ 2) + √(m_n ^ 2 - κ ^ 2) = M` and its uniqueness.
* `Deuteron.bindingMomentum_sq`, `Deuteron.bindingMomentum_sq_eq_mul_div`:
  `κ ^ 2 = -λ(M ^ 2, m_p ^ 2, m_n ^ 2) / (4 M ^ 2)`, and its factorised form.
* `Deuteron.bindingMomentum_sq_le`: `κ ^ 2 ≤ 2 μ B`.
* `Deuteron.bindingMomentum_sq_of_protonMass_eq_neutronMass`: `κ ^ 2 = m B - B ^ 2 / 4` for
  equal nucleon masses.

## References

* J. J. de Swart, C. P. F. Terheggen and V. G. J. Stoks, *The low-energy np scattering parameters
  and the deuteron*, arXiv:nucl-th/9509032 (1995), §3 (the relativistic relation between the
  deuteron binding energy and the binding momentum).
* E. Byckling and K. Kajantie, *Particle Kinematics*, Wiley (1973), §II.3 (two-body kinematics
  and the Källén function).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei

open QFT.Scattering.Kinematics (kallen kallen_right_comm kallen_sq_sq_neg
  twoBodyEnergy twoBodyEnergy_add_twoBodyEnergy twoBodyEnergy_pos
  twoBodyEnergy_sq_add_bindingMomentum_sq bindingMomentum_comm bindingMomentum_lt
  sqrt_sq_sub_bindingMomentum_sq sqrt_add_sqrt_bindingMomentum_eq
  sqrt_add_sqrt_eq_iff_eq_bindingMomentum)

/-- The deuteron as a bound state of a proton and a neutron: the proton mass `m_p`, the neutron
mass `m_n`, the deuteron mass `M` and the deuteron wave function.

The mass is below the threshold `m_p + m_n`, so the state is bound, and above each nucleon mass,
so that the binding energy is smaller than either nucleon mass and each nucleon carries positive
energy in the deuteron rest frame. Positivity of the three masses follows. The deuteron's total
angular momentum `1`, positive parity and isospin `0` are carried by the channels of the wave
function (`DeuteronWave.channelAmplitude`). -/
@[ext]
structure Deuteron where
  /-- The proton mass `m_p`. -/
  protonMass : ℝ
  /-- The neutron mass `m_n`. -/
  neutronMass : ℝ
  /-- The deuteron mass `M`. -/
  mass : ℝ
  /-- The wave function: the `r`-weighted `³S₁` and `³D₁` radial amplitudes. -/
  wave : DeuteronWave
  /-- The deuteron is heavier than the proton. -/
  protonMass_lt_mass : protonMass < mass
  /-- The deuteron is heavier than the neutron. -/
  neutronMass_lt_mass : neutronMass < mass
  /-- The deuteron is bound: its mass is below the proton-neutron threshold. -/
  mass_lt_protonMass_add_neutronMass : mass < protonMass + neutronMass

namespace Deuteron

variable (d : Deuteron)

/-! ### Masses and the binding energy -/

theorem neutronMass_pos : 0 < d.neutronMass := by
  linarith [d.protonMass_lt_mass, d.mass_lt_protonMass_add_neutronMass]

theorem protonMass_pos : 0 < d.protonMass := by
  linarith [d.neutronMass_lt_mass, d.mass_lt_protonMass_add_neutronMass]

theorem mass_pos : 0 < d.mass :=
  d.protonMass_pos.trans d.protonMass_lt_mass

/-- The squared nucleon masses differ by less than the squared deuteron mass,
`|m_p ^ 2 - m_n ^ 2| < M ^ 2`: both nucleons carry positive energy at the bound-state pole. -/
theorem abs_protonMass_sq_sub_neutronMass_sq_lt_mass_sq :
    |d.protonMass ^ 2 - d.neutronMass ^ 2| < d.mass ^ 2 :=
  abs_sub_lt_of_nonneg_of_lt (sq_nonneg _)
    (pow_lt_pow_left₀ d.protonMass_lt_mass d.protonMass_pos.le two_ne_zero) (sq_nonneg _)
    (pow_lt_pow_left₀ d.neutronMass_lt_mass d.neutronMass_pos.le two_ne_zero)

theorem protonMass_sq_sub_neutronMass_sq_lt_mass_sq :
    d.protonMass ^ 2 - d.neutronMass ^ 2 < d.mass ^ 2 :=
  (abs_sub_lt_iff.1 d.abs_protonMass_sq_sub_neutronMass_sq_lt_mass_sq).1

theorem neutronMass_sq_sub_protonMass_sq_lt_mass_sq :
    d.neutronMass ^ 2 - d.protonMass ^ 2 < d.mass ^ 2 :=
  (abs_sub_lt_iff.1 d.abs_protonMass_sq_sub_neutronMass_sq_lt_mass_sq).2

/-- The deuteron lies above the pseudo-threshold `|m_p - m_n|`. -/
theorem abs_protonMass_sub_neutronMass_lt_mass : |d.protonMass - d.neutronMass| < d.mass :=
  abs_sub_lt_iff.2 ⟨by linarith [d.protonMass_lt_mass, d.neutronMass_pos],
    by linarith [d.neutronMass_lt_mass, d.protonMass_pos]⟩

/-- The binding energy `B = m_p + m_n - M`: the energy needed to separate the deuteron into a
free proton and a free neutron at rest. -/
def bindingEnergy : ℝ := d.protonMass + d.neutronMass - d.mass

theorem bindingEnergy_def : d.bindingEnergy = d.protonMass + d.neutronMass - d.mass := (rfl)

/-- The deuteron mass is the threshold less the binding energy, `M = m_p + m_n - B`. -/
@[simp]
theorem protonMass_add_neutronMass_sub_bindingEnergy :
    d.protonMass + d.neutronMass - d.bindingEnergy = d.mass := by
  rw [bindingEnergy_def]
  ring

/-- The binding energy is positive: the deuteron is bound. -/
theorem bindingEnergy_pos : 0 < d.bindingEnergy := by
  rw [bindingEnergy_def]
  linarith [d.mass_lt_protonMass_add_neutronMass]

/-- The binding energy is smaller than the proton mass. -/
theorem bindingEnergy_lt_protonMass : d.bindingEnergy < d.protonMass := by
  rw [bindingEnergy_def]
  linarith [d.neutronMass_lt_mass]

/-- The binding energy is smaller than the neutron mass. -/
theorem bindingEnergy_lt_neutronMass : d.bindingEnergy < d.neutronMass := by
  rw [bindingEnergy_def]
  linarith [d.protonMass_lt_mass]

/-- The triangle function `λ(M ^ 2, m_p ^ 2, m_n ^ 2)` is negative: the deuteron lies between
the pseudo-threshold and the threshold. -/
theorem kallen_neg : kallen (d.mass ^ 2) (d.protonMass ^ 2) (d.neutronMass ^ 2) < 0 :=
  kallen_sq_sq_neg d.abs_protonMass_sub_neutronMass_lt_mass d.mass_lt_protonMass_add_neutronMass

/-- `Deuteron.kallen_neg` with the nucleon masses in the order neutron, proton. -/
theorem kallen_neg' : kallen (d.mass ^ 2) (d.neutronMass ^ 2) (d.protonMass ^ 2) < 0 := by
  rw [kallen_right_comm]
  exact d.kallen_neg

/-- The reduced mass `μ = m_p m_n / (m_p + m_n)` of the proton-neutron pair, the inertial mass of
their relative motion. -/
def reducedMass : ℝ := QFT.Scattering.Kinematics.reducedMass d.protonMass d.neutronMass

theorem reducedMass_def :
    d.reducedMass = QFT.Scattering.Kinematics.reducedMass d.protonMass d.neutronMass := (rfl)

theorem reducedMass_pos : 0 < d.reducedMass :=
  QFT.Scattering.Kinematics.reducedMass_pos d.protonMass_pos d.neutronMass_pos

/-! ### The nucleon energies at the bound-state pole -/

/-- The energy `E_p = (M ^ 2 + m_p ^ 2 - m_n ^ 2) / (2 M)` of the proton in the deuteron rest
frame at the bound-state pole, where the proton and the neutron are on their mass shells with
imaginary three-momenta `± i κ`, `κ = Deuteron.bindingMomentum`. -/
def protonEnergy : ℝ := twoBodyEnergy d.mass d.protonMass d.neutronMass

/-- The energy `E_n = (M ^ 2 + m_n ^ 2 - m_p ^ 2) / (2 M)` of the neutron in the deuteron rest
frame at the bound-state pole, where the proton and the neutron are on their mass shells with
imaginary three-momenta `± i κ`, `κ = Deuteron.bindingMomentum`. -/
def neutronEnergy : ℝ := twoBodyEnergy d.mass d.neutronMass d.protonMass

theorem protonEnergy_def : d.protonEnergy = twoBodyEnergy d.mass d.protonMass d.neutronMass :=
  (rfl)

theorem neutronEnergy_def : d.neutronEnergy = twoBodyEnergy d.mass d.neutronMass d.protonMass :=
  (rfl)

/-- The proton and neutron energies add up to the deuteron mass. -/
@[simp]
theorem protonEnergy_add_neutronEnergy : d.protonEnergy + d.neutronEnergy = d.mass :=
  twoBodyEnergy_add_twoBodyEnergy d.mass_pos.ne' _ _

theorem protonEnergy_pos : 0 < d.protonEnergy :=
  twoBodyEnergy_pos d.mass_pos d.neutronMass_sq_sub_protonMass_sq_lt_mass_sq

theorem neutronEnergy_pos : 0 < d.neutronEnergy :=
  twoBodyEnergy_pos d.mass_pos d.protonMass_sq_sub_neutronMass_sq_lt_mass_sq

/-! ### The binding momentum -/

/-- The binding momentum `κ`, the magnitude of the imaginary relative momentum `i κ` of the proton
and the neutron at the bound-state pole:
`κ = √(((m_p + m_n) ^ 2 - M ^ 2) (M ^ 2 - (m_p - m_n) ^ 2)) / (2 M)`, the square root of minus
the Källén function `λ(M ^ 2, m_p ^ 2, m_n ^ 2)` (`kallen`) over `2 M`. -/
def bindingMomentum : ℝ :=
  QFT.Scattering.Kinematics.bindingMomentum d.mass d.protonMass d.neutronMass

theorem bindingMomentum_def :
    d.bindingMomentum =
      QFT.Scattering.Kinematics.bindingMomentum d.mass d.protonMass d.neutronMass := (rfl)

/-- The binding momentum with the nucleon masses in the order neutron, proton. -/
theorem bindingMomentum_def' :
    d.bindingMomentum =
      QFT.Scattering.Kinematics.bindingMomentum d.mass d.neutronMass d.protonMass := by
  rw [bindingMomentum_def, bindingMomentum_comm]

/-- The square of the binding momentum is minus the Källén function over `4 M ^ 2`,
`κ ^ 2 = -λ(M ^ 2, m_p ^ 2, m_n ^ 2) / (4 M ^ 2)`. -/
theorem bindingMomentum_sq : d.bindingMomentum ^ 2 =
    -kallen (d.mass ^ 2) (d.protonMass ^ 2) (d.neutronMass ^ 2) / (4 * d.mass ^ 2) :=
  QFT.Scattering.Kinematics.bindingMomentum_sq d.kallen_neg.le

/-- The square of the binding momentum in factorised form,
`κ ^ 2 = ((m_p + m_n) ^ 2 - M ^ 2) (M ^ 2 - (m_p - m_n) ^ 2) / (4 M ^ 2)`. -/
theorem bindingMomentum_sq_eq_mul_div : d.bindingMomentum ^ 2 =
    ((d.protonMass + d.neutronMass) ^ 2 - d.mass ^ 2) *
      (d.mass ^ 2 - (d.protonMass - d.neutronMass) ^ 2) / (4 * d.mass ^ 2) :=
  QFT.Scattering.Kinematics.bindingMomentum_sq_eq_mul_div d.kallen_neg.le

theorem bindingMomentum_pos : 0 < d.bindingMomentum :=
  QFT.Scattering.Kinematics.bindingMomentum_pos d.mass_pos d.kallen_neg

/-- The proton is on its mass shell with relative momentum `i κ`: `E_p ^ 2 + κ ^ 2 = m_p ^ 2`. -/
@[simp]
theorem protonEnergy_sq_add_bindingMomentum_sq :
    d.protonEnergy ^ 2 + d.bindingMomentum ^ 2 = d.protonMass ^ 2 :=
  twoBodyEnergy_sq_add_bindingMomentum_sq d.mass_pos.ne' d.kallen_neg.le

/-- The neutron is on its mass shell with relative momentum `i κ`: `E_n ^ 2 + κ ^ 2 = m_n ^ 2`. -/
@[simp]
theorem neutronEnergy_sq_add_bindingMomentum_sq :
    d.neutronEnergy ^ 2 + d.bindingMomentum ^ 2 = d.neutronMass ^ 2 := by
  rw [bindingMomentum_def']
  exact twoBodyEnergy_sq_add_bindingMomentum_sq d.mass_pos.ne' d.kallen_neg'.le

/-- The binding momentum is smaller than the proton mass. -/
theorem bindingMomentum_lt_protonMass : d.bindingMomentum < d.protonMass :=
  bindingMomentum_lt d.mass_pos d.kallen_neg.le d.protonMass_pos.le
    d.neutronMass_sq_sub_protonMass_sq_lt_mass_sq

/-- The binding momentum is smaller than the neutron mass. -/
theorem bindingMomentum_lt_neutronMass : d.bindingMomentum < d.neutronMass := by
  rw [bindingMomentum_def']
  exact bindingMomentum_lt d.mass_pos d.kallen_neg'.le d.neutronMass_pos.le
    d.protonMass_sq_sub_neutronMass_sq_lt_mass_sq

/-- The proton energy at the bound-state pole is `√(m_p ^ 2 - κ ^ 2)`. -/
@[simp]
theorem sqrt_protonMass_sq_sub_bindingMomentum_sq :
    √(d.protonMass ^ 2 - d.bindingMomentum ^ 2) = d.protonEnergy :=
  sqrt_sq_sub_bindingMomentum_sq d.mass_pos d.kallen_neg.le
    d.neutronMass_sq_sub_protonMass_sq_lt_mass_sq.le

/-- The neutron energy at the bound-state pole is `√(m_n ^ 2 - κ ^ 2)`. -/
@[simp]
theorem sqrt_neutronMass_sq_sub_bindingMomentum_sq :
    √(d.neutronMass ^ 2 - d.bindingMomentum ^ 2) = d.neutronEnergy := by
  rw [bindingMomentum_def']
  exact sqrt_sq_sub_bindingMomentum_sq d.mass_pos d.kallen_neg'.le
    d.protonMass_sq_sub_neutronMass_sq_lt_mass_sq.le

/-- The bound-state condition: a proton and a neutron on their mass shells with relative
momentum `i κ` have total energy equal to the deuteron mass,
`√(m_p ^ 2 - κ ^ 2) + √(m_n ^ 2 - κ ^ 2) = M`. -/
theorem sqrt_add_sqrt_eq_mass :
    √(d.protonMass ^ 2 - d.bindingMomentum ^ 2) + √(d.neutronMass ^ 2 - d.bindingMomentum ^ 2) =
      d.mass :=
  sqrt_add_sqrt_bindingMomentum_eq d.mass_pos d.kallen_neg.le
    d.abs_protonMass_sq_sub_neutronMass_sq_lt_mass_sq.le

/-- The binding momentum is the only momentum `k ≥ 0` for which a proton and a neutron on their
mass shells with relative momentum `i k` have total energy equal to the deuteron mass. -/
theorem sqrt_add_sqrt_eq_mass_iff {k : ℝ} (hk : 0 ≤ k) :
    √(d.protonMass ^ 2 - k ^ 2) + √(d.neutronMass ^ 2 - k ^ 2) = d.mass ↔
      k = d.bindingMomentum :=
  sqrt_add_sqrt_eq_iff_eq_bindingMomentum d.mass_pos d.kallen_neg.le
    d.abs_protonMass_sq_sub_neutronMass_sq_lt_mass_sq.le hk

/-- The relativistic binding momentum lies below its non-relativistic value `√(2 μ B)`:
`κ ^ 2 ≤ 2 μ B`. -/
theorem bindingMomentum_sq_le :
    d.bindingMomentum ^ 2 ≤ 2 * d.reducedMass * d.bindingEnergy :=
  QFT.Scattering.Kinematics.bindingMomentum_sq_le d.abs_protonMass_sub_neutronMass_lt_mass
    d.mass_lt_protonMass_add_neutronMass

/-- For equal proton and neutron masses `m`, the binding momentum is `κ ^ 2 = m B - B ^ 2 / 4`,
the non-relativistic `2 μ B = m B` with the relativistic correction `- B ^ 2 / 4`. -/
theorem bindingMomentum_sq_of_protonMass_eq_neutronMass (h : d.protonMass = d.neutronMass) :
    d.bindingMomentum ^ 2 = d.protonMass * d.bindingEnergy - d.bindingEnergy ^ 2 / 4 := by
  rw [bindingEnergy_def]
  exact QFT.Scattering.Kinematics.bindingMomentum_sq_of_eq d.mass_pos.ne' d.kallen_neg.le h

end Deuteron

end EpsilonEridani.Particles.Nuclei

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Broadening.CompoundPoisson

/-!
# The formation time of a medium-induced emission and the coherence regimes

A gluon of energy `ω` emitted with transverse momentum `k⊥` separates from its parent parton after
the *formation time* `2 ω / k⊥²`, in units with `ℏ = c = 1`; in the eikonal limit this is also the
formation length along the path. How the scattering centres of a medium contribute to the emission
depends on how the formation length `ℓf` compares with the mean free path `mfp` and with the total
path length `L`:

* `ℓf ≤ mfp`, the incoherent (Bethe–Heitler) regime: each scattering radiates independently;
* `mfp < ℓf < L`, the coherent (Landau–Pomeranchuk–Migdal) regime: the centres within a formation
  length act together;
* `L ≤ ℓf`, the fully coherent (factorisation) regime: the whole medium acts as one centre.

In the medium the transverse momentum is itself accumulated by broadening. With the transport
coefficient `qhat`, the mean squared transverse momentum after the length `ℓ` is `qhat ℓ`, so the
formation length is the solution of `ℓ = 2 ω / (qhat ℓ)`, which is
`mediumFormationTime qhat ω = √(2 ω / qhat)`. It equals the path length `L` exactly at the
*characteristic energy* `omegaC qhat L = qhat L² / 2`. The characteristic energy is thus a
consequence of the coherence condition. In terms of the emission energy, the coherent regime is the
interval between `omegaC qhat mfp` and `omegaC qhat L`.

## Main definitions

* `formationTime ω kT`: the formation time `2 ω / kT²`.
* `mediumFormationTime qhat ω`: the formation time `√(2 ω / qhat)` of an emission whose transverse
  momentum is accumulated by broadening.
* `omegaC qhat L`: the characteristic energy `qhat L² / 2`.
* `coherenceNumber mfp ℓf`: the number `ℓf / mfp` of mean free paths in a formation length.
* `IncoherentRegime`, `CoherentRegime`, `FullyCoherentRegime`: the three regimes.

## Main results

* `formationTime_eq_iff`, `mediumFormationTime_eq_iff`: the emission energy at which the formation
  length equals a given length, at fixed transverse momentum and in the medium.
* `formationTime_sqrt_integral_norm_sq_harmonicOscillatorKernel_eq_iff`,
  `formationTime_sqrt_integral_norm_sq_compoundPoissonKernel_eq_iff`: the formation time at the
  root-mean-square transverse momentum accumulated over `L` equals `L` exactly when
  `ω = omegaC qhat L`, for the harmonic-oscillator kernel and for the compound Poisson kernel.
* `formationTime_sqrt_mul_eq_iff_mediumFormationTime_eq`: `mediumFormationTime qhat ω` is the only
  positive solution of the self-consistency condition.
* `mediumFormationTime_omegaC`, `omegaC_mediumFormationTime`: for `qhat > 0`, the formation time in
  the medium and the characteristic energy are inverse to each other on the nonnegative reals.
* `incoherentRegime_or_coherentRegime_or_fullyCoherentRegime`,
  `IncoherentRegime.not_coherentRegime`, `FullyCoherentRegime.not_coherentRegime`,
  `IncoherentRegime.not_fullyCoherentRegime`: the regimes are exhaustive, and they are mutually
  exclusive when the mean free path is shorter than the path length.
* `incoherentRegime_formationTime_iff`, `coherentRegime_formationTime_iff`,
  `fullyCoherentRegime_formationTime_iff`: the regimes as ranges of the emission energy at fixed
  transverse momentum.
* `incoherentRegime_mediumFormationTime_iff`, `coherentRegime_mediumFormationTime_iff`,
  `fullyCoherentRegime_mediumFormationTime_iff`: the same for the transverse momentum accumulated
  by broadening, with boundaries `omegaC qhat mfp` and `omegaC qhat L`.

## References

* R. Baier, Yu. L. Dokshitzer, A. H. Mueller, S. Peigné, D. Schiff, *Radiative energy loss of
  high energy quarks and gluons in a finite volume quark-gluon plasma*, Nucl. Phys. B 483 (1997)
  291.
* R. Baier, Yu. L. Dokshitzer, A. H. Mueller, D. Schiff, *Medium-induced radiative energy loss:
  equivalence between the BDMPS and Zakharov formalisms*, Nucl. Phys. B 531 (1998) 403.
-/

public section

open MeasureTheory

namespace EpsilonEridani.Nuclear.Medium

variable {ω kT qhat ℓ ℓf mfp L : ℝ}

/-! ### The formation time -/

/-- The formation time `2 ω / kT²` of an emission of energy `ω` and transverse momentum `kT`, in
units with `ℏ = c = 1`. In the eikonal limit it is also the formation length. At `kT = 0`, where
the emission never forms, it has the conventional value `0`. -/
noncomputable def formationTime (ω kT : ℝ) : ℝ :=
  2 * ω / kT ^ 2

theorem formationTime_def (ω kT : ℝ) : formationTime ω kT = 2 * ω / kT ^ 2 :=
  (rfl)

@[simp]
theorem formationTime_zero_left (kT : ℝ) : formationTime 0 kT = 0 := by
  simp [formationTime_def]

@[simp]
theorem formationTime_zero_right (ω : ℝ) : formationTime ω 0 = 0 := by
  simp [formationTime_def]

/-- The formation time is positive for a positive emission energy and a nonzero transverse
momentum. -/
theorem formationTime_pos (hω : 0 < ω) (hkT : kT ≠ 0) : 0 < formationTime ω kT := by
  rw [formationTime_def]
  positivity

/-- The formation time is at most `ℓ` exactly for emission energies up to `ℓ kT² / 2`. -/
theorem formationTime_le_iff (hkT : kT ≠ 0) : formationTime ω kT ≤ ℓ ↔ ω ≤ ℓ * kT ^ 2 / 2 := by
  rw [formationTime_def, div_le_iff₀ (by positivity), le_div_iff₀' two_pos]

/-- The formation time is at least `ℓ` exactly for emission energies from `ℓ kT² / 2` on. -/
theorem le_formationTime_iff (hkT : kT ≠ 0) : ℓ ≤ formationTime ω kT ↔ ℓ * kT ^ 2 / 2 ≤ ω := by
  rw [formationTime_def, le_div_iff₀ (by positivity), div_le_iff₀' two_pos]

/-- At fixed nonzero transverse momentum the formation time equals `ℓ` exactly at the emission
energy `ℓ kT² / 2`. -/
theorem formationTime_eq_iff (hkT : kT ≠ 0) : formationTime ω kT = ℓ ↔ ω = ℓ * kT ^ 2 / 2 := by
  rw [le_antisymm_iff, formationTime_le_iff hkT, le_formationTime_iff hkT, ← le_antisymm_iff]

/-- At fixed nonzero transverse momentum the formation time is strictly increasing in the emission
energy. -/
theorem strictMono_formationTime (hkT : kT ≠ 0) : StrictMono fun ω ↦ formationTime ω kT := by
  intro ω ω' h
  simp only [formationTime_def]
  gcongr

/-! ### The characteristic energy and the formation time in the medium -/

/-- The characteristic energy `qhat L² / 2` of a medium with transport coefficient `qhat` and path
length `L`: the emission energy at which the formation length in the medium equals `L`, by
`mediumFormationTime_eq_iff`. -/
noncomputable def omegaC (qhat L : ℝ) : ℝ :=
  qhat * L ^ 2 / 2

theorem omegaC_def (qhat L : ℝ) : omegaC qhat L = qhat * L ^ 2 / 2 :=
  (rfl)

@[simp]
theorem omegaC_zero_left (L : ℝ) : omegaC 0 L = 0 := by
  simp [omegaC_def]

@[simp]
theorem omegaC_zero_right (qhat : ℝ) : omegaC qhat 0 = 0 := by
  simp [omegaC_def]

/-- The characteristic energy is positive for a positive transport coefficient and path length. -/
theorem omegaC_pos (hq : 0 < qhat) (hL : 0 < L) : 0 < omegaC qhat L := by
  rw [omegaC_def]
  positivity

/-- The formation time `√(2 ω / qhat)` of an emission of energy `ω` whose transverse momentum is
accumulated by broadening with transport coefficient `qhat`: the solution `ℓ` of
`ℓ = 2 ω / (qhat ℓ)`, by `formationTime_sqrt_mul_eq_iff_mediumFormationTime_eq`. It is meant for
`qhat > 0` and `ω ≥ 0`; for `qhat = 0`, where no transverse momentum is accumulated and the emission
never forms, it has the conventional value `0`. -/
noncomputable def mediumFormationTime (qhat ω : ℝ) : ℝ :=
  √(2 * ω / qhat)

theorem mediumFormationTime_def (qhat ω : ℝ) : mediumFormationTime qhat ω = √(2 * ω / qhat) :=
  (rfl)

@[simp]
theorem mediumFormationTime_zero_left (ω : ℝ) : mediumFormationTime 0 ω = 0 := by
  simp [mediumFormationTime_def]

@[simp]
theorem mediumFormationTime_zero_right (qhat : ℝ) : mediumFormationTime qhat 0 = 0 := by
  simp [mediumFormationTime_def]

/-- The formation time in the medium is nonnegative. -/
theorem mediumFormationTime_nonneg (qhat ω : ℝ) : 0 ≤ mediumFormationTime qhat ω := by
  rw [mediumFormationTime_def]
  positivity

/-- The formation time in the medium is positive for a positive transport coefficient and emission
energy. -/
theorem mediumFormationTime_pos (hq : 0 < qhat) (hω : 0 < ω) : 0 < mediumFormationTime qhat ω := by
  rw [mediumFormationTime_def]
  positivity

/-- The formation time in the medium is at most `ℓ` exactly for emission energies up to the
characteristic energy of the length `ℓ`. -/
theorem mediumFormationTime_le_iff (hq : 0 < qhat) (hℓ : 0 ≤ ℓ) :
    mediumFormationTime qhat ω ≤ ℓ ↔ ω ≤ omegaC qhat ℓ := by
  rw [mediumFormationTime_def, omegaC_def, Real.sqrt_le_left hℓ, div_le_iff₀ hq,
    le_div_iff₀' two_pos, mul_comm qhat]

/-- The formation time in the medium is at least `ℓ > 0` exactly for emission energies from the
characteristic energy of the length `ℓ` on. -/
theorem le_mediumFormationTime_iff (hq : 0 < qhat) (hℓ : 0 < ℓ) :
    ℓ ≤ mediumFormationTime qhat ω ↔ omegaC qhat ℓ ≤ ω := by
  rw [mediumFormationTime_def, omegaC_def, Real.le_sqrt' hℓ, le_div_iff₀ hq,
    div_le_iff₀' two_pos, mul_comm qhat]

/-- The formation time in the medium equals the path length `L` exactly at the characteristic
energy `omegaC qhat L`. -/
theorem mediumFormationTime_eq_iff (hq : 0 < qhat) (hL : 0 < L) :
    mediumFormationTime qhat ω = L ↔ ω = omegaC qhat L := by
  rw [le_antisymm_iff, mediumFormationTime_le_iff hq hL.le, le_mediumFormationTime_iff hq hL,
    ← le_antisymm_iff]

/-- The formation time in the medium at the characteristic energy of the length `L ≥ 0` is `L`. -/
@[simp]
theorem mediumFormationTime_omegaC (hq : 0 < qhat) (hL : 0 ≤ L) :
    mediumFormationTime qhat (omegaC qhat L) = L := by
  obtain rfl | hL := hL.eq_or_lt
  · simp
  · exact (mediumFormationTime_eq_iff hq hL).2 rfl

/-- The characteristic energy of the formation length in the medium at the emission energy `ω ≥ 0`
is `ω`. -/
@[simp]
theorem omegaC_mediumFormationTime (hq : 0 < qhat) (hω : 0 ≤ ω) :
    omegaC qhat (mediumFormationTime qhat ω) = ω := by
  obtain rfl | hω := hω.eq_or_lt
  · simp
  · exact ((mediumFormationTime_eq_iff hq (mediumFormationTime_pos hq hω)).1 rfl).symm

/-- The formation time in the medium is strictly increasing in the emission energy `ω ≥ 0`. -/
theorem strictMonoOn_mediumFormationTime (hq : 0 < qhat) :
    StrictMonoOn (mediumFormationTime qhat) (Set.Ici 0) := by
  intro ω hω ω' _ h
  rw [Set.mem_Ici] at hω
  simp only [mediumFormationTime_def]
  gcongr

/-- The self-consistency condition for the formation length: the formation time at the squared
transverse momentum `qhat ℓ` accumulated over the length `ℓ > 0` equals `ℓ` exactly when `ℓ` is
`mediumFormationTime qhat ω`. -/
theorem formationTime_sqrt_mul_eq_iff_mediumFormationTime_eq (hq : 0 < qhat) (hℓ : 0 < ℓ) :
    formationTime ω √(qhat * ℓ) = ℓ ↔ mediumFormationTime qhat ω = ℓ := by
  rw [mediumFormationTime_eq_iff hq hℓ, formationTime_def, omegaC_def,
    Real.sq_sqrt (by positivity), div_eq_iff (by positivity), eq_div_iff two_ne_zero]
  ring_nf

/-- The formation time in the medium satisfies the self-consistency condition: it is the formation
time at the squared transverse momentum accumulated over its own length. -/
theorem formationTime_sqrt_mul_mediumFormationTime (hq : 0 < qhat) (hω : 0 < ω) :
    formationTime ω √(qhat * mediumFormationTime qhat ω) = mediumFormationTime qhat ω :=
  (formationTime_sqrt_mul_eq_iff_mediumFormationTime_eq hq (mediumFormationTime_pos hq hω)).2 rfl

/-- The characteristic energy from the coherence condition, in the harmonic-oscillator
approximation: the formation time at the root-mean-square transverse momentum accumulated over the
path length `L > 0` equals `L` exactly when the emission energy is `omegaC qhat L`. -/
theorem formationTime_sqrt_integral_norm_sq_harmonicOscillatorKernel_eq_iff (hq : 0 < qhat)
    (hL : 0 < L) :
    formationTime ω √(∫ p, ‖p‖ ^ 2 ∂harmonicOscillatorKernel qhat L) = L ↔
      ω = omegaC qhat L := by
  rw [integral_norm_sq_harmonicOscillatorKernel (by positivity),
    formationTime_sqrt_mul_eq_iff_mediumFormationTime_eq hq hL, mediumFormationTime_eq_iff hq hL]

section CompoundPoisson

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {ν : Measure V}

/-- The characteristic energy from the coherence condition, for a medium with a centred finite
scattering intensity `ν` of positive finite second moment `qhat = ∫ ‖q‖² ∂ν`: the formation time at
the root-mean-square transverse momentum accumulated over the path length `L > 0` equals `L`
exactly when the emission energy is `omegaC qhat L`. -/
theorem formationTime_sqrt_integral_norm_sq_compoundPoissonKernel_eq_iff [InnerProductSpace ℝ V]
    [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V] [IsFiniteMeasure ν]
    (hν : MemLp id 2 ν) (hν0 : ∫ q, q ∂ν = 0) (hq : 0 < ∫ q, ‖q‖ ^ 2 ∂ν) (hL : 0 < L) :
    formationTime ω √(∫ p, ‖p‖ ^ 2 ∂compoundPoissonKernel ν L) = L ↔
      ω = omegaC (∫ q, ‖q‖ ^ 2 ∂ν) L := by
  rw [integral_norm_sq_compoundPoissonKernel_of_integral_eq_zero hν hν0 hL.le, mul_comm L,
    formationTime_sqrt_mul_eq_iff_mediumFormationTime_eq hq hL, mediumFormationTime_eq_iff hq hL]

/-- The characteristic energy of one mean free path, the Bethe–Heitler energy, is half the mean
free path times the mean squared momentum transfer of a single scattering. -/
theorem omegaC_integral_norm_sq_meanFreePath (ν : Measure V) :
    omegaC (∫ q, ‖q‖ ^ 2 ∂ν) (meanFreePath ν) = meanFreePath ν * (⨍ q, ‖q‖ ^ 2 ∂ν) / 2 := by
  rw [omegaC_def, average_eq, meanFreePath_def, smul_eq_mul]
  ring

end CompoundPoisson

/-! ### The three regimes -/

/-- The coherence number `ℓf / mfp`: the number of mean free paths in a formation length `ℓf`. -/
noncomputable def coherenceNumber (mfp ℓf : ℝ) : ℝ :=
  ℓf / mfp

theorem coherenceNumber_def (mfp ℓf : ℝ) : coherenceNumber mfp ℓf = ℓf / mfp :=
  (rfl)

/-- The coherence number of an emission in the medium is the square root of its energy in units of
the characteristic energy of one mean free path. -/
theorem coherenceNumber_mediumFormationTime (hmfp : 0 ≤ mfp) :
    coherenceNumber mfp (mediumFormationTime qhat ω) = √(ω / omegaC qhat mfp) := by
  rw [coherenceNumber_def, mediumFormationTime_def, omegaC_def, div_div_eq_mul_div, mul_comm ω,
    ← div_div, Real.sqrt_div' _ (sq_nonneg mfp), Real.sqrt_sq hmfp]

/-- The incoherent, or Bethe–Heitler, regime: the formation length `ℓf` is at most the mean free
path `mfp`. -/
def IncoherentRegime (mfp ℓf : ℝ) : Prop :=
  ℓf ≤ mfp

/-- The coherent, or Landau–Pomeranchuk–Migdal, regime: the formation length `ℓf` lies strictly
between the mean free path `mfp` and the total path length `L`. -/
def CoherentRegime (mfp L ℓf : ℝ) : Prop :=
  mfp < ℓf ∧ ℓf < L

/-- The fully coherent, or factorisation, regime: the formation length `ℓf` is at least the total
path length `L`. -/
def FullyCoherentRegime (L ℓf : ℝ) : Prop :=
  L ≤ ℓf

@[grind =]
theorem incoherentRegime_iff : IncoherentRegime mfp ℓf ↔ ℓf ≤ mfp :=
  Iff.rfl

@[grind =]
theorem coherentRegime_iff : CoherentRegime mfp L ℓf ↔ mfp < ℓf ∧ ℓf < L :=
  Iff.rfl

@[grind =]
theorem fullyCoherentRegime_iff : FullyCoherentRegime L ℓf ↔ L ≤ ℓf :=
  Iff.rfl

/-- The regime is incoherent exactly when the coherence number is at most one. -/
theorem incoherentRegime_iff_coherenceNumber_le_one (hmfp : 0 < mfp) :
    IncoherentRegime mfp ℓf ↔ coherenceNumber mfp ℓf ≤ 1 := by
  rw [incoherentRegime_iff, coherenceNumber_def, div_le_one hmfp]

/-- The regime is coherent exactly when the coherence number exceeds one while the formation
length remains below the total path length. -/
theorem coherentRegime_iff_one_lt_coherenceNumber_and_lt (hmfp : 0 < mfp) :
    CoherentRegime mfp L ℓf ↔ 1 < coherenceNumber mfp ℓf ∧ ℓf < L := by
  rw [coherentRegime_iff, coherenceNumber_def, one_lt_div hmfp]

/-- Every formation length belongs to one of the three regimes. -/
theorem incoherentRegime_or_coherentRegime_or_fullyCoherentRegime (mfp L ℓf : ℝ) :
    IncoherentRegime mfp ℓf ∨ CoherentRegime mfp L ℓf ∨ FullyCoherentRegime L ℓf := by
  grind

/-- The incoherent and the coherent regime exclude each other. -/
theorem IncoherentRegime.not_coherentRegime (h : IncoherentRegime mfp ℓf) :
    ¬ CoherentRegime mfp L ℓf :=
  fun h' ↦ h'.1.not_ge h

/-- The fully coherent and the coherent regime exclude each other. -/
theorem FullyCoherentRegime.not_coherentRegime (h : FullyCoherentRegime L ℓf) :
    ¬ CoherentRegime mfp L ℓf :=
  fun h' ↦ h'.2.not_ge h

/-- The incoherent and the fully coherent regime exclude each other in a medium longer than the
mean free path. If `L ≤ mfp`, they overlap in the formation lengths from `L` to `mfp`. -/
theorem IncoherentRegime.not_fullyCoherentRegime (h : IncoherentRegime mfp ℓf) (hL : mfp < L) :
    ¬ FullyCoherentRegime L ℓf :=
  fun h' ↦ (hL.trans_le h').not_ge h

/-- A medium admits a coherent regime exactly when it is longer than the mean free path. In
particular, there is none when the path length equals the mean free path. -/
theorem exists_coherentRegime_iff : (∃ ℓf, CoherentRegime mfp L ℓf) ↔ mfp < L :=
  ⟨fun ⟨_, h⟩ ↦ h.1.trans h.2, exists_between⟩

/-! ### The regimes as ranges of the emission energy -/

/-- At fixed transverse momentum, emissions of energy up to `mfp kT² / 2` are incoherent. -/
theorem incoherentRegime_formationTime_iff (hkT : kT ≠ 0) :
    IncoherentRegime mfp (formationTime ω kT) ↔ ω ≤ mfp * kT ^ 2 / 2 := by
  rw [incoherentRegime_iff, formationTime_le_iff hkT]

/-- At fixed transverse momentum, the coherent regime is the range of emission energies between
`mfp kT² / 2` and `L kT² / 2`. -/
theorem coherentRegime_formationTime_iff (hkT : kT ≠ 0) :
    CoherentRegime mfp L (formationTime ω kT) ↔ mfp * kT ^ 2 / 2 < ω ∧ ω < L * kT ^ 2 / 2 := by
  rw [coherentRegime_iff, ← not_le, ← not_le, formationTime_le_iff hkT, le_formationTime_iff hkT,
    not_le, not_le]

/-- At fixed transverse momentum, emissions of energy from `L kT² / 2` on are fully coherent. -/
theorem fullyCoherentRegime_formationTime_iff (hkT : kT ≠ 0) :
    FullyCoherentRegime L (formationTime ω kT) ↔ L * kT ^ 2 / 2 ≤ ω := by
  rw [fullyCoherentRegime_iff, le_formationTime_iff hkT]

/-- In the medium, emissions of energy up to the characteristic energy of one mean free path are
incoherent. -/
theorem incoherentRegime_mediumFormationTime_iff (hq : 0 < qhat) (hmfp : 0 ≤ mfp) :
    IncoherentRegime mfp (mediumFormationTime qhat ω) ↔ ω ≤ omegaC qhat mfp := by
  rw [incoherentRegime_iff, mediumFormationTime_le_iff hq hmfp]

/-- In the medium, the coherent regime is the range of emission energies between the
characteristic energy of one mean free path and that of the total path length. -/
theorem coherentRegime_mediumFormationTime_iff (hq : 0 < qhat) (hmfp : 0 ≤ mfp) (hL : 0 < L) :
    CoherentRegime mfp L (mediumFormationTime qhat ω) ↔
      omegaC qhat mfp < ω ∧ ω < omegaC qhat L := by
  rw [coherentRegime_iff, ← not_le, ← not_le, mediumFormationTime_le_iff hq hmfp,
    le_mediumFormationTime_iff hq hL, not_le, not_le]

/-- In the medium, emissions of energy from the characteristic energy `omegaC qhat L` on are fully
coherent. -/
theorem fullyCoherentRegime_mediumFormationTime_iff (hq : 0 < qhat) (hL : 0 < L) :
    FullyCoherentRegime L (mediumFormationTime qhat ω) ↔ omegaC qhat L ≤ ω := by
  rw [fullyCoherentRegime_iff, le_mediumFormationTime_iff hq hL]

end EpsilonEridani.Nuclear.Medium

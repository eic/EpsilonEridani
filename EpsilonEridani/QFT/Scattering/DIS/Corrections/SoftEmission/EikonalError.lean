/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Eikonal
public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell
public import Mathlib.Analysis.CStarAlgebra.Matrix
import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Interference
import EpsilonEridani.Relativity.Causality.CausallyFollowsExtensions
import EpsilonEridani.Relativity.Fermions.Dirac.Norm
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import PhyslibAlpha.Relativity.Causality.LightCone

/-!
# The error of the eikonal approximation

A charged Dirac particle of mass `m` enters a hard scattering with momentum `p` and leaves it with
momentum `p'`. The tree amplitude for the emission of one photon of momentum `ℓ` and polarisation
`ε` from this line is

  `Q ū' [/ε (/p' + /ℓ + m) Γ / ((p' + ℓ)² - m²) + Γ (/p - /ℓ + m) /ε / ((p - ℓ)² - m²)] u`,

where the matrix `Γ` is the hard vertex. The eikonal approximation replaces it by the amplitude
without the photon times the coupling to the eikonal current, `(J(ℓ)·ε) ū' Γ u`. This file computes
the difference exactly and bounds it.

The dropped terms are the couplings `/ε /ℓ` and `/ℓ /ε` of the photon to the spin of the particle,
the term `ℓ²` in the propagators, and the dependence of the hard vertex on the photon momentum. As
the photon energy `ω = ℓ⁰` goes to zero the eikonal amplitude is at most a constant times `1 / ω`.
At a fixed hard vertex the dropped terms are bounded uniformly in `ω`. The change of the vertex with
the photon momentum is multiplied by the eikonal current, so its contribution is bounded if the
vertex changes by at most a constant times `ω`; this is a hypothesis on the hard process. Under it,
the absolute error times `ω` is at most linear in `ω / E` at fixed external momenta, with `E` the
energy of the particle; the coefficient depends on these momenta. This is not an error relative to
the eikonal amplitude, which can be smaller than `1 / ω` and vanishes for `p = p'`.

The photon may have a mass `λ` up to the mass `m` of the particle, so the estimates apply to an
amplitude regularised with a photon mass. For such a photon `ℓ² ≤ p·ℓ` at every energy, by the
reverse Cauchy-Schwarz inequality, which keeps the propagator before the hard vertex away from its
pole. The constants contain `E - |𝐩|`, which is positive because the particle is massive and
vanishes in the massless limit: the estimate is not uniform for photons collinear with a massless
particle. Energies, and the norms of matrices and spinors, refer to one fixed frame. The
polarisation vector is real; a complex polarisation is a combination of two real ones, in which the
amplitude is linear. The size of a polarisation vector is measured by `|ε⁰| + ‖ε.spatialPart‖`,
which is one for a purely spatial unit vector. The coupling `J(ℓ)·ε` is the eikonal amplitude of
`EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.MultiPhoton` for a single photon.

## Main definitions

* `diracEmissionAmplitude Q p p' m Γ ℓ ε v u`: the tree amplitude for the emission of one photon
  from a Dirac line.

## Main statements

* `diracEmissionAmplitude_self_eq_zero`: the amplitude vanishes for `ε = ℓ` (the Ward identity).
* `diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear`: the exact difference from the
  eikonal amplitude.
* `abs_minkowskiProduct_eikonalCurrent_le`: the coupling of a photon to the eikonal current of any
  finite family of legs is at most a constant over the photon energy.
* `norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_self_le`: at a fixed hard
  vertex the difference is bounded uniformly in the photon energy.
* `norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le`: the same bound including
  the change of the hard vertex with the photon momentum.
* `timeComponent_mul_norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le`: for
  photon energies up to `ω₀` the error times the photon energy is, at fixed external momenta, at
  most a constant times `ω₀ / E`, if the hard vertex changes by at most a constant times the photon
  energy.
* `ae_timeComponent_mul_norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le`: this
  bound on the phase space of a photon of mass `0 < λ ≤ m` and energy at most `ω₀`.

## References

* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. **13** (1961) 379.
* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory* (1995), §6.1.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open DIS.Kinematics Kinematics.PhaseSpace Lorentz Lorentz.Vector MeasureTheory Matrix spaceTime
open Fermion.Dirac.Slash
open scoped Matrix.Norms.L2Operator

variable {p p' ℓ : Vector 3} {m : ℝ} {v u : Fin 4 → ℂ}

/-- The tree amplitude for the emission of a photon of momentum `ℓ` and polarisation `ε` from a
Dirac particle of charge `Q` and mass `m`, which enters the process with momentum `p` and spinor `u`
and leaves it with momentum `p'` and spinor `v`; the hard vertex is the matrix `Γ`. The photon is
emitted after the hard vertex in the first term and before it in the second. The common phase of the
two diagrams is dropped. -/
def diracEmissionAmplitude (Q : ℝ) (p p' : Vector 3) (m : ℝ) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) : ℂ :=
  Q * (diracBilinear v (slash ε * diracMassShellNumerator (p' + ℓ) m * Γ) u /
        ((⟪p' + ℓ, p' + ℓ⟫ₘ - m ^ 2 : ℝ) : ℂ) +
      diracBilinear v (Γ * diracMassShellNumerator (p - ℓ) m * slash ε) u /
        ((⟪p - ℓ, p - ℓ⟫ₘ - m ^ 2 : ℝ) : ℂ))

lemma diracEmissionAmplitude_def (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v u =
      Q * (diracBilinear v (slash ε * diracMassShellNumerator (p' + ℓ) m * Γ) u /
            ((⟪p' + ℓ, p' + ℓ⟫ₘ - m ^ 2 : ℝ) : ℂ) +
          diracBilinear v (Γ * diracMassShellNumerator (p - ℓ) m * slash ε) u /
            ((⟪p - ℓ, p - ℓ⟫ₘ - m ^ 2 : ℝ) : ℂ)) := (rfl)

/-- The emission amplitude is additive in the polarisation. -/
@[simp]
theorem diracEmissionAmplitude_add_polarization (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε ε' : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ (ε + ε') v u =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u + diracEmissionAmplitude Q p p' m Γ ℓ ε' v u := by
  simp only [diracEmissionAmplitude_def, slash_add, add_mul, mul_add, diracBilinear_add]
  ring

/-- The emission amplitude is homogeneous in the polarisation. -/
@[simp]
theorem diracEmissionAmplitude_smul_polarization (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ : Vector 3) (c : ℝ) (ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ (c • ε) v u =
      c * diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, slash_smul, ← Complex.coe_smul, smul_mul_assoc,
    mul_smul_comm, diracBilinear_smul]
  ring

/-- The emission amplitude is additive in the hard vertex. -/
@[simp]
theorem diracEmissionAmplitude_add_vertex (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ Γ' : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m (Γ + Γ') ℓ ε v u =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u + diracEmissionAmplitude Q p p' m Γ' ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, add_mul, mul_add, diracBilinear_add]
  ring

/-- The emission amplitude is homogeneous in the hard vertex. -/
@[simp]
theorem diracEmissionAmplitude_smul_vertex (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (c : ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m (c • Γ) ℓ ε v u =
      c * diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, smul_mul_assoc, mul_smul_comm, diracBilinear_smul]
  ring

/-- The emission amplitude vanishes for zero polarisation. -/
@[simp]
theorem diracEmissionAmplitude_zero_polarization (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ 0 v u = 0 := by
  simp [diracEmissionAmplitude_def]

/-- The emission amplitude is odd in the polarisation. -/
@[simp]
theorem diracEmissionAmplitude_neg_polarization (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ (-ε) v u = -diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, diracSlash_neg, neg_mul, mul_neg, diracBilinear_neg]
  ring

/-- The emission amplitude of a difference of polarisations. -/
@[simp]
theorem diracEmissionAmplitude_sub_polarization (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε ε' : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ (ε - ε') v u =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u - diracEmissionAmplitude Q p p' m Γ ℓ ε' v u := by
  simp only [diracEmissionAmplitude_def, diracSlash_sub, sub_mul, mul_sub, diracBilinear_sub]
  ring

/-- The emission amplitude vanishes for zero hard vertex. -/
@[simp]
theorem diracEmissionAmplitude_zero_vertex (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m 0 ℓ ε v u = 0 := by
  simp [diracEmissionAmplitude_def]

/-- The emission amplitude is odd in the hard vertex. -/
@[simp]
theorem diracEmissionAmplitude_neg_vertex (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m (-Γ) ℓ ε v u = -diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, neg_mul, mul_neg, diracBilinear_neg]
  ring

/-- The emission amplitude of a difference of hard vertices. -/
@[simp]
theorem diracEmissionAmplitude_sub_vertex (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ Γ' : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m (Γ - Γ') ℓ ε v u =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u - diracEmissionAmplitude Q p p' m Γ' ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, sub_mul, mul_sub, diracBilinear_sub]
  ring

/-- The emission amplitude is additive in the outgoing spinor. -/
@[simp]
theorem diracEmissionAmplitude_add_spinor_left (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v v' u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε (v + v') u =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u + diracEmissionAmplitude Q p p' m Γ ℓ ε v' u := by
  simp only [diracEmissionAmplitude_def, diracBilinear_add_left]
  ring

/-- The emission amplitude is conjugate-homogeneous in the outgoing spinor. -/
@[simp]
theorem diracEmissionAmplitude_smul_spinor_left (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (c : ℂ) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε (c • v) u =
      star c * diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, diracBilinear_smul_left]
  ring

/-- The emission amplitude vanishes for zero outgoing spinor. -/
@[simp]
theorem diracEmissionAmplitude_zero_spinor_left (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε 0 u = 0 := by
  simp [diracEmissionAmplitude_def]

/-- The emission amplitude is odd in the outgoing spinor. -/
@[simp]
theorem diracEmissionAmplitude_neg_spinor_left (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε (-v) u = -diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, diracBilinear_neg_left]
  ring

/-- The emission amplitude of a difference of outgoing spinors. -/
@[simp]
theorem diracEmissionAmplitude_sub_spinor_left (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v v' u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε (v - v') u =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u - diracEmissionAmplitude Q p p' m Γ ℓ ε v' u := by
  simp only [diracEmissionAmplitude_def, diracBilinear_sub_left]
  ring

/-- The emission amplitude is additive in the incoming spinor. -/
@[simp]
theorem diracEmissionAmplitude_add_spinor_right (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u u' : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v (u + u') =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u + diracEmissionAmplitude Q p p' m Γ ℓ ε v u' := by
  simp only [diracEmissionAmplitude_def, diracBilinear_add_right]
  ring

/-- The emission amplitude is homogeneous in the incoming spinor. -/
@[simp]
theorem diracEmissionAmplitude_smul_spinor_right (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (c : ℂ) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v (c • u) =
      c * diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, diracBilinear_smul_right]
  ring

/-- The emission amplitude vanishes for zero incoming spinor. -/
@[simp]
theorem diracEmissionAmplitude_zero_spinor_right (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v 0 = 0 := by
  simp [diracEmissionAmplitude_def]

/-- The emission amplitude is odd in the incoming spinor. -/
@[simp]
theorem diracEmissionAmplitude_neg_spinor_right (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v (-u) = -diracEmissionAmplitude Q p p' m Γ ℓ ε v u := by
  simp only [diracEmissionAmplitude_def, diracBilinear_neg_right]
  ring

/-- The emission amplitude of a difference of incoming spinors. -/
@[simp]
theorem diracEmissionAmplitude_sub_spinor_right (Q : ℝ) (p p' : Vector 3) (m : ℝ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) (v u u' : Fin 4 → ℂ) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v (u - u') =
      diracEmissionAmplitude Q p p' m Γ ℓ ε v u - diracEmissionAmplitude Q p p' m Γ ℓ ε v u' := by
  simp only [diracEmissionAmplitude_def, diracBilinear_sub_right]
  ring

/-- The amplitude on the mass shell, with the scalar and spin couplings of the photon separated and
the propagator denominators `2 p'·ℓ + ℓ²` and `-(2 p·ℓ - ℓ²)`. -/
theorem diracEmissionAmplitude_eq (Q : ℝ) (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hv : slash p' *ᵥ v = (m : ℂ) • v) (hu : slash p *ᵥ u = (m : ℂ) • u)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ ε : Vector 3) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v u =
      Q * ((2 * (⟪p', ε⟫ₘ : ℂ) * diracBilinear v Γ u +
            diracBilinear v (slash ε * slash ℓ * Γ) u) / ((2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ : ℝ) : ℂ) -
          (2 * (⟪p, ε⟫ₘ : ℂ) * diracBilinear v Γ u -
            diracBilinear v (Γ * slash ℓ * slash ε) u) /
              ((2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ : ℝ) : ℂ)) := by
  have h' : ⟪p' + ℓ, p' + ℓ⟫ₘ - m ^ 2 = 2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ := by
    rw [minkowskiProduct_add_self, hp']; ring
  have h : ⟪p - ℓ, p - ℓ⟫ₘ - m ^ 2 = -(2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ) := by
    rw [minkowskiProduct_sub_self, hp]; ring
  rw [diracEmissionAmplitude_def, h', h,
    diracBilinear_diracSlash_mul_diracMassShellNumerator_add_mul hv,
    diracBilinear_mul_diracMassShellNumerator_sub_mul_diracSlash hu, Complex.ofReal_neg, div_neg,
    ← sub_eq_add_neg]

/-- **The Ward identity**: the emission amplitude of a charged line vanishes when the polarisation
is the photon momentum. -/
theorem diracEmissionAmplitude_self_eq_zero (Q : ℝ) (hp : ⟪p, p⟫ₘ = m ^ 2)
    (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hv : slash p' *ᵥ v = (m : ℂ) • v)
    (hu : slash p *ᵥ u = (m : ℂ) • u) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (h' : 2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ ≠ 0) (h : 2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ ≠ 0) :
    diracEmissionAmplitude Q p p' m Γ ℓ ℓ v u = 0 := by
  rw [diracEmissionAmplitude_eq Q hp hp' hv hu, mul_assoc Γ, diracSlash_mul_self, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, diracBilinear_smul, ← add_mul, ← sub_mul]
  have e' : 2 * (⟪p', ℓ⟫ₘ : ℂ) + (⟪ℓ, ℓ⟫ₘ : ℂ) = ((2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ : ℝ) : ℂ) := by
    push_cast; ring
  have e : 2 * (⟪p, ℓ⟫ₘ : ℂ) - (⟪ℓ, ℓ⟫ₘ : ℂ) = ((2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e', e, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h'),
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h), sub_self, mul_zero]

/-- **The terms dropped by the eikonal approximation**: the spin couplings `/ε /ℓ` and `/ℓ /ε`, and
a scalar term proportional to `ℓ²`, which vanishes for a massless photon. -/
theorem diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear (Q : ℝ) (hp : ⟪p, p⟫ₘ = m ^ 2)
    (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hv : slash p' *ᵥ v = (m : ℂ) • v)
    (hu : slash p *ᵥ u = (m : ℂ) • u) (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ε : Vector 3)
    (hpℓ' : ⟪p', ℓ⟫ₘ ≠ 0) (hpℓ : ⟪p, ℓ⟫ₘ ≠ 0)
    (h' : 2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ ≠ 0) (h : 2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ ≠ 0) :
    diracEmissionAmplitude Q p p' m Γ ℓ ε v u -
        ⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ *
          diracBilinear v Γ u =
      Q * (diracBilinear v (slash ε * slash ℓ * Γ) u / ((2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ : ℝ) : ℂ) +
        diracBilinear v (Γ * slash ℓ * slash ε) u / ((2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ : ℝ) : ℂ) -
        ((⟪ℓ, ℓ⟫ₘ * (⟪p', ε⟫ₘ / (⟪p', ℓ⟫ₘ * (2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ)) +
          ⟪p, ε⟫ₘ / (⟪p, ℓ⟫ₘ * (2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ))) : ℝ) : ℂ) * diracBilinear v Γ u) := by
  have hJ := apply_eikonalCurrent_chargedLine_left minkowskiProduct.toBilinForm p p' Q ℓ ε
  simp only [ContinuousLinearMap.toBilinForm_apply] at hJ
  rw [diracEmissionAmplitude_eq Q hp hp' hv hu, hJ]
  have c1 := Complex.ofReal_ne_zero.mpr hpℓ'
  have c2 := Complex.ofReal_ne_zero.mpr hpℓ
  have c3 := Complex.ofReal_ne_zero.mpr h'
  have c4 := Complex.ofReal_ne_zero.mpr h
  push_cast at c3 c4 ⊢
  field_simp
  ring

/-! ### Bounds on the soft region -/

/-- The coupling of a photon of energy `ω` to the eikonal current of a family of legs with future
timelike momenta is at most a constant times `1 / ω`. -/
theorem abs_minkowskiProduct_eikonalCurrent_le {ι : Type*} [Fintype ι]
    (L : ι → ChargedLeg (Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent) (ε : Vector 3) :
    |⟪eikonalCurrent minkowskiProduct.toBilinForm L ℓ, ε⟫ₘ| ≤
      (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (∑ i, |(L i).signedCharge| * ((L i).momentum.timeComponent /
          ((L i).momentum.timeComponent - ‖(L i).momentum.spatialPart‖))) / ℓ.timeComponent := by
  have hJ : ⟪eikonalCurrent minkowskiProduct.toBilinForm L ℓ, ε⟫ₘ =
      ∑ i, (L i).signedCharge * (⟪(L i).momentum, ε⟫ₘ / ⟪(L i).momentum, ℓ⟫ₘ) := by
    refine (apply_eikonalCurrent_left minkowskiProduct.toBilinForm L ℓ ε).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    simp only [ContinuousLinearMap.toBilinForm_apply]
    ring
  rw [hJ, Finset.mul_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (abs_minkowskiProduct_div_minkowskiProduct_le (hL i) hℓ hω ε) (abs_nonneg _)).trans_eq ?_
  rw [← div_div]
  ring

/-- The coupling of a photon of energy `ω` to the eikonal current of a charged line is at most a
constant times `1 / ω`. -/
theorem abs_minkowskiProduct_eikonalCurrent_chargedLine_le
    (hp0 : ‖p.spatialPart‖ < p.timeComponent) (hp0' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent) (Q : ℝ) (ε : Vector 3) :
    |⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ| ≤
      |Q| * (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) +
          p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖)) / ℓ.timeComponent := by
  refine (abs_minkowskiProduct_eikonalCurrent_le _
    (norm_spatialPart_chargedLine_lt_timeComponent hp0 hp0' Q) hℓ hω ε).trans_eq ?_
  simp only [Fin.sum_univ_two, chargedLine_zero, chargedLine_one, ChargedLeg.signedCharge_mk,
    LegDirection.sign_incoming, LegDirection.sign_outgoing, neg_mul, one_mul, abs_neg]
  ring

/-- The coupling `/ε /ℓ` of a future causal photon momentum to the spin of the outgoing particle is
linear in the photon energy. -/
private lemma norm_diracBilinear_diracSlash_mul_diracSlash_mul_le
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (ε : Vector 3) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (v u : Fin 4 → ℂ) :
    ‖diracBilinear v (slash ε * slash ℓ * Γ) u‖ ≤
      2 * ℓ.timeComponent * (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (‖Γ‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) := by
  have hω := (norm_nonneg _).trans hℓ
  calc _ ≤ ‖slash ε‖ * ‖slash ℓ‖ * ‖Γ‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ :=
        (norm_diracBilinear_le v u _).trans (by gcongr; exact norm_mul₃_le)
    _ ≤ (|ε.timeComponent| + ‖ε.spatialPart‖) * (2 * ℓ.timeComponent) * ‖Γ‖ *
          ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by
        gcongr
        exacts [norm_diracSlash_le ε, norm_diracSlash_le_two_mul_timeComponent hℓ]
    _ = _ := by ring

/-- The coupling `/ℓ /ε` of a future causal photon momentum to the spin of the incoming particle is
linear in the photon energy. -/
private lemma norm_diracBilinear_mul_diracSlash_mul_diracSlash_le
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (ε : Vector 3) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (v u : Fin 4 → ℂ) :
    ‖diracBilinear v (Γ * slash ℓ * slash ε) u‖ ≤
      2 * ℓ.timeComponent * (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (‖Γ‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) := by
  have hω := (norm_nonneg _).trans hℓ
  calc _ ≤ ‖Γ‖ * ‖slash ℓ‖ * ‖slash ε‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ :=
        (norm_diracBilinear_le v u _).trans (by gcongr; exact norm_mul₃_le)
    _ ≤ ‖Γ‖ * (2 * ℓ.timeComponent) * (|ε.timeComponent| + ‖ε.spatialPart‖) *
          ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖ := by
        gcongr
        exacts [norm_diracSlash_le_two_mul_timeComponent hℓ, norm_diracSlash_le ε]
    _ = _ := by ring

/-- The error of the eikonal approximation from one leg, for a spin term `X` of size `ω` and a
scalar term with the photon mass squared `s`, where `a` stands for `p·ℓ` and `D ≥ a` for the
propagator denominator. -/
private lemma norm_div_add_abs_mul_norm_le {X Y : ℂ} {E δ ω a D s w e G : ℝ} (hδ : 0 < δ)
    (hδE : δ ≤ E) (hω : 0 < ω) (he : 0 ≤ e) (ha : δ * ω ≤ a) (hD : a ≤ D) (hs0 : 0 ≤ s)
    (hs : s ≤ ω ^ 2) (hw : |w| ≤ E * e) (hX : ‖X‖ ≤ 2 * ω * e * G) (hY : ‖Y‖ ≤ G) :
    ‖X / (D : ℂ)‖ + |s * (w / (a * D))| * ‖Y‖ ≤ 3 * e * (E / δ ^ 2) * G := by
  have hG : 0 ≤ G := (norm_nonneg _).trans hY
  have hE : 0 < E := hδ.trans_le hδE
  have hδω : 0 < δ * ω := mul_pos hδ hω
  have ha0 : 0 < a := hδω.trans_le ha
  have hD0 : 0 < D := ha0.trans_le hD
  have h1 : ‖X / (D : ℂ)‖ ≤ 2 * e * (E / δ ^ 2) * G := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD0.le]
    calc ‖X‖ / D ≤ 2 * ω * e * G / (δ * ω) := div_le_div₀ (by positivity) hX hδω (ha.trans hD)
      _ = 2 * e * (δ / δ ^ 2) * G := by field_simp
      _ ≤ 2 * e * (E / δ ^ 2) * G := by gcongr
  have h2 : |s * (w / (a * D))| ≤ e * (E / δ ^ 2) := by
    rw [abs_mul, abs_div, abs_of_nonneg hs0, abs_of_pos (mul_pos ha0 hD0)]
    calc s * (|w| / (a * D)) ≤ ω ^ 2 * (E * e / (δ * ω * (δ * ω))) := by
          gcongr
          exact ha.trans hD
      _ = e * (E / δ ^ 2) := by field_simp
  calc _ ≤ 2 * e * (E / δ ^ 2) * G + e * (E / δ ^ 2) * G := by gcongr
    _ = _ := by ring

/-- **The error of the eikonal approximation is bounded uniformly in the photon energy.** For a
future causal photon momentum `ℓ` with `ℓ² ≤ m²`, and the same hard vertex `Γ` with and without the
photon, the emission amplitude differs from its eikonal approximation by at most a constant
independent of `ℓ`. The condition `ℓ² ≤ m²`, a photon not heavier than the particle, keeps the
propagator before the hard vertex away from its pole. -/
theorem norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_self_le
    (hp0 : ‖p.spatialPart‖ < p.timeComponent) (hp0' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent)
    (hℓm : ⟪ℓ, ℓ⟫ₘ ≤ m ^ 2) (Q : ℝ) (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hv : slash p' *ᵥ v = (m : ℂ) • v) (hu : slash p *ᵥ u = (m : ℂ) • u)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (ε : Vector 3) :
    ‖diracEmissionAmplitude Q p p' m Γ ℓ ε v u -
        ⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ *
          diracBilinear v Γ u‖ ≤
      3 * |Q| * (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) ^ 2 +
          p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖) ^ 2) *
        (‖Γ‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) := by
  have hδ := sub_pos.mpr hp0
  have hδ' := sub_pos.mpr hp0'
  have ha := sub_norm_spatialPart_mul_timeComponent_le_minkowskiProduct p hℓ
  have ha' := sub_norm_spatialPart_mul_timeComponent_le_minkowskiProduct p' hℓ
  have ha0 := (mul_pos hδ hω).trans_le ha
  have ha0' := (mul_pos hδ' hω).trans_le ha'
  have hℓc := (Minkowski.causallyFollows_iff_norm 0 ℓ).mpr (by simpa only [sub_zero] using hℓ)
  have hs0 : 0 ≤ ⟪ℓ, ℓ⟫ₘ := (causallyFollows_zero_iff.mp hℓc).1
  have hs := minkowskiProduct_self_le_timeComponent_sq ℓ
  -- the propagator before the hard vertex stays away from its pole
  have hsoft : ⟪ℓ, ℓ⟫ₘ ≤ ⟪p, ℓ⟫ₘ := minkowskiProduct_self_le_minkowskiProduct_of_causallyFollows
    ((Minkowski.causallyFollows_iff_norm 0 p).mpr (by simpa only [sub_zero] using hp0.le)) hℓc
    (hℓm.trans_eq hp.symm)
  have hout := norm_diracBilinear_diracSlash_mul_diracSlash_mul_le hℓ ε Γ v u
  have hin := norm_diracBilinear_mul_diracSlash_mul_diracSlash_le hℓ ε Γ v u
  have hY := norm_diracBilinear_le v u Γ
  set e := |ε.timeComponent| + ‖ε.spatialPart‖
  have he : 0 ≤ e := by positivity
  set G := ‖Γ‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖
  -- the error of each leg
  have h' := norm_div_add_abs_mul_norm_le hδ' (sub_le_self _ (norm_nonneg _)) hω he ha'
    (by linarith : ⟪p', ℓ⟫ₘ ≤ 2 * ⟪p', ℓ⟫ₘ + ⟪ℓ, ℓ⟫ₘ) hs0 hs
    (abs_minkowskiProduct_le_timeComponent_mul hp0'.le ε) hout hY
  have h := norm_div_add_abs_mul_norm_le hδ (sub_le_self _ (norm_nonneg _)) hω he ha
    (by linarith : ⟪p, ℓ⟫ₘ ≤ 2 * ⟪p, ℓ⟫ₘ - ⟪ℓ, ℓ⟫ₘ) hs0 hs
    (abs_minkowskiProduct_le_timeComponent_mul hp0.le ε) hin hY
  rw [diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear Q hp hp' hv hu Γ ε ha0'.ne'
    ha0.ne' (by linarith) (by linarith), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_add ⟪ℓ, ℓ⟫ₘ]
  -- the exact error is the sum of the errors of the two legs
  calc _ ≤ |Q| * (3 * e * (p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖) ^ 2) * G +
        3 * e * (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) ^ 2) * G) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add h' h)) (abs_nonneg Q)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_add_add_comm, ← add_mul]
        exact add_le_add (norm_add_le _ _)
          (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _))
    _ = _ := by ring

/-- The error of the eikonal approximation when the hard vertex `Γ` of the process with the photon
differs from the vertex `Γ₀` of the process without it, because the photon carries away momentum.
The change of the vertex is multiplied by the eikonal current, which is at most a constant times
`1 / ℓ⁰`, so this term is bounded when `‖Γ - Γ₀‖` is at most a constant times `ℓ⁰`. -/
theorem norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le
    (hp0 : ‖p.spatialPart‖ < p.timeComponent) (hp0' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent)
    (hℓm : ⟪ℓ, ℓ⟫ₘ ≤ m ^ 2) (Q : ℝ) (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hv : slash p' *ᵥ v = (m : ℂ) • v) (hu : slash p *ᵥ u = (m : ℂ) • u)
    (Γ Γ₀ : Matrix (Fin 4) (Fin 4) ℂ) (ε : Vector 3) :
    ‖diracEmissionAmplitude Q p p' m Γ ℓ ε v u -
        ⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ *
          diracBilinear v Γ₀ u‖ ≤
      |Q| * (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (3 * (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) ^ 2 +
            p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖) ^ 2) * ‖Γ‖ +
          (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) +
            p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖)) *
              (‖Γ - Γ₀‖ / ℓ.timeComponent)) *
        (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) := by
  have h1 := norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_self_le hp0 hp0' hℓ hω
    hℓm Q hp hp' hv hu Γ ε
  have h2 := mul_le_mul (abs_minkowskiProduct_eikonalCurrent_chargedLine_le hp0 hp0' hℓ hω Q ε)
    (norm_diracBilinear_le v u (Γ - Γ₀)) (norm_nonneg _) ((abs_nonneg _).trans
      (abs_minkowskiProduct_eikonalCurrent_chargedLine_le hp0 hp0' hℓ hω Q ε))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, diracBilinear_sub, mul_sub] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **The error of the eikonal approximation for a soft photon.** The hard vertex
`Γ` of the process with the photon is bounded by `B` and differs by at most `K ℓ⁰` from the vertex
`Γ₀` of the process without it. For photon energies up to `ω₀`, the difference between the emission
amplitude and the eikonal current times the amplitude without the photon, multiplied by the photon
energy, is at most a constant times `ω₀ / E`, with `E = p⁰` the energy of the incoming particle.
This bounds the absolute error weighted with `ℓ⁰`, not the error relative to the eikonal amplitude.
The constant does not depend on the photon momentum or on `ω₀`. It depends on `B`, `K`, `p`, `p'`,
`ε` and the spinors, and contains a factor `E`: the bound is linear in `ω₀` at fixed external
momenta, and does not by itself show a decrease with `E`. -/
theorem timeComponent_mul_norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le
    (hp0 : ‖p.spatialPart‖ < p.timeComponent) (hp0' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent)
    (hℓm : ⟪ℓ, ℓ⟫ₘ ≤ m ^ 2) {ω₀ : ℝ} (hω₀ : ℓ.timeComponent ≤ ω₀) (Q : ℝ)
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hv : slash p' *ᵥ v = (m : ℂ) • v) (hu : slash p *ᵥ u = (m : ℂ) • u)
    {Γ Γ₀ : Matrix (Fin 4) (Fin 4) ℂ} {B K : ℝ} (hB : ‖Γ‖ ≤ B)
    (hK : ‖Γ - Γ₀‖ ≤ K * ℓ.timeComponent) (ε : Vector 3) :
    ℓ.timeComponent * ‖diracEmissionAmplitude Q p p' m Γ ℓ ε v u -
        ⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ *
          diracBilinear v Γ₀ u‖ ≤
      |Q| * (|ε.timeComponent| + ‖ε.spatialPart‖) * p.timeComponent *
        (3 * (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) ^ 2 +
            p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖) ^ 2) * B +
          (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) +
            p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖)) * K) *
        (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) * (ω₀ / p.timeComponent) := by
  have hE := (norm_nonneg _).trans_lt hp0
  have hE' := (norm_nonneg _).trans_lt hp0'
  have hδ := sub_pos.mpr hp0
  have hδ' := sub_pos.mpr hp0'
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hK) hω
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hK' : ‖Γ - Γ₀‖ / ℓ.timeComponent ≤ K := (div_le_iff₀ hω).mpr hK
  have h := (norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le hp0 hp0' hℓ hω
    hℓm Q hp hp' hv hu Γ Γ₀ ε).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hB (by positivity))
        (mul_le_mul_of_nonneg_left hK' (by positivity))) (by positivity)) (by positivity))
  calc _ ≤ ω₀ * _ := mul_le_mul hω₀ h (norm_nonneg _) (hω.le.trans hω₀)
    _ = _ := by field_simp

/-- **The error of the eikonal approximation on the regulated soft region.** The bound of
`timeComponent_mul_norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le` holds at
almost every momentum of the invariant phase space of a photon of mass `0 < λ ≤ m` and energy at
most `ω₀`, the domain of the soft-real correction
`eikonalSoftRealContraction_eq_setIntegral_massShellMeasure`. The hard vertex `Γ ℓ` may depend on
the photon momentum, and the bound holds for all polarisation vectors at once. -/
theorem ae_timeComponent_mul_norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le
    (hp0 : ‖p.spatialPart‖ < p.timeComponent) (hp0' : ‖p'.spatialPart‖ < p'.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hlamm : lam ≤ m) (Q : ℝ)
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    (hv : slash p' *ᵥ v = (m : ℂ) • v) (hu : slash p *ᵥ u = (m : ℂ) • u)
    {Γ : Vector 3 → Matrix (Fin 4) (Fin 4) ℂ} {Γ₀ : Matrix (Fin 4) (Fin 4) ℂ} {B K : ℝ}
    (hB : ∀ᵐ ℓ ∂(massShellMeasure lam).restrict {ℓ | ℓ.timeComponent ≤ ω₀}, ‖Γ ℓ‖ ≤ B)
    (hK : ∀ᵐ ℓ ∂(massShellMeasure lam).restrict {ℓ | ℓ.timeComponent ≤ ω₀},
      ‖Γ ℓ - Γ₀‖ ≤ K * ℓ.timeComponent) :
    ∀ᵐ ℓ ∂(massShellMeasure lam).restrict {ℓ | ℓ.timeComponent ≤ ω₀}, ∀ ε : Vector 3,
      ℓ.timeComponent * ‖diracEmissionAmplitude Q p p' m (Γ ℓ) ℓ ε v u -
          ⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ *
            diracBilinear v Γ₀ u‖ ≤
        |Q| * (|ε.timeComponent| + ‖ε.spatialPart‖) * p.timeComponent *
          (3 * (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) ^ 2 +
              p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖) ^ 2) * B +
            (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) +
              p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖)) * K) *
          (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 u‖) * (ω₀ / p.timeComponent) := by
  filter_upwards [hB, hK, ae_restrict_of_ae (ae_onShell_massShellMeasure lam),
    ae_restrict_mem (measurableSet_le measurable_timeComponent measurable_const)]
    with ℓ hBℓ hKℓ hℓ hω₀ ε
  have hcausal : causallyFollows 0 ℓ := causallyFollows_zero_iff.mpr ⟨hℓ.1 ▸ sq_nonneg lam, hℓ.2⟩
  exact timeComponent_mul_norm_diracEmissionAmplitude_sub_eikonalCurrent_mul_diracBilinear_le
    hp0 hp0' (norm_spatialPart_le_timeComponent_of_causallyFollows hcausal)
    (timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos hcausal
      (hℓ.1 ▸ pow_pos hlam 2))
    (hℓ.1.trans_le (pow_le_pow_left₀ hlam.le hlamm 2)) hω₀ Q hp hp' hv hu hBℓ hKℓ ε

end EpsilonEridani.QFT.Scattering.DIS.Corrections

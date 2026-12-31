/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic

/-!
# The transverse staple link in the spectator correlator

The transverse link is the model's name for the link on the far segment. At finite cutoff
`Λ`, that segment joins `a + Λ • n` and `b + Λ • n`, where `a` and `b` are the quark field
points and `n = ofLightFront 0 1 0`. It generally spans both a light-cone and a transverse
separation. The axial-gauge reduction
`TMD.GaugeLink.pathLink_staplePath_eq_transverseLink_of_isAxialGauge` puts the entire future
staple link on this far segment in the model's light-cone gauge. Deleting its link gives the
same correlator as setting the link parameter `q` to zero at every cutoff, with the original
quark fields and target states in both expressions.

The potential satisfies the Lorenz condition (`divergence_gaugePotential`), and the segment
links are Wilson phases (`gaugeLink_apply_eq_exp_integral`). The same representative therefore
provides the full covariant-gauge correlator. By `GTMD.SpectatorModel.tendsto_correlator`, the
surviving phase shifts the limiting transverse Gaussian by `-q`. The real part of a diagonal
correlator is strictly smaller in the limit when the shift increases the squared distance to
the Gaussian centre and the diagonal spectator amplitude is nonzero. A nonzero `q` gives
such a comparison at the target's transverse momentum.

## Reference

* *Final state interactions and gauge invariant parton distributions*, Nucl. Phys. B 656
  (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open Fermion Fermion.Dirac Filter LightFront Lorentz.Vector MeasureTheory Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The forward quark correlator with the link on the far staple segment omitted. This adapts
`GTMD.regularQuarkCorrelator_forward` and `GTMD.quarkLightFrontProfile` by using the product of
the two leg links, with the same Fourier normalization, field points and target states. -/
def correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT
    (quarkLightFrontProfileOfLink (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) A ()
      (fun a b =>
        gaugeLink q a (a + Λ • ofLightFront 0 1 0) * gaugeLink q (b + Λ • ofLightFront 0 1 0) b)
      (targetState p α).val (targetState p β).val)

theorem correlatorWithoutTransverseLink_def (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT =
      (16 * (Real.pi : ℂ) ^ 3)⁻¹ * lightFrontFourier (x * plusComponent p) kT
        (quarkLightFrontProfileOfLink (phaseMul (E := E) (p := 2) (μ := volume))
          (quarkField p u) A ()
          (fun a b =>
            gaugeLink q a (a + Λ • ofLightFront 0 1 0) * gaugeLink q (b + Λ • ofLightFront 0 1 0) b)
          (targetState p α).val (targetState p β).val) := by
  rw [correlatorWithoutTransverseLink, quarkCorrelatorFourier_def]

/-- Omitting the far-segment link gives the correlator with link parameter zero because both
surviving links are trivial in the model's light-cone gauge. -/
@[simp]
theorem correlatorWithoutTransverseLink_eq_correlator_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT = correlator 0 p u A Λ α β x kT := by
  rw [correlator_def, regularQuarkCorrelator_forward, correlatorWithoutTransverseLink_def]
  have hZero (a b : Lorentz.Vector) : gaugeLink 0 a b = 1 := by
    ext s
    simp
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  have hReturn (b : Lorentz.Vector) : gaugeLink q (b + Λ • ofLightFront 0 1 0) b = 1 :=
    hAxial.apply_eq_one_of_sub_eq_smul (t := -Λ) (by module)
  have hLink (a b : Lorentz.Vector) :
      gaugeLink q a (a + Λ • ofLightFront 0 1 0) * gaugeLink q (b + Λ • ofLightFront 0 1 0) b =
        (gaugeLink 0).pathLink
          (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ a b) := by
    have hLeg := TMD.GaugeLink.isAxialGauge_iff.mp hAxial a Λ
    simp only [TMD.LinkPath.cutoffPath_stapleFuture, TMD.GaugeLink.pathLink_staplePath,
      TMD.GaugeLink.transverseLink_def, hZero, hLeg, hReturn, mul_one]
  congr 2
  funext z
  rw [quarkLightFrontProfile_eq_ofLink]
  simp only [hLink]

local notation "diagonalInsertion" i =>
  Matrix.toLin chiralBasis chiralBasis (Matrix.single i i (1 : ℂ))

/-- The real part of the full diagonal correlator in the Lorenz-gauge representative has a
strictly smaller limit than with the far-segment link omitted in light-cone gauge if the shift
increases the squared transverse distance and `u (α, i) ≠ 0`. At `kT = transversePart p`,
the distance hypothesis holds for any `q ≠ 0`. -/
theorem exists_tendsto_re_correlator_lt_correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0)
    (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (correlator q p u (diagonalInsertion i) Λ α α x kT).re) atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u (diagonalInsertion i) Λ α α x kT).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  simp only [correlatorWithoutTransverseLink_eq_correlator_zero]
  have hDensity := (momentumDensity_lt_momentumDensity_zero_iff q p x kT).2 hk
  exact ⟨_, _, tendsto_re_correlator_diagonal q p u α i x kT,
    tendsto_re_correlator_diagonal 0 p u α i x kT,
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hDensity (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hu))) (by positivity)⟩

/-- If the shift increases the squared transverse distance and `u (α, i) ≠ 0`, the real part of
the full diagonal correlator is strictly smaller than at parameter zero for every sufficiently
large cutoff. -/
theorem eventually_re_correlator_lt_re_correlator_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0)
    (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    ∀ᶠ Λ in atTop,
      (correlator q p u (diagonalInsertion i) Λ α α x kT).re <
        (correlator 0 p u (diagonalInsertion i) Λ α α x kT).re := by
  obtain ⟨_, _, hFull, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlator_lt_correlatorWithoutTransverseLink q p u α i hu x kT hk
  simpa only [correlatorWithoutTransverseLink_eq_correlator_zero] using
    hFull.eventually_lt hOmitted hlt

/-- At the target's transverse momentum, the strict comparison holds for all sufficiently large
cutoffs whenever `q ≠ 0` and `u (α, i) ≠ 0`. -/
theorem eventually_re_correlator_lt_re_correlator_zero_at_transversePart
    {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0) (x : ℝ) :
    ∀ᶠ Λ in atTop,
      (correlator q p u (diagonalInsertion i) Λ α α x (transversePart p)).re <
        (correlator 0 p u (diagonalInsertion i) Λ α α x (transversePart p)).re :=
  eventually_re_correlator_lt_re_correlator_zero q p u α i hu x (transversePart p)
    ((momentumDensity_lt_momentumDensity_zero_iff _ _ _ _).1
      (momentumDensity_lt_momentumDensity_zero_at_transversePart hq p x))

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

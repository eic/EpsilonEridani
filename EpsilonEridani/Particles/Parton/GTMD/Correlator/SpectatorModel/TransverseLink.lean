/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic

/-!
# The transverse staple link in the spectator correlator

The staple `transverseStaplePath` cuts both legs at the same minus coordinate `Λ`.
Since the two field points are on the light front, its far segment is purely transverse.
The two longitudinal links are trivial in axial gauge. Deleting the far segment gives the
same correlator as setting the link parameter `q` to zero, with the original fields and
target states. The purely transverse staple and the staple cut at equal leg lengths
have the same diagonal real-part limit (`tendsto_re_correlatorTransverseStaple` and
`tendsto_re_correlator_diagonal`).

The potential satisfies the Lorenz condition (`divergence_gaugePotential`), and the segment
links are Wilson phases (`gaugeLink_apply_eq_exp_neg_integral`). The same representative therefore
provides the full covariant-gauge correlator. By `GTMD.SpectatorModel.tendsto_correlator`, the
surviving phase shifts the limiting transverse Gaussian by `-q`. The real part of a diagonal
correlator is strictly smaller in the limit when the shift increases the squared distance to
the Gaussian centre and the diagonal spectator amplitude is nonzero. At the target's transverse
momentum a nonzero `q` always increases that squared distance.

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
        gaugeLink q a (a + (Λ - minusComponent a) • ofLightFront 0 1 0) *
          gaugeLink q (b + (Λ - minusComponent b) • ofLightFront 0 1 0) b)
      (targetState p α).val (targetState p β).val)

theorem correlatorWithoutTransverseLink_def (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT
        (quarkLightFrontProfileOfLink (phaseMul (E := E) (p := 2) (μ := volume))
          (quarkField p u) A ()
          (fun a b =>
            gaugeLink q a (a + (Λ - minusComponent a) • ofLightFront 0 1 0) *
              gaugeLink q (b + (Λ - minusComponent b) • ofLightFront 0 1 0) b)
          (targetState p α).val (targetState p β).val) := by
  rw [correlatorWithoutTransverseLink]

/-- Omitting the far-segment link gives the correlator with link parameter zero because both
surviving links are trivial in the model's light-cone gauge. -/
@[simp]
theorem correlatorWithoutTransverseLink_eq_correlator_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT = correlator 0 p u A Λ α β x kT := by
  rw [correlator_def, regularQuarkCorrelator_forward, correlatorWithoutTransverseLink_def]
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  have hLink (a b : Lorentz.Vector) :
      gaugeLink q a (a + (Λ - minusComponent a) • ofLightFront 0 1 0) *
          gaugeLink q (b + (Λ - minusComponent b) • ofLightFront 0 1 0) b =
        (gaugeLink 0).pathLink
          (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ a b) := by
    simp only [TMD.LinkPath.cutoffPath_stapleFuture, TMD.GaugeLink.pathLink_staplePath,
      TMD.GaugeLink.transverseLink_def, gaugeLink_zero_apply,
      hAxial.stapleLegs_mul_eq_one (Λ - minusComponent a) (Λ - minusComponent b) a b, mul_one]
  congr 2
  funext z
  rw [quarkLightFrontProfile_eq_ofLink]
  simp only [hLink]

/-- The real part of the full diagonal correlator in the Lorenz-gauge representative has a
strictly smaller limit than with the far-segment link omitted in light-cone gauge if the shift
increases the squared transverse distance and `u (α, i) ≠ 0`. At `kT = transversePart p`,
the distance hypothesis holds for any `q ≠ 0`. -/
theorem exists_tendsto_re_correlator_lt_re_correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0)
    (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (correlator q p u (chiralBasis.end (i, i)) Λ α α x kT).re) atTop (𝓝 full) ∧
      Tendsto (fun Λ =>
        (correlatorWithoutTransverseLink q p u (chiralBasis.end (i, i)) Λ α α x kT).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  simp only [correlatorWithoutTransverseLink_eq_correlator_zero]
  exact exists_tendsto_re_correlator_lt_re_correlator_zero q p u α i hu x kT hk

/-- At the target transverse momentum, the omitted-link limit in light-cone gauge has strictly
larger real part than the full limit in any gauge transform of the spectator representative
in the diagonal channel `(α, i)`, provided `q ≠ 0` and `u (α, i) ≠ 0`. The untransformed
representative already satisfies the Lorenz condition. -/
theorem gauge_link_transverse_not_removable {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0)
    (x : ℝ) (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle)) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    let A := chiralBasis.end (i, i)
    let v := targetState p α
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (regularQuarkCorrelator (Ω • gaugeLink q) ρ ψΩ A ()
        TMD.LinkPath.stapleFuture Λ v v
        (integrable_quarkLightFrontProfile_gaugeLink_smul _ _ _ _ _ _ _ _ _
          ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α α A) Ω) x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorTransverseStaple q p u Λ α i x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α α x (transversePart p)).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  have hk := (momentumDensity_lt_momentumDensity_zero_iff _ _ _ _).1
    (momentumDensity_lt_momentumDensity_zero_at_transversePart hq p x)
  obtain ⟨full, omitted, hFull, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlator_lt_re_correlatorWithoutTransverseLink q p u α i hu x
      (transversePart p) hk
  have hSame := tendsto_nhds_unique hFull
    (tendsto_re_correlator_diagonal q p u α i x (transversePart p))
  have hTransverse := tendsto_re_correlatorTransverseStaple q p u α i x (transversePart p)
  rw [← hSame] at hTransverse
  refine ⟨full, omitted, hFull.congr fun Λ => ?_, hTransverse, hOmitted, hlt⟩
  rw [correlator_def]
  exact congrArg Complex.re (regularQuarkCorrelator_gaugeLink_smul (gaugeLink q)
    (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) (chiralBasis.end (i, i)) ()
    TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p α)
    ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α α _) Ω x (transversePart p)).symm

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

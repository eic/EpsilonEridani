/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic

/-!
# The transverse staple segment in the spectator correlator

In the Abelian spectator model of `SpectatorModel.Basic`, the legs of a future staple are
trivial in light-cone gauge. The closing segment carries the entire gauge link. Replacing
that segment by the identity leaves the same unlinked quark fields as setting the link
parameter `q` to zero, at every cutoff.

The model potential also satisfies the Lorenz condition (`divergence_gaugePotential`), and
`gaugeLink_apply_eq_exp_integral` identifies the full staple's segment links with its Wilson
phases. Thus the same representative provides the full covariant-gauge correlator. For any
nonzero `q` and nonzero diagonal spectator amplitude,
`exists_tendsto_re_correlator_lt_omit_transverseLink` shows that its limiting real part at the
target's transverse momentum is strictly smaller than the limit obtained by deleting the
transverse segment in light-cone gauge. The surviving phase translates the transverse Gaussian
by `-q`.

## Reference

* *Final state interactions and gauge invariant parton distributions*, Nucl. Phys. B 656
  (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open Fermion Fermion.Dirac Filter Gaussian LightFront Lorentz.Vector MeasureTheory Topology
open scoped InnerProductSpace

/-- The spectator link is in axial gauge along any direction whose transverse projection
is orthogonal to the potential's transverse direction `q`. This includes the lightlike
direction of the staple legs, which has zero transverse projection. -/
theorem isAxialGauge_gaugeLink (q : Transverse) {n : Lorentz.Vector}
    (hn : ⟪q, transversePart n⟫_ℝ = 0) :
    (gaugeLink q).IsAxialGauge n := by
  rw [TMD.GaugeLink.isAxialGauge_iff]
  intro a t
  ext s
  simp [transversePart_smul, real_inner_smul_right, hn]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The forward quark correlator with the two longitudinal links and with the transverse
closing segment omitted. It uses the original quark fields and target states. -/
def correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  (16 * (Real.pi : ℂ) ^ 3)⁻¹ *
    lightFrontFourier (x * plusComponent p) kT (fun z =>
      let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
      let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
      let leg := Λ • ofLightFront 0 1 0
      GPD.quarkBilocalOfLink (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) A ()
        (gaugeLink q a (a + leg) * gaugeLink q (b + leg) b) a b
        (targetState p α).val (targetState p β).val)

/-- Omitting the closing segment gives the correlator with link parameter zero because both
surviving links are trivial in the model's light-cone gauge. -/
theorem correlator_zero_link_eq_correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlator 0 p u A Λ α β x kT = correlatorWithoutTransverseLink q p u A Λ α β x kT := by
  rw [correlator_def, regularQuarkCorrelator_forward, correlatorWithoutTransverseLink]
  have h (a b : Lorentz.Vector) : gaugeLink 0 a b = 1 := by
    ext s
    simp
  have hLeg := (TMD.GaugeLink.isAxialGauge_iff.mp
    (isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)))
  have hReturn (b : Lorentz.Vector) : gaugeLink q (b + Λ • ofLightFront 0 1 0) b = 1 := by
    rw [TMD.GaugeLink.apply_swap_eq_inv, hLeg, inv_one]
  congr 2
  funext z
  simp only [quarkLightFrontProfile_def, quarkBilocalOfLinkPath_def,
    TMD.LinkPath.cutoffPath_stapleFuture, TMD.GaugeLink.pathLink_staplePath,
    TMD.GaugeLink.transverseLink_def, h, hLeg, hReturn, mul_one]

local notation "diagonalInsertion" i =>
  Matrix.toLin chiralBasis chiralBasis (Matrix.single i i (1 : ℂ))

/-- The diagonal chiral projection converges to the momentum density times the squared
spectator amplitude, with the normalization of the quark correlator. -/
theorem tendsto_re_correlator_diagonal (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => (correlator q p u (diagonalInsertion i) Λ α α x kT).re) atTop
      (𝓝 ((16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * ‖u (α, i)‖ ^ 2))) := by
  have h := tendsto_correlator q p u (diagonalInsertion i) α α x kT
  have h' := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, Matrix.single_apply, ite_and, inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow] using h'

/-- At `k_T = p_T` the transverse staple segment strictly lowers the limiting momentum
density for a nonzero transverse potential. The comparison holds at every longitudinal
fraction since the full and unlinked Gaussians have the same longitudinal factor. -/
theorem momentumDensity_lt_zero_link_at_transversePart {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (x : ℝ) :
    momentumDensity q p x (transversePart p) < momentumDensity 0 p x (transversePart p) := by
  rw [momentumDensity_def, momentumDensity_def]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos Real.pi_pos _)
  simp only [sub_self, zero_add, prodGaussian_apply, norm_zero, zero_pow two_ne_zero, add_zero]
  apply Real.exp_lt_exp.mpr
  have hq' := norm_pos_iff.mpr hq
  nlinarith

/-- At `k_T = p_T` the full diagonal correlator in the Lorenz-gauge representative has a
strictly smaller limiting real part than the correlator with the transverse staple segment
omitted in light-cone gauge. The representative satisfies both gauge conditions by
`divergence_gaugePotential` and `isAxialGauge_gaugeLink`. -/
theorem exists_tendsto_re_correlator_lt_omit_transverseLink {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0) (x : ℝ) :
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (correlator q p u (diagonalInsertion i) Λ α α x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ =>
        (correlatorWithoutTransverseLink q p u (diagonalInsertion i) Λ α α x (transversePart p)).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  simp_rw [← correlator_zero_link_eq_correlatorWithoutTransverseLink]
  have hDensity := momentumDensity_lt_zero_link_at_transversePart hq p x
  exact ⟨_, _, tendsto_re_correlator_diagonal q p u α i x (transversePart p),
    tendsto_re_correlator_diagonal 0 p u α i x (transversePart p),
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hDensity (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hu))) (by positivity)⟩

/-- At `k_T = p_T` the strict comparison also holds for every sufficiently large cutoff. -/
theorem eventually_re_correlator_lt_zero_link_at_transversePart {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0) (x : ℝ) :
    ∀ᶠ Λ in atTop,
      (correlator q p u (diagonalInsertion i) Λ α α x (transversePart p)).re <
        (correlator 0 p u (diagonalInsertion i) Λ α α x (transversePart p)).re := by
  obtain ⟨_, _, hFull, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlator_lt_omit_transverseLink hq p u α i hu x
  simpa only [← correlator_zero_link_eq_correlatorWithoutTransverseLink] using
    hFull.eventually_lt hOmitted hlt

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

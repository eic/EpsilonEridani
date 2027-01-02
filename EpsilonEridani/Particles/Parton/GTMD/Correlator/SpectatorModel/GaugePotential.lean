/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic
public import Physlib.Mathematics.Calculus.Divergence
import EpsilonEridani.Particles.Parton.TMD.GaugeLink.SeparableIntegral
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# The spectator potential in Lorenz gauge

The theorem `GTMD.SpectatorModel.gaugeLink_apply_eq_exp_neg_integral` identifies the straight
link with the Wilson phase of the spectator potential along the segment.

For each fixed spectator position, `GTMD.SpectatorModel.divergence_gaugePotential` proves that
the divergence of the potential vanishes at every spacetime point. The potential depends only
on the minus coordinate and points in a transverse direction, so the model's light-cone-gauge
representative also satisfies the Lorenz condition.
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open LightFront Lorentz.Vector LinearMap.BilinForm.LightConeBasis
open scoped InnerProductSpace

/-- The raised four-potential centred at the spectator's longitudinal position `sMinus`.
Its Minkowski contraction with `w` is `φ(z⁻ - s⁻) ⟪q, w_T⟫`,
where `φ(t) = t / √(1 + t²)`. -/
noncomputable def gaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    Lorentz.Vector :=
  potential (minusComponent z - sMinus) • ofLightFront 0 0 (-q)

theorem gaugePotential_def (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    gaugePotential q sMinus z =
      potential (minusComponent z - sMinus) • ofLightFront 0 0 (-q) := (rfl)

/-- The Minkowski contraction of the potential with `w` is `φ(z⁻ - s⁻) ⟪q, w_T⟫`. -/
@[simp]
theorem minkowskiProduct_gaugePotential (q : Transverse) (sMinus : ℝ)
    (z w : Lorentz.Vector) :
    minkowskiProduct (gaugePotential q sMinus z) w =
      potential (minusComponent z - sMinus) * ⟪q, transversePart w⟫_ℝ := by
  rw [gaugePotential_def, minkowskiProduct_symm, map_smul, minkowskiProduct_symm]
  simp

/-- The straight link is the Abelian Wilson phase of `gaugePotential` along the segment. -/
theorem gaugeLink_apply_eq_exp_neg_integral (q : Transverse) (a b : Lorentz.Vector)
    (s : ℝ × Transverse) :
    gaugeLink q a b s = Circle.exp (-(∫ t in (0 : ℝ)..1,
      minkowskiProduct (gaugePotential q s.1 (a + t • (b - a))) (b - a))) := by
  rw [gaugeLink_apply_eq_ofSeparable, TMD.GaugeLink.ofSeparable_apply_eq_exp_neg_integral]
  · simp only [minkowskiProduct_gaugePotential, minkowskiAxis_two_minus_eq_minusComponent,
      transverseForm_apply, mul_comm]
  · fun_prop
  · intro t _
    rw [potential_def]
    exact ((Real.hasDerivAt_sqrt_one_add_sq (t - s.1)).comp_sub_const t s.1).hasDerivWithinAt
  · have hContinuous : Continuous potential := by
      rw [funext potential_def]
      exact (contDiff_div_sqrt_one_add_sq (n := 0)).continuous
    exact (hContinuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _

/-- The raised model potential satisfies the Lorenz condition: its divergence vanishes at every
spacetime point. -/
@[simp]
theorem divergence_gaugePotential (q : Transverse) (sMinus : ℝ) (z : Lorentz.Vector) :
    divergence ℝ (gaugePotential q sMinus) z = 0 := by
  let f := minkowskiProduct (minkowskiAxis (2 : Fin 3)).nPlus
  have hf (w : Lorentz.Vector) : f w = minusComponent w := by simp [f]
  have h := (contDiff_div_sqrt_one_add_sq.differentiable_one (f z - sMinus)).hasFDerivAt.comp z
    ((f.hasFDerivAt (x := z)).sub_const sMinus)
  simp only [Function.comp_def, hf] at h
  rw [funext (gaugePotential_def q sMinus)]
  simp only [potential_def]
  rw [divergence, TauCeti.trace_fderiv_smul_const h.differentiableAt, h.fderiv]
  simp [hf]

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Eikonal
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Radial
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Soft-real interference of massive charged lines

The squared soft-photon current contains both the self terms of individual charged lines and
cross terms between them. The energy cutoff must refer to a common frame for all these terms.
For the unit-energy photon `(1, u)` of spatial velocity `u`, the angular weight for two
charged-leg families is `-J_L(1,u) · J_M(1,u)`. Its solid-angle average at speed `v` integrates
`u = v n` over the unit two-sphere. At finite charged-particle masses the denominators are
bounded away from zero throughout the closed unit ball. Consequently the angular average is
Lipschitz up to the null endpoint and the common radial estimate gives a logarithmic
photon-mass asymptotic, with an absolutely integrable remainder and a quadratic mass-to-cutoff
error bound. The angular and radial contractions are algebraic for arbitrary leg families.
Their polarization-sum interpretation requires charge conservation and nonvanishing photon
denominators for both currents. `softRealRelativeCorrection` requires zero net charge and
future timelike momenta for each family. The mixed contraction of two separately conserved
currents enters their squared sum with a factor of two.

The convention for the soft current is that of Yennie, Frautschi and Suura, Ann. Phys. 13
(1961), 379–452. All integrals here are in the eikonal approximation and the coordinate frame
in which the energy cutoff is imposed.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Kinematics Lorentz.Vector Set MeasureTheory Filter Metric
open scoped NNReal Topology Lorentz.Vector InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The angular contraction of two eikonal currents for a unit-energy photon with spatial
velocity `u`. The negative sign is the polarization sum in the `(+,-,-,-)` metric for conserved
currents. -/
def eikonalAngularWeight (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -⟪eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L (ofTimeAndSpatial 1 u),
    eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm M (ofTimeAndSpatial 1 u)⟫ₘ

lemma eikonalAngularWeight_def (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) :
    eikonalAngularWeight L M u =
      -⟪eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L (ofTimeAndSpatial 1 u),
        eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm M (ofTimeAndSpatial 1 u)⟫ₘ := (rfl)

/-- The angular weight extracts the factor `1/ω²` from the eikonal contraction for a photon
of energy `ω` and velocity `u`, which gives the radial logarithmic measure `v dω/ω` when
combined with the photon phase-space factor `ω v dω`. -/
theorem neg_minkowskiProduct_eikonalCurrent_smul (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    -⟪eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L (ω • ofTimeAndSpatial 1 u),
      eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm M (ω • ofTimeAndSpatial 1 u)⟫ₘ =
      eikonalAngularWeight L M u / ω ^ 2 := by
  simp only [eikonalCurrent_smul, eikonalAngularWeight_def, map_smul,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- The angular contraction as a sum over pairs of external legs, with the energy-normalised
photon denominators expanded in the cutoff frame. -/
theorem eikonalAngularWeight_eq_sum (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) :
    eikonalAngularWeight L M u =
      -(∑ i, ∑ j, (L i).signedCharge * (M j).signedCharge *
        ⟪(L i).momentum, (M j).momentum⟫ₘ /
        (((L i).momentum.timeComponent - ⟪(L i).momentum.spatialPart, u⟫_ℝ) *
          ((M j).momentum.timeComponent - ⟪(M j).momentum.spatialPart, u⟫_ℝ))) := by
  unfold eikonalAngularWeight
  rw [← ContinuousLinearMap.toBilinForm_apply, apply_eikonalCurrent_eikonalCurrent]
  simp [ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_eq_timeComponent_spatialPart,
    timeComponent_ofTimeAndSpatial_eq, spatialPart_ofTimeAndSpatial_eq]

/-- The angular contraction is symmetric in the two families. -/
theorem eikonalAngularWeight_comm (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) :
    eikonalAngularWeight L M u = eikonalAngularWeight M L u := by
  unfold eikonalAngularWeight
  rw [minkowskiProduct_symm]

/-- Squaring the total current produces the two self terms and twice the mixed contraction. -/
theorem eikonalAngularWeight_sumElim_self (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) :
    eikonalAngularWeight (Sum.elim L M) (Sum.elim L M) u =
      eikonalAngularWeight L L u + eikonalAngularWeight M M u +
        2 * eikonalAngularWeight L M u := by
  simp only [eikonalAngularWeight, eikonalCurrent_sumElim, minkowskiProduct_add_self]
  ring

private theorem photonDenominator_pos {p : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < p.timeComponent) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ closedBall 0 1) : 0 < p.timeComponent - ⟪p.spatialPart, u⟫_ℝ := by
  have hnorm : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
  have hinner := real_inner_le_norm p.spatialPart u
  exact sub_pos.mpr ((hinner.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)).trans_lt hp)

/-- At a causal photon velocity, the negative square of a charge-conserving eikonal
current with future timelike external momenta is nonnegative. -/
theorem eikonalAngularWeight_self_nonneg (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hQ : netCharge L = 0) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ closedBall 0 1) :
    0 ≤ eikonalAngularWeight L L u := by
  rw [eikonalAngularWeight_def, neg_nonneg]
  apply minkowskiProduct_self_nonpos_of_causal_of_orthogonal
  · have hn : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
    rw [minkowskiProduct_self_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
      spatialPart_ofTimeAndSpatial_eq, norm_one]
    nlinarith [norm_nonneg u]
  · intro h
    have ht := congrArg timeComponent h
    simp at ht
  · rw [minkowskiProduct_symm, ← ContinuousLinearMap.toBilinForm_apply]
    refine eikonalCurrent_conserved_left_of_netCharge_eq_zero _ L _ (fun i => ?_) hQ
    simpa only [ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
      spatialPart_ofTimeAndSpatial_eq, mul_one] using
      (photonDenominator_pos (hL i) hu).ne'

/-- At future timelike external momenta, the angular weight is smooth on the closed unit ball.
The strict inequality between spatial norm and energy is the finite-mass condition. -/
theorem contDiffOn_eikonalAngularWeight (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (eikonalAngularWeight L M) (closedBall 0 1) := by
  rw [funext (eikonalAngularWeight_eq_sum L M)]
  apply ContDiffOn.neg
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  refine contDiffOn_const.div ?_ fun u hu => ?_
  · exact ((contDiff_const.sub (innerSL ℝ (L i).momentum.spatialPart).contDiff).mul
      (contDiff_const.sub (innerSL ℝ (M j).momentum.spatialPart).contDiff)).contDiffOn
  · exact mul_ne_zero (photonDenominator_pos (hL i) hu).ne'
      (photonDenominator_pos (hM j) hu).ne'

/-- The normalized solid-angle average of the eikonal contraction at speed `v` in the
coordinate frame of the given momenta. The null endpoint is `v = 1`. -/
def eikonalAngularAverage (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) : ℝ :=
  ⨍ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    eikonalAngularWeight L M (v • (n : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere

lemma eikonalAngularAverage_def (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage L M v =
      ⨍ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        eikonalAngularWeight L M (v • (n : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere := (rfl)

/-- The angular average is symmetric in the two families. -/
theorem eikonalAngularAverage_comm (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage L M v = eikonalAngularAverage M L v := by
  simp only [eikonalAngularAverage_def, eikonalAngularWeight_comm L M]

private theorem smul_sphere_mem_closedBall {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v • (n : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 1 := by
  simpa [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere n]
    using (abs_of_nonneg hv.1).trans_le hv.2

/-- The angular integrand is integrable over solid angle at any causal photon speed. -/
theorem integrable_eikonalAngularWeight_sphere (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    Integrable (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      eikonalAngularWeight L M (v • (n : EuclideanSpace ℝ (Fin 3)))) volume.toSphere := by
  have hc := (contDiffOn_eikonalAngularWeight L M hL hM 0).continuousOn
  have hc' : Continuous (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      eikonalAngularWeight L M (v • (n : EuclideanSpace ℝ (Fin 3)))) :=
    hc.comp_continuous (by fun_prop) (smul_sphere_mem_closedBall hv)
  exact hc'.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- At every causal photon speed the angular coefficient of the total current decomposes
into the two self terms and their interference, all in the same frame. -/
theorem eikonalAngularAverage_sumElim_self (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    eikonalAngularAverage (Sum.elim L M) (Sum.elim L M) v =
      eikonalAngularAverage L L v + eikonalAngularAverage M M v +
        2 * eikonalAngularAverage L M v := by
  have hLL := integrable_eikonalAngularWeight_sphere L L hL hL hv
  have hMM := integrable_eikonalAngularWeight_sphere M M hM hM hv
  have hLM := integrable_eikonalAngularWeight_sphere L M hL hM hv
  simp only [eikonalAngularAverage_def, eikonalAngularWeight_sumElim_self]
  have h := average_fun_add (hLL.add hMM) (hLM.const_mul 2)
  simp only [Pi.add_apply] at h
  rw [h, average_fun_add hLL hMM, average_const_mul]

/-- The solid-angle average is Lipschitz up to and including the null endpoint, even for
cross terms whose angular contraction can have either sign. -/
theorem exists_lipschitzOnWith_eikonalAngularAverage (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent) :
    ∃ K : ℝ≥0, LipschitzOnWith K (eikonalAngularAverage L M) (Icc 0 1) := by
  obtain ⟨K, hK⟩ := (contDiffOn_eikonalAngularWeight L M hL hM 1).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_⟩
  rw [dist_eq_norm, eikonalAngularAverage_def, eikonalAngularAverage_def,
    ← average_fun_sub (integrable_eikonalAngularWeight_sphere L M hL hM hv)
      (integrable_eikonalAngularWeight_sphere L M hL hM hw), average_eq']
  have h := norm_integral_le_of_norm_le_const (C := (K : ℝ) * dist v w)
    (μ := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ)⁻¹ • volume.toSphere)
    (f := fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      eikonalAngularWeight L M (v • (n : EuclideanSpace ℝ (Fin 3))) -
      eikonalAngularWeight L M (w • (n : EuclideanSpace ℝ (Fin 3)))) (ae_of_all _ fun n => by
        have hn := hK.dist_le_mul _ (smul_sphere_mem_closedBall hv n)
          _ (smul_sphere_mem_closedBall hw n)
        simpa only [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_of_mem_sphere n, mul_one]
          using hn)
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [measureReal_def, smul_apply, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]
    exact ENNReal.div_self_le_one)

/-- The contribution of a single contraction of conserved currents to the relative soft-real
cross section, with future timelike external momenta, positive regulator mass and cutoff at or
above the mass. For two distinct conserved currents the interference contribution is twice this
value. The angular average includes the signed charges of the external legs. The net-charge
and future timelike proofs license the polarization sum by ensuring current conservation;
the underlying algebraic integral `softRadialIntegral` is available for arbitrary angular
weights. -/
def softRealRelativeCorrection (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (_hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (_hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (_hQL : netCharge L = 0) (_hQM : netCharge M = 0)
    (lam ω₀ : ℝ) : ℝ :=
  α / Real.pi * softRadialIntegral (eikonalAngularAverage L M) lam ω₀

lemma softRealRelativeCorrection_def (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hQL : netCharge L = 0) (hQM : netCharge M = 0)
    (lam ω₀ : ℝ) :
    softRealRelativeCorrection α L M hL hM hQL hQM lam ω₀ =
      α / Real.pi * softRadialIntegral (eikonalAngularAverage L M) lam ω₀ := (rfl)

/-- Exchanging the charged-leg families preserves the mixed contribution. -/
theorem softRealRelativeCorrection_comm (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hQL : netCharge L = 0) (hQM : netCharge M = 0)
    (lam ω₀ : ℝ) :
    softRealRelativeCorrection α L M hL hM hQL hQM lam ω₀ =
      softRealRelativeCorrection α M L hM hL hQM hQL lam ω₀ := by
  simp only [softRealRelativeCorrection_def, funext (eikonalAngularAverage_comm L M)]

/-- The self term of a conserved current is nonnegative for a nonnegative coupling and
physical regulator mass and cutoff. -/
theorem softRealRelativeCorrection_self_nonneg {α : ℝ} (hα : 0 ≤ α)
    (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hQ : netCharge L = 0) {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    0 ≤ softRealRelativeCorrection α L L hL hL hQ hQ lam ω₀ := by
  rw [softRealRelativeCorrection_def, softRadialIntegral_def]
  apply mul_nonneg (div_nonneg hα Real.pi_pos.le)
  apply intervalIntegral.integral_nonneg ((le_div_iff₀ hlam).2 (by simpa using hcut))
  intro r hr
  rw [softRadialWeight_def]
  apply div_nonneg (mul_nonneg (massivePhotonSpeed_nonneg r) _) (zero_le_one.trans hr.1)
  rw [eikonalAngularAverage_def]
  exact average_nonneg fun n => eikonalAngularWeight_self_nonneg L hL hQ
    (smul_sphere_mem_closedBall (massivePhotonSpeed_mem_Icc r) n)

/-- The regulated soft-real correction for the union of two separately conserved currents
includes both self terms and the interference term in a common soft-energy cutoff frame. -/
theorem softRealRelativeCorrection_sumElim_self (α : ℝ)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hQL : netCharge L = 0) (hQM : netCharge M = 0)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    softRealRelativeCorrection α (Sum.elim L M) (Sum.elim L M)
        (Sum.rec hL hM) (Sum.rec hL hM)
        (by simp [hQL, hQM]) (by simp [hQL, hQM]) lam ω₀ =
      softRealRelativeCorrection α L L hL hL hQL hQL lam ω₀ +
        softRealRelativeCorrection α M M hM hM hQM hQM lam ω₀ +
        2 * softRealRelativeCorrection α L M hL hM hQL hQM lam ω₀ := by
  obtain ⟨_, hLL⟩ := exists_lipschitzOnWith_eikonalAngularAverage L L hL hL
  obtain ⟨_, hMM⟩ := exists_lipschitzOnWith_eikonalAngularAverage M M hM hM
  obtain ⟨_, hLM⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  have h2 : ContinuousOn (fun v => 2 * eikonalAngularAverage L M v) (Icc 0 1) :=
    continuousOn_const.mul hLM.continuousOn
  have hc : 1 ≤ ω₀ / lam := (le_div_iff₀ hlam).2 (by simpa using hcut)
  rw [softRealRelativeCorrection_def, softRealRelativeCorrection_def,
    softRealRelativeCorrection_def, softRealRelativeCorrection_def]
  rw [softRadialIntegral_congr (B := eikonalAngularAverage L L + eikonalAngularAverage M M +
      fun v => 2 * eikonalAngularAverage L M v)
    (fun v hv => eikonalAngularAverage_sumElim_self L M hL hM hv),
    softRadialIntegral_add (hLL.continuousOn.add hMM.continuousOn)
      h2 hc,
    softRadialIntegral_add hLL.continuousOn hMM.continuousOn hc,
    softRadialIntegral_const_mul]
  ring

/-- The photon-mass infrared logarithm for a pair of separately charge-conserving families in
the same cutoff frame. After subtracting it, the limit exists at fixed finite charged-particle
masses and positive soft cutoff. -/
theorem tendsto_softRealRelativeCorrection_sub_log (α : ℝ)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hQL : netCharge L = 0) (hQM : netCharge M = 0)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => softRealRelativeCorrection α L M hL hM hQL hQM lam ω₀ -
      α / Real.pi * (eikonalAngularAverage L M 1 * Real.log (ω₀ / lam))) (𝓝[>] 0)
      (𝓝 (α / Real.pi * softRadialRemainder (eikonalAngularAverage L M))) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  simpa only [softRealRelativeCorrection_def, mul_sub] using
    (tendsto_softRadialIntegral_sub_log hK hω).const_mul (α / Real.pi)

/-- The finite-mass error after subtracting the infrared logarithm and its finite remainder
is quadratic in the ratio of photon mass to cutoff. -/
theorem exists_abs_softRealRelativeCorrection_sub_log_sub_le
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hQL : netCharge L = 0) (hQM : netCharge M = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) {lam ω₀ : ℝ}, 0 < lam → lam ≤ ω₀ →
      |softRealRelativeCorrection α L M hL hM hQL hQM lam ω₀ -
        α / Real.pi * (eikonalAngularAverage L M 1 * Real.log (ω₀ / lam)) -
        α / Real.pi * softRadialRemainder (eikonalAngularAverage L M)| ≤
        |α / Real.pi| * (C * (lam / ω₀) ^ 2 / 2) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  obtain ⟨C, hC, hbound⟩ := exists_abs_softRadialIntegral_sub_log_sub_le hK
  refine ⟨C, hC, fun α {lam ω₀} hlam hcut => ?_⟩
  rw [softRealRelativeCorrection_def, ← mul_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hbound hlam hcut) (abs_nonneg _)

end EpsilonEridani.QFT.Scattering.DIS.Corrections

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
import TauCeti.MeasureTheory.Integral.Average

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
error bound. The angular weight decomposes algebraically for arbitrary leg families. The
decomposition after angular averaging and radial integration requires integrability, supplied
here by continuity for future timelike external momenta.
The polarization-sum interpretation requires charge conservation and nonvanishing photon
denominators for both currents, which are positive for future timelike momenta. The mixed
contraction of two separately conserved currents enters their squared sum with a factor of two.

The current itself is of order `1/ω` in the photon energy `ω`: its coupling to a polarisation vector
is at most a constant over `ω`, for any finite family of future timelike legs
(`abs_minkowskiProduct_eikonalCurrent_le`) and for a charged line
(`abs_minkowskiProduct_eikonalCurrent_chargedLine_le`).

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

/-- Both legs of a charged line between future timelike momenta are future timelike. This is the
hypothesis on the legs in the regularity and infrared results below. -/
lemma norm_spatialPart_chargedLine_lt_timeComponent {p p' : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent) (Q : ℝ)
    (i : Fin 2) : ‖(chargedLine p p' Q i).momentum.spatialPart‖ <
      (chargedLine p p' Q i).momentum.timeComponent := by
  fin_cases i <;> simpa

/-- The coupling of a photon of energy `ω` to the eikonal current of a family of legs with future
timelike momenta is at most a constant times `1 / ω`. -/
theorem abs_minkowskiProduct_eikonalCurrent_le (L : ι → ChargedLeg (Lorentz.Vector 3))
    {ℓ : Lorentz.Vector 3}
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent) (ε : Lorentz.Vector 3) :
    |⟪eikonalCurrent minkowskiProduct.toBilinForm L ℓ, ε⟫ₘ| ≤
      (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (∑ i, |(L i).signedCharge| * ((L i).momentum.timeComponent /
          ((L i).momentum.timeComponent - ‖(L i).momentum.spatialPart‖))) / ℓ.timeComponent := by
  have hJ : ⟪eikonalCurrent minkowskiProduct.toBilinForm L ℓ, ε⟫ₘ =
      ∑ i, (L i).signedCharge * (⟪(L i).momentum, ε⟫ₘ / ⟪(L i).momentum, ℓ⟫ₘ) := by
    rw [← ContinuousLinearMap.toBilinForm_apply, apply_eikonalCurrent_left]
    refine Finset.sum_congr rfl fun i _ => ?_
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
theorem abs_minkowskiProduct_eikonalCurrent_chargedLine_le {p p' ℓ : Lorentz.Vector 3}
    (hp0 : ‖p.spatialPart‖ < p.timeComponent) (hp0' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hℓ : ‖ℓ.spatialPart‖ ≤ ℓ.timeComponent) (hω : 0 < ℓ.timeComponent) (Q : ℝ)
    (ε : Lorentz.Vector 3) :
    |⟪eikonalCurrent minkowskiProduct.toBilinForm (chargedLine p p' Q) ℓ, ε⟫ₘ| ≤
      |Q| * (|ε.timeComponent| + ‖ε.spatialPart‖) *
        (p.timeComponent / (p.timeComponent - ‖p.spatialPart‖) +
          p'.timeComponent / (p'.timeComponent - ‖p'.spatialPart‖)) / ℓ.timeComponent := by
  refine (abs_minkowskiProduct_eikonalCurrent_le _
    (norm_spatialPart_chargedLine_lt_timeComponent hp0 hp0' Q) hℓ hω ε).trans_eq ?_
  simp only [Fin.sum_univ_two, chargedLine_zero, chargedLine_one, ChargedLeg.signedCharge_mk,
    LegDirection.sign_incoming, LegDirection.sign_outgoing, neg_mul, one_mul, abs_neg]
  ring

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
theorem neg_minkowskiProduct_eikonalCurrent_eikonalCurrent_smul_eq_eikonalAngularWeight_div
    (L : ι → ChargedLeg (Lorentz.Vector 3))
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
@[simp] theorem eikonalAngularWeight_sumElim_self (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (u : EuclideanSpace ℝ (Fin 3)) :
    eikonalAngularWeight (Sum.elim L M) (Sum.elim L M) u =
      eikonalAngularWeight L L u + eikonalAngularWeight M M u +
        2 * eikonalAngularWeight L M u := by
  simp only [eikonalAngularWeight, eikonalCurrent_sumElim, minkowskiProduct_add_self]
  ring

/-- At a causal photon velocity, the negative square of a charge-conserving eikonal
current with nonvanishing photon denominators is nonnegative. -/
theorem eikonalAngularWeight_self_nonneg (L : ι → ChargedLeg (Lorentz.Vector 3))
    {u : EuclideanSpace ℝ (Fin 3)}
    (hL : ∀ i, ⟪(L i).momentum, ofTimeAndSpatial 1 u⟫ₘ ≠ 0)
    (hQ : netCharge L = 0) (hu : u ∈ closedBall 0 1) :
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
    exact eikonalCurrent_conserved_left_of_netCharge_eq_zero _ L _
      (by simpa only [ContinuousLinearMap.toBilinForm_apply] using hL) hQ

/-- Future timelike external momenta guarantee nonnegative self weight at every causal
photon velocity for a conserved current. -/
theorem eikonalAngularWeight_self_nonneg_of_norm_lt_timeComponent
    (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hQ : netCharge L = 0) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ closedBall 0 1) :
    0 ≤ eikonalAngularWeight L L u := by
  have hn : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
  exact eikonalAngularWeight_self_nonneg L
    (fun i => (minkowskiProduct_ofTimeAndSpatial_one_pos (hL i) hn).ne') hQ hu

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
  · have hn : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
    have hi := (minkowskiProduct_ofTimeAndSpatial_one_pos (hL i) hn).ne'
    have hj := (minkowskiProduct_ofTimeAndSpatial_one_pos (hM j) hn).ne'
    simp only [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
      spatialPart_ofTimeAndSpatial_eq, mul_one] at hi hj
    exact mul_ne_zero hi hj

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

/-- Independently rescaling the momenta in either family by nonzero factors preserves the
angular average at every speed `v` when the signed charges are fixed. -/
theorem eikonalAngularAverage_eq_of_momentum_eq_smul
    (L L' : ι → ChargedLeg (Lorentz.Vector 3)) (M M' : κ → ChargedLeg (Lorentz.Vector 3))
    (v : ℝ) (c : ι → ℝ) (d : κ → ℝ)
    (hQL : ∀ i, (L' i).signedCharge = (L i).signedCharge)
    (hQM : ∀ j, (M' j).signedCharge = (M j).signedCharge)
    (hpL : ∀ i, (L' i).momentum = c i • (L i).momentum)
    (hpM : ∀ j, (M' j).momentum = d j • (M j).momentum)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ j, d j ≠ 0) :
    eikonalAngularAverage L' M' v = eikonalAngularAverage L M v := by
  simp only [eikonalAngularAverage_def, eikonalAngularWeight_def,
    eikonalCurrent_eq_of_momentum_eq_smul _ L L' _ c hQL hpL hc,
    eikonalCurrent_eq_of_momentum_eq_smul _ M M' _ d hQM hpM hd]

/-- Rescaling the outgoing momentum of a charged line by a nonzero factor preserves its angular
average against any family of legs. -/
@[simp] theorem eikonalAngularAverage_chargedLine_smul_right {c : ℝ} (hc : c ≠ 0)
    (p p' : Lorentz.Vector 3) (Q : ℝ) (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage (chargedLine p (c • p') Q) M v =
      eikonalAngularAverage (chargedLine p p' Q) M v :=
  eikonalAngularAverage_eq_of_momentum_eq_smul _ _ _ _ v ![1, c] 1
    (fun i => by fin_cases i <;> simp) (fun _ => rfl) (fun i => by fin_cases i <;> simp)
    (fun _ => by simp) (fun i => by fin_cases i <;> simp [hc]) (fun _ => one_ne_zero)

/-- Rescaling the incoming momentum of a charged line by a nonzero factor preserves its angular
average against any family of legs. -/
@[simp] theorem eikonalAngularAverage_chargedLine_smul_left {c : ℝ} (hc : c ≠ 0)
    (p p' : Lorentz.Vector 3) (Q : ℝ) (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage (chargedLine (c • p) p' Q) M v =
      eikonalAngularAverage (chargedLine p p' Q) M v :=
  eikonalAngularAverage_eq_of_momentum_eq_smul _ _ _ _ v ![c, 1] 1
    (fun i => by fin_cases i <;> simp) (fun _ => rfl) (fun i => by fin_cases i <;> simp)
    (fun _ => by simp) (fun i => by fin_cases i <;> simp [hc]) (fun _ => one_ne_zero)

/-- The angular average is symmetric in the two families. -/
theorem eikonalAngularAverage_comm (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage L M v = eikonalAngularAverage M L v := by
  simp only [eikonalAngularAverage_def, eikonalAngularWeight_comm L M]

/-- The angular average of a charged line without momentum transfer against any family of legs is
zero. -/
@[simp] theorem eikonalAngularAverage_chargedLine_self (p : Lorentz.Vector 3) (Q : ℝ)
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage (chargedLine p p Q) M v = 0 := by
  simp [eikonalAngularAverage_def, eikonalAngularWeight_def]

/-- Exchanging the incoming and outgoing momenta of a charged line reverses its current, and with it
the sign of the angular average against any family of legs. -/
theorem eikonalAngularAverage_chargedLine_swap (p p' : Lorentz.Vector 3) (Q : ℝ)
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (v : ℝ) :
    eikonalAngularAverage (chargedLine p' p Q) M v =
      -eikonalAngularAverage (chargedLine p p' Q) M v := by
  simp only [eikonalAngularAverage_def, eikonalAngularWeight_def,
    eikonalCurrent_chargedLine_swap _ p p', map_neg, _root_.neg_apply]
  rw [average_fun_neg]

/-- The angular average of any family of legs against a charged line without momentum transfer is
zero. -/
@[simp] theorem eikonalAngularAverage_right_chargedLine_self
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (p : Lorentz.Vector 3) (Q v : ℝ) :
    eikonalAngularAverage L (chargedLine p p Q) v = 0 := by
  rw [eikonalAngularAverage_comm, eikonalAngularAverage_chargedLine_self]

/-- Exchanging the incoming and outgoing momenta of a charged line in the second family reverses the
sign of the angular average. -/
theorem eikonalAngularAverage_right_chargedLine_swap (L : ι → ChargedLeg (Lorentz.Vector 3))
    (p p' : Lorentz.Vector 3) (Q v : ℝ) :
    eikonalAngularAverage L (chargedLine p' p Q) v =
      -eikonalAngularAverage L (chargedLine p p' Q) v := by
  rw [eikonalAngularAverage_comm, eikonalAngularAverage_chargedLine_swap p p',
    eikonalAngularAverage_comm]

/-- Rescaling the outgoing momentum of a charged line in the second family by a nonzero factor
preserves the angular average. -/
@[simp] theorem eikonalAngularAverage_right_chargedLine_smul_right {c : ℝ} (hc : c ≠ 0)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (p p' : Lorentz.Vector 3) (Q v : ℝ) :
    eikonalAngularAverage L (chargedLine p (c • p') Q) v =
      eikonalAngularAverage L (chargedLine p p' Q) v := by
  rw [eikonalAngularAverage_comm, eikonalAngularAverage_chargedLine_smul_right hc,
    eikonalAngularAverage_comm]

/-- Rescaling the incoming momentum of a charged line in the second family by a nonzero factor
preserves the angular average. -/
@[simp] theorem eikonalAngularAverage_right_chargedLine_smul_left {c : ℝ} (hc : c ≠ 0)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (p p' : Lorentz.Vector 3) (Q v : ℝ) :
    eikonalAngularAverage L (chargedLine (c • p) p' Q) v =
      eikonalAngularAverage L (chargedLine p p' Q) v := by
  rw [eikonalAngularAverage_comm, eikonalAngularAverage_chargedLine_smul_left hc,
    eikonalAngularAverage_comm]

/-- The angular average of a conserved current's self weight is nonnegative at causal
photon speeds for future timelike external momenta. -/
theorem eikonalAngularAverage_self_nonneg (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hQ : netCharge L = 0) {v : ℝ} (hv : v ∈ Icc 0 1) :
    0 ≤ eikonalAngularAverage L L v := by
  rw [eikonalAngularAverage_def]
  exact average_nonneg fun n => eikonalAngularWeight_self_nonneg_of_norm_lt_timeComponent L hL hQ
    ((convex_closedBall _ _).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one)
      (sphere_subset_closedBall n.property) hv)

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
    hc.comp_continuous (by fun_prop) (fun n => (convex_closedBall _ _).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) (sphere_subset_closedBall n.property) hv)
  exact hc'.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- At every causal photon speed the angular coefficient of the total current decomposes
into the two self terms and their interference, all in the same frame. -/
@[simp] theorem eikonalAngularAverage_sumElim_self (L : ι → ChargedLeg (Lorentz.Vector 3))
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
      (integrable_eikonalAngularWeight_sphere L M hL hM hw)]
  simpa only [Measure.restrict_univ] using
    (TauCeti.norm_setAverage_le_of_norm_le_const
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) (s := univ)
      (f := fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        eikonalAngularWeight L M (v • (n : EuclideanSpace ℝ (Fin 3))) -
        eikonalAngularWeight L M (w • (n : EuclideanSpace ℝ (Fin 3))))
      (by positivity : 0 ≤ (K : ℝ) * dist v w) fun n _ => by
        have hn := hK.dist_le_mul _ ((convex_closedBall _ _).smul_mem_of_zero_mem
          (mem_closedBall_self zero_le_one) (sphere_subset_closedBall n.property) hv)
          _ ((convex_closedBall _ _).smul_mem_of_zero_mem
            (mem_closedBall_self zero_le_one) (sphere_subset_closedBall n.property) hw)
        simpa only [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_of_mem_sphere n, mul_one]
          using hn)

/-- The contribution of one contraction of two eikonal currents to the relative soft-real
cross section. For two distinct conserved currents the interference contribution is twice this
value. The angular average includes the signed charges of the external legs. Its polarization-sum
interpretation requires charge conservation and nonvanishing photon denominators for both
currents, with a positive regulator mass and cutoff at or above the mass. -/
def eikonalSoftRealContraction (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (lam ω₀ : ℝ) : ℝ :=
  α / Real.pi * softRadialIntegral (eikonalAngularAverage L M) lam ω₀

lemma eikonalSoftRealContraction_def (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α L M lam ω₀ =
      α / Real.pi * softRadialIntegral (eikonalAngularAverage L M) lam ω₀ := (rfl)

/-- The soft-real correction is linear in the fine-structure constant. -/
theorem eikonalSoftRealContraction_eq_mul (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α L M lam ω₀ =
      α * eikonalSoftRealContraction 1 L M lam ω₀ := by
  rw [eikonalSoftRealContraction_def, eikonalSoftRealContraction_def]
  ring

/-- Exchanging the charged-leg families preserves the mixed contribution. -/
theorem eikonalSoftRealContraction_comm (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α L M lam ω₀ =
      eikonalSoftRealContraction α M L lam ω₀ := by
  simp only [eikonalSoftRealContraction_def, funext (eikonalAngularAverage_comm L M)]

/-- The soft-real contraction of a charged line without momentum transfer with any family of legs is
zero. -/
@[simp] theorem eikonalSoftRealContraction_chargedLine_self (α Q : ℝ) (p : Lorentz.Vector 3)
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α (chargedLine p p Q) M lam ω₀ = 0 := by
  have h : eikonalAngularAverage (chargedLine p p Q) M = 0 :=
    funext (eikonalAngularAverage_chargedLine_self p Q M)
  rw [eikonalSoftRealContraction_def, h, softRadialIntegral_zero, mul_zero]

/-- The soft-real contraction of any family of legs with a charged line without momentum transfer is
zero. -/
@[simp] theorem eikonalSoftRealContraction_right_chargedLine_self (α Q : ℝ)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (p : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α L (chargedLine p p Q) lam ω₀ = 0 := by
  rw [eikonalSoftRealContraction_comm, eikonalSoftRealContraction_chargedLine_self]

/-- Exchanging the incoming and outgoing momenta of a charged line reverses the sign of its
soft-real contraction with any family of legs. -/
theorem eikonalSoftRealContraction_chargedLine_swap (α Q : ℝ) (p p' : Lorentz.Vector 3)
    (M : κ → ChargedLeg (Lorentz.Vector 3)) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α (chargedLine p' p Q) M lam ω₀ =
      -eikonalSoftRealContraction α (chargedLine p p' Q) M lam ω₀ := by
  have h : eikonalAngularAverage (chargedLine p' p Q) M =
      fun v => -1 * eikonalAngularAverage (chargedLine p p' Q) M v :=
    funext fun v => by rw [eikonalAngularAverage_chargedLine_swap p p', neg_one_mul]
  rw [eikonalSoftRealContraction_def, eikonalSoftRealContraction_def, h,
    softRadialIntegral_const_mul, neg_one_mul, mul_neg]

/-- Exchanging the incoming and outgoing momenta of a charged line reverses the sign of the
soft-real contraction of any family of legs with it. -/
theorem eikonalSoftRealContraction_right_chargedLine_swap (α Q : ℝ)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (p p' : Lorentz.Vector 3) (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α L (chargedLine p' p Q) lam ω₀ =
      -eikonalSoftRealContraction α L (chargedLine p p' Q) lam ω₀ := by
  rw [eikonalSoftRealContraction_comm, eikonalSoftRealContraction_chargedLine_swap α Q p p',
    eikonalSoftRealContraction_comm]

/-- Exchanging the incoming and outgoing momenta preserves the soft-real correction of a charged
line. -/
theorem eikonalSoftRealContraction_chargedLine_comm (α Q : ℝ) (p p' : Lorentz.Vector 3)
    (lam ω₀ : ℝ) :
    eikonalSoftRealContraction α (chargedLine p p' Q) (chargedLine p p' Q) lam ω₀ =
      eikonalSoftRealContraction α (chargedLine p' p Q) (chargedLine p' p Q) lam ω₀ := by
  rw [eikonalSoftRealContraction_chargedLine_swap α Q p' p,
    eikonalSoftRealContraction_right_chargedLine_swap α Q _ p' p, neg_neg]

/-- The self term of a conserved current is nonnegative for a nonnegative coupling and
physical regulator mass and cutoff. -/
theorem eikonalSoftRealContraction_self_nonneg {α : ℝ} (hα : 0 ≤ α)
    (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hQ : netCharge L = 0) {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    0 ≤ eikonalSoftRealContraction α L L lam ω₀ := by
  rw [eikonalSoftRealContraction_def, softRadialIntegral_def]
  apply mul_nonneg (div_nonneg hα Real.pi_pos.le)
  apply intervalIntegral.integral_nonneg ((one_le_div hlam).2 hcut)
  intro r hr
  rw [softRadialWeight_def]
  exact div_nonneg (mul_nonneg (massivePhotonSpeed_nonneg r)
    (eikonalAngularAverage_self_nonneg L hL hQ (massivePhotonSpeed_mem_Icc r)))
    (zero_le_one.trans hr.1)

/-- The soft-real contraction of the total current with itself decomposes into both self terms
and twice the mixed contraction in a common soft-energy cutoff frame. -/
@[simp] theorem eikonalSoftRealContraction_sumElim_self (α : ℝ)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    eikonalSoftRealContraction α (Sum.elim L M) (Sum.elim L M) lam ω₀ =
      eikonalSoftRealContraction α L L lam ω₀ +
        eikonalSoftRealContraction α M M lam ω₀ +
        2 * eikonalSoftRealContraction α L M lam ω₀ := by
  obtain ⟨_, hLL⟩ := exists_lipschitzOnWith_eikonalAngularAverage L L hL hL
  obtain ⟨_, hMM⟩ := exists_lipschitzOnWith_eikonalAngularAverage M M hM hM
  obtain ⟨_, hLM⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  have h2 : ContinuousOn (fun v => 2 * eikonalAngularAverage L M v) (Icc 0 1) :=
    continuousOn_const.mul hLM.continuousOn
  have hc : 1 ≤ ω₀ / lam := (one_le_div hlam).2 hcut
  rw [eikonalSoftRealContraction_def, eikonalSoftRealContraction_def,
    eikonalSoftRealContraction_def, eikonalSoftRealContraction_def]
  rw [softRadialIntegral_congr (B := eikonalAngularAverage L L + eikonalAngularAverage M M +
      fun v => 2 * eikonalAngularAverage L M v)
    (fun v hv => eikonalAngularAverage_sumElim_self L M hL hM hv),
    softRadialIntegral_add (hLL.continuousOn.add hMM.continuousOn)
      h2 hc,
    softRadialIntegral_add hLL.continuousOn hMM.continuousOn hc,
    softRadialIntegral_const_mul]
  ring

/-- The photon-mass infrared logarithm of the contraction of two charged-leg families in
the same cutoff frame. After subtracting it, the limit exists at fixed finite charged-particle
masses and positive soft cutoff. -/
theorem tendsto_eikonalSoftRealContraction_sub_log (α : ℝ)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => eikonalSoftRealContraction α L M lam ω₀ -
      α / Real.pi * (eikonalAngularAverage L M 1 * Real.log (ω₀ / lam))) (𝓝[>] 0)
      (𝓝 (α / Real.pi * softRadialRemainder (eikonalAngularAverage L M))) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  simpa only [eikonalSoftRealContraction_def, mul_sub] using
    (tendsto_softRadialIntegral_sub_log hK hω).const_mul (α / Real.pi)

/-- The soft-real contraction of two families of future timelike legs diverges to `+∞` as the photon
mass is removed, if the coefficient of its infrared logarithm is positive. -/
theorem tendsto_eikonalSoftRealContraction_nhdsGT_zero_atTop {α : ℝ} (hα : 0 < α)
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    (hpos : 0 < eikonalAngularAverage L M 1) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => eikonalSoftRealContraction α L M lam ω₀) (𝓝[>] 0) atTop := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  simpa only [eikonalSoftRealContraction_def] using
    (tendsto_softRadialIntegral_nhdsGT_zero_atTop hK hpos hω).const_mul_atTop
      (div_pos hα Real.pi_pos)

/-- A virtual correction `V` whose infrared logarithm is opposite to that of the soft-real
contraction of two families of legs has a finite sum with it. The limit depends on the soft cutoff
through the logarithm of `ω₀`. -/
theorem tendsto_add_eikonalSoftRealContraction_of_tendsto_add_log {α F : ℝ} {V : ℝ → ℝ}
    {L : ι → ChargedLeg (Lorentz.Vector 3)} {M : κ → ChargedLeg (Lorentz.Vector 3)}
    (hV : Tendsto (fun lam => V lam + α / Real.pi * eikonalAngularAverage L M 1 *
      Real.log lam⁻¹) (𝓝[>] 0) (𝓝 F))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => V lam + eikonalSoftRealContraction α L M lam ω₀) (𝓝[>] 0)
      (𝓝 (F + α / Real.pi * (softRadialRemainder (eikonalAngularAverage L M) +
        eikonalAngularAverage L M 1 * Real.log ω₀))) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  simpa only [eikonalSoftRealContraction_def] using
    tendsto_add_softRadialIntegral_of_tendsto_add_log hK hV hω

/-- The finite-photon-mass error after subtracting the infrared logarithm and its finite remainder
is quadratic in the ratio of photon mass to cutoff. -/
theorem exists_abs_eikonalSoftRealContraction_sub_log_sub_le
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) {lam ω₀ : ℝ}, 0 < lam → lam ≤ ω₀ →
      |eikonalSoftRealContraction α L M lam ω₀ -
        α / Real.pi * (eikonalAngularAverage L M 1 * Real.log (ω₀ / lam)) -
        α / Real.pi * softRadialRemainder (eikonalAngularAverage L M)| ≤
        |α / Real.pi| * (C * (lam / ω₀) ^ 2 / 2) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_eikonalAngularAverage L M hL hM
  obtain ⟨C, hC, hbound⟩ := exists_abs_softRadialIntegral_sub_log_sub_le hK
  refine ⟨C, hC, fun α {lam ω₀} hlam hcut => ?_⟩
  rw [eikonalSoftRealContraction_def, ← mul_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hbound hlam hcut) (abs_nonneg _)

end EpsilonEridani.QFT.Scattering.DIS.Corrections

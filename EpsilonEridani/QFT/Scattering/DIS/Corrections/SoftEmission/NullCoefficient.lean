/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Interference
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.AngularAverage

/-!
# Invariant coefficient of the soft-real infrared logarithm

At the null endpoint the mixed soft-real angular average is a sum over pairs of charged
legs. Combining two photon denominators by a Feynman parameter reduces the angular integral
to that of one squared denominator. PhyslibAlpha's directional sphere integral evaluates it
as the inverse Minkowski square of the interpolated momentum. Thus the logarithmic
coefficient for timelike pairs in the same time cone is invariant under any simultaneous
Lorentz transformation, including time reversal. The energy cutoff and the finite soft
remainder refer to a particular frame.

The soft-photon pair integral follows Yennie, Frautschi and Suura, Ann. Phys. 13 (1961),
379–452.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Kinematics Lorentz.Vector MeasureTheory Metric
open scoped Lorentz.Vector InnerProductSpace

local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "σ" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The solid-angle average at the null endpoint `v = 1` is a signed sum of invariant
Feynman-parameter integrals, one for each pair of legs. The two momenta in each pair are timelike
and lie in the same time cone. This average multiplies `log (ω₀ / λ)` in
`tendsto_eikonalSoftRealContraction_sub_log`, with the overall factor `α / π`. -/
theorem eikonalAngularAverage_one_eq_neg_sum (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hLM : ∀ i j, 0 < ⟪(L i).momentum, (L i).momentum⟫ₘ ∧
      0 < ⟪(M j).momentum, (M j).momentum⟫ₘ ∧ 0 < ⟪(L i).momentum, (M j).momentum⟫ₘ) :
    eikonalAngularAverage L M 1 =
      -(∑ i, ∑ j, (L i).signedCharge * (M j).signedCharge *
        ⟪(L i).momentum, (M j).momentum⟫ₘ *
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ 2 * ⟪(L i).momentum, (L i).momentum⟫ₘ +
              2 * t * (1 - t) * ⟪(L i).momentum, (M j).momentum⟫ₘ +
              t ^ 2 * ⟪(M j).momentum, (M j).momentum⟫ₘ)⁻¹) := by
  let c (i : ι) (j : κ) :=
    (L i).signedCharge * (M j).signedCharge * ⟪(L i).momentum, (M j).momentum⟫ₘ
  let f (i : ι) (j : κ) (n : ↥S²) := c i j *
    (⟪(L i).momentum, ofTimeAndSpatial 1 n.val⟫ₘ *
      ⟪(M j).momentum, ofTimeAndSpatial 1 n.val⟫ₘ)⁻¹
  have hf (i : ι) (j : κ) : Integrable (f i j) σ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    apply continuous_const.mul (Continuous.inv₀ (by fun_prop) ?_)
    intro n
    have hn := (norm_eq_of_mem_sphere n).le
    exact mul_ne_zero
      (minkowskiProduct_ofTimeAndSpatial_one_ne_zero
        ((minkowskiProduct_self_pos_iff _).mp (hLM i j).1) hn)
      (minkowskiProduct_ofTimeAndSpatial_one_ne_zero
        ((minkowskiProduct_self_pos_iff _).mp (hLM i j).2.1) hn)
  calc
    _ = ⨍ n : ↥S², -(∑ i, ∑ j, f i j n) ∂σ := by
      simp only [eikonalAngularAverage_def, one_smul, eikonalAngularWeight_eq_sum,
        f, c, minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
        spatialPart_ofTimeAndSpatial_eq, mul_one, div_eq_mul_inv]
    _ = -(∑ i, ∑ j, ⨍ n : ↥S², f i j n ∂σ) := by
      rw [average_fun_neg, average_fun_finsetSum
        (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
      simp_rw [average_fun_finsetSum (fun j _ => hf _ j)]
    _ = _ := by
      have hpair (i : ι) (j : κ) :=
        average_inv_mul_minkowskiProduct_ofTimeAndSpatial_one
          (hLM i j).1 (hLM i j).2.1 (hLM i j).2.2
      simp only [f, average_const_mul, hpair, c]

/-- The solid-angle average at the null endpoint `v = 1` for timelike pairs in the same time
cone is invariant under the full Lorentz group, including time reversal. This average multiplies
`log (ω₀ / λ)` in `tendsto_eikonalSoftRealContraction_sub_log`, with the overall factor `α / π`. -/
theorem eikonalAngularAverage_one_invariant
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (Λ : LorentzGroup 3)
    (hLM : ∀ i j, 0 < ⟪(L i).momentum, (L i).momentum⟫ₘ ∧
      0 < ⟪(M j).momentum, (M j).momentum⟫ₘ ∧ 0 < ⟪(L i).momentum, (M j).momentum⟫ₘ) :
    eikonalAngularAverage (fun i => (L i).mapMomentum (Λ • ·))
      (fun j => (M j).mapMomentum (Λ • ·)) 1 =
        eikonalAngularAverage L M 1 := by
  let L' (i : ι) := (L i).mapMomentum (Λ • ·)
  let M' (j : κ) := (M j).mapMomentum (Λ • ·)
  have h := eikonalAngularAverage_one_eq_neg_sum L' M'
    (by simpa only [L', M', ChargedLeg.mapMomentum_momentum, minkowskiProduct_invariant] using hLM)
  have h' := eikonalAngularAverage_one_eq_neg_sum L M hLM
  refine h.trans ?_
  rw [h']
  simp only [L', M', ChargedLeg.signedCharge_mapMomentum, ChargedLeg.mapMomentum_momentum,
    minkowskiProduct_invariant]

private theorem minkowskiProducts_pos_of_future {p q : Lorentz.Vector 3}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hq : ‖q.spatialPart‖ < q.timeComponent) :
    0 < ⟪p, p⟫ₘ ∧ 0 < ⟪q, q⟫ₘ ∧ 0 < ⟪p, q⟫ₘ := by
  have hp' := (minkowskiProduct_self_pos_iff p).mpr (hp.trans_le (le_abs_self _))
  have hq' := (minkowskiProduct_self_pos_iff q).mpr (hq.trans_le (le_abs_self _))
  exact ⟨hp', hq', (minkowskiProduct_pos_iff_of_timeLike
    ((timeLike_iff_norm_sq_pos p).mpr hp') ((timeLike_iff_norm_sq_pos q).mpr hq')).mpr
    (Or.inl ⟨(norm_nonneg _).trans_lt hp, (norm_nonneg _).trans_lt hq⟩)⟩

/-- The signed sum for the logarithmic coefficient in
`tendsto_eikonalSoftRealContraction_sub_log` under that theorem's future-timelike hypotheses. -/
theorem eikonalAngularAverage_one_eq_neg_sum_of_future
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent) :
    eikonalAngularAverage L M 1 =
      -(∑ i, ∑ j, (L i).signedCharge * (M j).signedCharge *
        ⟪(L i).momentum, (M j).momentum⟫ₘ *
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ 2 * ⟪(L i).momentum, (L i).momentum⟫ₘ +
              2 * t * (1 - t) * ⟪(L i).momentum, (M j).momentum⟫ₘ +
              t ^ 2 * ⟪(M j).momentum, (M j).momentum⟫ₘ)⁻¹) :=
  eikonalAngularAverage_one_eq_neg_sum L M fun i j => minkowskiProducts_pos_of_future (hL i) (hM j)

/-- Lorentz invariance of the logarithmic coefficient under the future-timelike hypotheses of
`tendsto_eikonalSoftRealContraction_sub_log`. The Lorentz transformation may reverse the time
cone. -/
theorem eikonalAngularAverage_one_invariant_of_future
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (Λ : LorentzGroup 3)
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent) :
    eikonalAngularAverage (fun i => (L i).mapMomentum (Λ • ·))
      (fun j => (M j).mapMomentum (Λ • ·)) 1 =
        eikonalAngularAverage L M 1 :=
  eikonalAngularAverage_one_invariant L M Λ fun i j => minkowskiProducts_pos_of_future (hL i) (hM j)

end EpsilonEridani.QFT.Scattering.DIS.Corrections

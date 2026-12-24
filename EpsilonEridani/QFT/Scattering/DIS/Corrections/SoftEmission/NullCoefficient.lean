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

/-- The soft-real logarithm's null-angle coefficient is a signed sum of invariant
Feynman-parameter integrals, one for each pair of legs. The two momenta in each
pair are timelike and lie in the same time cone. -/
theorem eikonalAngularAverage_one_eq_neg_sum (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, 0 < ⟪(L i).momentum, (L i).momentum⟫ₘ)
    (hM : ∀ j, 0 < ⟪(M j).momentum, (M j).momentum⟫ₘ)
    (hLM : ∀ i j, 0 < ⟪(L i).momentum, (M j).momentum⟫ₘ) :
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
    simp only [f, minkowskiProduct_eq_timeComponent_spatialPart,
      timeComponent_ofTimeAndSpatial_eq, spatialPart_ofTimeAndSpatial_eq, mul_one]
    apply continuous_const.mul (Continuous.inv₀ (by fun_prop) ?_)
    intro n
    have hn := (norm_eq_of_mem_sphere n).le
    simpa only [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
      spatialPart_ofTimeAndSpatial_eq, mul_one] using
      mul_ne_zero
        (minkowskiProduct_ofTimeAndSpatial_one_ne_zero
          ((minkowskiProduct_self_pos_iff _).mp (hL i)) hn)
        (minkowskiProduct_ofTimeAndSpatial_one_ne_zero
          ((minkowskiProduct_self_pos_iff _).mp (hM j)) hn)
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
      simp only [f, average_const_mul, average_inv_mul_minkowskiProduct_ofTimeAndSpatial_one
        (hL _) (hM _) (hLM _ _), c]

/-- The null-angle coefficient for timelike pairs in the same time cone is invariant under
the full Lorentz group, including transformations that reverse the time cone. -/
@[simp]
theorem eikonalAngularAverage_one_invariant
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (Λ : LorentzGroup 3)
    (hL : ∀ i, 0 < ⟪(L i).momentum, (L i).momentum⟫ₘ)
    (hM : ∀ j, 0 < ⟪(M j).momentum, (M j).momentum⟫ₘ)
    (hLM : ∀ i j, 0 < ⟪(L i).momentum, (M j).momentum⟫ₘ) :
    eikonalAngularAverage (fun i => { L i with momentum := Λ • (L i).momentum })
      (fun j => { M j with momentum := Λ • (M j).momentum }) 1 =
        eikonalAngularAverage L M 1 := by
  let L' (i : ι) := { L i with momentum := Λ • (L i).momentum }
  let M' (j : κ) := { M j with momentum := Λ • (M j).momentum }
  have h := eikonalAngularAverage_one_eq_neg_sum L' M'
    (by simpa only [L', minkowskiProduct_invariant] using hL)
    (by simpa only [M', minkowskiProduct_invariant] using hM)
    (by simpa only [L', M', minkowskiProduct_invariant] using hLM)
  have h' := eikonalAngularAverage_one_eq_neg_sum L M hL hM hLM
  refine h.trans ?_
  rw [h']
  simp only [L', M', ChargedLeg.signedCharge, minkowskiProduct_invariant]

end EpsilonEridani.QFT.Scattering.DIS.Corrections

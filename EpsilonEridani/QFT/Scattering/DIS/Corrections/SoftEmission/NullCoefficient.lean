/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Interference
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.AngularAverage

/-!
# Null-endpoint soft-emission angular average

At the null endpoint the mixed soft-real angular average is a sum over pairs of charged
legs. Combining two photon denominators by a Feynman parameter reduces the angular integral
to that of one squared denominator. PhyslibAlpha's directional sphere integral evaluates it
as the inverse Minkowski square of the interpolated momentum. The null-endpoint angular
average for timelike legs is invariant under the full Lorentz group, including time reversal.
Independent changes of momentum sign reduce the proof to pairs in a common time cone.
For future timelike legs, the average gives the coefficient in the soft-real infrared asymptotic,
with the factor `α / π`. This interpretation applies in both frames
under orthochronous Lorentz transformations. The energy cutoff and the finite soft remainder
refer to a particular frame. For future timelike legs,
`EpsilonEridani.minkowskiProducts_pos_of_norm_lt_timeComponent` supplies the three product
inequalities used below.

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
and lie in the same time cone. For future timelike legs, this average multiplies
`log (ω₀ / λ)` in `tendsto_eikonalSoftRealContraction_sub_log`, with the factor `α / π`. -/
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

/-- Same-cone pairs give equal null-endpoint averages by the invariant integral formula. -/
private theorem eikonalAngularAverage_one_invariant_of_minkowskiProducts_pos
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

/-- The solid-angle average at the null endpoint `v = 1` for timelike legs is invariant under the
full Lorentz group, including time reversal. For future timelike legs and orthochronous
transformations, both averages give the logarithmic coefficient of
`tendsto_eikonalSoftRealContraction_sub_log`, with the factor `α / π`. -/
theorem eikonalAngularAverage_one_invariant
    (L : ι → ChargedLeg (Lorentz.Vector 3)) (M : κ → ChargedLeg (Lorentz.Vector 3))
    (Λ : LorentzGroup 3)
    (hL : ∀ i, 0 < ⟪(L i).momentum, (L i).momentum⟫ₘ)
    (hM : ∀ j, 0 < ⟪(M j).momentum, (M j).momentum⟫ₘ) :
    eikonalAngularAverage (fun i => (L i).mapMomentum (Λ • ·))
      (fun j => (M j).mapMomentum (Λ • ·)) 1 =
        eikonalAngularAverage L M 1 := by
  let futureSign (p : Lorentz.Vector 3) : ℝ := if 0 ≤ p.timeComponent then 1 else -1
  let future (p : Lorentz.Vector 3) := futureSign p • p
  have hsign (p : Lorentz.Vector 3) : futureSign p ≠ 0 := by
    unfold futureSign
    split <;> simp
  have hfuture (p : Lorentz.Vector 3) (hp : 0 < ⟪p, p⟫ₘ) :
      ‖(future p).spatialPart‖ < (future p).timeComponent := by
    have h := (minkowskiProduct_self_pos_iff p).mp hp
    by_cases ht : 0 ≤ p.timeComponent
    · simpa only [future, futureSign, ite_eq_left ht, one_smul, abs_of_nonneg ht] using h
    · rw [abs_of_neg (lt_of_not_ge ht)] at h
      simpa only [future, futureSign, ite_eq_right ht, neg_one_smul] using
        norm_spatialPart_neg_lt_timeComponent h
  have hsignΛ (p : Lorentz.Vector 3) :
      Λ • future p = futureSign p • (Λ • p) := by
    simpa only [future, actionCLM_apply] using (actionCLM Λ).map_smul (futureSign p) p
  let L' (i : ι) := (L i).mapMomentum future
  let M' (j : κ) := (M j).mapMomentum future
  let g := (minkowskiProduct (d := 3)).toBilinForm
  have hJL (k : Lorentz.Vector 3) : eikonalCurrent g L' k = eikonalCurrent g L k :=
    eikonalCurrent_eq_of_momentum_eq_smul g L L' k (fun i => futureSign (L i).momentum)
      (fun _ => rfl) (fun _ => rfl) (fun i => hsign _)
  have hJM (k : Lorentz.Vector 3) : eikonalCurrent g M' k = eikonalCurrent g M k :=
    eikonalCurrent_eq_of_momentum_eq_smul g M M' k (fun j => futureSign (M j).momentum)
      (fun _ => rfl) (fun _ => rfl) (fun j => hsign _)
  have hJLΛ (k : Lorentz.Vector 3) :
      eikonalCurrent g (fun i => (L' i).mapMomentum (Λ • ·)) k =
        eikonalCurrent g (fun i => (L i).mapMomentum (Λ • ·)) k :=
    eikonalCurrent_eq_of_momentum_eq_smul g _ _ k (fun i => futureSign (L i).momentum)
      (fun _ => rfl) (fun i => hsignΛ _) (fun i => hsign _)
  have hJMΛ (k : Lorentz.Vector 3) :
      eikonalCurrent g (fun j => (M' j).mapMomentum (Λ • ·)) k =
        eikonalCurrent g (fun j => (M j).mapMomentum (Λ • ·)) k :=
    eikonalCurrent_eq_of_momentum_eq_smul g _ _ k (fun j => futureSign (M j).momentum)
      (fun _ => rfl) (fun j => hsignΛ _) (fun j => hsign _)
  calc
    _ = eikonalAngularAverage (fun i => (L' i).mapMomentum (Λ • ·))
        (fun j => (M' j).mapMomentum (Λ • ·)) 1 := by
      simp only [eikonalAngularAverage_def, eikonalAngularWeight_def, ← hJLΛ, ← hJMΛ, g]
    _ = eikonalAngularAverage L' M' 1 :=
      eikonalAngularAverage_one_invariant_of_minkowskiProducts_pos L' M' Λ fun i j =>
        minkowskiProducts_pos_of_norm_lt_timeComponent (hfuture _ (hL i)) (hfuture _ (hM j))
    _ = _ := by
      simp only [eikonalAngularAverage_def, eikonalAngularWeight_def, hJL, hJM, g]

end EpsilonEridani.QFT.Scattering.DIS.Corrections

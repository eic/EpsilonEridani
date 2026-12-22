/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Calculus.Tensor.PartialDeriv
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Divergence
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integrating tensor divergences on constant-time slices

An antisymmetric superpotential has zero time-time component. In coordinates where the inverse
metric has no mixed time-space entries, its time-component divergence therefore reduces to
spatial derivatives. This yields equality of the integrated time components of tensor fields
related by a superpotential divergence, under integrability hypotheses.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix MeasureTheory

variable {d : ℕ}

/-- Two tensors differing by a superpotential divergence have equal integrated time components
on a constant-time slice when the time coordinate is orthogonal to the spatial coordinates with
respect to the inverse metric. Only the vanishing entry `B_{00}` of the antisymmetric
superpotential is needed here. The last index of the superpotential is held fixed and suppressed. -/
theorem integral_timeComponent_eq_of_add_superpotential_divergence
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hg : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    {B X Y : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hB : ∀ x, B x 0 0 = 0) (t : ℝ) (ν : Fin (d + 1))
    (hDiff : ∀ (i : Fin d) κ (y : Fin d → ℝ),
      LineDifferentiableAt ℝ (fun x => B x κ 0) (Fin.cons t y) (Pi.single i.succ 1))
    (hInt : ∀ κ, Integrable (fun y : Fin d → ℝ => B (Fin.cons t y) κ 0))
    (hdInt : ∀ (i : Fin d) κ, Integrable (fun y : Fin d → ℝ =>
      tensorPartialDeriv B (Fin.cons t y) i.succ κ 0))
    (hY : Integrable (fun y : Fin d → ℝ => Y (Fin.cons t y) 0 ν))
    (hImprovement : ∀ y : Fin d → ℝ, X (Fin.cons t y) 0 ν =
      Y (Fin.cons t y) 0 ν + tensorDivergence g (tensorPartialDeriv B (Fin.cons t y)) 0) :
    (∫ y : Fin d → ℝ, X (Fin.cons t y) 0 ν) =
      ∫ y : Fin d → ℝ, Y (Fin.cons t y) 0 ν := by
  let b (κ : Fin (d + 1)) (y : Fin d → ℝ) := B (Fin.cons t y) κ 0
  let D (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :=
    tensorPartialDeriv B (Fin.cons t y) i.succ κ 0
  have hslice (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :
      HasLineDerivAt ℝ (b κ) (D i κ y) y (Pi.single i 1) := by
    have h := (hDiff i κ y).hasLineDerivAt
    rw [← tensorPartialDeriv_apply] at h
    have he (s : ℝ) : (Fin.cons t y : Fin (d + 1) → ℝ) +
        s • (Pi.single i.succ 1 : Fin (d + 1) → ℝ) =
          Fin.cons t (y + s • (Pi.single i 1 : Fin d → ℝ)) := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · by_cases hk : k = i <;> simp [hk, Pi.single_eq_of_ne]
    simp only [HasLineDerivAt, he] at h
    exact h
  have hdiv (y : Fin d → ℝ) : tensorDivergence g (tensorPartialDeriv B (Fin.cons t y)) 0 =
      ∑ i : Fin d, ∑ κ : Fin (d + 1), g⁻¹ i.succ κ * D i κ y := by
    simp only [tensorDivergence_apply, Matrix.mul_apply, Fin.sum_univ_succ (f := fun ρ =>
      ∑ κ, g⁻¹ ρ κ * tensorPartialDeriv B (Fin.cons t y) ρ κ 0), D]
    have htime : (∑ κ, g⁻¹ 0 κ * tensorPartialDeriv B (Fin.cons t y) 0 κ 0) = 0 := by
      have hb00 : (fun x => B x 0 0) = fun _ => 0 := funext hB
      have hd00 : tensorPartialDeriv B (Fin.cons t y) 0 0 0 = 0 := by
        rw [tensorPartialDeriv_apply, hb00]
        simpa using ((hasFDerivAt_const (0 : ℝ) (Fin.cons t y : Fin (d + 1) → ℝ)).hasLineDerivAt
          (Pi.single 0 1)).lineDeriv
      rw [Fin.sum_univ_succ, hd00]
      simp [hg]
    rw [htime, zero_add]
  -- Each spatial derivative integrates to zero by integration by parts against the constant 1.
  have hzero (i : Fin d) (κ : Fin (d + 1)) : (∫ y, D i κ y) = 0 := by
    simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (Fin d → ℝ))) (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
      (g := b κ) (g' := D i κ) (v := Pi.single i 1) (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simp) (by simpa [D] using hdInt i κ) (by simpa [b] using hInt κ)
      (fun y _ => by simpa using (hasFDerivAt_const (1 : ℝ) y).hasLineDerivAt (Pi.single i 1))
      (fun y _ => hslice i κ y)
  have hint (i : Fin d) (κ : Fin (d + 1)) :
      Integrable (fun y => g⁻¹ i.succ κ * D i κ y) := (hdInt i κ).const_mul _
  have hs (i : Fin d) : Integrable (fun y => ∑ κ, g⁻¹ i.succ κ * D i κ y) :=
    integrable_finsetSum _ (fun κ _ => hint i κ)
  simp_rw [hImprovement, hdiv]
  rw [integral_add hY (integrable_finsetSum _ fun i _ => hs i),
    integral_finsetSum _ (fun i _ => hs i)]
  simp_rw [integral_finsetSum _ (fun κ _ => hint _ κ), integral_const_mul, hzero, mul_zero,
    Finset.sum_const_zero, add_zero]

end EpsilonEridani

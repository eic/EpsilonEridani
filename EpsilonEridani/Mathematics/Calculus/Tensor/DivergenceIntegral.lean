/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Calculus.Tensor.PartialDeriv
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Divergence
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrating tensor divergences on constant-time slices

An antisymmetric superpotential has zero time-time component. In coordinates where the inverse
metric has no mixed time-space entries, its time-component divergence therefore reduces to
spatial derivatives. This yields equality of the integrated time components of tensor fields
related by a superpotential divergence. More generally, integrating the divergence of a tensor
on a constant-time slice gives the time derivative of its integrated time component, provided
the metric has unit time-time inverse component, the spatial components and derivatives are
integrable, and differentiation under the integral is justified.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

/-- The spatial partial derivative of a tensor component integrates to zero on a constant-time
slice when the component and the derivative are integrable. -/
theorem integral_tensorPartialDeriv_succ_eq_zero
    {X : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (t : ℝ) (i : Fin d) (κ ν : Fin (d + 1))
    (hDiff : ∀ y : Fin d → ℝ,
      LineDifferentiableAt ℝ (fun x => X x κ ν) (Fin.cons t y) (Pi.single i.succ 1))
    (hInt : Integrable (fun y : Fin d → ℝ => X (Fin.cons t y) κ ν))
    (hdInt : Integrable (fun y : Fin d → ℝ => tensorPartialDeriv X (Fin.cons t y) i.succ κ ν)) :
    (∫ y : Fin d → ℝ, tensorPartialDeriv X (Fin.cons t y) i.succ κ ν) = 0 := by
  have hslice (y : Fin d → ℝ) : HasLineDerivAt ℝ (fun z => X (Fin.cons t z) κ ν)
      (tensorPartialDeriv X (Fin.cons t y) i.succ κ ν) y (Pi.single i 1) := by
    have h := (hDiff y).hasLineDerivAt
    rw [← tensorPartialDeriv_apply] at h
    have he (s : ℝ) : (Fin.cons t y : Fin (d + 1) → ℝ) +
        s • (Pi.single i.succ 1 : Fin (d + 1) → ℝ) =
          Fin.cons t (y + s • (Pi.single i 1 : Fin d → ℝ)) := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · by_cases hk : k = i <;> simp [hk, Pi.single_eq_of_ne]
    simpa only [HasLineDerivAt, he] using h
  simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin d → ℝ))) (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
    (g := fun y => X (Fin.cons t y) κ ν)
    (g' := fun y => tensorPartialDeriv X (Fin.cons t y) i.succ κ ν)
    (v := Pi.single i 1) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using hdInt) (by simpa using hInt)
    (fun y _ => by simpa using (hasFDerivAt_const (1 : ℝ) y).hasLineDerivAt (Pi.single i 1))
    (fun y _ => hslice y)

/-- The ordinary time derivative of a tensor component along a constant-position trajectory
is its zeroth coordinate partial derivative. -/
theorem hasDerivAt_tensorComponent_timeSlice
    {X : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (t : ℝ) (y : Fin d → ℝ) (κ ν : Fin (d + 1))
    (h : LineDifferentiableAt ℝ (fun x => X x κ ν) (Fin.cons t y) (Pi.single 0 1)) :
    HasDerivAt (fun r => X (Fin.cons r y) κ ν)
      (tensorPartialDeriv X (Fin.cons t y) 0 κ ν) t := by
  have ht := h.hasLineDerivAt
  rw [← tensorPartialDeriv_apply] at ht
  have he (s : ℝ) : (Fin.cons t y : Fin (d + 1) → ℝ) +
      s • (Pi.single 0 1 : Fin (d + 1) → ℝ) = Fin.cons (t + s) y := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp
  simp only [HasLineDerivAt, he] at ht
  have hshift : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id t).sub_const t
  have hc := ht.comp_of_eq t hshift (sub_self t).symm
  simpa [Function.comp_def] using hc

/-- Integrability and time regularity of a tensor on a constant-time slice. The components
`X_{κν}` and their spatial partial derivatives are integrable at `t`. The time derivative of
`X_{0ν}` is locally bounded in time by an integrable function of the spatial variable. -/
structure TimeSliceIntegrability
    (X : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (t : ℝ) (ν : Fin (d + 1)) : Prop where
  dominatedTimeDerivative : ∃ s ∈ 𝓝 t, ∃ bound : (Fin d → ℝ) → ℝ,
    Integrable bound ∧
    (∀ᵐ y ∂volume, ∀ r ∈ s,
      LineDifferentiableAt ℝ (fun x => X x 0 ν) (Fin.cons r y) (Pi.single 0 1)) ∧
    (∀ᵐ y ∂volume, ∀ r ∈ s, ‖tensorPartialDeriv X (Fin.cons r y) 0 0 ν‖ ≤ bound y)
  measurableTimeComponent : ∀ᶠ r in 𝓝 t,
    AEStronglyMeasurable (fun y : Fin d → ℝ => X (Fin.cons r y) 0 ν)
  measurableTimeDerivative : AEStronglyMeasurable (fun y : Fin d → ℝ =>
    tensorPartialDeriv X (Fin.cons t y) 0 0 ν)
  integrableComponent : ∀ κ, Integrable (fun y : Fin d → ℝ => X (Fin.cons t y) κ ν)
  integrableSpatialDerivative : ∀ (i : Fin d) κ, Integrable (fun y : Fin d → ℝ =>
    tensorPartialDeriv X (Fin.cons t y) i.succ κ ν)

/-- In coordinates with `g^{00} = 1` and `g^{0i} = 0`, the rate of change of the integrated
component `X_{0ν}` is the spatial integral of the divergence `∂^μ X_{μν}`. -/
theorem hasDerivAt_integral_timeComponent
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hg00 : g⁻¹ 0 0 = 1) (hg0i : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    {X : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {t : ℝ} {ν : Fin (d + 1)} (h : TimeSliceIntegrability X t ν)
    (hSpace : ∀ (i : Fin d) κ (y : Fin d → ℝ),
      LineDifferentiableAt ℝ (fun x => X x κ ν) (Fin.cons t y) (Pi.single i.succ 1)) :
    HasDerivAt (fun r => ∫ y : Fin d → ℝ, X (Fin.cons r y) 0 ν)
      (∫ y : Fin d → ℝ, tensorDivergence g (tensorPartialDeriv X (Fin.cons t y)) ν) t := by
  obtain ⟨s, hs, bound, hBound, hTime, hDom⟩ := h.dominatedTimeDerivative
  obtain ⟨htInt, ht⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    h.measurableTimeComponent (h.integrableComponent 0) h.measurableTimeDerivative hDom hBound
    (hTime.mono fun y hy r hr => hasDerivAt_tensorComponent_timeSlice r y 0 ν (hy r hr))
  have hdiv (y : Fin d → ℝ) : tensorDivergence g (tensorPartialDeriv X (Fin.cons t y)) ν =
      tensorPartialDeriv X (Fin.cons t y) 0 0 ν +
        ∑ i : Fin d, ∑ κ, g⁻¹ i.succ κ * tensorPartialDeriv X (Fin.cons t y) i.succ κ ν := by
    simp only [tensorDivergence_apply, Matrix.mul_apply, Fin.sum_univ_succ (f := fun ρ =>
      ∑ κ, g⁻¹ ρ κ * tensorPartialDeriv X (Fin.cons t y) ρ κ ν)]
    simp [Fin.sum_univ_succ, hg00, hg0i]
  have hint (i : Fin d) (κ : Fin (d + 1)) : Integrable (fun y : Fin d → ℝ =>
      g⁻¹ i.succ κ * tensorPartialDeriv X (Fin.cons t y) i.succ κ ν) :=
    (h.integrableSpatialDerivative i κ).const_mul _
  have hsum (i : Fin d) : Integrable (fun y : Fin d → ℝ => ∑ κ,
      g⁻¹ i.succ κ * tensorPartialDeriv X (Fin.cons t y) i.succ κ ν) :=
    integrable_finsetSum _ (fun κ _ => hint i κ)
  have hzero i κ := integral_tensorPartialDeriv_succ_eq_zero t i κ ν
    (hSpace i κ) (h.integrableComponent κ) (h.integrableSpatialDerivative i κ)
  simp_rw [hdiv, integral_add htInt (integrable_finsetSum _ fun i _ => hsum i),
    integral_finsetSum _ (fun i _ => hsum i), integral_finsetSum _ (fun κ _ => hint _ κ),
    integral_const_mul, hzero, mul_zero, Finset.sum_const_zero, add_zero]
  exact ht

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
  let D (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :=
    tensorPartialDeriv B (Fin.cons t y) i.succ κ 0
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
  have hzero (i : Fin d) (κ : Fin (d + 1)) : (∫ y, D i κ y) = 0 :=
    integral_tensorPartialDeriv_succ_eq_zero t i κ 0 (hDiff i κ) (hInt κ) (hdInt i κ)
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

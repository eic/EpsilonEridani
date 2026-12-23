/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Covariant differentiation along a straight gauge link

For a colour-valued field restricted to the line `x + t • v`, a covariant derivative is
obtained by transporting nearby values back to the point of differentiation before taking
an ordinary real derivative. Subdivision of the straight link identifies the iterates of this
local operation with ordinary iterated derivatives of the field transported to a fixed base
point. This gives the covariant Taylor coefficients of straight-link bilinear matrix elements.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.TMD.GaugeLink

variable {V G C : Type*} [AddCommGroup V] [Module ℝ V] [Group G]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  (W : GaugeLink V G) (ρ : G →* C ≃ₗᵢ[ℂ] C) (x v : V)

/-- The covariant derivative of a colour field `φ` along the affine line `x + t • v`,
using the link from the nearby point to the point of differentiation. -/
def covariantDerivAlong (φ : ℝ → C) (t : ℝ) : C :=
  deriv (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) t

/-- The local derivative as the derivative with the straight link inserted. -/
theorem covariantDerivAlong_def (φ : ℝ → C) (t : ℝ) :
    W.covariantDerivAlong ρ x v φ t =
      deriv (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) t := (rfl)

/-- Under transport to a common base point, the covariant derivative becomes the ordinary
real derivative. The equality also respects Lean's totalization of derivatives, since link
transport is an invertible continuous linear map. -/
theorem deriv_transport_eq (φ : ℝ → C) (t : ℝ) :
    deriv (fun s => ρ (W x (x + s • v)) (φ s)) t =
      ρ (W x (x + t • v)) (W.covariantDerivAlong ρ x v φ t) := by
  let e := (ρ (W x (x + t • v))).toContinuousLinearEquiv.restrictScalars ℝ
  have he : (fun s => ρ (W x (x + s • v)) (φ s)) =
      e ∘ (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) := by
    funext s
    have h : ρ (W x (x + s • v)) (φ s) =
        ρ (W x (x + t • v)) (ρ (W (x + t • v) (x + s • v)) (φ s)) := by
      rw [W.apply_add_smul_add_smul, map_mul, map_inv, LinearIsometryEquiv.coe_mul,
        Function.comp_apply, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
    exact h
  rw [he, ← fderiv_apply_one_eq_deriv, e.comp_fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_one_eq_deriv, covariantDerivAlong_def]
  rfl

/-- Repeated covariant differentiation along the line gives the iterated derivative of the
transported field, with transport back to the base point on the right. -/
theorem iteratedDeriv_transport_eq (φ : ℝ → C) (k : ℕ) :
    iteratedDeriv k (fun s => ρ (W x (x + s • v)) (φ s)) =
      fun t => ρ (W x (x + t • v)) ((W.covariantDerivAlong ρ x v)^[k] φ t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext (W.deriv_transport_eq ρ x v ((W.covariantDerivAlong ρ x v)^[k] φ))

/-- At the base point every Taylor derivative is a local iterated covariant derivative. -/
theorem iteratedDeriv_transport_zero (φ : ℝ → C) (k : ℕ) :
    iteratedDeriv k (fun s => ρ (W x (x + s • v)) (φ s)) 0 =
      (W.covariantDerivAlong ρ x v)^[k] φ 0 := by
  simp [iteratedDeriv_transport_eq]

/-- The covariant derivative transforms in the colour representation at the point where it
is evaluated. No differentiability of the gauge transformation is needed: the links cancel
its values at the nearby points before differentiation. -/
theorem covariantDerivAlong_smul (Ω : V → G) (φ : ℝ → C) (t : ℝ) :
    (Ω • W).covariantDerivAlong ρ x v (fun s => ρ (Ω (x + s • v)) (φ s)) t =
      ρ (Ω (x + t • v)) (W.covariantDerivAlong ρ x v φ t) := by
  let e := (ρ (Ω (x + t • v))).toContinuousLinearEquiv.restrictScalars ℝ
  have he : (fun s => ρ ((Ω • W) (x + t • v) (x + s • v))
      (ρ (Ω (x + s • v)) (φ s))) =
      e ∘ (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) := by
    funext s
    simp only [smul_apply, map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [covariantDerivAlong_def, he, ← fderiv_apply_one_eq_deriv, e.comp_fderiv,
    ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, covariantDerivAlong_def]
  rfl

/-- Every iterated covariant derivative transforms in the same colour representation as the
field itself, at its own point of evaluation. -/
theorem iterate_covariantDerivAlong_smul (Ω : V → G) (φ : ℝ → C) (k : ℕ) :
    ((Ω • W).covariantDerivAlong ρ x v)^[k] (fun s => ρ (Ω (x + s • v)) (φ s)) =
      fun t => ρ (Ω (x + t • v)) ((W.covariantDerivAlong ρ x v)^[k] φ t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact funext (W.covariantDerivAlong_smul ρ x v Ω ((W.covariantDerivAlong ρ x v)^[k] φ))

end EpsilonEridani.Particles.Parton.TMD.GaugeLink

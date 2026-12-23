/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul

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
theorem deriv_map_apply_add_smul_eq_map_covariantDerivAlong (φ : ℝ → C) (t : ℝ) :
    deriv (fun s => ρ (W x (x + s • v)) (φ s)) t =
      ρ (W x (x + t • v)) (W.covariantDerivAlong ρ x v φ t) := by
  let e := (ρ (W x (x + t • v))).toContinuousLinearEquiv.restrictScalars ℝ
  have he : (fun s => ρ (W x (x + s • v)) (φ s)) =
      e ∘ (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) := by
    funext s
    simp only [Function.comp_apply, e, ContinuousLinearEquiv.restrictScalars_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, W.apply_add_smul_add_smul,
      map_mul, map_inv, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he, e.comp_deriv, covariantDerivAlong_def]
  simp only [e, ContinuousLinearEquiv.restrictScalars_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- Repeated covariant differentiation along the line gives the iterated derivative of the
transported field, with transport back to the base point on the right. -/
theorem iteratedDeriv_map_apply_add_smul_eq_iterate_covariantDerivAlong (φ : ℝ → C) (k : ℕ) :
    iteratedDeriv k (fun s => ρ (W x (x + s • v)) (φ s)) =
      fun t => ρ (W x (x + t • v)) ((W.covariantDerivAlong ρ x v)^[k] φ t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext (W.deriv_map_apply_add_smul_eq_map_covariantDerivAlong ρ x v
      ((W.covariantDerivAlong ρ x v)^[k] φ))

/-- At the base point every Taylor derivative is a local iterated covariant derivative. -/
theorem iteratedDeriv_map_apply_add_smul_zero_eq_iterate_covariantDerivAlong
    (φ : ℝ → C) (k : ℕ) :
    iteratedDeriv k (fun s => ρ (W x (x + s • v)) (φ s)) 0 =
      (W.covariantDerivAlong ρ x v)^[k] φ 0 := by
  simp [iteratedDeriv_map_apply_add_smul_eq_iterate_covariantDerivAlong]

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
      LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply, e,
      ContinuousLinearEquiv.restrictScalars_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [covariantDerivAlong_def, he, e.comp_deriv, covariantDerivAlong_def]
  simp only [e, ContinuousLinearEquiv.restrictScalars_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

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

/-- The covariant derivative commutes with constant complex rescaling of the field. -/
theorem covariantDerivAlong_const_smul (c : ℂ) (φ : ℝ → C) (t : ℝ) :
    W.covariantDerivAlong ρ x v (fun s => c • φ s) t =
      c • W.covariantDerivAlong ρ x v φ t := by
  simp only [covariantDerivAlong_def, map_smul, deriv_fun_const_smul_field]

/-- Constant complex rescaling commutes with every iterated covariant derivative. -/
theorem iterate_covariantDerivAlong_const_smul (c : ℂ) (φ : ℝ → C) (k : ℕ) :
    (W.covariantDerivAlong ρ x v)^[k] (fun s => c • φ s) =
      fun t => c • (W.covariantDerivAlong ρ x v)^[k] φ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact funext (W.covariantDerivAlong_const_smul ρ x v c
      ((W.covariantDerivAlong ρ x v)^[k] φ))

/-- In axial gauge for the direction of the line, the covariant derivative is the ordinary
real derivative. -/
theorem IsAxialGauge.covariantDerivAlong_eq_deriv {W : GaugeLink V G} {v : V}
    (hW : W.IsAxialGauge v) (φ : ℝ → C) : W.covariantDerivAlong ρ x v φ = deriv φ := by
  funext t
  simp only [covariantDerivAlong_def, W.apply_add_smul_add_smul, isAxialGauge_iff.mp hW,
    inv_one, mul_one, map_one, LinearIsometryEquiv.coe_one, id_eq]

/-- In axial gauge the iterated covariant derivatives are ordinary Taylor derivatives. -/
theorem IsAxialGauge.iterate_covariantDerivAlong_eq_iteratedDeriv {W : GaugeLink V G} {v : V}
    (hW : W.IsAxialGauge v) (φ : ℝ → C) (k : ℕ) :
    (W.covariantDerivAlong ρ x v)^[k] φ = iteratedDeriv k φ := by
  rw [funext (hW.covariantDerivAlong_eq_deriv ρ x), iteratedDeriv_eq_iterate]

end EpsilonEridani.Particles.Parton.TMD.GaugeLink

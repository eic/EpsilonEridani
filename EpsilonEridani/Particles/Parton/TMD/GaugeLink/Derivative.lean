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
  (W : GaugeLink V G)

open scoped Topology

section Representation

variable {F : Type*} [Monoid F] [FunLike F C C] (ρ : G →* F) (x v : V)

/-- The covariant derivative of a colour field `φ` along the affine line `x + t • v`,
transporting the nearby value `φ s` to `x + t • v` with the link
`W (x + t • v) (x + s • v)`. -/
def covariantDerivAlong (φ : ℝ → C) (t : ℝ) : C :=
  deriv (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) t

/-- The local derivative as the derivative with the straight link inserted. -/
theorem covariantDerivAlong_def (φ : ℝ → C) (t : ℝ) :
    W.covariantDerivAlong ρ x v φ t =
      deriv (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) t := (rfl)

/-- A derivative of the locally transported field computes the covariant derivative. -/
theorem covariantDerivAlong_eq_of_hasDerivAt {φ : ℝ → C} {t : ℝ} {d : C}
    (h : HasDerivAt (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) d t) :
    W.covariantDerivAlong ρ x v φ t = d := h.deriv

/-- At parameter zero the derivative uses transport to the base point of the line. -/
theorem covariantDerivAlong_zero (φ : ℝ → C) :
    W.covariantDerivAlong ρ x v φ 0 = deriv (fun s => ρ (W x (x + s • v)) (φ s)) 0 := by
  simp only [covariantDerivAlong_def, zero_smul, add_zero]

/-- At the base point, a derivative of the anchored transport computes the covariant derivative. -/
theorem covariantDerivAlong_zero_eq_of_hasDerivAt {φ : ℝ → C} {d : C}
    (h : HasDerivAt (fun s => ρ (W x (x + s • v)) (φ s)) d 0) :
    W.covariantDerivAlong ρ x v φ 0 = d := by
  rw [covariantDerivAlong_zero, h.deriv]

/-- The covariant derivative depends only on the germ of the field at the evaluation point. -/
theorem covariantDerivAlong_congr {φ ψ : ℝ → C} {t : ℝ} (h : φ =ᶠ[𝓝 t] ψ) :
    W.covariantDerivAlong ρ x v φ t = W.covariantDerivAlong ρ x v ψ t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [h] with s hs
  rw [hs]

/-- Composing a representation with an action-preserving homomorphism leaves the
covariant derivative unchanged. -/
theorem covariantDerivAlong_comp {F' : Type*} [Monoid F'] [FunLike F' C C]
    (ι : F →* F') (hι : ∀ f z, ι f z = f z) :
    W.covariantDerivAlong (ι.comp ρ) x v = W.covariantDerivAlong ρ x v := by
  funext φ t
  simp only [covariantDerivAlong_def, MonoidHom.comp_apply, hι]

variable [ZeroHomClass F C C] in
/-- The covariant derivative of the zero field vanishes. -/
@[simp]
theorem covariantDerivAlong_const_zero (t : ℝ) :
    W.covariantDerivAlong ρ x v (fun _ => 0) t = 0 := by
  simp [covariantDerivAlong_def]

variable [LinearMapClass F ℂ C C]

/-- The covariant derivative is additive on fields whose local transports are differentiable. -/
theorem covariantDerivAlong_add (φ ψ : ℝ → C) (t : ℝ)
    (hφ : DifferentiableAt ℝ (fun s => ρ (W (x + t • v) (x + s • v)) (φ s)) t)
    (hψ : DifferentiableAt ℝ (fun s => ρ (W (x + t • v) (x + s • v)) (ψ s)) t) :
    W.covariantDerivAlong ρ x v (fun s => φ s + ψ s) t =
      W.covariantDerivAlong ρ x v φ t + W.covariantDerivAlong ρ x v ψ t := by
  simp only [covariantDerivAlong_def, map_add, deriv_fun_add hφ hψ]

/-- The covariant derivative commutes with constant complex rescaling of the field. -/
@[simp]
theorem covariantDerivAlong_const_smul (c : ℂ) (φ : ℝ → C) (t : ℝ) :
    W.covariantDerivAlong ρ x v (fun s => c • φ s) t =
      c • W.covariantDerivAlong ρ x v φ t := by
  simp only [covariantDerivAlong_def, map_smul, deriv_fun_const_smul_field]

/-- Constant complex rescaling commutes with every iterated covariant derivative. -/
@[simp]
theorem iterate_covariantDerivAlong_const_smul (c : ℂ) (φ : ℝ → C) (k : ℕ) :
    (W.covariantDerivAlong ρ x v)^[k] (fun s => c • φ s) =
      fun t => c • (W.covariantDerivAlong ρ x v)^[k] φ t := by
  have h : Function.Commute (fun (f : ℝ → C) t => c • f t)
      (W.covariantDerivAlong ρ x v) := fun f =>
    (funext (W.covariantDerivAlong_const_smul ρ x v c f)).symm
  exact ((h.iterate_right k).eq φ).symm

end Representation

variable (ρ : G →* (C →L[ℂ] C)) (x v : V)

/-- Under transport to a common base point, the covariant derivative becomes the ordinary
real derivative. The equality also respects Lean's totalization of derivatives, since link
transport is an invertible continuous linear map. -/
theorem deriv_map_apply_add_smul_eq_map_covariantDerivAlong (φ : ℝ → C) (t : ℝ) :
    deriv (fun s => ρ (W x (x + s • v)) (φ s)) t =
      ρ (W x (x + t • v)) (W.covariantDerivAlong ρ x v φ t) := by
  let f : ℝ → C := fun s => ρ (W (x + t • v) (x + s • v)) (φ s)
  let e := ContinuousLinearEquiv.unitsEquiv ℂ C (ρ.toHomUnits (W x (x + t • v)))
  have he : deriv (fun s => ρ (W x (x + t • v)) (f s)) t =
      ρ (W x (x + t • v)) (deriv f t) := by
    simpa only [e, Function.comp_def, ContinuousLinearEquiv.restrictScalars_apply,
      ContinuousLinearEquiv.unitsEquiv_apply, MonoidHom.coe_toHomUnits] using
        (e.restrictScalars ℝ).comp_deriv f t
  rw [covariantDerivAlong_def, ← he]
  congr 1
  funext s
  exact (W.map_apply_map_apply_add_smul ρ x v t s (φ s)).symm

/-- Repeated covariant differentiation along the line gives the iterated derivative of the
transported field, with transport back to the base point on the right. -/
theorem iteratedDeriv_map_apply_add_smul_eq_map_iterate_covariantDerivAlong (φ : ℝ → C) (k : ℕ) :
    iteratedDeriv k (fun s => ρ (W x (x + s • v)) (φ s)) =
      fun t => ρ (W x (x + t • v)) ((W.covariantDerivAlong ρ x v)^[k] φ t) := by
  have h : Function.Semiconj (fun (f : ℝ → C) t => ρ (W x (x + t • v)) (f t))
      (W.covariantDerivAlong ρ x v) deriv := fun f =>
    (funext (W.deriv_map_apply_add_smul_eq_map_covariantDerivAlong ρ x v f)).symm
  rw [iteratedDeriv_eq_iterate]
  exact ((h.iterate_right k).eq φ).symm

/-- At the base point every Taylor derivative is a local iterated covariant derivative. -/
theorem iteratedDeriv_map_apply_add_smul_zero_eq_iterate_covariantDerivAlong
    (φ : ℝ → C) (k : ℕ) :
    iteratedDeriv k (fun s => ρ (W x (x + s • v)) (φ s)) 0 =
      (W.covariantDerivAlong ρ x v)^[k] φ 0 := by
  simp [iteratedDeriv_map_apply_add_smul_eq_map_iterate_covariantDerivAlong]

/-- The covariant derivative transforms in the colour representation at the point where it
is evaluated. No differentiability of the gauge transformation is needed: the links cancel
its values at the nearby points before differentiation. -/
@[simp]
theorem covariantDerivAlong_smul (Ω : V → G) (φ : ℝ → C) (t : ℝ) :
    (Ω • W).covariantDerivAlong ρ x v (fun s => ρ (Ω (x + s • v)) (φ s)) t =
      ρ (Ω (x + t • v)) (W.covariantDerivAlong ρ x v φ t) := by
  let f : ℝ → C := fun s => ρ (W (x + t • v) (x + s • v)) (φ s)
  let e := ContinuousLinearEquiv.unitsEquiv ℂ C (ρ.toHomUnits (Ω (x + t • v)))
  have he : deriv (fun s => ρ (Ω (x + t • v)) (f s)) t =
      ρ (Ω (x + t • v)) (deriv f t) := by
    simpa only [e, Function.comp_def, ContinuousLinearEquiv.restrictScalars_apply,
      ContinuousLinearEquiv.unitsEquiv_apply, MonoidHom.coe_toHomUnits] using
        (e.restrictScalars ℝ).comp_deriv f t
  rw [covariantDerivAlong_def, covariantDerivAlong_def, ← he]
  congr 1
  funext s
  rw [← mul_apply_eq_comp, ← map_mul, smul_apply, mul_assoc, mul_assoc, inv_mul_cancel,
    mul_one, map_mul, mul_apply_eq_comp]

/-- Every iterated covariant derivative transforms in the same colour representation as the
field itself, at its own point of evaluation. -/
@[simp]
theorem iterate_covariantDerivAlong_smul (Ω : V → G) (φ : ℝ → C) (k : ℕ) :
    ((Ω • W).covariantDerivAlong ρ x v)^[k] (fun s => ρ (Ω (x + s • v)) (φ s)) =
      fun t => ρ (Ω (x + t • v)) ((W.covariantDerivAlong ρ x v)^[k] φ t) := by
  have h : Function.Semiconj (fun (f : ℝ → C) t => ρ (Ω (x + t • v)) (f t))
      (W.covariantDerivAlong ρ x v) ((Ω • W).covariantDerivAlong ρ x v) := fun f =>
    (funext (W.covariantDerivAlong_smul ρ x v Ω f)).symm
  exact ((h.iterate_right k).eq φ).symm

/-- In axial gauge for the direction of the line, the covariant derivative is the ordinary
real derivative. -/
theorem IsAxialGauge.covariantDerivAlong_eq_deriv {W : GaugeLink V G} {v : V}
    (hW : W.IsAxialGauge v) (φ : ℝ → C) : W.covariantDerivAlong ρ x v φ = deriv φ := by
  funext t
  simp only [covariantDerivAlong_def, W.apply_add_smul_add_smul, isAxialGauge_iff.mp hW,
    inv_one, mul_one, map_one, one_apply_eq_self]

/-- In axial gauge the iterated covariant derivatives are ordinary Taylor derivatives. -/
theorem IsAxialGauge.iterate_covariantDerivAlong_eq_iteratedDeriv {W : GaugeLink V G} {v : V}
    (hW : W.IsAxialGauge v) (φ : ℝ → C) (k : ℕ) :
    (W.covariantDerivAlong ρ x v)^[k] φ = iteratedDeriv k φ := by
  rw [funext (hW.covariantDerivAlong_eq_deriv ρ x), iteratedDeriv_eq_iterate]

end EpsilonEridani.Particles.Parton.TMD.GaugeLink

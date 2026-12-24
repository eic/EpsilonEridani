/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Isometry-invariant and -covariant functions of two vectors

A function of two vectors of a finite-dimensional real inner product space that is invariant
under every linear isometry depends on the pair only through its Gram data `(‖u‖², ‖v‖², ⟪u, v⟫)`:
two pairs with the same Gram data are related by a linear isometry, by Gram rigidity
(`TauCeti.exists_linearIsometryEquiv_of_inner_eq`).

In an oriented Euclidean plane the orientation-sensitive analogues are classified as well. A
*pseudoscalar* function, one that picks up the determinant of the isometry,
`f (R u) (R v) = det R • f u v`, is the area form `ω (u, v)` times a function of the Gram data. A
*pseudovector-valued* function, a family of linear functionals `T u v` of a third vector `t` with
`T (R u) (R v) (R t) = det R • T u v t`, is `ω (u, t) • a + ω (v, t) • b` with `a` and `b`
functions of the Gram data. In both cases the coefficients are unique wherever `ω (u, v) ≠ 0`.
The key geometric input for the degenerate pairs, those with `ω (u, v) = 0`, is that a collinear
pair is fixed by a reflection, which has determinant `-1`.

These are the statements behind the decomposition of a rotation- and reflection-covariant
amplitude of two transverse momenta into scalar structure functions of the invariants, as in the
classification of generalized parton correlators.

## Main statements

* `EpsilonEridani.factorsThrough_norm_sq_inner`,
  `EpsilonEridani.exists_forall_eq_apply_norm_sq_inner`: an isometry-invariant function of two
  vectors factors through the Gram data.
* `Orientation.areaForm_comp_linearIsometryEquiv_eq_det_mul`:
  `ω (R u, R v) = det R * ω (u, v)`, and
  `Orientation.areaForm_comp_linearIsometryEquiv_inv_smul_det_smul`: the quotient by the area form
  of a pseudoscalar quantity is invariant.
* `Orientation.rightAngleRotation_comp_linearIsometryEquiv_eq_det_smul`:
  `J (R x) = det R • R (J x)`.
* `Orientation.exists_det_eq_neg_one_apply_eq_self_of_areaForm_eq_zero`: two vectors with
  vanishing area form are fixed by an isometry of determinant `-1`.
* `Orientation.exists_forall_eq_areaForm_smul`: a pseudoscalar function of two vectors is the area
  form times a function of the Gram data.
* `Orientation.pseudovector_eq_areaForm_smulRight_of_areaForm_eq_zero`,
  `Orientation.pseudovector_zero_left_eq_areaForm_smulRight`: on a pair with vanishing area form a
  pseudovector-valued function is `ω (u, ·)`, or `ω (v, ·)` when `u = 0`, times one vector.
* `Orientation.exists_forall_eq_areaForm_smul_add_areaForm_smul`: a pseudovector-valued function
  of two vectors is `ω (u, ·) • a + ω (v, ·) • b` with `a`, `b` functions of the Gram data.
* `Orientation.eq_and_eq_of_areaForm_ne_zero_of_areaForm_smul_add_areaForm_smul_eq`: uniqueness
  of the pseudovector coefficients where `ω (u, v) ≠ 0`.

## References

* S. Meissner, A. Metz, M. Schlegel and K. Goeke, *Generalized parton correlation functions for a
  spin-0 hadron*, JHEP 08 (2008) 038, arXiv:0805.3165, §3, for the use of these decompositions.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace EpsilonEridani

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function of two vectors invariant under every linear isometry factors through the Gram data
`(‖u‖², ‖v‖², ⟪u, v⟫)`. -/
theorem factorsThrough_norm_sq_inner {f : E → E → X}
    (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) u v, f (R u) (R v) = f u v) :
    Function.FactorsThrough (fun p : E × E => f p.1 p.2)
      (fun p : E × E => (‖p.1‖ ^ 2, ‖p.2‖ ^ 2, ⟪p.1, p.2⟫)) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hu, hv, huv⟩ := h
  -- Pairs with equal Gram data are related by a linear isometry (Gram rigidity).
  obtain ⟨R, hR⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℝ) (v := ![u, v])
    (w := ![u', v']) fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [hu, hv, huv, real_inner_comm u, real_inner_comm u']
  have hu' : R u = u' := hR 0
  have hv' : R v = v' := hR 1
  simpa only [hu', hv'] using (hf R u v).symm

/-- A function of two vectors invariant under every linear isometry is a function of the Gram
data `(‖u‖², ‖v‖², ⟪u, v⟫)`. -/
theorem exists_forall_eq_apply_norm_sq_inner {f : E → E → X}
    (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) u v, f (R u) (R v) = f u v) :
    ∃ g : ℝ × ℝ × ℝ → X, ∀ u v, f u v = g (‖u‖ ^ 2, ‖v‖ ^ 2, ⟪u, v⟫) :=
  ⟨Function.extend (fun p : E × E => (‖p.1‖ ^ 2, ‖p.2‖ ^ 2, ⟪p.1, p.2⟫))
      (fun p : E × E => f p.1 p.2) (fun _ => f 0 0),
    fun u v => ((factorsThrough_norm_sq_inner hf).extend_apply _ (u, v)).symm⟩

end EpsilonEridani

namespace Orientation

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]
  (o : Orientation ℝ V (Fin 2)) [AddCommGroup X] [Module ℝ X]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => o.rightAngleRotation

/-- A linear isometry of an oriented plane multiplies the area form by its determinant. This is
`Orientation.areaForm_comp_eq_det_mul` for the underlying linear map, stated with the isometry's
own coercion `R u`, which the upstream lemma's `(R.toLinearEquiv : V →ₗ[ℝ] V) u` does not match
syntactically, so the upstream lemma cannot rewrite `ω (R u, R v)`. -/
theorem areaForm_comp_linearIsometryEquiv_eq_det_mul (R : V ≃ₗᵢ[ℝ] V) (u v : V) :
    o.areaForm (R u) (R v) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) * o.areaForm u v :=
  o.areaForm_comp_eq_det_mul _ u v

/-- The area form of two vectors vanishes if and only if that of their images under a linear
isometry does. -/
theorem areaForm_comp_linearIsometryEquiv_eq_zero_iff (R : V ≃ₗᵢ[ℝ] V) (u v : V) :
    o.areaForm (R u) (R v) = 0 ↔ o.areaForm u v = 0 := by
  rw [o.areaForm_comp_linearIsometryEquiv_eq_det_mul, mul_eq_zero,
    or_iff_right (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero]

/-- Dividing by the area form cancels the determinant picked up by a pseudoscalar quantity:
`ω (R u, R v)⁻¹ • (det R • x) = ω (u, v)⁻¹ • x` for every linear isometry `R`. -/
theorem areaForm_comp_linearIsometryEquiv_inv_smul_det_smul (R : V ≃ₗᵢ[ℝ] V) (u v : V) (x : X) :
    (o.areaForm (R u) (R v))⁻¹ • (LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • x) =
      (o.areaForm u v)⁻¹ • x := by
  have hdet := (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero
  rw [o.areaForm_comp_linearIsometryEquiv_eq_det_mul, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ hdet]

/-- The quarter turn `J` of an oriented plane commutes with a linear isometry up to its
determinant: `J (R x) = det R • R (J x)`. -/
theorem rightAngleRotation_comp_linearIsometryEquiv_eq_det_smul (R : V ≃ₗᵢ[ℝ] V) (x : V) :
    o.rightAngleRotation (R x) =
      LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • R (o.rightAngleRotation x) := by
  -- Pair both sides with `R y`; the inner products with a quarter turn are area forms.
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨y, rfl⟩ := R.surjective y
  simp [o.inner_rightAngleRotation_left, real_inner_smul_left,
    o.areaForm_comp_linearIsometryEquiv_eq_det_mul]

/-- In an oriented plane, two vectors with vanishing area form, that is two collinear vectors, are
fixed by a linear isometry of determinant `-1`: the reflection in their common line. -/
theorem exists_det_eq_neg_one_apply_eq_self_of_areaForm_eq_zero {u v : V}
    (h : o.areaForm u v = 0) :
    ∃ R : V ≃ₗᵢ[ℝ] V, LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) = -1 ∧ R u = u ∧ R v = v := by
  -- Reflect in the line through `u`, or through `v` when `u = 0`; it contains both vectors.
  have h2 : 2 ≤ finrank ℝ V := (Fact.out : finrank ℝ V = 2).ge
  by_cases hu : u = 0
  · subst hu
    obtain ⟨R, hdet, hv⟩ := TauCeti.exists_det_eq_neg_one_apply_eq_self (𝕜 := ℝ) h2 v
    exact ⟨R, by rw [← LinearEquiv.coe_det, hdet], map_zero R, hv⟩
  · obtain ⟨R, hdet, hRu⟩ := TauCeti.exists_det_eq_neg_one_apply_eq_self (𝕜 := ℝ) h2 u
    refine ⟨R, by rw [← LinearEquiv.coe_det, hdet], hRu, ?_⟩
    -- Collinearity: `‖u‖² • v = ⟪u, v⟫ • u`, which `R` fixes.
    have hcol := o.sq_norm_smul_eq_of_areaForm_eq_zero h
    have hR := congrArg R hcol
    rw [map_smul, map_smul, hRu] at hR
    exact smul_right_injective V (pow_ne_zero 2 (norm_ne_zero_iff.2 hu)) (hR.trans hcol.symm)

variable {o}

/-- A pseudoscalar function of two vectors of an oriented plane, one that picks up the
determinant of every linear isometry, vanishes on pairs with vanishing area form. -/
theorem pseudoscalar_eq_zero_of_areaForm_eq_zero {f : V → V → X}
    (hf : ∀ (R : V ≃ₗᵢ[ℝ] V) u v,
      f (R u) (R v) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • f u v)
    {u v : V} (h : o.areaForm u v = 0) : f u v = 0 := by
  obtain ⟨R, hdet, hu, hv⟩ := o.exists_det_eq_neg_one_apply_eq_self_of_areaForm_eq_zero h
  -- `f u v = -f u v`, so `2 • f u v = 0`.
  have h' : f u v = -f u v := by simpa [hu, hv, hdet] using hf R u v
  have h2 : (2 : ℝ) • f u v = 0 := by linear_combination (norm := module) h'
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable (o)

/-- A pseudoscalar function of two vectors of an oriented plane, `f (R u) (R v) = det R • f u v`
for every linear isometry `R`, is the area form times a function of the Gram data. -/
theorem exists_forall_eq_areaForm_smul {f : V → V → X}
    (hf : ∀ (R : V ≃ₗᵢ[ℝ] V) u v,
      f (R u) (R v) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • f u v) :
    ∃ g : ℝ × ℝ × ℝ → X, ∀ u v, f u v = o.areaForm u v • g (‖u‖ ^ 2, ‖v‖ ^ 2, ⟪u, v⟫) := by
  -- The quotient `ω (u, v)⁻¹ • f u v` is invariant, and `f` vanishes where `ω (u, v) = 0`.
  obtain ⟨g, hg⟩ := EpsilonEridani.exists_forall_eq_apply_norm_sq_inner
    (f := fun u v => (o.areaForm u v)⁻¹ • f u v) fun R u v => by
      rw [hf, o.areaForm_comp_linearIsometryEquiv_inv_smul_det_smul]
  refine ⟨g, fun u v => ?_⟩
  rw [← hg]
  by_cases h : o.areaForm u v = 0
  · rw [h, zero_smul, pseudoscalar_eq_zero_of_areaForm_eq_zero hf h]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-- A linear map on an oriented plane vanishing at two vectors with nonzero area form is zero:
the two vectors span the plane. -/
theorem linearMap_eq_zero_of_areaForm_ne_zero {φ : V →ₗ[ℝ] X} {u v : V}
    (h : o.areaForm u v ≠ 0) (hu : φ u = 0) (hv : φ v = 0) : φ = 0 := by
  have hli : LinearIndependent ℝ ![u, v] :=
    volumeForm_apply_ne_zero_iff.1 (by rwa [← o.areaForm_to_volumeForm])
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [(Fact.out : finrank ℝ V = 2)])
  refine LinearMap.ext_on_range hspan fun i => ?_
  fin_cases i
  · simpa using hu
  · simpa using hv

/-- A linear map on an oriented plane is determined by its values at two vectors `u`, `v` with
nonzero area form: `φ = ω (u, ·) • (ω (u, v)⁻¹ • φ v) - ω (v, ·) • (ω (u, v)⁻¹ • φ u)`. -/
theorem linearMap_eq_areaForm_smulRight_sub_areaForm_smulRight_of_areaForm_ne_zero
    (φ : V →ₗ[ℝ] X) {u v : V} (h : o.areaForm u v ≠ 0) :
    φ = (o.areaForm u).smulRight ((o.areaForm u v)⁻¹ • φ v) -
      (o.areaForm v).smulRight ((o.areaForm u v)⁻¹ • φ u) := by
  -- Both sides agree at `u` and at `v`.
  rw [← sub_eq_zero]
  exact o.linearMap_eq_zero_of_areaForm_ne_zero h (by simp [o.areaForm_swap v u, smul_smul, h])
    (by simp [smul_smul, h])

/-- A linear map on an oriented plane vanishing at a nonzero vector and at its quarter turn is
zero. -/
theorem linearMap_eq_zero_of_apply_eq_zero_of_apply_rightAngleRotation_eq_zero {φ : V →ₗ[ℝ] X}
    {x : V} (hx : x ≠ 0) (h₁ : φ x = 0) (h₂ : φ (J x) = 0) : φ = 0 :=
  o.linearMap_eq_zero_of_areaForm_ne_zero
    (by rw [o.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq]; positivity) h₁ h₂

/-- Evaluated at the quarter turn `J w` of its third vector, a pseudovector-valued function of two
vectors of an oriented plane is isometry invariant: the determinants picked up by `T` and by `J`
cancel. -/
theorem pseudovector_apply_rightAngleRotation_comp_linearIsometryEquiv {T : V → V → V →ₗ[ℝ] X}
    (hT : ∀ (R : V ≃ₗᵢ[ℝ] V) u v t,
      T (R u) (R v) (R t) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • T u v t)
    (R : V ≃ₗᵢ[ℝ] V) (u v w : V) : T (R u) (R v) (J (R w)) = T u v (J w) := by
  simp [o.rightAngleRotation_comp_linearIsometryEquiv_eq_det_smul, hT, smul_smul,
    mul_self_eq_one_iff.2 R.det_eq_one_or_neg_one]

variable {o}

/-- A pseudovector-valued function of two vectors of an oriented plane, at a pair with vanishing
area form and nonzero first vector `u`, is `ω (u, ·)` times its value at `J u` over `‖u‖²`. -/
theorem pseudovector_eq_areaForm_smulRight_of_areaForm_eq_zero {T : V → V → V →ₗ[ℝ] X}
    (hT : ∀ (R : V ≃ₗᵢ[ℝ] V) u v t,
      T (R u) (R v) (R t) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • T u v t)
    {u v : V} (h : o.areaForm u v = 0) (hu : u ≠ 0) :
    T u v = (o.areaForm u).smulRight ((‖u‖ ^ 2)⁻¹ • T u v (J u)) := by
  -- `T u v u` is a pseudoscalar function of `(u, v)`, so it vanishes on the collinear pair.
  have hTu : T u v u = 0 :=
    pseudoscalar_eq_zero_of_areaForm_eq_zero (f := fun u v => T u v u) (fun R u v => hT R u v u) h
  have hu' : ‖u‖ ^ 2 ≠ 0 := by positivity
  rw [← sub_eq_zero]
  refine o.linearMap_eq_zero_of_apply_eq_zero_of_apply_rightAngleRotation_eq_zero hu ?_ ?_ <;>
    simp [hTu, smul_smul, hu']

variable (o)

/-- A pseudovector-valued function of two vectors of an oriented plane, with vanishing first
vector, is `ω (v, ·)` times its value at `J v` over `‖v‖²`. -/
theorem pseudovector_zero_left_eq_areaForm_smulRight {T : V → V → V →ₗ[ℝ] X}
    (hT : ∀ (R : V ≃ₗᵢ[ℝ] V) u v t,
      T (R u) (R v) (R t) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • T u v t)
    (v : V) : T 0 v = (o.areaForm v).smulRight ((‖v‖ ^ 2)⁻¹ • T 0 v (J v)) := by
  by_cases hv : v = 0
  · subst hv
    ext t
    -- `t ↦ T 0 0 t` is pseudoscalar as a function of the pair `(t, t)`, whose area form vanishes.
    simpa using pseudoscalar_eq_zero_of_areaForm_eq_zero (f := fun t _ : V => T 0 0 t)
      (fun R t _ => by simpa using hT R 0 0 t) (o.areaForm_apply_self t)
  · -- With its two vector arguments swapped, `T` is pseudovector-valued at the collinear pair
    -- `(v, 0)`.
    exact pseudovector_eq_areaForm_smulRight_of_areaForm_eq_zero (T := fun x y => T y x)
      (fun R u v t => hT R v u t) (by simp) hv

/-- A pseudovector-valued function of two vectors of an oriented plane, a family of linear
functionals `T u v` with `T (R u) (R v) (R t) = det R • T u v t` for every linear isometry `R`, is
`ω (u, t) • a + ω (v, t) • b` with coefficients `a` and `b` functions of the Gram data. -/
theorem exists_forall_eq_areaForm_smul_add_areaForm_smul {T : V → V → V →ₗ[ℝ] X}
    (hT : ∀ (R : V ≃ₗᵢ[ℝ] V) u v t,
      T (R u) (R v) (R t) = LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) • T u v t) :
    ∃ a b : ℝ × ℝ × ℝ → X, ∀ u v t,
      T u v t = o.areaForm u t • a (‖u‖ ^ 2, ‖v‖ ^ 2, ⟪u, v⟫) +
        o.areaForm v t • b (‖u‖ ^ 2, ‖v‖ ^ 2, ⟪u, v⟫) := by
  classical
  -- Away from `ω (u, v) = 0` the coefficients are read off at `t = v` and `t = u`; on collinear
  -- pairs they are read off at `t = J u`, or at `t = J v` when `u = 0`.
  let fa : V → V → X := fun u v =>
    if o.areaForm u v = 0 then (‖u‖ ^ 2)⁻¹ • T u v (J u) else (o.areaForm u v)⁻¹ • T u v v
  let fb : V → V → X := fun u v =>
    if o.areaForm u v = 0 then (if u = 0 then (‖v‖ ^ 2)⁻¹ • T u v (J v) else 0)
    else -((o.areaForm u v)⁻¹ • T u v u)
  -- Both are isometry invariant, so they factor through the Gram data.
  obtain ⟨a, ha⟩ := EpsilonEridani.exists_forall_eq_apply_norm_sq_inner (f := fa) fun R u v => by
    simp only [fa, o.areaForm_comp_linearIsometryEquiv_eq_zero_iff, hT,
      o.areaForm_comp_linearIsometryEquiv_inv_smul_det_smul,
      o.pseudovector_apply_rightAngleRotation_comp_linearIsometryEquiv hT, R.norm_map]
  obtain ⟨b, hb⟩ := EpsilonEridani.exists_forall_eq_apply_norm_sq_inner (f := fb) fun R u v => by
    simp only [fb, o.areaForm_comp_linearIsometryEquiv_eq_zero_iff, hT,
      o.areaForm_comp_linearIsometryEquiv_inv_smul_det_smul,
      o.pseudovector_apply_rightAngleRotation_comp_linearIsometryEquiv hT, R.norm_map,
      R.map_eq_zero_iff]
  refine ⟨a, b, fun u v t => ?_⟩
  rw [← ha, ← hb]
  by_cases h : o.areaForm u v = 0
  · by_cases hu : u = 0
    · subst hu
      rw [LinearMap.congr_fun (o.pseudovector_zero_left_eq_areaForm_smulRight hT v) t]
      simp [fa, fb]
    · rw [LinearMap.congr_fun (pseudovector_eq_areaForm_smulRight_of_areaForm_eq_zero hT h hu) t]
      simp [fa, fb, h, hu]
  · -- `T u v` is determined by its values at the spanning pair `u, v`.
    rw [LinearMap.congr_fun
      (o.linearMap_eq_areaForm_smulRight_sub_areaForm_smulRight_of_areaForm_ne_zero (T u v) h) t]
    simp [fa, fb, h, sub_eq_add_neg]

/-- The two coefficients of a pseudovector-valued function are unique where the area form of the
two vectors does not vanish. -/
theorem eq_and_eq_of_areaForm_ne_zero_of_areaForm_smul_add_areaForm_smul_eq {u v : V}
    {a b a' b' : X} (h : o.areaForm u v ≠ 0)
    (hab : ∀ t, o.areaForm u t • a + o.areaForm v t • b =
      o.areaForm u t • a' + o.areaForm v t • b') : a = a' ∧ b = b' := by
  -- Evaluate at `t = v` and at `t = u`.
  exact ⟨by simpa [h] using hab v, by simpa [h, o.areaForm_swap v u] using hab u⟩

end Orientation

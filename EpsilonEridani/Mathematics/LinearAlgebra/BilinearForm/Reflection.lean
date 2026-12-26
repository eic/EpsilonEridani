/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.RootSystem.OfBilinear
public import EpsilonEridani.Mathematics.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Reflection in the hyperplane orthogonal to a non-null vector

For a bilinear form `g` on a vector space `V` over a field `K` and a vector `u`, the reflection
`LinearMap.BilinForm.reflection g u : v ↦ v - 2 (g u v / g u u) • u` is
`Module.preReflection u f` for the functional `f = 2 g u · / g u u`. It is defined
unconditionally and is the identity when `g u u = 0`, since `(0 : K)⁻¹ = 0`. For `g u u ≠ 0` the
vector `u` is reflective in the sense of `LinearMap.IsReflective`, and the reflection is Mathlib's
`Module.reflection` along the associated coroot, so the upstream reflection API applies.

## Main statements

* `LinearMap.BilinForm.isReflective_of_apply_self_ne_zero`, `reflection_eq_moduleReflection`: for
  `g u u ≠ 0`, `u` is reflective and `g.reflection u` is the corresponding `Module.reflection`.
* `LinearMap.BilinForm.reflection_reflection_apply`, `isOrthogonal_reflection`: the reflection is
  an involution and, for symmetric `g`, a `g`-isometry (`LinearMap.IsOrthogonal`).
* `LinearMap.BilinForm.reflection_apply_eq_self_iff`: in characteristic `≠ 2`, the reflection in
  a non-null `u` fixes exactly the vectors `g`-orthogonal to `u`.
* `LinearMap.BilinForm.isPairStabilizer_reflection`: for symmetric `g`, the reflection in a
  direction `g`-orthogonal to two vectors lies in the stabilizer
  `LinearMap.BilinForm.IsPairStabilizer` of the pair.
* `LinearMap.BilinForm.det_reflection`: for `g u u ≠ 0` it has determinant `-1` in finite
  dimension, and `LinearMap.BilinForm.det_reflection_comp_reflection`: the composite of two
  reflections in non-null directions has determinant one.
* `LinearMap.BilinForm.reflection_sub_apply_left`, `reflection_sub_apply_right`: for symmetric
  `g` and `u`, `u'` of equal norm with `u - u'` non-null, the reflection in `u - u'` exchanges
  `u` and `u'`. By `LinearMap.BilinForm.apply_sub_self_ne_zero_of_orthogonal`, `u - u'` is non-null
  when `u` and `u'` are orthogonal and non-null, and `isPairStabilizer_reflection_sub` gives the
  pairs that the reflection stabilizes.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Reflection of `V` in the `g`-orthogonal hyperplane to `u`, `v ↦ v - 2 (g u v / g u u) u`:
`Module.preReflection u f` for the functional `f = 2 g u · / g u u`, which satisfies `f u = 2`
when `g u u ≠ 0`. The definition is unconditional; it is a `g`-isometry
(`LinearMap.IsOrthogonal`) when `g` is symmetric (`isOrthogonal_reflection`), and degenerates to
the identity when `g u u = 0`, since `(0 : K)⁻¹ = 0`. -/
noncomputable def reflection (g : BilinForm K V) (u : V) : V →ₗ[K] V :=
  Module.preReflection u ((2 * (g u u)⁻¹) • g u)

lemma reflection_apply (g : BilinForm K V) (u v : V) :
    reflection g u v = v - (2 * (g u u)⁻¹ * g u v) • u := by
  simp only [reflection, Module.preReflection_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The reflection in `u` reverses `u`. -/
@[simp]
lemma reflection_apply_self (g : BilinForm K V) (u : V) (hu : g u u ≠ 0) :
    reflection g u u = -u :=
  Module.preReflection_apply_self <| by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one]

/-- The reflection in `u` fixes every vector `g`-orthogonal to `u`. -/
@[simp]
lemma reflection_apply_of_orthogonal (g : BilinForm K V) (u v : V) (h : g u v = 0) :
    reflection g u v = v := by
  rw [reflection_apply, h, mul_zero, zero_smul, sub_zero]

/-- In characteristic `≠ 2`, the reflection in a non-null `u` fixes exactly the vectors
`g`-orthogonal to `u`. -/
lemma reflection_apply_eq_self_iff (g : BilinForm K V) (h2 : (2 : K) ≠ 0) {u : V}
    (hu : g u u ≠ 0) (v : V) : reflection g u v = v ↔ g u v = 0 := by
  refine ⟨fun h ↦ ?_, g.reflection_apply_of_orthogonal u v⟩
  rw [reflection_apply, sub_eq_self, smul_eq_zero] at h
  rcases h with h | h
  · simpa [h2, hu] using h
  · simp [h] at hu

/-- A non-null vector is reflective for `g` in the sense of `LinearMap.IsReflective`. -/
lemma isReflective_of_apply_self_ne_zero (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    LinearMap.IsReflective g u where
  regular := (isUnit_iff_ne_zero.mpr hu).isRegular
  dvd_two_mul _ := (isUnit_iff_ne_zero.mpr hu).dvd

/-- For non-null `u`, `g.reflection u` is Mathlib's `Module.reflection` along the coroot of the
reflective vector `u`. -/
lemma reflection_eq_moduleReflection (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    g.reflection u = (Module.reflection (LinearMap.IsReflective.coroot_apply_self g
      (g.isReflective_of_apply_self_ne_zero hu)) : V →ₗ[K] V) := by
  ext v
  have h := LinearMap.IsReflective.apply_self_mul_coroot_apply g
    (g.isReflective_of_apply_self_ne_zero hu) (y := v)
  rw [reflection_apply, LinearEquiv.coe_toLinearMap, Module.reflection_apply]
  congr 2
  field_simp
  linear_combination -h

/-- The reflection is an involution. For `g u u = 0` it is the identity. -/
@[simp]
lemma reflection_reflection_apply (g : BilinForm K V) (u v : V) :
    reflection g u (reflection g u v) = v := by
  rcases eq_or_ne (g u u) 0 with hu | hu
  · simp [reflection_apply, hu]
  exact Module.involutive_preReflection
    (by rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one]) v

/-- The reflection is a `g`-isometry when `g` is symmetric: for `g u u ≠ 0` this is Mathlib's
`LinearMap.IsReflective.isOrthogonal_reflection`, and for `g u u = 0` it is the identity. -/
lemma isOrthogonal_reflection (g : BilinForm K V) (hSymm : g.IsSymm) (u : V) :
    g.IsOrthogonal (reflection g u) := by
  rcases eq_or_ne (g u u) 0 with hu | hu
  · intro v w
    simp [reflection_apply, hu]
  rw [g.reflection_eq_moduleReflection hu, LinearEquiv.coe_toLinearMap]
  exact LinearMap.IsReflective.isOrthogonal_reflection g _ (isSymm_iff.mp hSymm)

/-- Reflection in a direction `g`-orthogonal to both `a` and `b` is a stabilizer of the pair
`(a, b)`. -/
lemma isPairStabilizer_reflection (g : BilinForm K V) (hSymm : g.IsSymm) (u : V)
    {a b : V} (hua : g u a = 0) (hub : g u b = 0) :
    g.IsPairStabilizer a b (g.reflection u) where
  isOrthogonal := g.isOrthogonal_reflection hSymm u
  fixes_left := g.reflection_apply_of_orthogonal u a hua
  fixes_right := g.reflection_apply_of_orthogonal u b hub

/-- For `u` and `u'` both `g`-orthogonal to `a` and `b`, the reflection in `u - u'` is a stabilizer
of the pair `(a, b)`. -/
lemma isPairStabilizer_reflection_sub (g : BilinForm K V) (hSymm : g.IsSymm) {a b u u' : V}
    (hua : g u a = 0) (hub : g u b = 0) (hu'a : g u' a = 0) (hu'b : g u' b = 0) :
    g.IsPairStabilizer a b (g.reflection (u - u')) :=
  g.isPairStabilizer_reflection hSymm (u - u')
    (by rw [map_sub, LinearMap.sub_apply, hua, hu'a, sub_zero])
    (by rw [map_sub, LinearMap.sub_apply, hub, hu'b, sub_zero])

/-- The difference of two orthogonal vectors of equal non-zero norm is not null, in characteristic
`≠ 2`. -/
lemma apply_sub_self_ne_zero_of_orthogonal [NeZero (2 : K)] (g : BilinForm K V)
    (hSymm : g.IsSymm) {u u' : V} (hu : g u u ≠ 0) (huu' : g u u' = 0)
    (hnorm : g u u = g u' u') : g (u - u') (u - u') ≠ 0 := by
  have h : g (u - u') (u - u') = 2 * g u u := by
    simp only [map_sub, LinearMap.sub_apply, hSymm.eq u' u, huu', ← hnorm]
    ring
  rw [h]
  exact mul_ne_zero two_ne_zero hu

/-- For `g` symmetric and `u`, `u'` of equal norm with `u - u'` non-null, the reflection in
`u - u'` sends `u` to `u'`. -/
lemma reflection_sub_apply_left (g : BilinForm K V) (hSymm : g.IsSymm) {u u' : V}
    (hnorm : g u u = g u' u') (hd : g (u - u') (u - u') ≠ 0) :
    reflection g (u - u') u = u' := by
  have hdd : g (u - u') (u - u') = 2 * g (u - u') u := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hSymm.eq u' u, ← hnorm]
    ring
  have hc : 2 * (g (u - u') (u - u'))⁻¹ * g (u - u') u
      = (g (u - u') (u - u'))⁻¹ * g (u - u') (u - u') := by
    rw [hdd]; ring
  rw [reflection_apply, hc, inv_mul_cancel₀ hd, one_smul]
  abel

/-- For `g` symmetric and `u`, `u'` of equal norm with `u - u'` non-null, the reflection in
`u - u'` sends `u'` to `u`. -/
lemma reflection_sub_apply_right (g : BilinForm K V) (hSymm : g.IsSymm) {u u' : V}
    (hnorm : g u u = g u' u') (hd : g (u - u') (u - u') ≠ 0) :
    reflection g (u - u') u' = u :=
  (congrArg (reflection g (u - u')) (reflection_sub_apply_left g hSymm hnorm hd)).symm.trans
    (reflection_reflection_apply g (u - u') u)

/-- A reflection in a non-null direction of a finite-dimensional space has determinant `-1`. -/
@[simp]
lemma det_reflection [FiniteDimensional K V] (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    LinearMap.det (reflection g u) = -1 := by
  have h : reflection g u = LinearMap.transvection (-(2 * (g u u)⁻¹) • g u) u := by
    ext v
    rw [reflection_apply, LinearMap.transvection.apply, LinearMap.smul_apply, smul_eq_mul]
    module
  rw [h, LinearMap.transvection.det, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The composite of two reflections in non-null directions has determinant one. -/
lemma det_reflection_comp_reflection (g : BilinForm K V) {u u' : V} (hu : g u u ≠ 0)
    (hu' : g u' u' ≠ 0) : LinearMap.det (reflection g u ∘ₗ reflection g u') = 1 := by
  by_cases hfin : Module.Finite K V
  · rw [LinearMap.det_comp, g.det_reflection hu, g.det_reflection hu']
    norm_num
  · -- Mathlib defines `LinearMap.det` to be `1` outside finite dimension, so this branch
    -- is vacuous and carries no geometric content.
    exact LinearMap.det_eq_one_of_not_module_finite hfin _

end LinearMap.BilinForm

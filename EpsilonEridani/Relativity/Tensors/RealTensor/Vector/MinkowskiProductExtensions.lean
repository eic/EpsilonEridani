/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Alternating.BilinMap
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Basis
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.PropertiesExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.FiniteDimensional.LemmasExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.QuadraticForm.IsometryExtensions
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Extensions of the Minkowski product on Lorentz vectors

General facts about `Physlib`'s Minkowski product on `Lorentz.Vector d`, used downstream by the
kinematics of emission processes and of off-forward (generalized parton) kinematics, and by the
rapidity and invariant mass of systems collinear with a beam axis. In
declaration order, the file contains:

* the expansion of the square of a difference, `⟪u - v, u - v⟫ₘ = ⟪u, u⟫ₘ - 2 ⟪u, v⟫ₘ + ⟪v, v⟫ₘ`
  (`minkowskiProduct_sub_self`), companion to `Lorentz.Vector.minkowskiProduct_add_self`;
* the symmetry of the Minkowski product as a bilinear form
  (`EpsilonEridani.isSymm_toBilinForm_minkowskiProduct`), the witness that supplies the `IsRefl`
  hypothesis of the reflexive-form results about light-cone bases in
  `EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic`, and the symmetry
  hypothesis of the polarization identity below;
* the invariance `⟪R v, R w⟫ₘ = ⟪v, w⟫ₘ` of the Minkowski product under the reflection
  `LinearMap.BilinForm.reflection` in a vector (`minkowskiProduct_reflection_reflection`), and the
  values of the reflection on the vector itself, on a vector orthogonal to it, and, for the
  reflection in the difference of two vectors of equal square, on these vectors
  (`reflection_apply_self`, `reflection_apply_of_orthogonal`, `reflection_sub_apply_left`,
  `reflection_sub_apply_right`);
* the preservation of the Minkowski bilinear form by isometries of its quadratic form
  (`EpsilonEridani.minkowskiQuadraticForm`, `EpsilonEridani.isOrthogonal_minkowskiIsometryEquiv`);
* the Lorentz action as an isometry of the Minkowski product (`actionIsometry`), through which
  statements about isometries of abstract bilinear forms apply to a change of Lorentz frame;
* the product of a sum with a difference, `⟪u + v, v - u⟫ₘ = ⟪v, v⟫ₘ - ⟪u, u⟫ₘ`
  (`minkowskiProduct_add_sub_eq`), and, for two vectors `u`, `v` on a common shell
  `⟪u, u⟫ₘ = ⟪v, v⟫ₘ = m`, the products in terms of `⟪v - u, v - u⟫ₘ`:
  `⟪u, v⟫ₘ = m - ⟪v - u, v - u⟫ₘ / 2` (`minkowskiProduct_eq_of_minkowskiProduct_self_eq`),
  `⟪u + v, u + v⟫ₘ = 4 m - ⟪v - u, v - u⟫ₘ`
  (`minkowskiProduct_add_self_eq_of_minkowskiProduct_self_eq`),
  `⟪u, v - u⟫ₘ = -⟪v - u, v - u⟫ₘ / 2`
  (`minkowskiProduct_sub_right_eq_neg_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq`)
  and `⟪v - u, v⟫ₘ = ⟪v - u, v - u⟫ₘ / 2`
  (`minkowskiProduct_sub_left_eq_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq`;
  the last two need only `⟪u, u⟫ₘ = ⟪v, v⟫ₘ`). These are the identities of the average momentum and
  momentum transfer
  of an elastic transition. The bullet ends with the fact that a non-negative multiple of `x`
  with the same non-zero square is `x` (`eq_of_nonneg_of_minkowskiProduct_self_eq_of_eq_smul`);
* the length of the spatial part of a vector, `√((p⁰)² - ⟪p, p⟫ₘ)`, which is `√((p⁰)² - m²)` on
  the mass shell `⟪p, p⟫ₘ = m²` (`norm_spatialPart_eq_sqrt_sq_sub_minkowskiProduct_self`);
* the closed future light cone, `‖v.spatialPart‖ ≤ v⁰ ↔ 0 ≤ v⁰ ∧ 0 ≤ ⟪v, v⟫ₘ`
  (`norm_spatialPart_le_timeComponent_iff`);
* the bound of the virtuality of a vector by the square of its spatial momentum,
  `-⟪q, q⟫ₘ ≤ ‖q.spatialPart‖²`, which holds in every frame
  (`neg_minkowskiProduct_self_le_norm_spatialPart_sq`);
* the momentum transfer in the rest frame of the initial particle: if `p` is at rest with mass
  `m ≠ 0` and `p'` lies on the same mass shell, the transfer `q = p - p'` of virtuality
  `Q² = -⟪q, q⟫ₘ` has spatial momentum `‖q.spatialPart‖² = Q² (1 + Q² / (4 m²))`, at least `Q²`
  (`norm_spatialPart_sub_sq_of_spatialPart_eq_zero_of_massShell`);
* the product `⟪u, v⟫ₘ = u⁰ v⁰ - b ⟪u.spatialPart, n⟫` with a vector whose spatial part is `b • n`
  (`minkowskiProduct_eq_mul_sub_mul_inner_of_spatialPart_eq_smul`), the resulting square
  `⟪u + v, u + v⟫ₘ = ⟪u, u⟫ₘ + ⟪v, v⟫ₘ + 2 (u⁰ v⁰ - b ⟪u.spatialPart, n⟫)` of a sum
  (`minkowskiProduct_add_self_of_spatialPart_eq_smul`), and, for `u.spatialPart = a • n` and a
  unit vector `n`, `⟪u, v⟫ₘ = u⁰ v⁰ - a b`
  (`minkowskiProduct_eq_mul_sub_mul_of_spatialPart_eq_smul`);
* the factorisation `⟪v, v⟫ₘ = (v⁰ + a) (v⁰ - a)` of the Minkowski square of a vector whose spatial
  part is `a • n` along a unit vector `n` into its light-cone components
  (`minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul`), and its nullness when `a = v⁰`
  (`minkowskiProduct_self_eq_zero_of_timeComponent_eq_of_spatialPart_eq_smul`), so that the sum of
  such a null vector `u` and a vector `v` with spatial part `b • n` has
  `⟪u + v, u + v⟫ₘ = ⟪v, v⟫ₘ + 2 u⁰ (v⁰ - b)`
  (`minkowskiProduct_add_self_of_spatialPart_eq_timeComponent_smul`); for any vector,
  `⟪v, v⟫ₘ = 0 ↔ ‖v.spatialPart‖ = |v⁰|` (`minkowskiProduct_self_eq_zero_iff`);
* the positivity of `⟪v, v⟫ₘ` and of `√⟪v, v⟫ₘ` inside the light cone in either time direction,
  `‖v.spatialPart‖ < |v⁰|` (`minkowskiProduct_self_pos_iff`, `sqrt_minkowskiProduct_self_pos`),
  so in particular when `|a| < |v⁰|` (`sqrt_minkowskiProduct_self_pos_of_spatialPart_eq_smul`),
  and for a sum of two collinear vectors, with spatial parts `a • n` and `b • n`, whose total
  satisfies `|a + b| < |u⁰ + v⁰|` (`sqrt_minkowskiProduct_add_self_pos_of_spatialPart_eq_smul`),
  and the form
  `⟪v, v⟫ₘ = (v⁰)² - ⟪v.spatialPart, n⟫²` in terms of the component along `n`
  (`minkowskiProduct_self_eq_sq_sub_inner_sq_of_spatialPart_eq_smul`);
* the Minkowski product of the vector `ofTimeAndSpatial x s` with time component `x` and spatial
  part `s` (defined in `EpsilonEridani.Relativity.Tensors.RealTensor.Vector.BasicExtensions`),
  `⟪ofTimeAndSpatial x s, ofTimeAndSpatial x' s'⟫ₘ = x x' - ⟪s, s'⟫`
  (`minkowskiProduct_ofTimeAndSpatial_eq`), so that `(1, u)` is light-like for a unit vector `u`
  (`minkowskiProduct_ofTimeAndSpatial_one_self_eq_zero`);
* positivity of the product of a future timelike vector with a causal vector of unit time component
  (`minkowskiProduct_ofTimeAndSpatial_one_pos`) and nonvanishing for timelike vectors in either
  time cone (`EpsilonEridani.minkowskiProduct_ofTimeAndSpatial_one_ne_zero`);
* bounds of the product with a future causal vector: `⟪p, k⟫ₘ ≥ (p⁰ - ‖p.spatialPart‖) k⁰` for
  such a `k` (`sub_norm_spatialPart_mul_timeComponent_le_minkowskiProduct`),
  `|⟪p, v⟫ₘ| ≤ p⁰ (|v⁰| + ‖v.spatialPart‖)` for such a `p`
  (`abs_minkowskiProduct_le_timeComponent_mul`), and the resulting bound of the ratio
  `⟪p, v⟫ₘ / ⟪p, k⟫ₘ` (`abs_minkowskiProduct_div_minkowskiProduct_le`);
* the causal-orthogonality bound: the Minkowski orthogonal complement of a non-zero causal
  (time-like or light-like) vector `n` contains no time-like vector, i.e. every `w` with
  `⟪n, w⟫ₘ = 0` has `⟪w, w⟫ₘ ≤ 0` (`minkowskiProduct_self_nonpos_of_causal_of_orthogonal`). For
  light-like `n`, in light-cone coordinates adapted to `n` the condition `⟪n, w⟫ₘ = 0` says that
  one light-cone component of `w` vanishes, so that `⟪w, w⟫ₘ = -‖w⊥‖²` is minus the square of the
  transverse part. This is the inequality behind lower bounds on momentum transfers at fixed
  light-cone momentum fractions, such as the minimal momentum transfer of off-forward parton
  kinematics;
* the Minkowski product and square of an affine interpolant
  (`minkowskiProduct_lineMap_left`, `minkowskiProduct_lineMap_self`);
* the existence of a non-zero vector Minkowski-orthogonal to each of a finite family of fewer
  than `d + 1` given vectors (`exists_ne_zero_forall_minkowskiProduct_eq_zero`), the Minkowski
  instance of the dimension count `LinearMap.exists_ne_zero_forall_apply_eq_zero`;
* the vanishing of a symmetric bilinear map that vanishes on the pairs from `d + 1` orthogonal
  non-null vectors, which form a basis (`bilinMap_eq_zero_of_minkowskiProduct_eq_zero`);
* in at least two spatial dimensions, the existence of two vectors on the mass shell with
  prescribed energies above the mass and a prescribed angle between their spatial parts
  (`exists_massShell_pair_angle_eq`);
* the nondegeneracy of the Minkowski product as a bilinear form
  (`nondegenerate_toBilinForm_minkowskiProduct`), the witness that supplies the `Nondegenerate`
  hypotheses of the results about raising an index;
* the components `(E u)^μ = η^{μμ} F(u, e_μ)` of a bilinear form `F` with its second index raised
  by the Minkowski metric (`LinearMap.BilinForm.symmCompOfNondegenerate_minkowskiProduct_apply`),
  and in particular of an alternating map with all but two arguments fixed
  (`AlternatingMap.bilinMapRaise_minkowskiProduct_apply`,
  `AlternatingMap.minkowskiProduct_bilinMapRaise`).
-/

public section

noncomputable section

namespace Lorentz
namespace Vector

open Real InnerProductGeometry
open scoped InnerProductSpace Lorentz.Vector

/-- `⟪u - v, u - v⟫ₘ = ⟪u, u⟫ₘ - 2 ⟪u, v⟫ₘ + ⟪v, v⟫ₘ`. -/
lemma minkowskiProduct_sub_self {d : ℕ} (u v : Vector d) :
    ⟪u - v, u - v⟫ₘ = ⟪u, u⟫ₘ - 2 * ⟪u, v⟫ₘ + ⟪v, v⟫ₘ := by
  simp only [map_sub, _root_.sub_apply]
  rw [minkowskiProduct_symm v u]
  ring

/-- The Minkowski product is a symmetric bilinear form; in particular the reflexivity hypothesis
of `LightConeBasis.bilinForm_eq_plus_mul_minus_add` and
`LightConeBasis.isSelfAdjoint_transverseProj` holds for it (via `IsSymm.isRefl`). -/
theorem _root_.EpsilonEridani.isSymm_toBilinForm_minkowskiProduct {d : ℕ} :
    (minkowskiProduct (d := d)).toBilinForm.IsSymm :=
  ⟨minkowskiProduct_symm⟩

/-- The reflection in a vector `e` preserves the Minkowski product. For a null `e` the reflection
is the identity. -/
@[simp]
theorem minkowskiProduct_reflection_reflection {d : ℕ} (e v w : Vector d) :
    ⟪LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v,
      LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e w⟫ₘ = ⟪v, w⟫ₘ := by
  have h := LinearMap.BilinForm.isOrthogonal_reflection _
    EpsilonEridani.isSymm_toBilinForm_minkowskiProduct e v w
  rwa [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply] at h

/-- The reflection in a non-null vector reverses it. -/
theorem reflection_apply_self {d : ℕ} {e : Vector d} (he : ⟪e, e⟫ₘ ≠ 0) :
    LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e e = -e :=
  LinearMap.BilinForm.reflection_apply_self _ e (by rwa [ContinuousLinearMap.toBilinForm_apply])

/-- The reflection in a vector fixes every vector orthogonal to it. -/
theorem reflection_apply_of_orthogonal {d : ℕ} {e v : Vector d} (h : ⟪e, v⟫ₘ = 0) :
    LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e v = v :=
  LinearMap.BilinForm.reflection_apply_of_orthogonal _ e v
    (by rwa [ContinuousLinearMap.toBilinForm_apply])

/-- For `u` and `u'` of equal Minkowski square with non-null difference, the reflection in `u - u'`
sends `u` to `u'`. -/
theorem reflection_sub_apply_left {d : ℕ} {u u' : Vector d} (h : ⟪u, u⟫ₘ = ⟪u', u'⟫ₘ)
    (hd : ⟪u - u', u - u'⟫ₘ ≠ 0) :
    LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm (u - u') u = u' := by
  refine LinearMap.BilinForm.reflection_sub_apply_left _
    EpsilonEridani.isSymm_toBilinForm_minkowskiProduct ?_ ?_ <;>
  simpa only [ContinuousLinearMap.toBilinForm_apply]

/-- For `u` and `u'` of equal Minkowski square with non-null difference, the reflection in `u - u'`
sends `u'` to `u`. -/
theorem reflection_sub_apply_right {d : ℕ} {u u' : Vector d} (h : ⟪u, u⟫ₘ = ⟪u', u'⟫ₘ)
    (hd : ⟪u - u', u - u'⟫ₘ ≠ 0) :
    LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm (u - u') u' = u := by
  refine LinearMap.BilinForm.reflection_sub_apply_right _
    EpsilonEridani.isSymm_toBilinForm_minkowskiProduct ?_ ?_ <;>
  simpa only [ContinuousLinearMap.toBilinForm_apply]

/-- The quadratic form obtained by evaluating the Minkowski product on the diagonal. -/
def _root_.EpsilonEridani.minkowskiQuadraticForm {d : ℕ} : QuadraticForm ℝ (Vector d) :=
  (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap

/-- The Minkowski quadratic form is the quadratic map of the Minkowski bilinear form. -/
theorem _root_.EpsilonEridani.minkowskiQuadraticForm_def {d : ℕ} :
    EpsilonEridani.minkowskiQuadraticForm (d := d) =
      (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap := (rfl)

@[simp]
theorem _root_.EpsilonEridani.minkowskiQuadraticForm_apply {d : ℕ} (v : Vector d) :
    EpsilonEridani.minkowskiQuadraticForm v = ⟪v, v⟫ₘ := (rfl)

/-- An isometry of the Minkowski quadratic form preserves the Minkowski bilinear form. -/
theorem _root_.EpsilonEridani.isOrthogonal_minkowskiIsometryEquiv {d : ℕ}
    (e : (EpsilonEridani.minkowskiQuadraticForm (d := d)).IsometryEquiv
      (EpsilonEridani.minkowskiQuadraticForm (d := d))) :
    minkowskiProduct.toBilinForm.IsOrthogonal e.toLinearEquiv.toLinearMap :=
  LinearMap.BilinForm.isOrthogonal_of_isometry
    (IsRegular.of_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0)).left
    EpsilonEridani.isSymm_toBilinForm_minkowskiProduct e.toIsometry

/-- The Lorentz action `p ↦ Λ • p` as an isometry of the Minkowski product, which it preserves
(`minkowskiProduct_invariant`). Through it, statements about isometries `g →bᵢ h` of abstract
bilinear forms apply to a change of Lorentz frame. -/
def actionIsometry {d : ℕ} (Λ : LorentzGroup d) :
    (minkowskiProduct (d := d)).toBilinForm →bᵢ (minkowskiProduct (d := d)).toBilinForm where
  toLinearMap := actionCLM Λ
  map_app' p q := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, LinearMap.toFun_eq_coe,
      ContinuousLinearMap.coe_coe, actionCLM_apply] using minkowskiProduct_invariant p q Λ

/-- The Lorentz isometry `actionIsometry Λ` acts as `Λ`. Not a `simp` lemma: rewriting
`actionIsometry Λ p` to `Λ • p` would stop the `simp` lemmas about isometries from firing. -/
lemma actionIsometry_apply {d : ℕ} (Λ : LorentzGroup d) (p : Vector d) :
    actionIsometry Λ p = Λ • p := (rfl)

/-- The identity Lorentz transformation acts as the identity isometry. -/
@[simp] lemma actionIsometry_one {d : ℕ} :
    actionIsometry (1 : LorentzGroup d) = .id (minkowskiProduct (d := d)).toBilinForm := by
  ext p
  simp [actionIsometry_apply]

/-- The Lorentz isometry of a product is the composite of the Lorentz isometries, so two
successive changes of Lorentz frame merge into one. -/
lemma actionIsometry_mul {d : ℕ} (Λ Λ' : LorentzGroup d) :
    actionIsometry (Λ * Λ') = (actionIsometry Λ).comp (actionIsometry Λ') := by
  ext p
  simp [actionIsometry_apply, mul_smul]

/-! ### Two vectors of equal Minkowski square

For `u`, `v` with `⟪u, u⟫ₘ = ⟪v, v⟫ₘ`, such as the two momenta of an elastic transition, the sum
`u + v` and the difference `v - u` satisfy the polarization identities below; the average
momentum `P = (p + p') / 2` and the momentum transfer `Δ = p' - p` of elastic and off-forward
kinematics inherit them. The section ends with a rigidity statement: for a vector of non-zero
square, a non-negative multiple with the same square is the vector itself. -/

section EqualSquare

variable {d : ℕ} {u v : Vector d}

/-- The product of a sum with a difference, `⟪u + v, v - u⟫ₘ = ⟪v, v⟫ₘ - ⟪u, u⟫ₘ`, the
Minkowski instance of `LinearMap.BilinForm.apply_sub_left_add_right`. -/
lemma minkowskiProduct_add_sub_eq (u v : Vector d) :
    ⟪u + v, v - u⟫ₘ = ⟪v, v⟫ₘ - ⟪u, u⟫ₘ := by
  rw [minkowskiProduct_symm (u + v) (v - u)]
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (minkowskiProduct (d := d)).toBilinForm.apply_sub_left_add_right
      EpsilonEridani.isSymm_toBilinForm_minkowskiProduct u v

/-- For two vectors on a common shell `⟪u, u⟫ₘ = ⟪v, v⟫ₘ = m`, their product is
`⟪u, v⟫ₘ = m - ⟪v - u, v - u⟫ₘ / 2`. -/
lemma minkowskiProduct_eq_of_minkowskiProduct_self_eq {m : ℝ} (hu : ⟪u, u⟫ₘ = m)
    (hv : ⟪v, v⟫ₘ = m) : ⟪u, v⟫ₘ = m - ⟪v - u, v - u⟫ₘ / 2 := by
  rw [minkowskiProduct_sub_self, hu, hv, minkowskiProduct_symm v u]
  ring

/-- For two vectors on a common shell `⟪u, u⟫ₘ = ⟪v, v⟫ₘ = m`, the sum has Minkowski square
`⟪u + v, u + v⟫ₘ = 4 m - ⟪v - u, v - u⟫ₘ`. -/
lemma minkowskiProduct_add_self_eq_of_minkowskiProduct_self_eq {m : ℝ} (hu : ⟪u, u⟫ₘ = m)
    (hv : ⟪v, v⟫ₘ = m) : ⟪u + v, u + v⟫ₘ = 4 * m - ⟪v - u, v - u⟫ₘ := by
  rw [minkowskiProduct_add_self, minkowskiProduct_sub_self, hu, hv, minkowskiProduct_symm v u]
  ring

/-- For two vectors of equal Minkowski square, `⟪u, v - u⟫ₘ = -⟪v - u, v - u⟫ₘ / 2`. -/
lemma minkowskiProduct_sub_right_eq_neg_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq
    (h : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) : ⟪u, v - u⟫ₘ = -⟪v - u, v - u⟫ₘ / 2 := by
  rw [minkowskiProduct_sub_self, map_sub, ← h, minkowskiProduct_symm v u]
  ring

/-- For two vectors of equal Minkowski square, `⟪v - u, v⟫ₘ = ⟪v - u, v - u⟫ₘ / 2`. With the
difference in the left slot it is the companion of
`minkowskiProduct_sub_right_eq_neg_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq`,
which has it in the right slot. -/
lemma minkowskiProduct_sub_left_eq_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq
    (h : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) : ⟪v - u, v⟫ₘ = ⟪v - u, v - u⟫ₘ / 2 := by
  rw [minkowskiProduct_symm, minkowskiProduct_sub_self, map_sub, h]
  ring

/-- A non-negative multiple `y = μ x` of a vector `x` with `⟪x, x⟫ₘ ≠ 0` that has the same
Minkowski square as `x` is `x` itself. -/
lemma eq_of_nonneg_of_minkowskiProduct_self_eq_of_eq_smul {x y : Vector d} {μ : ℝ} (hμ : 0 ≤ μ)
    (hx : ⟪x, x⟫ₘ ≠ 0) (hxy : ⟪y, y⟫ₘ = ⟪x, x⟫ₘ) (hyx : y = μ • x) : y = x := by
  rw [hyx, minkowskiProduct_smul_self] at hxy
  have hμ2 : μ ^ 2 = 1 := mul_right_cancel₀ hx (hxy.trans (one_mul _).symm)
  rw [hyx, (pow_eq_one_iff_of_nonneg hμ two_ne_zero).mp hμ2, one_smul]

end EqualSquare

/-- The spatial part of `p` has length `√((p⁰)² - ⟪p, p⟫ₘ)`; on the mass shell `⟪p, p⟫ₘ = m²`
this is `√((p⁰)² - m²)`. -/
lemma norm_spatialPart_eq_sqrt_sq_sub_minkowskiProduct_self {d : ℕ} (p : Vector d) :
    ‖p.spatialPart‖ = √(p.timeComponent ^ 2 - ⟪p, p⟫ₘ) := by
  rw [minkowskiProduct_self_eq_sq_sub, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]

/-- **The closed future light cone.** The length of the spatial part of `v` is at most `v⁰` exactly
when `0 ≤ v⁰` and `0 ≤ ⟪v, v⟫ₘ`. -/
lemma norm_spatialPart_le_timeComponent_iff {d : ℕ} (v : Vector d) :
    ‖v.spatialPart‖ ≤ v.timeComponent ↔ 0 ≤ v.timeComponent ∧ 0 ≤ ⟪v, v⟫ₘ := by
  rw [minkowskiProduct_self_eq_sq_sub, sub_nonneg]
  exact ⟨fun h => ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩,
    fun h => le_of_sq_le_sq h.2 h.1⟩

/-- The virtuality of a vector is at most the square of its spatial momentum:
`-⟪q, q⟫ₘ = ‖q.spatialPart‖² - (q⁰)² ≤ ‖q.spatialPart‖²`, in every frame. -/
lemma neg_minkowskiProduct_self_le_norm_spatialPart_sq {d : ℕ} (q : Vector d) :
    -⟪q, q⟫ₘ ≤ ‖q.spatialPart‖ ^ 2 := by
  rw [minkowskiProduct_self_eq_sq_sub]
  nlinarith [sq_nonneg q.timeComponent]

/-- **The momentum transfer in the rest frame.** If `p` is at rest (`p.spatialPart = 0`) with
time component `m ≠ 0`, and `p'` lies on the mass shell `⟪p', p'⟫ₘ = m²`, the transfer
`q = p - p'` of virtuality `Q² = -⟪q, q⟫ₘ` carries the spatial momentum
`‖q.spatialPart‖² = Q² (1 + Q² / (4 m²))`. -/
lemma norm_spatialPart_sub_sq_of_spatialPart_eq_zero_of_massShell {d : ℕ}
    {p p' : Vector d} {m : ℝ} (hm : m ≠ 0) (hp : p.spatialPart = 0) (hp0 : p.timeComponent = m)
    (hp' : ⟪p', p'⟫ₘ = m ^ 2) :
    ‖(p - p').spatialPart‖ ^ 2 =
      -⟪p - p', p - p'⟫ₘ * (1 + -⟪p - p', p - p'⟫ₘ / (4 * m ^ 2)) := by
  have hpp : ⟪p, p⟫ₘ = m ^ 2 := by
    simp [minkowskiProduct_self_eq_sq_sub, hp, hp0]
  have hpp' : ⟪p, p'⟫ₘ = m * p'.timeComponent := by
    simp [minkowskiProduct_eq_timeComponent_spatialPart, hp, hp0]
  have hs := minkowskiProduct_self_eq_sq_sub (p - p')
  have ht : (p - p').timeComponent = m - p'.timeComponent := by
    simp [hp0]
  rw [ht] at hs
  -- the virtuality fixes the energy transfer: `Q² = 2 m (p'⁰ - m)`
  have hQ : -⟪p - p', p - p'⟫ₘ = 2 * m * (p'.timeComponent - m) := by
    rw [minkowskiProduct_sub_self, hpp, hpp', hp']
    ring
  have h2 : 2 * m * (p'.timeComponent - m) * (2 * m * (p'.timeComponent - m) / (4 * m ^ 2)) =
      (p'.timeComponent - m) ^ 2 := by
    field_simp
    ring
  rw [hQ, mul_add, mul_one, h2]
  linear_combination hs + hQ

/-- The Minkowski product with a four-vector whose spatial part is `b • n` sees only the
component of the other spatial part along `n`: `⟪u, v⟫ₘ = u⁰ v⁰ - b ⟪u.spatialPart, n⟫`, for any
`n`. -/
theorem minkowskiProduct_eq_mul_sub_mul_inner_of_spatialPart_eq_smul {d : ℕ} {u v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hv : v.spatialPart = b • n) :
    ⟪u, v⟫ₘ = u.timeComponent * v.timeComponent - b * ⟪u.spatialPart, n⟫_ℝ := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, hv, real_inner_smul_right]

/-- The Minkowski square of the sum of a four-vector `u` and a four-vector whose spatial part is
`b • n` is `⟪u + v, u + v⟫ₘ = ⟪u, u⟫ₘ + ⟪v, v⟫ₘ + 2 (u⁰ v⁰ - b ⟪u.spatialPart, n⟫)`, for any `n`. -/
theorem minkowskiProduct_add_self_of_spatialPart_eq_smul {d : ℕ} {u v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hv : v.spatialPart = b • n) :
    ⟪u + v, u + v⟫ₘ = ⟪u, u⟫ₘ + ⟪v, v⟫ₘ +
      2 * (u.timeComponent * v.timeComponent - b * ⟪u.spatialPart, n⟫_ℝ) := by
  rw [minkowskiProduct_add_self, minkowskiProduct_eq_mul_sub_mul_inner_of_spatialPart_eq_smul hv]
  ring

/-- The Minkowski product of two four-vectors whose spatial parts are `a • n` and `b • n`, for a
unit vector `n`, is `⟪u, v⟫ₘ = u⁰ v⁰ - a b`. -/
theorem minkowskiProduct_eq_mul_sub_mul_of_spatialPart_eq_smul {d : ℕ} {u v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a b : ℝ} (hu : u.spatialPart = a • n)
    (hv : v.spatialPart = b • n) :
    ⟪u, v⟫ₘ = u.timeComponent * v.timeComponent - a * b := by
  rw [minkowskiProduct_eq_mul_sub_mul_inner_of_spatialPart_eq_smul hv,
    inner_spatialPart_eq_of_spatialPart_eq_smul hn hu, mul_comm b a]

/-- The Minkowski square of a four-vector whose spatial part is `a • n`, for a unit vector `n`, is
the product `(v⁰ + a) (v⁰ - a)` of its light-cone components along `n`. -/
theorem minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul {d : ℕ} {v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ} (hv : v.spatialPart = a • n) :
    ⟪v, v⟫ₘ = (v.timeComponent + a) * (v.timeComponent - a) := by
  rw [minkowskiProduct_eq_mul_sub_mul_of_spatialPart_eq_smul hn hv hv]
  ring

/-- A four-vector is null exactly when the length of its spatial part is `|v⁰|`. -/
theorem minkowskiProduct_self_eq_zero_iff {d : ℕ} (v : Vector d) :
    ⟪v, v⟫ₘ = 0 ↔ ‖v.spatialPart‖ = |v.timeComponent| := by
  rw [minkowskiProduct_self_eq_sq_sub, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_norm, eq_comm]

/-- A four-vector of time component `a` whose spatial part is `a • n`, for a unit vector `n`, is
null: `⟪v, v⟫ₘ = 0`. -/
theorem minkowskiProduct_self_eq_zero_of_timeComponent_eq_of_spatialPart_eq_smul {d : ℕ}
    {v : Vector d} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ} (ht : v.timeComponent = a)
    (hv : v.spatialPart = a • n) : ⟪v, v⟫ₘ = 0 := by
  rw [minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul hn hv, ht, sub_self, mul_zero]

/-- The Minkowski square of the sum of a four-vector `u` null along a unit vector `n`, with spatial
part `u⁰ • n`, and a four-vector `v` with spatial part `b • n` is
`⟪u + v, u + v⟫ₘ = ⟪v, v⟫ₘ + 2 u⁰ (v⁰ - b)`. -/
theorem minkowskiProduct_add_self_of_spatialPart_eq_timeComponent_smul {d : ℕ} {u v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {b : ℝ}
    (hu : u.spatialPart = u.timeComponent • n) (hv : v.spatialPart = b • n) :
    ⟪u + v, u + v⟫ₘ = ⟪v, v⟫ₘ + 2 * u.timeComponent * (v.timeComponent - b) := by
  rw [minkowskiProduct_add_self_of_spatialPart_eq_smul hv,
    minkowskiProduct_self_eq_zero_of_timeComponent_eq_of_spatialPart_eq_smul hn rfl hu,
    inner_spatialPart_eq_of_spatialPart_eq_smul hn hu]
  ring

/-- A four-vector is timelike, `0 < ⟪v, v⟫ₘ`, exactly when the length of its spatial part is
less than `|v⁰|`, inside the light cone in either time direction. -/
theorem minkowskiProduct_self_pos_iff {d : ℕ} (v : Vector d) :
    0 < ⟪v, v⟫ₘ ↔ ‖v.spatialPart‖ < |v.timeComponent| := by
  rw [minkowskiProduct_self_eq_sq_sub, sub_pos, sq_lt_sq, abs_norm]

/-- A four-vector inside the light cone in either time direction, `‖v.spatialPart‖ < |v⁰|`, has
positive invariant mass: `0 < √⟪v, v⟫ₘ`. -/
theorem sqrt_minkowskiProduct_self_pos {d : ℕ} {v : Vector d}
    (h : ‖v.spatialPart‖ < |v.timeComponent|) : 0 < √⟪v, v⟫ₘ :=
  Real.sqrt_pos.2 ((minkowskiProduct_self_pos_iff v).mpr h)

/-- A four-vector whose spatial part is `a • n`, for a unit vector `n`, with `|a| < |v⁰|` has
positive invariant mass: `0 < √⟪v, v⟫ₘ`. -/
theorem sqrt_minkowskiProduct_self_pos_of_spatialPart_eq_smul {d : ℕ} {v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ} (hv : v.spatialPart = a • n)
    (h : |a| < |v.timeComponent|) : 0 < √⟪v, v⟫ₘ :=
  sqrt_minkowskiProduct_self_pos (by rwa [hv, norm_smul, hn, mul_one, Real.norm_eq_abs])

/-- Two four-vectors whose spatial parts are `a • n` and `b • n`, for a unit vector `n`, with
`|a + b| < |u⁰ + v⁰|` form a system of positive invariant mass: `0 < √⟪u + v, u + v⟫ₘ`. -/
theorem sqrt_minkowskiProduct_add_self_pos_of_spatialPart_eq_smul {d : ℕ} {u v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a b : ℝ} (hu : u.spatialPart = a • n)
    (hv : v.spatialPart = b • n) (h : |a + b| < |u.timeComponent + v.timeComponent|) :
    0 < √⟪u + v, u + v⟫ₘ := by
  rw [← timeComponent_add] at h
  exact sqrt_minkowskiProduct_self_pos_of_spatialPart_eq_smul hn
    (spatialPart_add_eq_smul_of_spatialPart_eq_smul hu hv) h

/-- The Minkowski square of a four-vector whose spatial part is `a • n`, for a unit vector `n`, is
`(v⁰)² - ⟪v.spatialPart, n⟫²`, the square of its time component minus the square of its
component along `n`. -/
theorem minkowskiProduct_self_eq_sq_sub_inner_sq_of_spatialPart_eq_smul {d : ℕ} {v : Vector d}
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {a : ℝ} (hv : v.spatialPart = a • n) :
    ⟪v, v⟫ₘ = v.timeComponent ^ 2 - ⟪v.spatialPart, n⟫_ℝ ^ 2 := by
  rw [minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul hn hv,
    inner_spatialPart_eq_of_spatialPart_eq_smul hn hv, sq_sub_sq]

/-- The Minkowski product of two vectors given by their time components and spatial parts is
`x x' - ⟪s, s'⟫`. -/
@[simp]
lemma minkowskiProduct_ofTimeAndSpatial_eq {d : ℕ} (x x' : ℝ) (s s' : EuclideanSpace ℝ (Fin d)) :
    ⟪ofTimeAndSpatial x s, ofTimeAndSpatial x' s'⟫ₘ = x * x' - ⟪s, s'⟫_ℝ := by
  simp [minkowskiProduct_eq_timeComponent_spatialPart]

/-- For a unit vector `u`, the vector `(1, u)` is light-like. -/
lemma minkowskiProduct_ofTimeAndSpatial_one_self_eq_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) : ⟪(ofTimeAndSpatial 1 u : Vector d), ofTimeAndSpatial 1 u⟫ₘ = 0 := by
  rw [minkowskiProduct_self_eq_zero_iff, spatialPart_ofTimeAndSpatial_eq,
    timeComponent_ofTimeAndSpatial_eq, hu, abs_one]

/-- The Minkowski product of a future timelike vector with a causal vector of unit time
component is positive. -/
lemma minkowskiProduct_ofTimeAndSpatial_one_pos {d : ℕ} {p : Vector d}
    (hp : ‖p.spatialPart‖ < p.timeComponent) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ ≤ 1) : 0 < ⟪p, ofTimeAndSpatial 1 u⟫ₘ := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
    spatialPart_ofTimeAndSpatial_eq, mul_one]
  exact sub_pos.mpr (((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)).trans_lt hp)

/-- The product of a timelike vector with a causal vector of unit time component
is nonzero, in either time cone. -/
theorem _root_.EpsilonEridani.minkowskiProduct_ofTimeAndSpatial_one_ne_zero
    {d : ℕ} {p : Vector d} (hp : ‖p.spatialPart‖ < |p.timeComponent|)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) : ⟪p, ofTimeAndSpatial 1 u⟫ₘ ≠ 0 := by
  rcases EpsilonEridani.norm_spatialPart_lt_timeComponent_or_neg hp with hp | hp
  · exact (minkowskiProduct_ofTimeAndSpatial_one_pos hp hu).ne'
  · simpa only [map_neg, _root_.neg_apply, neg_ne_zero] using
      (minkowskiProduct_ofTimeAndSpatial_one_pos hp hu).ne'

/-- The Minkowski product with a future causal vector `k` is at least `(p⁰ - ‖p.spatialPart‖) k⁰`.
For a future timelike `p` this bounds the product below by a positive multiple of the energy of
`k`, uniformly in its direction. -/
lemma sub_norm_spatialPart_mul_timeComponent_le_minkowskiProduct {d : ℕ} (p : Vector d)
    {k : Vector d} (hk : ‖k.spatialPart‖ ≤ k.timeComponent) :
    (p.timeComponent - ‖p.spatialPart‖) * k.timeComponent ≤ ⟪p, k⟫ₘ := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, sub_mul]
  exact sub_le_sub_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hk (norm_nonneg _))) _

/-- The Minkowski product with a future causal vector `p` is at most its energy times the sum of
the sizes of the time component and of the spatial part of the other vector. -/
lemma abs_minkowskiProduct_le_timeComponent_mul {d : ℕ} {p : Vector d}
    (hp : ‖p.spatialPart‖ ≤ p.timeComponent) (v : Vector d) :
    |⟪p, v⟫ₘ| ≤ p.timeComponent * (|v.timeComponent| + ‖v.spatialPart‖) := by
  have hp0 : 0 ≤ p.timeComponent := (norm_nonneg _).trans hp
  rw [minkowskiProduct_eq_timeComponent_spatialPart, mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hp0]
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

/-- For a future timelike `p` and a future causal `k`, the ratio `⟪p, v⟫ₘ / ⟪p, k⟫ₘ` is at most
`p⁰ / (p⁰ - ‖p.spatialPart‖)` times the size of `v` over the energy of `k`. -/
lemma abs_minkowskiProduct_div_minkowskiProduct_le {d : ℕ} {p k : Vector d}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hk : ‖k.spatialPart‖ ≤ k.timeComponent)
    (hk0 : 0 < k.timeComponent) (v : Vector d) :
    |⟪p, v⟫ₘ / ⟪p, k⟫ₘ| ≤ p.timeComponent * (|v.timeComponent| + ‖v.spatialPart‖) /
      ((p.timeComponent - ‖p.spatialPart‖) * k.timeComponent) := by
  have hδk := mul_pos (sub_pos.mpr hp) hk0
  have h := sub_norm_spatialPart_mul_timeComponent_le_minkowskiProduct p hk
  rw [abs_div, abs_of_pos (hδk.trans_le h)]
  exact div_le_div₀ (mul_nonneg ((norm_nonneg _).trans hp.le) (by positivity))
    (abs_minkowskiProduct_le_timeComponent_mul hp.le v) hδk h

/-- A vector Minkowski-orthogonal to a non-zero causal vector is space-like or light-like:
if `0 ≤ ⟪n, n⟫ₘ`, `n ≠ 0` and `⟪n, w⟫ₘ = 0`, then `⟪w, w⟫ₘ ≤ 0`. -/
lemma minkowskiProduct_self_nonpos_of_causal_of_orthogonal {d : ℕ} (w : Vector d) {n : Vector d}
    (hn : 0 ≤ ⟪n, n⟫ₘ) (hn0 : n ≠ 0) (hnw : ⟪n, w⟫ₘ = 0) : ⟪w, w⟫ₘ ≤ 0 := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart] at hn hnw ⊢
  have hs := real_inner_self_nonneg (x := n.spatialPart)
  have ha : n.timeComponent ≠ 0 := by
    intro ha
    refine hn0 (eq_zero_of_timeComponent_of_spatialPart ha ?_)
    simp only [ha, mul_zero, zero_sub, neg_nonneg] at hn
    exact inner_self_eq_zero.mp (le_antisymm hn hs)
  -- Cauchy–Schwarz on the spatial parts: writing `s := n.spatialPart` and `t := w.spatialPart`,
  -- `⟪s, t⟫ * ⟪s, t⟫ ≤ ⟪s, s⟫ * ⟪t, t⟫`, where orthogonality `n⁰ w⁰ - ⟪s, t⟫ = 0` lets us
  -- replace `⟪s, t⟫` by `n⁰ w⁰`
  have hcs := real_inner_mul_inner_self_le n.spatialPart w.spatialPart
  have hw := real_inner_self_nonneg (x := w.spatialPart)
  rw [← sub_eq_zero.mp hnw] at hcs
  have ha2 : 0 < n.timeComponent ^ 2 := by positivity
  -- `(n⁰)² (w⁰)² ≤ ⟪s, s⟫ ⟪t, t⟫ ≤ (n⁰)² ⟪t, t⟫` by causality `⟪s, s⟫ ≤ (n⁰)²`; dividing
  -- by `(n⁰)² > 0` gives `(w⁰)² ≤ ⟪t, t⟫`
  nlinarith [mul_le_mul_of_nonneg_right hn hw]

end Vector
end Lorentz

namespace EpsilonEridani

open Real InnerProductGeometry Lorentz.Vector
open scoped InnerProductSpace Lorentz.Vector

/-- At fixed second argument, the Minkowski product maps affine interpolation
to scalar affine interpolation. -/
theorem minkowskiProduct_lineMap_left {d : ℕ} (p q k : Lorentz.Vector d) (t : ℝ) :
    ⟪AffineMap.lineMap p q t, k⟫ₘ = AffineMap.lineMap ⟪p, k⟫ₘ ⟪q, k⟫ₘ t := by
  simpa only [minkowskiProduct_symm _ k, LinearMap.coe_toAffineMap,
    ContinuousLinearMap.coe_coe] using
    (minkowskiProduct k).toLinearMap.toAffineMap.apply_lineMap p q t

/-- The Minkowski square along the segment from `p` to `q`. -/
theorem minkowskiProduct_lineMap_self {d : ℕ} (p q : Lorentz.Vector d) (t : ℝ) :
    ⟪AffineMap.lineMap p q t, AffineMap.lineMap p q t⟫ₘ =
      (1 - t) ^ 2 * ⟪p, p⟫ₘ + 2 * t * (1 - t) * ⟪p, q⟫ₘ + t ^ 2 * ⟪q, q⟫ₘ := by
  simp only [AffineMap.lineMap_apply_module, minkowskiProduct_add_self,
    map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- Contracting a Minkowski product against the inverse metric evaluates the first
slot of a bilinear map at the paired vector. -/
theorem sum_minkowskiMatrix_smul_minkowskiProduct_smul {d : ℕ} {V E : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid E] [Module ℝ E]
    (B : Lorentz.Vector d →ₗ[ℝ] V →ₗ[ℝ] E) (v : Lorentz.Vector d) (w : V) :
    ∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ • (minkowskiProduct v (basis μ) •
      B (basis μ) w) = B v w := by
  simpa only [minkowskiProduct_basis_right, smul_smul, ← mul_assoc,
    minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul, map_sum, map_smul,
    LinearMap.flip_apply, basis_repr_apply] using congrArg (B.flip w) (basis.sum_repr v)

/-- The Minkowski product of two vectors as the metric contraction of their products with the basis
vectors. For `w = v`, minus this expression is the sum over photon polarisations, with `-η_{μν}`, of
the squared coupling to `v`. -/
theorem minkowskiProduct_eq_sum_minkowskiMatrix_mul {d : ℕ} (v w : Lorentz.Vector d) :
    ⟪v, w⟫ₘ = ∑ μ, minkowskiMatrix μ μ * (⟪v, basis μ⟫ₘ * ⟪w, basis μ⟫ₘ) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, minkowskiProduct_symm _ w] using
    (sum_minkowskiMatrix_smul_minkowskiProduct_smul (minkowskiProduct (d := d)).toBilinForm v
      w).symm

/-- A finite family of fewer than `d + 1` vectors in `d + 1`-dimensional Minkowski space has a
common non-zero Minkowski-orthogonal vector: the Minkowski products with the given vectors are
fewer linear functionals than the dimension of the space
(`LinearMap.exists_ne_zero_forall_apply_eq_zero`). With two spatial dimensions
this supplies the *spectator* of every elastic transition
(`ElasticKinematics.exists_spectator`). -/
theorem exists_ne_zero_forall_minkowskiProduct_eq_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (hn : Fintype.card ι < d + 1) (a : ι → Lorentz.Vector d) :
    ∃ e : Lorentz.Vector d, e ≠ 0 ∧ ∀ i, ⟪a i, e⟫ₘ = 0 := by
  obtain ⟨e, he, hfe⟩ := LinearMap.exists_ne_zero_forall_apply_eq_zero
    (fun i => (minkowskiProduct (a i)).toLinearMap) (by
      rw [Lorentz.Vector.finrank_eq]
      omega)
  exact ⟨e, he, fun i => hfe i⟩

/-- A symmetric bilinear map on Lorentz vectors that vanishes on the pairs from `d + 1` orthogonal
non-null vectors is zero, since these vectors form a basis. -/
theorem bilinMap_eq_zero_of_minkowskiProduct_eq_zero {d : ℕ} {M : Type*}
    [AddCommMonoid M] [Module ℝ M]
    {D : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d →ₗ[ℝ] M} (hD : ∀ v w, D v w = D w v)
    (u : Fin (d + 1) → Lorentz.Vector d) (hu0 : ∀ i, ⟪u i, u i⟫ₘ ≠ 0)
    (hu : ∀ i j, i < j → ⟪u i, u j⟫ₘ = 0) (h : ∀ i j, i ≤ j → D (u i) (u j) = 0) : D = 0 := by
  refine LinearMap.BilinForm.bilinMap_eq_zero_of_iIsOrtho (g := minkowskiProduct.toBilinForm) hD
    (by rw [Lorentz.Vector.finrank_eq, Fintype.card_fin, add_comm])
    (LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => ?_) (fun i => ?_) h
  · rw [ContinuousLinearMap.toBilinForm_apply]
    exact hij.lt_or_gt.elim (hu i j) fun hji => by rw [minkowskiProduct_symm, hu j i hji]
  · rw [ContinuousLinearMap.toBilinForm_apply]
    exact hu0 i

/-- In at least two spatial dimensions, for energies `E`, `E'` above `|m|` and an angle
`θ ∈ [0, π]`, there are two vectors on the mass shell `⟪p, p⟫ₘ = m²` with time components `E` and
`E'` whose spatial parts make the angle `θ`. -/
lemma exists_massShell_pair_angle_eq {d : ℕ} (hd : 2 ≤ d) {m E E' θ : ℝ} (hE : |m| < E)
    (hE' : |m| < E') (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∃ p p' : Lorentz.Vector d, ⟪p, p⟫ₘ = m ^ 2 ∧ ⟪p', p'⟫ₘ = m ^ 2 ∧ p.timeComponent = E ∧
      p'.timeComponent = E' ∧ angle p.spatialPart p'.spatialPart = θ := by
  -- the spatial parts are `P e₀` and `P' (cos θ e₀ + sin θ e₁)`, with `e₀ ⊥ e₁` unit vectors
  set P := √(E ^ 2 - m ^ 2)
  set P' := √(E' ^ 2 - m ^ 2)
  have hPsq : P ^ 2 = E ^ 2 - m ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs m, abs_nonneg m])
  have hP'sq : P' ^ 2 = E' ^ 2 - m ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs m, abs_nonneg m])
  have hP : 0 < P := Real.sqrt_pos.2 (by nlinarith [sq_abs m, abs_nonneg m])
  have hP' : 0 < P' := Real.sqrt_pos.2 (by nlinarith [sq_abs m, abs_nonneg m])
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let e₀ := b ⟨0, by omega⟩
  let e₁ := b ⟨1, by omega⟩
  let u := cos θ • e₀ + sin θ • e₁
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 _
  have he₁ : ‖e₁‖ = 1 := b.orthonormal.1 _
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff])
  have hu₀ : ⟪e₀, u⟫_ℝ = cos θ := by
    simp [u, inner_add_right, inner_smul_right, he₀, he₀₁]
  have hu : ‖u‖ = 1 := by
    have horth : ⟪cos θ • e₀, sin θ • e₁⟫_ℝ = 0 := by
      simp [inner_smul_left, inner_smul_right, he₀₁]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    simp only [norm_smul, he₀, he₁, Real.norm_eq_abs] at h
    have h1 : ‖u‖ * ‖u‖ = 1 := by
      simp only [u]
      nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg u]
  let p := ofTimeAndSpatial E (P • e₀)
  let p' := ofTimeAndSpatial E' (P' • u)
  have hps : p.spatialPart = P • e₀ := spatialPart_ofTimeAndSpatial_eq ..
  have hp's : p'.spatialPart = P' • u := spatialPart_ofTimeAndSpatial_eq ..
  have hpt : p.timeComponent = E := timeComponent_ofTimeAndSpatial_eq ..
  have hp't : p'.timeComponent = E' := timeComponent_ofTimeAndSpatial_eq ..
  refine ⟨p, p', ?_, ?_, hpt, hp't, ?_⟩
  · rw [minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul he₀ hps, hpt]
    linear_combination -hPsq
  · rw [minkowskiProduct_self_eq_add_mul_sub_of_spatialPart_eq_smul hu hp's, hp't]
    linear_combination -hP'sq
  · rw [hps, hp's, angle_smul_left_of_pos _ _ hP, angle_smul_right_of_pos _ _ hP']
    simp [angle, hu₀, he₀, hu, Real.arccos_cos h0 hπ]

/-- The Minkowski product is a nondegenerate bilinear form: a vector orthogonal to every vector
is zero. -/
theorem nondegenerate_toBilinForm_minkowskiProduct {d : ℕ} :
    (minkowskiProduct (d := d)).toBilinForm.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    isSymm_toBilinForm_minkowskiProduct.isRefl).2 fun p hp =>
      (minkowskiProduct_eq_zero_forall_iff p).1 fun q => by
        rw [← ContinuousLinearMap.toBilinForm_apply]
        exact hp q

/-- In four-dimensional space-time, a nonzero null vector and two mutually orthogonal non-null
vectors in its Minkowski orthogonal complement span that complement. -/
theorem exists_eq_smul_add_smul_add_smul_of_minkowskiProduct_eq_zero
    {n w e a : Lorentz.Vector 3} (hn : n ≠ 0) (hnn : ⟪n, n⟫ₘ = 0)
    (hnw : ⟪n, w⟫ₘ = 0) (hne : ⟪n, e⟫ₘ = 0) (hwe : ⟪w, e⟫ₘ = 0)
    (hw : ⟪w, w⟫ₘ ≠ 0) (he : ⟪e, e⟫ₘ ≠ 0) (ha : ⟪n, a⟫ₘ = 0) :
    ∃ b d f : ℝ, a = b • n + d • w + f • e := by
  have hq : ∃ q : Lorentz.Vector 3, ⟪n, q⟫ₘ ≠ 0 := by
    by_contra! h
    exact hn ((minkowskiProduct_eq_zero_forall_iff n).mp h)
  obtain ⟨q, hnq⟩ := hq
  let v : Fin 4 → Lorentz.Vector 3 := ![n, w, e, q]
  have hi : LinearIndependent ℝ v := by
    refine minkowskiProduct.toBilinForm.linearIndependent_of_det_ne_zero ?_
    -- Only the last entry in the first row contributes to the Gram determinant.
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    norm_num [v, ContinuousLinearMap.toBilinForm_apply, hnn, hnw, hne,
      Matrix.det_fin_three, Fin.succAbove, minkowskiProduct_symm w n,
      minkowskiProduct_symm e n, minkowskiProduct_symm q n, minkowskiProduct_symm e w,
      hwe, hnq, hw, he]
  have htop := hi.span_eq_top_of_card_eq_finrank (by simp [Lorentz.Vector.finrank_eq])
  have hmem : a ∈ Submodule.span ℝ (Set.range v) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have ha' : c 0 • n + c 1 • w + c 2 • e + c 3 • q = a := by
    simpa [v, Fin.sum_univ_four, add_assoc] using hc
  have hq' : c 3 * ⟪n, q⟫ₘ = 0 := by
    simpa [hnn, hnw, hne, ha] using congrArg (fun x => ⟪n, x⟫ₘ) ha'
  exact ⟨c 0, c 1, c 2, by simpa [(mul_eq_zero.mp hq').resolve_right hnq] using ha'.symm⟩

end EpsilonEridani

namespace LinearMap.BilinForm

open Lorentz.Vector EpsilonEridani
open scoped Lorentz.Vector

/-- A bilinear form `F` with its second index raised by the Minkowski metric, in components: the
endomorphism `E` with `⟪E u, v⟫ₘ = F u v` has `(E u)^μ = η^{μμ} F(u, e_μ)`. -/
theorem symmCompOfNondegenerate_minkowskiProduct_apply {d : ℕ}
    (F : LinearMap.BilinForm ℝ (Lorentz.Vector d)) (u : Lorentz.Vector d) (μ : Fin 1 ⊕ Fin d) :
    F.symmCompOfNondegenerate (minkowskiProduct (d := d)).toBilinForm
        nondegenerate_toBilinForm_minkowskiProduct u μ =
      minkowskiMatrix μ μ * F u (basis μ) := by
  have h := symmCompOfNondegenerate_left_apply F
    nondegenerate_toBilinForm_minkowskiProduct (basis μ) u
  rw [ContinuousLinearMap.toBilinForm_apply, minkowskiProduct_basis_right] at h
  rw [← h, ← _root_.mul_assoc, minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul]

end LinearMap.BilinForm

namespace AlternatingMap

open Lorentz.Vector EpsilonEridani
open scoped Lorentz.Vector

/-- The characteristic property of `f.bilinMapRaise m` raised by the Minkowski metric, stated with
the Minkowski product: `⟪E u, v⟫ₘ = f.bilinMap m u v`. -/
@[simp]
theorem minkowskiProduct_bilinMapRaise {d n : ℕ} (f : Lorentz.Vector d [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ)
    (m : Fin n → Lorentz.Vector d) (u v : Lorentz.Vector d) :
    ⟪f.bilinMapRaise m nondegenerate_toBilinForm_minkowskiProduct u, v⟫ₘ = f.bilinMap m u v := by
  rw [← ContinuousLinearMap.toBilinForm_apply, bilinForm_bilinMapRaise_apply]

/-- The components of `f.bilinMapRaise m` raised by the Minkowski metric:
`(E u)^μ = η^{μμ} f(u, e_μ, m 0, …, m (n - 1))`. -/
theorem bilinMapRaise_minkowskiProduct_apply {d n : ℕ}
    (f : Lorentz.Vector d [⋀^Fin (n + 2)]→ₗ[ℝ] ℝ) (m : Fin n → Lorentz.Vector d)
    (u : Lorentz.Vector d) (μ : Fin 1 ⊕ Fin d) :
    f.bilinMapRaise m nondegenerate_toBilinForm_minkowskiProduct u μ =
      minkowskiMatrix μ μ * f (Matrix.vecCons u (Matrix.vecCons (basis μ) m)) := by
  rw [bilinMapRaise_def, LinearMap.BilinForm.symmCompOfNondegenerate_minkowskiProduct_apply,
    bilinMap_apply]

end AlternatingMap

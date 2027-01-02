/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck, Joseph Tooby-Smith
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.BasicExtensions
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex

/-!
# Orthogonal projection along a non-null vector

For a bilinear form `g` on a vector space `V` over a field `K` and a vector `u` with
`g u u ≠ 0`, this file defines the projection
`LinearMap.BilinForm.orthogonalProjectionCompl g u : v ↦ v - (g v u / g u u) • u` along `K ∙ u`
onto the `g`-orthogonal complement of `u`, the vectors `v` with `g v u = 0`. It is
`Module.preReflection u f` for the functional `f = g · u / g u u`, and its pairing reduces to the
expansion `LinearMap.BilinForm.apply_sub_smul_sub_smul` of `g` on two vectors shifted along `u`.
For symmetric `g`, the reflection in the same hyperplane is `LinearMap.BilinForm.reflection` in
`EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection`. The two-vector analogue of
the projection, along a light-cone pair, is `LinearMap.BilinForm.LightConeBasis.transverseProj` in
`EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic`.

## Main statements

* `LinearMap.BilinForm.apply_orthogonalProjectionCompl_eq_zero`,
  `orthogonalProjectionCompl_orthogonalProjectionCompl`, `ker_orthogonalProjectionCompl`,
  `range_orthogonalProjectionCompl`, `isProj_orthogonalProjectionCompl`: for `g u u ≠ 0` the
  projection is an idempotent with kernel `K ∙ u` and range `g.flip.orthogonal (K ∙ u)`.
* `LinearMap.BilinForm.orthogonalProjectionCompl_pairing`:
  `g (P v) (P w) = g v w - g v u * g u w / g u u`.
* `LinearMap.BilinForm.orthogonalProjectionCompl_pairing_sq_le`: the squared pairing of
  two projections satisfies the bound from TauCeti's
  `LinearMap.BilinForm.apply_sq_le_of_apply_eq_zero`.
* `LinearMap.BilinForm.exists_eq_smul_orthogonalProjectionCompl_of_mem_span_pair`: in the plane
  of `v` and `u`, the vectors `g`-orthogonal to `u` are the multiples of `P v`.
* `LinearMap.BilinForm.map_orthogonalProjectionCompl_of_map_eq_zero`: a linear map vanishing at `u`
  does not distinguish `P v` from `v`.
* `LinearMap.BilinForm.apply_apply_orthogonalProjectionCompl_of_isSelfAdjoint`: the bilinear form
  `g (A ·) ·` of a self-adjoint endomorphism `A` annihilating `u` does not distinguish two vectors
  from their projections along `u`.
* `LinearMap.IsOrthogonal.map_orthogonalProjectionCompl`: an isometry `f` of `g` carries the
  projection along `u` to the projection along `f u`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The projection along `K ∙ u` onto the `g`-orthogonal complement of `u`,
`v ↦ v - (g v u / g u u) • u`. It is `Module.preReflection u f` for the functional
`f = g · u / g u u`, which satisfies `f u = 1` when `g u u ≠ 0` (rather than the `f u = 2` of a
reflection). The definition is unconditional and degenerates to the identity when `g u u = 0`,
since `(0 : K)⁻¹ = 0`. -/
noncomputable def orthogonalProjectionCompl (g : BilinForm K V) (u : V) : V →ₗ[K] V :=
  Module.preReflection u ((g u u)⁻¹ • g.flip u)

lemma orthogonalProjectionCompl_apply (g : BilinForm K V) (u v : V) :
    g.orthogonalProjectionCompl u v = v - (g v u / g u u) • u := by
  simp [orthogonalProjectionCompl, Module.preReflection_apply, div_eq_inv_mul]

/-- The projection of any vector is `g`-orthogonal to `u`. -/
@[simp]
lemma apply_orthogonalProjectionCompl_eq_zero (g : BilinForm K V) {u : V} (hu : g u u ≠ 0)
    (v : V) :
    g (g.orthogonalProjectionCompl u v) u = 0 := by
  simp [orthogonalProjectionCompl_apply, hu]

/-- The projection annihilates `u`. -/
@[simp]
lemma orthogonalProjectionCompl_apply_self (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    g.orthogonalProjectionCompl u u = 0 := by
  rw [orthogonalProjectionCompl_apply, div_self hu, one_smul, sub_self]

/-- The projection fixes exactly the vectors `v` with `g v u = 0`. -/
lemma orthogonalProjectionCompl_eq_self_iff (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) {v : V} :
    g.orthogonalProjectionCompl u v = v ↔ g v u = 0 := by
  rw [orthogonalProjectionCompl_apply, sub_eq_self, smul_eq_zero, div_eq_zero_iff]
  simp [hu, LinearMap.BilinForm.ne_zero_of_not_isOrtho_self u hu]

/-- The projection fixes every vector `v` with `g v u = 0`. For `g u u ≠ 0` these are the only ones
(`orthogonalProjectionCompl_eq_self_iff`). -/
@[simp]
lemma orthogonalProjectionCompl_apply_of_orthogonal (g : BilinForm K V) {u v : V}
    (h : g v u = 0) : g.orthogonalProjectionCompl u v = v := by
  rw [orthogonalProjectionCompl_apply, h, zero_div, zero_smul, sub_zero]

/-- A linear map vanishing at `u` takes the same value at a vector and at its projection. -/
@[simp]
lemma map_orthogonalProjectionCompl_of_map_eq_zero {W : Type*} [AddCommGroup W] [Module K W]
    (g : BilinForm K V) {φ : V →ₗ[K] W} {u : V} (h : φ u = 0) (v : V) :
    φ (g.orthogonalProjectionCompl u v) = φ v := by
  rw [orthogonalProjectionCompl_apply, map_sub, map_smul, h, smul_zero, sub_zero]

/-- The bilinear form `g (A ·) ·` of a self-adjoint endomorphism `A` annihilating `u` takes the
same value at two vectors and at their projections along `u`: the range of `A` is `g`-orthogonal
to `u`. -/
lemma apply_apply_orthogonalProjectionCompl_of_isSelfAdjoint (g : BilinForm K V)
    {A : V →ₗ[K] V} (hsa : g.IsSelfAdjoint A) {u : V} (h : A u = 0) (v w : V) :
    g (A (g.orthogonalProjectionCompl u v)) (g.orthogonalProjectionCompl u w) = g (A v) w := by
  have h' : g (A v) u = 0 := by rw [hsa, h, map_zero]
  rw [g.map_orthogonalProjectionCompl_of_map_eq_zero h v,
    g.map_orthogonalProjectionCompl_of_map_eq_zero h' w]

/-- The projection is idempotent. For `g u u = 0` it is the identity. -/
@[simp]
lemma orthogonalProjectionCompl_orthogonalProjectionCompl (g : BilinForm K V) (u v : V) :
    g.orthogonalProjectionCompl u (g.orthogonalProjectionCompl u v) =
      g.orthogonalProjectionCompl u v := by
  rcases eq_or_ne (g u u) 0 with hu | hu
  · simp [orthogonalProjectionCompl_apply, hu]
  exact (g.orthogonalProjectionCompl_eq_self_iff hu).mpr
    (g.apply_orthogonalProjectionCompl_eq_zero hu v)

/-- The kernel of the projection is the line `K ∙ u`. -/
lemma ker_orthogonalProjectionCompl (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    LinearMap.ker (g.orthogonalProjectionCompl u) = K ∙ u := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    rw [orthogonalProjectionCompl_apply, sub_eq_zero] at hv
    exact ⟨g v u / g u u, hv.symm⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, g.orthogonalProjectionCompl_apply_self hu, smul_zero]

/-- The range of the projection is the set of vectors `v` with `g v u = 0`, that is, the
orthogonal complement of `K ∙ u` for `g.flip` in the sense of `LinearMap.BilinForm.orthogonal`.
For a symmetric form this is `g.orthogonal (K ∙ u)`. -/
lemma range_orthogonalProjectionCompl (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    LinearMap.range (g.orthogonalProjectionCompl u) = g.flip.orthogonal (K ∙ u) := by
  rw [LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_span_singleton]
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
  exact ⟨by rintro ⟨w, rfl⟩; exact g.apply_orthogonalProjectionCompl_eq_zero hu w,
    fun hv ↦ ⟨v, (g.orthogonalProjectionCompl_eq_self_iff hu).mpr hv⟩⟩

/-- The projection is a projection onto `g.flip.orthogonal (K ∙ u)` in the sense of
`LinearMap.IsProj`, giving access to Mathlib's projection API (`LinearMap.IsProj.isCompl`, …). -/
lemma isProj_orthogonalProjectionCompl (g : BilinForm K V) {u : V} (hu : g u u ≠ 0) :
    LinearMap.IsProj (g.flip.orthogonal (K ∙ u)) (g.orthogonalProjectionCompl u) where
  map_mem v := g.range_orthogonalProjectionCompl hu ▸ LinearMap.mem_range_self _ v
  map_id v hv := by
    rw [← g.range_orthogonalProjectionCompl hu] at hv
    obtain ⟨w, rfl⟩ := hv
    exact g.orthogonalProjectionCompl_orthogonalProjectionCompl u w

/-- The pairing of two projected vectors: `g (P v) (P w)
= g v w - g v u * g u w / g u u`. No symmetry of `g` is needed, and when `g u u = 0` both sides
are `g v w`. -/
lemma orthogonalProjectionCompl_pairing (g : BilinForm K V) (u v w : V) :
    g (g.orthogonalProjectionCompl u v) (g.orthogonalProjectionCompl u w) =
      g v w - g v u * g u w / g u u := by
  rcases eq_or_ne (g u u) 0 with hu | hu
  · simp [orthogonalProjectionCompl_apply, hu]
  rw [orthogonalProjectionCompl_apply, orthogonalProjectionCompl_apply, apply_sub_smul_sub_smul]
  field_simp
  ring

/-- For a symmetric form negative semidefinite on the orthogonal complement of a vector
`p` with `g p p ≠ 0`, the squared pairing of the projections of `q` and `ℓ` is bounded
by the product of their projected squares. -/
theorem orthogonalProjectionCompl_pairing_sq_le [LinearOrder K] [IsStrictOrderedRing K]
    (g : BilinForm K V) {p q : V} (hg : g.IsSymm) (hp : g p p ≠ 0)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {ℓ : V} :
    (g q ℓ - g p q * g p ℓ / g p p) ^ 2 ≤
      ((g p q) ^ 2 / g p p - g q q) * (g p ℓ ^ 2 / g p p - g ℓ ℓ) := by
  have h := g.apply_sq_le_of_apply_eq_zero hg hneg
    (g.apply_orthogonalProjectionCompl_eq_zero hp q)
    (g.apply_orthogonalProjectionCompl_eq_zero hp ℓ)
  calc
    _ ≤ (g q q - g p q * g p q / g p p) * (g ℓ ℓ - g p ℓ * g p ℓ / g p p) := by
      simpa only [g.orthogonalProjectionCompl_pairing, hg.eq q p, hg.eq ℓ p] using h
    _ = _ := by ring

/-- The projection of `v` lies in the plane of `v` and `u`. -/
lemma orthogonalProjectionCompl_mem_span_pair (g : BilinForm K V) (u v : V) :
    g.orthogonalProjectionCompl u v ∈ Submodule.span K {v, u} :=
  Submodule.mem_span_pair.mpr ⟨1, -(g v u / g u u), by
    rw [orthogonalProjectionCompl_apply, one_smul, neg_smul, sub_eq_add_neg]⟩

/-- Within the plane of `v` and `u`, the vectors `w` with `g w u = 0` are the multiples of the
projection of `v`. This is the converse of `orthogonalProjectionCompl_mem_span_pair` together with
`apply_orthogonalProjectionCompl_eq_zero`. -/
lemma exists_eq_smul_orthogonalProjectionCompl_of_mem_span_pair (g : BilinForm K V) {u v w : V}
    (hu : g u u ≠ 0) (hw : g w u = 0) (hspan : w ∈ Submodule.span K {v, u}) :
    ∃ a : K, w = a • g.orthogonalProjectionCompl u v := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hspan
  refine ⟨a, ?_⟩
  rw [← (g.orthogonalProjectionCompl_eq_self_iff hu).mpr hw, map_add, map_smul, map_smul,
    g.orthogonalProjectionCompl_apply_self hu, smul_zero, add_zero]

/-- The projection depends on `u` only through the line `K ∙ u`. -/
lemma orthogonalProjectionCompl_smul_eq (g : BilinForm K V) {c : K} (hc : c ≠ 0) (u : V) :
    g.orthogonalProjectionCompl (c • u) = g.orthogonalProjectionCompl u := by
  ext v
  rcases eq_or_ne (g u u) 0 with hu | hu
  · simp [orthogonalProjectionCompl_apply, hu]
  simp only [orthogonalProjectionCompl_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_smul]
  congr 2
  field_simp

/-- An isometry `f` of `g` carries the projection along `u` to the projection along `f u`. -/
lemma _root_.LinearMap.IsOrthogonal.map_orthogonalProjectionCompl {g : BilinForm K V}
    {f : V →ₗ[K] V} (hf : g.IsOrthogonal f) (u v : V) :
    f (g.orthogonalProjectionCompl u v) = g.orthogonalProjectionCompl (f u) (f v) := by
  simp only [orthogonalProjectionCompl_apply, map_sub, map_smul, hf _ _]

/-- An isometry of `g` fixing `u` commutes with the projection along `u`. -/
lemma _root_.LinearMap.IsOrthogonal.map_orthogonalProjectionCompl_of_map_eq_self
    {g : BilinForm K V} {f : V →ₗ[K] V} (hf : g.IsOrthogonal f) {u : V} (hu : f u = u) (v : V) :
    f (g.orthogonalProjectionCompl u v) = g.orthogonalProjectionCompl u (f v) := by
  rw [hf.map_orthogonalProjectionCompl, hu]

end LinearMap.BilinForm

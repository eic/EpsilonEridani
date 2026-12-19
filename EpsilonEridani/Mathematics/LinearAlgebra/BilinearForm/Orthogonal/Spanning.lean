/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spanning a module by a pair of vectors and their orthogonal complement

For a bilinear form `g` on a module `M` over a commutative ring and a pair of vectors `(a, b)`,
this file records two properties of the vectors `g`-orthogonal to both `a` and `b` (in physics
applications, the *spectator* directions of a pair of momenta), and what they say about the
vectors fixed by the stabilizer of the pair.

## Main definitions

* `LinearMap.BilinForm.IsSpanningWithOrthogonalCompl g a b`: every vector is a combination of
  `a` and `b` plus a vector `g`-orthogonal to both.
* `LinearMap.BilinForm.IsAnisotropicOrthogonalCompl g a b`: `g` is anisotropic on the vectors
  `g`-orthogonal to both `a` and `b`: none of them except `0` is `g`-null.

## Main statements

* `LinearMap.BilinForm.isSpanningWithOrthogonalCompl_iff`,
  `LinearMap.BilinForm.isAnisotropicOrthogonalCompl_iff`: both properties in terms of the
  orthogonal complement `g.orthogonal (Submodule.span R {a, b})`.
* `LinearMap.BilinForm.isSpanningWithOrthogonalCompl_of_gramDet_ne_zero`: over a field, a pair
  with non-zero Gram determinant spans together with its orthogonal complement, by Cramer's rule.
* `LinearMap.BilinForm.IsSpanningWithOrthogonalCompl.symm`, `IsAnisotropicOrthogonalCompl.symm`:
  both properties are independent of the order of the pair.
* `LinearMap.BilinForm.IsAnisotropicOrthogonalCompl.separatingRight`, `nondegenerate`:
  anisotropy of the spectator space implies right-separation and, for reflexive forms,
  nondegeneracy.
* `LinearMap.BilinForm.apply_eq_zero_of_forall_isPairStabilizer`: for symmetric `g` in
  characteristic `≠ 2`, a vector fixed by the stabilizer `IsPairStabilizer g a b` is
  `g`-orthogonal to every non-null vector orthogonal to `a` and `b`, since the reflection in that
  vector lies in the stabilizer.
* `LinearMap.BilinForm.IsSpanningWithOrthogonalCompl.exists_eq_smul_add_smul`: for symmetric `g`
  in characteristic `≠ 2` and under both properties, a vector fixed by the stabilizer of the pair
  is a combination of `a` and `b`.

## Relation to the orthogonal-complement API

The vectors `g`-orthogonal to both `a` and `b` are the elements of the orthogonal complement
`g.orthogonal (Submodule.span R {a, b})` (`LinearMap.BilinForm.orthogonal`,
`LinearMap.BilinForm.mem_orthogonal_span_pair_iff`). In those terms
`IsSpanningWithOrthogonalCompl g a b` says that `span R {a, b}` and its orthogonal complement have
sup `⊤` (`LinearMap.BilinForm.isSpanningWithOrthogonalCompl_iff`), and
`IsAnisotropicOrthogonalCompl g a b` says that no non-zero vector of the orthogonal complement is
`g`-null (`LinearMap.BilinForm.isAnisotropicOrthogonalCompl_iff`), that is, that the quadratic form
of `g` restricted to the orthogonal complement is `QuadraticMap.Anisotropic`. Both are stated
elementwise and indexed by the pair instead, because every consumer destructures them into the
two orthogonality equations `g a u = 0`, `g b u = 0`, which the reflection lemmas of
`EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection` take in the transposed order
`g u a = 0`, `g u b = 0` (converted with `hSymm.eq`).

The spanning property deliberately asserts no directness. The stronger statement
`IsCompl (span K {a, b}) (g.orthogonal (span K {a, b}))` is TauCeti's
`LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective`
(`TauCeti.LinearAlgebra.BilinearForm.Orthogonal`), but it takes as hypotheses a symmetric form
and bijectivity of `g.restrict (span K {a, b})`. For a pair, establishing that bijectivity is the
same Cramer computation that proves `isSpanningWithOrthogonalCompl_of_gramDet_ne_zero` directly,
which moreover needs no symmetry of `g`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The pair `(a, b)` and its `g`-orthogonal complement span `M`: every vector is a combination of
`a` and `b` plus a vector `g`-orthogonal to both. No directness of the sum is asserted. -/
structure IsSpanningWithOrthogonalCompl (g : BilinForm R M) (a b : M) : Prop where
  /-- Every vector is a combination of `a` and `b` plus a vector `g`-orthogonal to both. -/
  span : ∀ v : M, ∃ (x y : R) (u : M), g a u = 0 ∧ g b u = 0 ∧ v = x • a + y • b + u

/-- The spanning property does not depend on the order of the pair. -/
lemma IsSpanningWithOrthogonalCompl.symm {g : BilinForm R M} {a b : M}
    (h : g.IsSpanningWithOrthogonalCompl a b) : g.IsSpanningWithOrthogonalCompl b a where
  span v := by
    obtain ⟨x, y, u, hau, hbu, rfl⟩ := h.span v
    exact ⟨y, x, u, hbu, hau, by abel⟩

/-- `g` is anisotropic on the orthogonal complement of the pair `(a, b)`: no non-zero vector
`g`-orthogonal to both `a` and `b` is `g`-null, so over a field the reflection in it
(`LinearMap.BilinForm.reflection`) reverses it. -/
structure IsAnisotropicOrthogonalCompl (g : BilinForm R M) (a b : M) : Prop where
  /-- A non-zero vector `g`-orthogonal to both `a` and `b` is not `g`-null. -/
  apply_self_ne_zero : ∀ u : M, g a u = 0 → g b u = 0 → u ≠ 0 → g u u ≠ 0

/-- Anisotropy does not depend on the order of the pair. -/
lemma IsAnisotropicOrthogonalCompl.symm {g : BilinForm R M} {a b : M}
    (h : g.IsAnisotropicOrthogonalCompl a b) : g.IsAnisotropicOrthogonalCompl b a :=
  ⟨fun u hbu hau hu => h.apply_self_ne_zero u hau hbu hu⟩

/-- Anisotropy of the orthogonal complement of a pair implies right-separation. -/
lemma IsAnisotropicOrthogonalCompl.separatingRight {g : BilinForm R M} {a b : M}
    (h : g.IsAnisotropicOrthogonalCompl a b) : g.SeparatingRight := by
  intro u hu
  by_contra hne
  exact h.apply_self_ne_zero u (hu a) (hu b) hne (hu u)

/-- A reflexive bilinear form with anisotropic orthogonal complement of a pair is nondegenerate. -/
lemma IsAnisotropicOrthogonalCompl.nondegenerate {g : BilinForm R M} {a b : M}
    (h : g.IsAnisotropicOrthogonalCompl a b) (hRefl : g.IsRefl) : g.Nondegenerate :=
  hRefl.nondegenerate_iff_separatingRight.mpr h.separatingRight

/-- A vector lies in the `g`-orthogonal complement of `span R {a, b}` exactly when it is
`g`-orthogonal to both `a` and `b`. -/
-- High priority, matching `Submodule.mem_orthogonalBilin_span`, so it is preferred over
-- `LinearMap.BilinForm.mem_orthogonal_iff`.
@[simp high]
lemma mem_orthogonal_span_pair_iff {g : BilinForm R M} {a b u : M} :
    u ∈ g.orthogonal (Submodule.span R {a, b}) ↔ g a u = 0 ∧ g b u = 0 := by
  rw [orthogonal, Submodule.mem_orthogonalBilin_span]
  simp

/-- The spanning property in terms of the orthogonal-complement API: `span R {a, b}` and its
`g`-orthogonal complement have sup `⊤`. -/
lemma isSpanningWithOrthogonalCompl_iff {g : BilinForm R M} {a b : M} :
    g.IsSpanningWithOrthogonalCompl a b ↔
      Submodule.span R {a, b} ⊔ g.orthogonal (Submodule.span R {a, b}) = ⊤ := by
  simp only [Submodule.eq_top_iff', Submodule.mem_sup, Submodule.mem_span_pair,
    mem_orthogonal_span_pair_iff]
  refine ⟨fun h v => ?_, fun h => ⟨fun v => ?_⟩⟩
  · obtain ⟨x, y, u, hau, hbu, rfl⟩ := h.span v
    exact ⟨_, ⟨x, y, rfl⟩, u, ⟨hau, hbu⟩, rfl⟩
  · obtain ⟨_, ⟨x, y, rfl⟩, u, ⟨hau, hbu⟩, rfl⟩ := h v
    exact ⟨x, y, u, hau, hbu, rfl⟩

/-- Anisotropy in terms of the orthogonal-complement API: the only `g`-null vector of the
`g`-orthogonal complement of `span R {a, b}` is `0`. -/
lemma isAnisotropicOrthogonalCompl_iff {g : BilinForm R M} {a b : M} :
    g.IsAnisotropicOrthogonalCompl a b ↔
      ∀ u ∈ g.orthogonal (Submodule.span R {a, b}), g u u = 0 → u = 0 := by
  simp only [mem_orthogonal_span_pair_iff]
  exact ⟨fun h u hu huu => by_contra fun hne => h.apply_self_ne_zero u hu.1 hu.2 hne huu,
    fun h => ⟨fun u hau hbu hne huu => hne (h u ⟨hau, hbu⟩ huu)⟩⟩

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two vectors with non-zero Gram determinant span `V` together with their orthogonal
complement: the coefficients of `v` solve the
linear system `g a v = x g a a + y g a b`, `g b v = x g b a + y g b b` by Cramer's rule, and the
remainder is `g`-orthogonal to both. -/
lemma isSpanningWithOrthogonalCompl_of_gramDet_ne_zero (g : BilinForm K V) {a b : V}
    (h : g a a * g b b - g a b * g b a ≠ 0) : g.IsSpanningWithOrthogonalCompl a b := by
  refine ⟨fun v => ?_⟩
  set D := g a a * g b b - g a b * g b a
  set x := (g a v * g b b - g a b * g b v) / D
  set y := (g a a * g b v - g b a * g a v) / D
  refine ⟨x, y, v - x • a - y • b, ?_, ?_, by abel⟩ <;>
    simp only [map_sub, map_smul, smul_eq_mul, x, y] <;> field_simp <;> ring

/-- For symmetric `g` in characteristic `≠ 2`, a vector `v` fixed by every element of the
stabilizer of `(a, b)` is `g`-orthogonal to every non-null `u` orthogonal to `a` and `b`: the
reflection in `u` lies in the stabilizer and moves `v` by a multiple of `g u v`. -/
lemma apply_eq_zero_of_forall_isPairStabilizer (g : BilinForm K V) (h2 : (2 : K) ≠ 0)
    (hSymm : g.IsSymm) {a b u v : V} (hv : ∀ f, g.IsPairStabilizer a b f → f v = v)
    (hu : g u u ≠ 0) (hau : g a u = 0) (hbu : g b u = 0) : g u v = 0 :=
  (g.reflection_apply_eq_self_iff h2 hu v).mp
    (hv _ (g.isPairStabilizer_reflection hSymm u (by rwa [hSymm.eq]) (by rwa [hSymm.eq])))

/-- **Vectors fixed by the stabilizer of a pair.** For symmetric `g` in characteristic `≠ 2`, if
`(a, b)` and its orthogonal complement span `V` and no non-zero vector orthogonal to both is null,
then a vector fixed by every element of the stabilizer of `(a, b)` is a combination of `a` and
`b`. -/
theorem IsSpanningWithOrthogonalCompl.exists_eq_smul_add_smul {g : BilinForm K V} {a b : V}
    (hS : g.IsSpanningWithOrthogonalCompl a b) (han : g.IsAnisotropicOrthogonalCompl a b)
    (h2 : (2 : K) ≠ 0) (hSymm : g.IsSymm) {v : V} (hv : ∀ f, g.IsPairStabilizer a b f → f v = v) :
    ∃ x y : K, v = x • a + y • b := by
  obtain ⟨x, y, u, hau, hbu, rfl⟩ := hS.span v
  by_cases hu : u = 0
  · exact ⟨x, y, by rw [hu, add_zero]⟩
  have huu := han.apply_self_ne_zero u hau hbu hu
  have h := g.apply_eq_zero_of_forall_isPairStabilizer h2 hSymm hv huu hau hbu
  have hua : g u a = 0 := by rwa [hSymm.eq]
  have hub : g u b = 0 := by rwa [hSymm.eq]
  simp only [map_add, map_smul, hua, hub, smul_zero, zero_add] at h
  exact absurd h huu

end Field

end LinearMap.BilinForm

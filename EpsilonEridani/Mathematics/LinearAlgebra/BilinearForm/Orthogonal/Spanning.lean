/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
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
* `LinearMap.BilinForm.pairGramDet`, `pairDualLeft`, `pairDualRight`: the Gram determinant and
  the two vectors dual to the pair when that determinant is nonzero.
* `LinearMap.BilinForm.isSpanningWithOrthogonalCompl_of_pairGramDet_ne_zero`: over a field, a pair
  with non-zero Gram determinant spans together with its orthogonal complement, by Cramer's rule.
* `LinearMap.BilinForm.IsSpanningWithOrthogonalCompl.symm`, `IsAnisotropicOrthogonalCompl.symm`:
  both properties are independent of the order of the pair.
* `LinearMap.BilinForm.IsAnisotropicOrthogonalCompl.separatingRight`:
  anisotropy of the spectator space implies right-separation.
* `EpsilonEridani.exists_isPairStabilizer_apply_eq_of_isAnisotropicOrthogonalCompl`:
  for symmetric `g`, the pair stabilizer acts transitively on vectors orthogonal to the pair
  with equal self-pairing when the orthogonal complement is anisotropic.
* `LinearMap.BilinForm.apply_eq_zero_of_forall_isPairStabilizer`: for symmetric `g` in
  characteristic `≠ 2`, a vector fixed by the stabilizer `IsPairStabilizer g a b` is
  `g`-orthogonal to every non-null vector orthogonal to `a` and `b`, since the reflection in that
  vector lies in the stabilizer.
* `LinearMap.BilinForm.IsSpanningWithOrthogonalCompl.exists_eq_smul_add_smul`: for symmetric `g`
  in characteristic `≠ 2` and under both properties, a vector fixed by the stabilizer of the pair
  is a combination of `a` and `b`.
* `LinearMap.BilinForm.linearMap_apply_eq_zero_of_forall_isPairStabilizer`: a linear map
  invariant under the pair stabilizer vanishes on non-null vectors orthogonal to the pair.
* `LinearMap.BilinForm.IsAnisotropicOrthogonalCompl.linearMap_apply_eq_smul_add_smul`:
  with anisotropic orthogonal complement and nonzero Gram determinant, such a map is
  determined by its values on the dual vectors.

## Relation to the orthogonal-complement API

The vectors `g`-orthogonal to both `a` and `b` are the elements of the orthogonal complement
`g.orthogonal (Submodule.span R {a, b})` (`LinearMap.BilinForm.orthogonal`, and Tau Ceti's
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
same Cramer computation that proves `isSpanningWithOrthogonalCompl_of_pairGramDet_ne_zero` directly,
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

/-- The determinant of the Gram matrix of an ordered pair. -/
def pairGramDet (g : BilinForm R M) (a b : M) : R :=
  g a a * g b b - g a b * g b a

lemma pairGramDet_def (g : BilinForm R M) (a b : M) :
    g.pairGramDet a b = g a a * g b b - g a b * g b a := (rfl)

/-- Exchanging the vectors leaves the Gram determinant unchanged. -/
lemma pairGramDet_comm (g : BilinForm R M) (a b : M) :
    g.pairGramDet b a = g.pairGramDet a b := by
  simp only [pairGramDet_def]
  ring

/-- The Gram determinant is preserved by a form-preserving linear map. -/
@[simp]
lemma pairGramDet_map (g : BilinForm R M) {f : M →ₗ[R] M} (hf : g.IsOrthogonal f) (a b : M) :
    g.pairGramDet (f a) (f b) = g.pairGramDet a b := by
  simp only [pairGramDet_def, hf a a, hf b b, hf a b, hf b a]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The vector in the span of the pair dual to the first vector, when the Gram determinant
is nonzero. -/
noncomputable def pairDualLeft (g : BilinForm K V) (a b : V) : V :=
  (g.pairGramDet a b)⁻¹ • (g b b • a - g b a • b)

lemma pairDualLeft_def (g : BilinForm K V) (a b : V) :
    g.pairDualLeft a b = (g.pairGramDet a b)⁻¹ • (g b b • a - g b a • b) := (rfl)

/-- The vector in the span of the pair dual to the second vector, when the Gram determinant
is nonzero. -/
noncomputable def pairDualRight (g : BilinForm K V) (a b : V) : V :=
  (g.pairGramDet a b)⁻¹ • (g a a • b - g a b • a)

lemma pairDualRight_def (g : BilinForm K V) (a b : V) :
    g.pairDualRight a b = (g.pairGramDet a b)⁻¹ • (g a a • b - g a b • a) := (rfl)

/-- Exchanging the vectors exchanges their Gram-dual vectors. -/
lemma pairDualLeft_comm (g : BilinForm K V) (a b : V) :
    g.pairDualLeft b a = g.pairDualRight a b := by
  rw [pairDualLeft_def, pairDualRight_def, pairGramDet_comm g a b]

/-- The first Gram-dual vector lies in the span of the pair. -/
lemma pairDualLeft_mem_span (g : BilinForm K V) (a b : V) :
    g.pairDualLeft a b ∈ Submodule.span K {a, b} := by
  rw [pairDualLeft_def]
  apply Submodule.smul_mem
  apply Submodule.sub_mem <;> apply Submodule.smul_mem <;>
    exact Submodule.subset_span (by simp)

/-- The second Gram-dual vector lies in the span of the pair. -/
lemma pairDualRight_mem_span (g : BilinForm K V) (a b : V) :
    g.pairDualRight a b ∈ Submodule.span K {a, b} := by
  rw [← pairDualLeft_comm, Set.pair_comm a b]
  exact g.pairDualLeft_mem_span b a

/-- A form-preserving linear map transports the first Gram-dual vector. -/
@[simp]
lemma pairDualLeft_map (g : BilinForm K V) {f : V →ₗ[K] V} (hf : g.IsOrthogonal f) (a b : V) :
    f (g.pairDualLeft a b) = g.pairDualLeft (f a) (f b) := by
  simp only [pairDualLeft_def, pairGramDet_map g hf, hf b b, hf b a, map_smul, map_sub]

/-- A form-preserving linear map transports the second Gram-dual vector. -/
@[simp]
lemma pairDualRight_map (g : BilinForm K V) {f : V →ₗ[K] V} (hf : g.IsOrthogonal f) (a b : V) :
    f (g.pairDualRight a b) = g.pairDualRight (f a) (f b) := by
  simp only [pairDualRight_def, pairGramDet_map g hf, hf a a, hf a b, map_smul, map_sub]

/-- The first vector pairs to one with its Gram-dual vector. -/
@[simp]
lemma apply_left_pairDualLeft (g : BilinForm K V) {a b : V} (hD : g.pairGramDet a b ≠ 0) :
    g a (g.pairDualLeft a b) = 1 := by
  simp only [pairDualLeft, map_smul, map_sub, smul_eq_mul]
  convert inv_mul_cancel₀ hD using 1
  rw [pairGramDet]
  ring

/-- The second vector is orthogonal to the Gram-dual vector of the first. -/
@[simp]
lemma apply_right_pairDualLeft (g : BilinForm K V) (a b : V) :
    g b (g.pairDualLeft a b) = 0 := by
  simp only [pairDualLeft, map_smul, map_sub, smul_eq_mul]
  ring

/-- The first vector is orthogonal to the Gram-dual vector of the second. -/
@[simp]
lemma apply_left_pairDualRight (g : BilinForm K V) (a b : V) :
    g a (g.pairDualRight a b) = 0 := by
  simp only [pairDualRight, map_smul, map_sub, smul_eq_mul]
  ring

/-- The second vector pairs to one with its Gram-dual vector. -/
@[simp]
lemma apply_right_pairDualRight (g : BilinForm K V) {a b : V} (hD : g.pairGramDet a b ≠ 0) :
    g b (g.pairDualRight a b) = 1 := by
  simp only [pairDualRight, map_smul, map_sub, smul_eq_mul]
  convert inv_mul_cancel₀ hD using 1
  rw [pairGramDet]

/-- Two vectors with non-zero Gram determinant span `V` together with their orthogonal
complement: the coefficients of `v` solve the
linear system `g a v = x g a a + y g a b`, `g b v = x g b a + y g b b` by Cramer's rule, and the
remainder is `g`-orthogonal to both. -/
lemma isSpanningWithOrthogonalCompl_of_pairGramDet_ne_zero (g : BilinForm K V) {a b : V}
    (hD : g.pairGramDet a b ≠ 0) : g.IsSpanningWithOrthogonalCompl a b := by
  refine ⟨fun v => ?_⟩
  let D := g.pairGramDet a b
  let x := D⁻¹ * (g a v * g b b - g a b * g b v)
  let y := D⁻¹ * (g a a * g b v - g b a * g a v)
  let u := v - (g a v • g.pairDualLeft a b + g b v • g.pairDualRight a b)
  refine ⟨x, y, u, by simp [u, hD], by simp [u, hD], ?_⟩
  have hxy : x • a + y • b = g a v • g.pairDualLeft a b + g b v • g.pairDualRight a b := by
    dsimp only [x, y, D, pairDualLeft, pairDualRight]
    module
  rw [hxy]
  dsimp only [u]
  abel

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

variable {N : Type*} [AddCommGroup N] [Module K N]

/-- A linear map invariant under the pair stabilizer vanishes on every non-null vector
orthogonal to the pair, since reflection in that vector reverses it. -/
lemma linearMap_apply_eq_zero_of_forall_isPairStabilizer (g : BilinForm K V) (h2 : (2 : K) ≠ 0)
    (hSymm : g.IsSymm) {a b u : V} {L : V →ₗ[K] N}
    (hL : ∀ f, g.IsPairStabilizer a b f → L ∘ₗ f = L)
    (hu : g u u ≠ 0) (hau : g a u = 0) (hbu : g b u = 0) : L u = 0 := by
  have h := LinearMap.congr_fun
    (hL _ (g.isPairStabilizer_reflection hSymm u
      (by rwa [hSymm.eq]) (by rwa [hSymm.eq]))) u
  rw [LinearMap.comp_apply, g.reflection_apply_self u hu, map_neg] at h
  apply (smul_eq_zero_iff_right h2).mp
  rw [two_smul]
  exact neg_eq_iff_add_eq_zero.mp h

/-- A linear map invariant under the pair stabilizer is determined by its values on the
Gram-dual vectors if the Gram determinant is nonzero and the orthogonal complement is
anisotropic. -/
theorem IsAnisotropicOrthogonalCompl.linearMap_apply_eq_smul_add_smul
    {g : BilinForm K V} {a b : V} (han : g.IsAnisotropicOrthogonalCompl a b)
    (h2 : (2 : K) ≠ 0) (hSymm : g.IsSymm) (hD : g.pairGramDet a b ≠ 0)
    {L : V →ₗ[K] N} (hL : ∀ f, g.IsPairStabilizer a b f → L ∘ₗ f = L) (v : V) :
    L v = g a v • L (g.pairDualLeft a b) + g b v • L (g.pairDualRight a b) := by
  let u := v - (g a v • g.pairDualLeft a b + g b v • g.pairDualRight a b)
  have hau : g a u = 0 := by simp [u, hD]
  have hbu : g b u = 0 := by simp [u, hD]
  have hzero : L u = 0 := by
    by_cases hu : u = 0
    · simp [hu]
    · exact g.linearMap_apply_eq_zero_of_forall_isPairStabilizer h2 hSymm hL
        (han.apply_self_ne_zero u hau hbu hu) hau hbu
  simpa [u, sub_eq_zero] using hzero

end Field

end LinearMap.BilinForm

namespace EpsilonEridani

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For a symmetric form with anisotropic orthogonal complement to `(a, b)`, its pair
stabilizer sends any vector in that complement to any other with equal self-pairing. -/
theorem exists_isPairStabilizer_apply_eq_of_isAnisotropicOrthogonalCompl
    {g : BilinForm K V} {a b u u' : V} (han : g.IsAnisotropicOrthogonalCompl a b)
    (hSymm : g.IsSymm) (hau : g a u = 0) (hbu : g b u = 0)
    (hau' : g a u' = 0) (hbu' : g b u' = 0) (h : g u u = g u' u') :
    ∃ f, g.IsPairStabilizer a b f ∧ f u = u' := by
  by_cases huu' : u = u'
  · exact ⟨LinearMap.id, g.isPairStabilizer_id a b, huu'⟩
  have had : g a (u - u') = 0 := by simp [hau, hau']
  have hbd : g b (u - u') = 0 := by simp [hbu, hbu']
  exact ⟨g.reflection (u - u'),
    g.isPairStabilizer_reflection hSymm _ (by rwa [hSymm.eq]) (by rwa [hSymm.eq]),
    g.reflection_sub_apply_left hSymm h (han.apply_self_ne_zero _ had hbd (sub_ne_zero.mpr huu'))⟩

end EpsilonEridani

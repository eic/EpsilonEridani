/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Alternating.BilinMap
public import EpsilonEridani.Mathematics.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Light-cone bases and the transverse projector

A *light-cone basis* for a bilinear form `B` on a module `V` is a pair of vectors `n₊`, `n₋`
that are light-like (`n₊ · n₊ = n₋ · n₋ = 0`) and normalised by `n₊ · n₋ = n₋ · n₊ = 1`.
Relative to such a pair every vector has light-cone components

  `v⁺ = n₋ · v`,  `v⁻ = n₊ · v`,

and a transverse part `v_T = v - v⁺ n₊ - v⁻ n₋`, so that `v = v⁺ n₊ + v⁻ n₋ + v_T` with
`n₊ · v_T = n₋ · v_T = 0`. The map `v ↦ v_T` is the transverse projector
`g_T^{μν} = g^{μν} - n₊^μ n₋^ν - n₋^μ n₊^ν`.

This is the kinematic frame of transverse-momentum-dependent and higher-twist factorisation:
light-cone components of hadron and parton momenta, and transverse momenta `k_T`, are taken with
respect to a light-cone basis aligned with the collision axis. The standard light-cone basis of
Minkowski space, `n± = (e₀ ± eᵢ)/√2`, is constructed in `EpsilonEridani.Relativity.LightConeBasis`.

Contracting an alternating four-form `ε` with the two basis vectors gives the *transverse
antisymmetric tensor* `ε_{T μν} = ε_{μνρσ} n₊^ρ n₋^σ`, the bilinear form
`(u, v) ↦ ε(u, v, n₊, n₋)`. It is alternating, vanishes on the longitudinal subspace and only sees
the transverse parts of its arguments. When `V` is finite-dimensional over a field and `B` is
nondegenerate, its second index can be raised (`AlternatingMap.bilinMapRaise`), giving the
endomorphism `E` with `B (E u) v = ε(u, v, n₊, n₋)`, i.e.
`(E u)^μ = ε_{T ν}{}^{μ} u^ν = -ε_T^{μ}{}_{ν} u^ν`; it kills `n₊` and `n₋`, for a reflexive
form it takes values in the transverse subspace, and for a symmetric form it is skew-adjoint. In
four-dimensional Minkowski space, with `ε` the volume form, `E` is a rotation by a right angle
of the transverse plane: it squares to minus the transverse projector
(`EpsilonEridani.Relativity.LightConeBasis`).

The material is stated for an arbitrary bilinear form over a commutative ring, except the following.
The dimension results, the relative transverse part (which divides by `v⁺`), the existence of a
vector with prescribed plus component, transverse part and square, the formula for the minus
component from the square, the extension of a light-like vector and an orthogonal family to a
light-cone basis (these last three also need characteristic `≠ 2`) and the raised transverse
antisymmetric tensor need a field (and, for the latter and `finrank_transverse_add_two_eq`,
finite-dimensionality). The bound `v · v ≤ 2 v⁺ v⁻` needs an ordered ring and a reflexive form that
is negative semidefinite on the transverse subspace; the transverse Cauchy–Schwarz inequality and
the results on causal vectors need, in addition, that the form is symmetric.
The pairing is required in both orders, so no symmetry of `B` is needed for the decomposition
itself; the splitting `u · v = u⁺ v⁻ + u⁻ v⁺ + u_T · v_T` of the scalar product uses only
reflexivity.
The transverse subspace is Mathlib's `LinearMap.BilinForm.orthogonal`, which puts the basis
vectors in the left argument: `v` is transverse iff `B n₊ v = B n₋ v = 0`. The other order
`B v n₊ = B v n₋ = 0` characterises it only when `B` is reflexive
(`LightConeBasis.mem_transverse_iff_bilinForm_right_eq_zero`).

## Main definitions

* `LinearMap.BilinForm.LightConeBasis B`: a light-cone basis `(n₊, n₋)` for `B`.
* `EpsilonEridani.lightConeBasisOfNull`: complete a null vector using a companion whose
  pairings agree and are invertible. Normalization makes both pairings equal to one.
* `LightConeBasis.plus`, `LightConeBasis.minus`: the light-cone components `v⁺`, `v⁻`.
* `LightConeBasis.swap`: the light-cone basis `(n₋, n₊)` with the two vectors exchanged, which
  exchanges `v⁺` and `v⁻` and has the same transverse projector.
* `LightConeBasis.rescale`: the light-cone basis `(c n₊, c⁻¹ n₋)` for a unit `c`, which rescales
  `v⁺` by `c⁻¹` and `v⁻` by `c` and has the same transverse projector; it is the frame change
  effected by a boost along the light-cone axis.
* `LightConeBasis.map`: the image `(g n₊, g n₋)` of a light-cone basis under an isometry `g` of `B`,
  which is the basis itself iff `g` fixes `n₊` and `n₋` (`LightConeBasis.map_eq_self_iff`).
* `LightConeBasis.rescaleMap`: the rescaling `v ↦ c v⁺ n₊ + c⁻¹ v⁻ n₋ + v_T` along the light-cone
  axis as a linear map, which takes `L` to `L.rescale c` (`LightConeBasis.map_rescaleMap`), is an
  isometry for a reflexive form (`LightConeBasis.isOrthogonal_rescaleMap`) and, for a symmetric
  form, is TauCeti's hyperbolic-pair torus (`LightConeBasis.rescaleMap_eq_hyperbolicPairTorus`, in
  `LightConeBasis/TransverseBoost.lean`).
* `LightConeBasis.longitudinal`: the span of `n₊` and `n₋`.
* `LightConeBasis.transverse`: the transverse subspace `{v | n₊ · v = n₋ · v = 0}`, the
  (right) orthogonal complement of the longitudinal subspace.
* `LightConeBasis.transverseProj`: the transverse projector `v ↦ v_T`.
* `LightConeBasis.lightConeCoordinates`: the linear equivalence `V ≃ₗ[R] R × R × L.transverse`.
* `LightConeBasis.transverseEps`: the transverse antisymmetric tensor `(u, v) ↦ ε(u, v, n₊, n₋)`.
* `LightConeBasis.transverseEpsRaise`: the same tensor with its second index raised by a
  nondegenerate form, the endomorphism `E` with `B (E u) v = ε(u, v, n₊, n₋)`.
* `LightConeBasis.relativeTransverse`: the transverse part of `u` relative to `v`,
  `u_T - (u⁺ / v⁺) v_T`, the light-cone-basis analogue of the relative transverse momentum
  `Lorentz.Vector.relativeTransverse`, which is built from the standard Minkowski light-front
  components and takes values in transverse coordinates.

## Main statements

* `LightConeBasis.isProj_transverseProj`: the transverse projector is a projection onto the
  transverse subspace.
* `LightConeBasis.transverseProj_transverseProj_eq`: the transverse projector is idempotent.
* `LightConeBasis.ker_transverseProj_eq_longitudinal`: its kernel is the longitudinal subspace.
* `LightConeBasis.isCompl_longitudinal_transverse`: `V` is the direct sum of the longitudinal and
  transverse subspaces.
* `LightConeBasis.smul_add_smul_add_eq_iff`: uniqueness of the decomposition
  `v = v⁺ n₊ + v⁻ n₋ + v_T`.
* `LightConeBasis.bilinForm_eq_plus_mul_minus_add`: `u · v = u⁺ v⁻ + u⁻ v⁺ + u_T · v_T`.
* `LightConeBasis.exists_plus_eq_and_transverseProj_eq_and_bilinForm_self_eq`: over a field of
  characteristic not two, a vector with prescribed non-zero plus component, transverse part and
  square.
* `LightConeBasis.exists_nMinus_eq_and_forall_mem_transverse`: over a field of characteristic not
  two, for a symmetric form, a light-like vector `n` and an orthogonal family of non-isotropic
  vectors orthogonal to `n` extend to a light-cone basis with `n₋ = n` and the family transverse.
* `LightConeBasis.bilinForm_self_eq_two_mul_plus_mul_minus_add`: `v · v = 2 v⁺ v⁻ + v_T · v_T`.
* `LightConeBasis.bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero`:
  `v · v = 2 v⁺ v⁻` when `v_T = 0`.
* `LightConeBasis.bilinForm_self_eq_transverseProj_self_of_plus_eq_zero`: `v · v = v_T · v_T`
  when `v⁺ = 0`.
* `LightConeBasis.bilinForm_add_self_sub_bilinForm_self_eq`: for a symmetric form,
  `(u + v) · (u + v) - u · u = 2 u⁺ v⁻ + (2 v⁺ u⁻ + 2 u_T · v_T + v²)`, the eikonal term of a mixed
  denominator plus the three terms it has to dominate.
* `LightConeBasis.minus_eq_bilinForm_self_sub_div_of_plus_ne_zero`: over a field of
  characteristic not two, `v⁻ = (v · v - v_T · v_T) / (2 v⁺)` when `v⁺ ≠ 0`.
* `LightConeBasis.relativeTransverse_mem_transverse`: the relative transverse part is a
  transverse vector.
* `LightConeBasis.bilinForm_relativeTransverse_self_eq_bilinForm_sub_smul_self`: the square of
  the relative transverse part of `u` is that of `u - (u⁺ / v⁺) v`, for a reflexive form with
  `v⁺ ≠ 0`.
* `LightConeBasis.isSelfAdjoint_transverseProj`: for a reflexive form the transverse projector is
  self-adjoint.
* `LightConeBasis.apply_mem_transverse_of_isPairStabilizer`: an isometry fixing `n₊` and `n₋`
  maps the transverse subspace to itself.
* `LightConeBasis.plus_map_apply`, `LightConeBasis.minus_map_apply`,
  `LightConeBasis.transverseProj_map_apply`, `LightConeBasis.apply_mem_transverse_map`: an isometry
  carries the light-cone components and the transverse part of `v` in `L` to those of its image in
  the image frame.
* `LightConeBasis.sq_bilinForm_le_mul_of_mem_transverse`: the Cauchy–Schwarz inequality on the
  transverse subspace of a symmetric form negative semidefinite there, from Mathlib's
  `LinearMap.BilinForm.apply_sq_le_of_symm`.
* `LightConeBasis.bilinForm_self_le_two_mul_plus_mul_minus`: over an ordered ring, for a
  reflexive form negative semidefinite on the transverse subspace, `v · v ≤ 2 v⁺ v⁻`.
* `LightConeBasis.bilinForm_nonneg_of_plus_nonneg_of_minus_nonneg`: over an ordered ring, for a
  symmetric form negative semidefinite on the transverse subspace, two causal vectors with
  non-negative light-cone components have a non-negative scalar product.
* `LightConeBasis.plus_mul_minus_neg_of_transverseProj_eq_zero`: over an ordered ring, for a
  reflexive form, a vector with no transverse part and negative square has light-cone components
  of opposite signs, `v⁺ v⁻ < 0`.
* `LightConeBasis.plus_pos_iff_minus_pos_of_sq_le`: over an ordered ring, a vector with
  `m² ≤ 2 v⁺ v⁻` for some `m ≠ 0` has `v⁺ > 0` exactly when `v⁻ > 0`.
* `LightConeBasis.plus_mul_minus_le_plus_sum_mul_minus_sum`: over an ordered ring, for a family
  with non-negative light-cone components, `(p k)⁺ (p j)⁻ ≤ (∑ p)⁺ (∑ p)⁻`.
* `LightConeBasis.sq_le_two_mul_plus_sum_mul_minus_sum`: over an ordered ring, the bound
  `m² ≤ 2 v⁺ v⁻` passes from the members of a nonempty family with positive plus components to
  their sum.
* `LightConeBasis.finrank_transverse_add_two_eq`: the transverse subspace has codimension two.
* `LightConeBasis.transverseEps_transverseProj_left`,
  `LightConeBasis.transverseEps_transverseProj_right`: the transverse antisymmetric tensor only
  sees the transverse parts of its arguments.
* `LightConeBasis.eq_transverseEpsRaise_iff`: `E u` is the unique vector `w` with
  `B w v = ε(u, v, n₊, n₋)` for all `v`.
* `LightConeBasis.transverseEpsRaise_mem_transverse`: for a reflexive form, `E` takes values in
  the transverse subspace.
* `LightConeBasis.isSkewAdjoint_transverseEpsRaise`: for a symmetric form `E` is skew-adjoint.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for
  polarized deep-inelastic leptoproduction*, Nucl. Phys. B461 (1996) 197.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module

/-- A *light-cone basis* for a bilinear form `B`: two light-like vectors `n₊`, `n₋` with
`n₊ · n₋ = n₋ · n₊ = 1`. -/
@[ext]
structure LightConeBasis {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : BilinForm R V) where
  /-- The light-like vector `n₊`. -/
  nPlus : V
  /-- The light-like vector `n₋`. -/
  nMinus : V
  /-- `n₊` is light-like. -/
  nPlus_nPlus_eq_zero : B nPlus nPlus = 0
  /-- `n₋` is light-like. -/
  nMinus_nMinus_eq_zero : B nMinus nMinus = 0
  /-- The normalisation `n₊ · n₋ = 1`. -/
  nPlus_nMinus_eq_one : B nPlus nMinus = 1
  /-- The normalisation `n₋ · n₊ = 1`. -/
  nMinus_nPlus_eq_one : B nMinus nPlus = 1

namespace LightConeBasis

attribute [simp] nPlus_nPlus_eq_zero nMinus_nMinus_eq_zero nPlus_nMinus_eq_one nMinus_nPlus_eq_one

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B)

/-! ### Light-cone components -/

/-- The plus component `v⁺ = n₋ · v`, the coefficient of `n₊` in `v`. -/
def plus : V →ₗ[R] R :=
  B L.nMinus

/-- The minus component `v⁻ = n₊ · v`, the coefficient of `n₋` in `v`. -/
def minus : V →ₗ[R] R :=
  B L.nPlus

theorem plus_apply (v : V) : L.plus v = B L.nMinus v :=
  (rfl)

theorem minus_apply (v : V) : L.minus v = B L.nPlus v :=
  (rfl)

@[simp]
theorem plus_nPlus_eq_one : L.plus L.nPlus = 1 := by
  simp [plus_apply]

@[simp]
theorem plus_nMinus_eq_zero : L.plus L.nMinus = 0 := by
  simp [plus_apply]

@[simp]
theorem minus_nPlus_eq_zero : L.minus L.nPlus = 0 := by
  simp [minus_apply]

@[simp]
theorem minus_nMinus_eq_one : L.minus L.nMinus = 1 := by
  simp [minus_apply]

/-! ### The longitudinal and transverse subspaces -/

/-- The longitudinal subspace, spanned by `n₊` and `n₋`. -/
def longitudinal : Submodule R V :=
  Submodule.span R {L.nPlus, L.nMinus}

/-- The transverse subspace `{v | n₊ · v = 0 ∧ n₋ · v = 0}`, the orthogonal complement
`B.orthogonal` of the longitudinal subspace (with `n₊`, `n₋` in the left argument of `B`). -/
def transverse : Submodule R V :=
  B.orthogonal L.longitudinal

theorem longitudinal_def : L.longitudinal = Submodule.span R {L.nPlus, L.nMinus} :=
  (rfl)

theorem transverse_def : L.transverse = B.orthogonal L.longitudinal :=
  (rfl)

theorem nPlus_mem_longitudinal : L.nPlus ∈ L.longitudinal :=
  Submodule.subset_span (by simp)

theorem nMinus_mem_longitudinal : L.nMinus ∈ L.longitudinal :=
  Submodule.subset_span (by simp)

/-- A vector is transverse iff both of its light-cone components vanish. -/
@[simp]
theorem mem_transverse_iff {v : V} : v ∈ L.transverse ↔ L.plus v = 0 ∧ L.minus v = 0 := by
  rw [transverse_def, longitudinal_def]
  exact Submodule.mem_orthogonalBilin_span.trans (by simp [plus_apply, minus_apply, and_comm])

/-! ### Completion of a null vector -/

section OfNull

variable [Invertible (2 : R)] (n P : V) (hn : B n n = 0)
  (hnP : IsUnit (B n P)) (hPn : B P n = B n P)

/-- Complete a null vector `n` using a companion `P` whose pairing with `n` is a unit and is
symmetric. Normalize the companion to unit pairing and subtract a multiple of `n` to make
the normalized companion null. -/
noncomputable def _root_.EpsilonEridani.lightConeBasisOfNull : LightConeBasis B := by
  let Q := Ring.inverse (B n P) • P
  have hnQ : B n Q = 1 := by simp [Q, Ring.inverse_mul_cancel _ hnP]
  have hQn : B Q n = 1 := by simp [Q, hPn, Ring.inverse_mul_cancel _ hnP]
  exact
    { nPlus := n
      nMinus := Q - (⅟2 * B Q Q) • n
      nPlus_nPlus_eq_zero := hn
      nMinus_nMinus_eq_zero := by
        have hnull : B.toQuadraticMap n = 0 := by
          rwa [LinearMap.BilinMap.toQuadraticMap_apply]
        have hpolar : QuadraticMap.polar B.toQuadraticMap Q n = 2 := by
          rw [LinearMap.BilinMap.polar_toQuadraticMap, hQn, hnQ, one_add_one_eq_two]
        rw [← LinearMap.BilinMap.toQuadraticMap_apply,
          QuadraticMap.apply_sub_smul_of_apply_eq_zero hnull, hpolar,
          LinearMap.BilinMap.toQuadraticMap_apply, smul_eq_mul, mul_right_comm, invOf_mul_self,
          one_mul, sub_self]
      nPlus_nMinus_eq_one := by simp [hnQ, hn]
      nMinus_nPlus_eq_one := by simp [hQn, hn] }

/-- The first null vector is the supplied null direction. -/
@[simp]
theorem _root_.EpsilonEridani.nPlus_lightConeBasisOfNull :
    (EpsilonEridani.lightConeBasisOfNull n P hn hnP hPn).nPlus = n := (rfl)

/-- For the normalized companion `Q`, the second null vector is `Q - (⅟2 * B Q Q) • n`. -/
@[simp]
theorem _root_.EpsilonEridani.nMinus_lightConeBasisOfNull :
    let Q := Ring.inverse (B n P) • P
    (EpsilonEridani.lightConeBasisOfNull n P hn hnP hPn).nMinus = Q - (⅟2 * B Q Q) • n := (rfl)

/-- The longitudinal subspace of the completed null basis is spanned by the input vectors. -/
@[simp]
theorem _root_.EpsilonEridani.longitudinal_lightConeBasisOfNull :
    (EpsilonEridani.lightConeBasisOfNull n P hn hnP hPn).longitudinal =
      Submodule.span R {n, P} := by
  have hunit : IsUnit (Ring.inverse (B n P)) := by
    rw [Ring.inverse_of_isUnit hnP]
    exact Units.isUnit _
  rw [longitudinal_def, EpsilonEridani.nPlus_lightConeBasisOfNull,
    EpsilonEridani.nMinus_lightConeBasisOfNull, Submodule.span_insert, Submodule.span_insert,
    ← Submodule.span_singleton_smul_eq hunit P]
  apply Submodule.sup_span_singleton_eq_of_sub_mem
  rw [sub_right_comm, sub_self, zero_sub]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self n))

/-- The resulting transverse subspace is the common orthogonal complement of `n` and `P`. -/
@[simp]
theorem _root_.EpsilonEridani.transverse_lightConeBasisOfNull :
    (EpsilonEridani.lightConeBasisOfNull n P hn hnP hPn).transverse =
      B.orthogonal (Submodule.span R {n, P}) := by
  rw [transverse_def, EpsilonEridani.longitudinal_lightConeBasisOfNull]

end OfNull

/-! ### The transverse projector -/

/-- The transverse projector `v ↦ v_T = v - v⁺ n₊ - v⁻ n₋`. -/
def transverseProj : V →ₗ[R] V :=
  LinearMap.id - L.plus.smulRight L.nPlus - L.minus.smulRight L.nMinus

theorem transverseProj_apply (v : V) :
    L.transverseProj v = v - L.plus v • L.nPlus - L.minus v • L.nMinus :=
  (rfl)

/-- Every vector is the sum of its light-cone and transverse parts,
`v = v⁺ n₊ + v⁻ n₋ + v_T`. -/
theorem plus_smul_add_minus_smul_add_transverseProj_eq (v : V) :
    L.plus v • L.nPlus + L.minus v • L.nMinus + L.transverseProj v = v := by
  rw [transverseProj_apply]
  abel

@[simp]
theorem plus_transverseProj_eq_zero (v : V) : L.plus (L.transverseProj v) = 0 := by
  simp [transverseProj_apply]

@[simp]
theorem minus_transverseProj_eq_zero (v : V) : L.minus (L.transverseProj v) = 0 := by
  simp [transverseProj_apply]

/-- The transverse projector is a projection onto the transverse subspace. -/
theorem isProj_transverseProj : LinearMap.IsProj L.transverse L.transverseProj where
  map_mem v := L.mem_transverse_iff.2 ⟨L.plus_transverseProj_eq_zero v,
    L.minus_transverseProj_eq_zero v⟩
  map_id v h := by
    obtain ⟨hp, hm⟩ := L.mem_transverse_iff.1 h
    simp [transverseProj_apply, hp, hm]

/-- The transverse projector is idempotent. -/
@[simp]
theorem transverseProj_transverseProj_eq (v : V) :
    L.transverseProj (L.transverseProj v) = L.transverseProj v :=
  L.isProj_transverseProj.map_id _ (L.isProj_transverseProj.map_mem v)

@[simp]
theorem transverseProj_nPlus_eq_zero : L.transverseProj L.nPlus = 0 := by
  simp [transverseProj_apply]

@[simp]
theorem transverseProj_nMinus_eq_zero : L.transverseProj L.nMinus = 0 := by
  simp [transverseProj_apply]

/-- The kernel of the transverse projector is the longitudinal subspace. -/
@[simp]
theorem ker_transverseProj_eq_longitudinal : LinearMap.ker L.transverseProj = L.longitudinal := by
  ext v
  rw [LinearMap.mem_ker]
  rw [longitudinal_def, Submodule.mem_span_pair]
  refine ⟨fun h => ⟨L.plus v, L.minus v, ?_⟩, fun ⟨a, b, hv⟩ => ?_⟩
  · simpa [h] using L.plus_smul_add_minus_smul_add_transverseProj_eq v
  · subst hv
    simp

/-- A vector is longitudinal iff its transverse part vanishes. -/
@[simp]
theorem mem_longitudinal_iff {v : V} : v ∈ L.longitudinal ↔ L.transverseProj v = 0 := by
  rw [← ker_transverseProj_eq_longitudinal, LinearMap.mem_ker]

/-- `V` is the direct sum of the longitudinal and the transverse subspaces. -/
theorem isCompl_longitudinal_transverse : IsCompl L.longitudinal L.transverse := by
  simpa [ker_transverseProj_eq_longitudinal] using L.isProj_transverseProj.isCompl.symm

/-- The decomposition `v = v⁺ n₊ + v⁻ n₋ + v_T` with `v_T` transverse is unique. -/
theorem smul_add_smul_add_eq_iff {a b : R} {w v : V} (hw : w ∈ L.transverse) :
    a • L.nPlus + b • L.nMinus + w = v ↔
      a = L.plus v ∧ b = L.minus v ∧ w = L.transverseProj v := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨hp, hm⟩ := L.mem_transverse_iff.1 hw
    refine ⟨by simp [hp], by simp [hm], ?_⟩
    simp [L.isProj_transverseProj.map_id w hw]
  · rintro ⟨rfl, rfl, rfl⟩
    exact L.plus_smul_add_minus_smul_add_transverseProj_eq v

/-- The light-cone coordinates identify the ambient module with the product of its
two longitudinal coordinates and the transverse subspace. -/
def lightConeCoordinates : V ≃ₗ[R] R × R × L.transverse :=
  { toFun := fun v => (L.plus v, L.minus v,
      ⟨L.transverseProj v, L.isProj_transverseProj.map_mem v⟩)
    invFun := fun x => x.1 • L.nPlus + x.2.1 • L.nMinus + x.2.2
    left_inv := L.plus_smul_add_minus_smul_add_transverseProj_eq
    right_inv := by
      intro ⟨x, y, z⟩
      obtain ⟨hzp, hzm⟩ := L.mem_transverse_iff.mp z.property
      ext <;> simp [hzp, hzm, L.isProj_transverseProj.map_id _ z.property]
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp }

/-- The forward coordinate equivalence gives the longitudinal components and transverse part. -/
@[simp]
theorem lightConeCoordinates_apply (v : V) :
    L.lightConeCoordinates v =
      (L.plus v, L.minus v, ⟨L.transverseProj v, L.isProj_transverseProj.map_mem v⟩) := (rfl)

/-- The inverse coordinate equivalence reconstructs a vector from its three components. -/
@[simp]
theorem lightConeCoordinates_symm_apply (x : R × R × L.transverse) :
    L.lightConeCoordinates.symm x = x.1 • L.nPlus + x.2.1 • L.nMinus + x.2.2 := (rfl)

/-- `n₊` and `n₋` are linearly independent. -/
theorem linearIndependent : LinearIndependent R ![L.nPlus, L.nMinus] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ⟨?_, ?_⟩
  · simpa using congrArg L.plus h
  · simpa using congrArg L.minus h

/-! ### Exchanging `n₊` and `n₋` -/

/-- The light-cone basis `(n₋, n₊)` obtained by exchanging the two light-like vectors. It
exchanges the plus and minus components and leaves the transverse projector unchanged. -/
def swap : LightConeBasis B where
  nPlus := L.nMinus
  nMinus := L.nPlus
  nPlus_nPlus_eq_zero := L.nMinus_nMinus_eq_zero
  nMinus_nMinus_eq_zero := L.nPlus_nPlus_eq_zero
  nPlus_nMinus_eq_one := L.nMinus_nPlus_eq_one
  nMinus_nPlus_eq_one := L.nPlus_nMinus_eq_one

@[simp]
theorem nPlus_swap : L.swap.nPlus = L.nMinus :=
  (rfl)

@[simp]
theorem nMinus_swap : L.swap.nMinus = L.nPlus :=
  (rfl)

@[simp]
theorem swap_swap : L.swap.swap = L :=
  (rfl)

@[simp]
theorem plus_swap : L.swap.plus = L.minus :=
  (rfl)

@[simp]
theorem minus_swap : L.swap.minus = L.plus :=
  (rfl)

@[simp]
theorem transverseProj_swap : L.swap.transverseProj = L.transverseProj := by
  ext v
  simp only [transverseProj_apply, plus_swap, minus_swap, nPlus_swap, nMinus_swap]
  abel

@[simp]
theorem longitudinal_swap : L.swap.longitudinal = L.longitudinal := by
  simp only [longitudinal_def, nPlus_swap, nMinus_swap, Set.pair_comm]

@[simp]
theorem transverse_swap : L.swap.transverse = L.transverse := by
  simp only [transverse_def, longitudinal_swap]

/-! ### Rescaling `n₊` and `n₋` -/

/-- The light-cone basis `(c n₊, c⁻¹ n₋)` for a unit `c`. It rescales the plus component by
`c⁻¹` and the minus component by `c` and leaves the transverse projector unchanged. For
`c = e^{-η}` the components change as `v⁺ ↦ e^{η} v⁺`, `v⁻ ↦ e^{-η} v⁻`, as under a boost of
rapidity `η` along the light-cone axis. -/
def rescale (c : Rˣ) : LightConeBasis B where
  nPlus := (c : R) • L.nPlus
  nMinus := (↑c⁻¹ : R) • L.nMinus
  nPlus_nPlus_eq_zero := by simp
  nMinus_nMinus_eq_zero := by simp
  nPlus_nMinus_eq_one := by simp
  nMinus_nPlus_eq_one := by simp

@[simp]
theorem nPlus_rescale (c : Rˣ) : (L.rescale c).nPlus = (c : R) • L.nPlus :=
  (rfl)

@[simp]
theorem nMinus_rescale (c : Rˣ) : (L.rescale c).nMinus = (↑c⁻¹ : R) • L.nMinus :=
  (rfl)

@[simp]
theorem rescale_one : L.rescale 1 = L := by
  ext <;> simp

@[simp]
theorem rescale_rescale (c d : Rˣ) : (L.rescale c).rescale d = L.rescale (c * d) := by
  ext <;> simp [smul_smul, mul_comm]

@[simp]
theorem swap_rescale (c : Rˣ) : (L.rescale c).swap = L.swap.rescale c⁻¹ := by
  ext <;> simp

@[simp]
theorem plus_rescale (c : Rˣ) : (L.rescale c).plus = (↑c⁻¹ : R) • L.plus := by
  ext v
  simp [plus_apply]

@[simp]
theorem minus_rescale (c : Rˣ) : (L.rescale c).minus = (c : R) • L.minus := by
  ext v
  simp [minus_apply]

@[simp]
theorem transverseProj_rescale (c : Rˣ) : (L.rescale c).transverseProj = L.transverseProj := by
  ext v
  simp [transverseProj_apply, smul_smul, mul_comm]

@[simp]
theorem transverse_rescale (c : Rˣ) : (L.rescale c).transverse = L.transverse := by
  ext v
  simp

@[simp]
theorem longitudinal_rescale (c : Rˣ) : (L.rescale c).longitudinal = L.longitudinal := by
  rw [← ker_transverseProj_eq_longitudinal, transverseProj_rescale,
    ker_transverseProj_eq_longitudinal]

/-! ### The scalar product in light-cone components -/

section IsRefl

variable (hB : B.IsRefl)
include hB

/-- For a reflexive form, pairing with `n₊` in the right argument also gives the minus
component, `v · n₊ = v⁻`. -/
theorem bilinForm_nPlus_right_eq_minus (v : V) : B v L.nPlus = L.minus v := by
  have hT : B (L.transverseProj v) L.nPlus = 0 :=
    hB _ _ (by rw [← minus_apply, minus_transverseProj_eq_zero])
  conv_lhs => rw [← L.plus_smul_add_minus_smul_add_transverseProj_eq v]
  simp [hT]

/-- For a reflexive form, pairing with `n₋` in the right argument also gives the plus
component, `v · n₋ = v⁺`. -/
theorem bilinForm_nMinus_right_eq_plus (v : V) : B v L.nMinus = L.plus v := by
  have hT : B (L.transverseProj v) L.nMinus = 0 :=
    hB _ _ (by rw [← plus_apply, plus_transverseProj_eq_zero])
  conv_lhs => rw [← L.plus_smul_add_minus_smul_add_transverseProj_eq v]
  simp [hT]

/-- For a reflexive form, transversality can be tested with `n₊`, `n₋` in the right argument:
`w` is transverse iff `w · n₊ = w · n₋ = 0`. -/
theorem mem_transverse_iff_bilinForm_right_eq_zero {w : V} :
    w ∈ L.transverse ↔ B w L.nPlus = 0 ∧ B w L.nMinus = 0 := by
  rw [mem_transverse_iff, L.bilinForm_nPlus_right_eq_minus hB, L.bilinForm_nMinus_right_eq_plus hB]
  exact and_comm

/-- The scalar product in light-cone components, `u · v = u⁺ v⁻ + u⁻ v⁺ + u_T · v_T`. -/
theorem bilinForm_eq_plus_mul_minus_add (u v : V) :
    B u v = L.plus u * L.minus v + L.minus u * L.plus v +
      B (L.transverseProj u) (L.transverseProj v) := by
  conv_lhs =>
    rw [← L.plus_smul_add_minus_smul_add_transverseProj_eq u,
      ← L.plus_smul_add_minus_smul_add_transverseProj_eq v]
  simp [((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1
      (L.isProj_transverseProj.map_mem _)).1,
    ((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1
      (L.isProj_transverseProj.map_mem _)).2,
    ← plus_apply, ← minus_apply]

/-- The square of a vector in light-cone components, `v · v = 2 v⁺ v⁻ + v_T · v_T`. -/
theorem bilinForm_self_eq_two_mul_plus_mul_minus_add (v : V) :
    B v v = 2 * L.plus v * L.minus v + B (L.transverseProj v) (L.transverseProj v) := by
  rw [L.bilinForm_eq_plus_mul_minus_add hB]
  ring

/-- A vector with vanishing plus component has the square of its transverse part:
`v⁺ = 0 → v · v = v_T · v_T`. -/
theorem bilinForm_self_eq_transverseProj_self_of_plus_eq_zero {v : V} (h : L.plus v = 0) :
    B v v = B (L.transverseProj v) (L.transverseProj v) := by
  rw [L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB, h, mul_zero, zero_mul, zero_add]

/-- A vector with no transverse part has square twice the product of its light-cone components:
`v_T = 0 → v · v = 2 v⁺ v⁻`. -/
theorem bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero {v : V}
    (h : L.transverseProj v = 0) : B v v = 2 * L.plus v * L.minus v := by
  rw [L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB, h, map_zero, add_zero]

/-- The transverse projector is self-adjoint. -/
theorem isSelfAdjoint_transverseProj : B.IsSelfAdjoint L.transverseProj := by
  intro u v
  rw [L.bilinForm_eq_plus_mul_minus_add hB, L.bilinForm_eq_plus_mul_minus_add hB u]
  simp

end IsRefl

/-- The exact identity behind the eikonal expansion of a mixed denominator: for a symmetric form
the square of `u + v` minus the square of `u` is the eikonal term `2 u⁺ v⁻` plus the three terms
it has to dominate, `2 v⁺ u⁻ + 2 u_T · v_T + v²`. -/
theorem bilinForm_add_self_sub_bilinForm_self_eq (hB : B.IsSymm) (u v : V) :
    B (u + v) (u + v) - B u u =
      2 * L.plus u * L.minus v +
        (2 * L.plus v * L.minus u + 2 * B (L.transverseProj u) (L.transverseProj v) + B v v) := by
  have h : B (u + v) (u + v) - B u u = B u v + B v u + B v v := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [h, hB.eq v u, L.bilinForm_eq_plus_mul_minus_add hB.isRefl u v]
  ring

/-! ### Isometries -/

/-- The image of a light-cone basis under an isometry `g` of `B`: the light-cone basis
`(g n₊, g n₋)`. -/
def map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) : LightConeBasis B where
  nPlus := g L.nPlus
  nMinus := g L.nMinus
  nPlus_nPlus_eq_zero := by rw [hg, nPlus_nPlus_eq_zero]
  nMinus_nMinus_eq_zero := by rw [hg, nMinus_nMinus_eq_zero]
  nPlus_nMinus_eq_one := by rw [hg, nPlus_nMinus_eq_one]
  nMinus_nPlus_eq_one := by rw [hg, nMinus_nPlus_eq_one]

@[simp]
theorem nPlus_map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) : (L.map g hg).nPlus = g L.nPlus :=
  (rfl)

@[simp]
theorem nMinus_map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) : (L.map g hg).nMinus = g L.nMinus :=
  (rfl)

@[simp]
theorem map_id : L.map LinearMap.id (fun _ _ => rfl) = L :=
  (rfl)

@[simp]
theorem map_map (g f : V →ₗ[R] V) (hg : B.IsOrthogonal g) (hf : B.IsOrthogonal f) :
    (L.map g hg).map f hf =
      L.map (f ∘ₗ g) (hf.comp hg) :=
  (rfl)

/-- An isometry leaves a light-cone basis unchanged iff it fixes both `n₊` and `n₋`, i.e. lies in
the stabilizer of the pair. -/
theorem map_eq_self_iff (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) :
    L.map g hg = L ↔ B.IsPairStabilizer L.nPlus L.nMinus g := by
  rw [LightConeBasis.ext_iff, nPlus_map, nMinus_map]
  exact ⟨fun h => ⟨hg, h.1, h.2⟩, fun h => ⟨h.fixes_left, h.fixes_right⟩⟩

/-- The plus component in the image frame of the image of `v` is the plus component of `v`. -/
@[simp]
theorem plus_map_apply (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) (v : V) :
    (L.map g hg).plus (g v) = L.plus v := by
  rw [plus_apply, plus_apply, nMinus_map, hg]

/-- The minus component in the image frame of the image of `v` is the minus component of `v`. -/
@[simp]
theorem minus_map_apply (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) (v : V) :
    (L.map g hg).minus (g v) = L.minus v := by
  rw [minus_apply, minus_apply, nPlus_map, hg]

/-- The transverse part in the image frame of the image of `v` is the image of `v_T`. -/
@[simp]
theorem transverseProj_map_apply (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) (v : V) :
    (L.map g hg).transverseProj (g v) = g (L.transverseProj v) := by
  simp only [transverseProj_apply, plus_map_apply, minus_map_apply, nPlus_map, nMinus_map,
    map_sub, map_smul]

/-- An isometry maps the transverse subspace of `L` into that of the image frame. -/
theorem apply_mem_transverse_map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) {v : V}
    (hv : v ∈ L.transverse) : g v ∈ (L.map g hg).transverse := by
  rw [mem_transverse_iff] at hv ⊢
  rw [plus_map_apply, minus_map_apply]
  exact hv

/-- An isometry fixing `n₊` and `n₋` maps the transverse subspace to itself: it acts as an
isometry of the transverse plane (a rotation or a reflection in Minkowski space). -/
theorem apply_mem_transverse_of_isPairStabilizer {r : V →ₗ[R] V}
    (hr : B.IsPairStabilizer L.nPlus L.nMinus r) {v : V} (hv : v ∈ L.transverse) :
    r v ∈ L.transverse := by
  rw [mem_transverse_iff, plus_apply, minus_apply] at hv ⊢
  rw [← hr.fixes_left, ← hr.fixes_right, hr.isOrthogonal, hr.isOrthogonal]
  exact hv

/-- The rescaling along the light-cone axis by a unit `c` as a linear map,
`v ↦ c v⁺ n₊ + c⁻¹ v⁻ n₋ + v_T`. For a reflexive form it is an isometry
(`isOrthogonal_rescaleMap`) taking `L` to `L.rescale c` (`map_rescaleMap`); for `c = e^{-η}` it is
then the boost of rapidity `-η` along the axis, and over an ordered ring a negative `c` also
reverses `n₊` and `n₋`. For a symmetric form it is TauCeti's hyperbolic-pair torus
`TauCeti.QuadraticMap.hyperbolicPairTorus` of `v ↦ ½ (v · v)` for the pair `(n₊, n₋)`
(`rescaleMap_eq_hyperbolicPairTorus`, in `LightConeBasis/TransverseBoost.lean`); its lemmas here
need no symmetry. -/
def rescaleMap (c : Rˣ) : V →ₗ[R] V :=
  ((c : R) • L.plus).smulRight L.nPlus + ((↑c⁻¹ : R) • L.minus).smulRight L.nMinus +
    L.transverseProj

theorem rescaleMap_apply (c : Rˣ) (v : V) :
    L.rescaleMap c v =
      ((c : R) * L.plus v) • L.nPlus + ((↑c⁻¹ : R) * L.minus v) • L.nMinus + L.transverseProj v :=
  (rfl)

@[simp]
theorem plus_rescaleMap (c : Rˣ) (v : V) : L.plus (L.rescaleMap c v) = (c : R) * L.plus v := by
  simp [rescaleMap_apply]

@[simp]
theorem minus_rescaleMap (c : Rˣ) (v : V) :
    L.minus (L.rescaleMap c v) = (↑c⁻¹ : R) * L.minus v := by
  simp [rescaleMap_apply]

@[simp]
theorem transverseProj_rescaleMap (c : Rˣ) (v : V) :
    L.transverseProj (L.rescaleMap c v) = L.transverseProj v := by
  simp [rescaleMap_apply]

@[simp]
theorem rescaleMap_nPlus (c : Rˣ) : L.rescaleMap c L.nPlus = (c : R) • L.nPlus := by
  simp [rescaleMap_apply]

@[simp]
theorem rescaleMap_nMinus (c : Rˣ) : L.rescaleMap c L.nMinus = (↑c⁻¹ : R) • L.nMinus := by
  simp [rescaleMap_apply]

@[simp]
theorem rescaleMap_one : L.rescaleMap 1 = LinearMap.id := by
  ext v
  simp [rescaleMap_apply, L.plus_smul_add_minus_smul_add_transverseProj_eq]

/-- Rescalings along the light-cone axis compose by multiplying their parameters. -/
@[simp]
theorem rescaleMap_rescaleMap (c d : Rˣ) (v : V) :
    L.rescaleMap c (L.rescaleMap d v) = L.rescaleMap (c * d) v := by
  simp only [rescaleMap_apply (v := L.rescaleMap d v), plus_rescaleMap, minus_rescaleMap,
    transverseProj_rescaleMap, rescaleMap_apply (c := c * d), Units.val_mul, mul_inv_rev]
  module

/-- Rescalings along the light-cone axis compose by multiplying their parameters. -/
@[simp]
theorem rescaleMap_comp_rescaleMap (c d : Rˣ) :
    L.rescaleMap c ∘ₗ L.rescaleMap d = L.rescaleMap (c * d) :=
  LinearMap.ext (L.rescaleMap_rescaleMap c d)

/-- A rescaling along the light-cone axis is bijective, with inverse the rescaling by `c⁻¹`. -/
theorem rescaleMap_bijective (c : Rˣ) : Function.Bijective (L.rescaleMap c) :=
  Function.bijective_iff_has_inverse.2 ⟨L.rescaleMap c⁻¹, fun v => by simp, fun v => by simp⟩

/-- For a reflexive form, a rescaling along the light-cone axis is an isometry. -/
theorem isOrthogonal_rescaleMap (hB : B.IsRefl) (c : Rˣ) : B.IsOrthogonal (L.rescaleMap c) := by
  intro v w
  rw [L.bilinForm_eq_plus_mul_minus_add hB, L.bilinForm_eq_plus_mul_minus_add hB v]
  simp only [plus_rescaleMap, minus_rescaleMap, transverseProj_rescaleMap]
  linear_combination (L.plus v * L.minus w + L.minus v * L.plus w) * c.mul_inv

/-- The image of `L` under the rescaling map by `c` is the rescaled frame `L.rescale c`; `hg` is
any proof that the map is an isometry, such as `isOrthogonal_rescaleMap` for a reflexive form. -/
@[simp]
theorem map_rescaleMap (c : Rˣ) (hg : B.IsOrthogonal (L.rescaleMap c)) :
    L.map (L.rescaleMap c) hg = L.rescale c := by
  ext <;> simp

end CommRing

/-! ### Dimension of the transverse subspace -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
  (L : LightConeBasis B)

/-- The longitudinal subspace is two-dimensional. -/
@[simp]
theorem finrank_longitudinal_eq_two : finrank K L.longitudinal = 2 := by
  rw [longitudinal_def]
  have h := finrank_span_eq_card L.linearIndependent
  rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h

/-- The transverse subspace has codimension two. -/
theorem finrank_transverse_add_two_eq [FiniteDimensional K V] :
    finrank K L.transverse + 2 = finrank K V := by
  rw [← L.finrank_longitudinal_eq_two, add_comm]
  exact Submodule.finrank_add_eq_of_isCompl L.isCompl_longitudinal_transverse

/-! ### Relative transverse vectors -/

/-- The transverse part of `u` relative to `v`, `u_T - (u⁺ / v⁺) v_T`: the transverse part of
`u - (u⁺ / v⁺) v`, that is, of `u` once its component along `v` is removed. For `v⁺ ≠ 0` this is
the transverse part of `u` in the light-front frame in which `v` has no transverse component;
the definition covers `v⁺ = 0` only through the division convention. It is the light-cone-basis
analogue of `Lorentz.Vector.relativeTransverse`, which is built from the standard Minkowski
light-front components and takes values in transverse coordinates. -/
def relativeTransverse (u v : V) : V :=
  L.transverseProj u - (L.plus u / L.plus v) • L.transverseProj v

/-- Defining expression for `relativeTransverse`. -/
theorem relativeTransverse_def (u v : V) :
    L.relativeTransverse u v =
      L.transverseProj u - (L.plus u / L.plus v) • L.transverseProj v :=
  (rfl)

/-- The transverse part of `u` relative to `v` is the transverse part of `u - (u⁺ / v⁺) v`. -/
theorem relativeTransverse_eq_transverseProj_sub_smul (u v : V) :
    L.relativeTransverse u v = L.transverseProj (u - (L.plus u / L.plus v) • v) := by
  rw [relativeTransverse_def, map_sub, map_smul]

/-- The transverse part relative to `v` is additive in the vector it is taken of. -/
@[simp]
theorem relativeTransverse_add (u u' v : V) :
    L.relativeTransverse (u + u') v = L.relativeTransverse u v + L.relativeTransverse u' v := by
  simp only [relativeTransverse_def, map_add, add_div, add_smul]
  abel

/-- The transverse part relative to `v` is homogeneous in the vector it is taken of. -/
@[simp]
theorem relativeTransverse_smul (c : K) (u v : V) :
    L.relativeTransverse (c • u) v = c • L.relativeTransverse u v := by
  simp only [relativeTransverse_def, map_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

/-- The transverse part of `0` relative to any `v` vanishes. -/
@[simp]
theorem relativeTransverse_zero (v : V) : L.relativeTransverse 0 v = 0 := by
  simpa using L.relativeTransverse_smul 0 0 v

/-- The transverse part relative to `v` commutes with negation. -/
@[simp]
theorem relativeTransverse_neg (u v : V) :
    L.relativeTransverse (-u) v = -L.relativeTransverse u v := by
  simpa using L.relativeTransverse_smul (-1) u v

/-- The transverse part relative to `v` commutes with subtraction. -/
@[simp]
theorem relativeTransverse_sub (u u' v : V) :
    L.relativeTransverse (u - u') v = L.relativeTransverse u v - L.relativeTransverse u' v := by
  simp [sub_eq_add_neg]

/-- The transverse part of `u` relative to `v` has no plus component. -/
@[simp]
theorem plus_relativeTransverse_eq_zero (u v : V) : L.plus (L.relativeTransverse u v) = 0 := by
  simp [relativeTransverse_def]

/-- The transverse part of `u` relative to `v` has no minus component. -/
@[simp]
theorem minus_relativeTransverse_eq_zero (u v : V) : L.minus (L.relativeTransverse u v) = 0 := by
  simp [relativeTransverse_def]

/-- The transverse part of `u` relative to `v` is a transverse vector. -/
theorem relativeTransverse_mem_transverse (u v : V) :
    L.relativeTransverse u v ∈ L.transverse := by
  simp

/-- The transverse part of `v` relative to itself vanishes when `v⁺ ≠ 0`. -/
@[simp]
theorem relativeTransverse_self_eq_zero {v : V} (hv : L.plus v ≠ 0) :
    L.relativeTransverse v v = 0 := by
  rw [relativeTransverse_def, div_self hv, one_smul, sub_self]

/-- The transverse part of a vector `u` with no plus component, relative to any `v`, is the
transverse part of `u`. -/
theorem relativeTransverse_eq_transverseProj_of_plus_eq_zero {u : V} (h : L.plus u = 0) (v : V) :
    L.relativeTransverse u v = L.transverseProj u := by
  rw [relativeTransverse_def, h, zero_div, zero_smul, sub_zero]

/-- Relative to a vector `v` with no transverse part, the transverse part of `u` relative to
`v` is the transverse part of `u`. -/
theorem relativeTransverse_eq_transverseProj_of_transverseProj_eq_zero (u : V) {v : V}
    (h : L.transverseProj v = 0) : L.relativeTransverse u v = L.transverseProj u := by
  rw [relativeTransverse_def, h, smul_zero, sub_zero]

/-- For a reflexive form and non-vanishing `v⁺`, the square of the transverse part of `u`
relative to `v` is the square of `u - (u⁺ / v⁺) v`: at the relative coefficient `u⁺ / v⁺` the
vector `u - (u⁺ / v⁺) v` has no plus component, so its square is that of its transverse part. -/
theorem bilinForm_relativeTransverse_self_eq_bilinForm_sub_smul_self (hB : B.IsRefl) (u v : V)
    (hv : L.plus v ≠ 0) :
    B (L.relativeTransverse u v) (L.relativeTransverse u v) =
      B (u - (L.plus u / L.plus v) • v) (u - (L.plus u / L.plus v) • v) := by
  have h : L.plus (u - (L.plus u / L.plus v) • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  rw [L.bilinForm_self_eq_transverseProj_self_of_plus_eq_zero hB h,
    L.relativeTransverse_eq_transverseProj_sub_smul]

/-! ### Vectors with prescribed components and square -/

/-- For a reflexive form over a field of characteristic not two, there is a vector with any
prescribed non-zero plus component `a`, transverse part `w` and square `m`: the minus component
is fixed by `m = 2 a v⁻ + w · w`. In kinematics this puts a momentum with given plus and transverse
components on the mass shell `v · v = m`. -/
theorem exists_plus_eq_and_transverseProj_eq_and_bilinForm_self_eq [NeZero (2 : K)] (hB : B.IsRefl)
    {a : K} (ha : a ≠ 0) {w : V} (hw : w ∈ L.transverse) (m : K) :
    ∃ v, L.plus v = a ∧ L.transverseProj v = w ∧ B v v = m := by
  set v := a • L.nPlus + ((m - B w w) / (2 * a)) • L.nMinus + w with hv
  obtain ⟨hp, hm, hT⟩ := (L.smul_add_smul_add_eq_iff hw).1 hv.symm
  refine ⟨v, hp.symm, hT.symm, ?_⟩
  rw [L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB, ← hp, ← hm, ← hT]
  field_simp
  ring

/-- **The minus component from the square.** For a reflexive form over a field of characteristic
not two and `v⁺ ≠ 0`, `v⁻ = (v · v - v_T · v_T) / (2 v⁺)`. -/
theorem minus_eq_bilinForm_self_sub_div_of_plus_ne_zero [NeZero (2 : K)] (hB : B.IsRefl) {v : V}
    (hv : L.plus v ≠ 0) :
    L.minus v = (B v v - B (L.transverseProj v) (L.transverseProj v)) / (2 * L.plus v) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hv), L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB v]
  ring

/-! ### Extending a light-like vector to a light-cone basis -/

/-- Over a field of characteristic not two let `n` be a light-like vector of a symmetric form that
is not orthogonal to every vector, and let `e` be a finite orthogonal family of non-isotropic
vectors orthogonal to `n`. Then there is a light-cone basis with `n₋ = n` whose transverse subspace
contains the family. -/
theorem exists_nMinus_eq_and_forall_mem_transverse [NeZero (2 : K)] (hB : B.IsSymm) {ι : Type*}
    [Finite ι] {n x : V} (hn : B n n = 0) (hx : B x n ≠ 0) {e : ι → V} (hne : ∀ i, B (e i) n = 0)
    (he : B.iIsOrtho e) (he0 : ∀ i, B (e i) (e i) ≠ 0) :
    ∃ L : LightConeBasis B, L.nMinus = n ∧ ∀ i, e i ∈ L.transverse := by
  have := Fintype.ofFinite ι
  -- Normalise `x` and remove its components along the family.
  let w := (B x n)⁻¹ • x
  let y := w - ∑ i, (B w (e i) / B (e i) (e i)) • e i
  have hyn : B y n = 1 := by simp [y, w, hne, hx]
  have hye (j : ι) : B y (e j) = 0 := by
    have h : ∑ i, B w (e i) / B (e i) (e i) * B (e i) (e j) = B w (e j) := by
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [iIsOrtho_def.1 he i j hij, mul_zero])
        (by simp), div_mul_cancel₀ _ (he0 j)]
    simp [y, h]
  have hny : B n y = 1 := by rw [hB.eq, hyn]
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let L := EpsilonEridani.lightConeBasisOfNull n y hn (hny ▸ isUnit_one) (hyn.trans hny.symm)
  refine ⟨L.swap, L.nMinus_swap.trans (EpsilonEridani.nPlus_lightConeBasisOfNull ..),
    fun i => ?_⟩
  have hni : B n (e i) = 0 := by rw [hB.eq, hne]
  rw [L.transverse_swap, L.mem_transverse_iff, plus_apply, minus_apply]
  simp [L, hye, hni]

end Field

/-! ### Future-directed causal vectors -/

section Ordered

variable {R V : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup V]
  [Module R V] {B : BilinForm R V} (L : LightConeBasis B)

/-- The Cauchy–Schwarz inequality on the transverse subspace of a symmetric form that is negative
semidefinite there: `(a · b)² ≤ (a · a)(b · b)` for transverse `a`, `b`. This is Mathlib's
`LinearMap.BilinForm.apply_sq_le_of_symm` for the restriction of `-B` to the transverse
subspace. -/
theorem sq_bilinForm_le_mul_of_mem_transverse (hB : B.IsSymm)
    (htr : ∀ w ∈ L.transverse, B w w ≤ 0) {a b : V} (ha : a ∈ L.transverse)
    (hb : b ∈ L.transverse) : B a b ^ 2 ≤ B a a * B b b := by
  have h := ((-B).restrict L.transverse).apply_sq_le_of_symm
    (fun w => neg_nonneg.mpr (htr w w.property)) ⟨fun x y => by simp [hB.eq (x : V) y]⟩ ⟨a, ha⟩
    ⟨b, hb⟩
  simpa using h

/-- **Two future-directed causal vectors have a non-negative scalar product.** For a symmetric
form that is negative semidefinite on the transverse subspace, if `u · u ≥ 0` and `v · v ≥ 0` and
the light-cone components `u⁺`, `u⁻`, `v⁺`, `v⁻` are non-negative, then `u · v ≥ 0`. -/
theorem bilinForm_nonneg_of_plus_nonneg_of_minus_nonneg (hB : B.IsSymm)
    (htr : ∀ w ∈ L.transverse, B w w ≤ 0) {u v : V} (hu : 0 ≤ B u u) (hup : 0 ≤ L.plus u)
    (hum : 0 ≤ L.minus u) (hv : 0 ≤ B v v) (hvp : 0 ≤ L.plus v) (hvm : 0 ≤ L.minus v) :
    0 ≤ B u v := by
  have ha := L.isProj_transverseProj.map_mem u
  have hb := L.isProj_transverseProj.map_mem v
  have hcs := L.sq_bilinForm_le_mul_of_mem_transverse hB htr ha hb
  rw [L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB.isRefl] at hu hv
  rw [L.bilinForm_eq_plus_mul_minus_add hB.isRefl]
  -- `(u_T · v_T)² ≤ (u_T²)(v_T²) ≤ (2 u⁺ u⁻)(2 v⁺ v⁻) ≤ (u⁺ v⁻ + u⁻ v⁺)²`
  have hprod : B (L.transverseProj u) (L.transverseProj u) *
      B (L.transverseProj v) (L.transverseProj v) ≤
        2 * L.plus u * L.minus u * (2 * L.plus v * L.minus v) := by
    rw [← neg_mul_neg]
    exact mul_le_mul (by linarith) (by linarith) (neg_nonneg.mpr (htr _ hb)) (by positivity)
  have hS : 0 ≤ L.plus u * L.minus v + L.minus u * L.plus v := by positivity
  have hsq : B (L.transverseProj u) (L.transverseProj v) ^ 2 ≤
      (L.plus u * L.minus v + L.minus u * L.plus v) ^ 2 := by
    nlinarith [sq_nonneg (L.plus u * L.minus v - L.minus u * L.plus v)]
  linarith [(abs_le_of_sq_le_sq' hsq hS).1]

/-- For a reflexive form that is negative semidefinite on the transverse subspace, the square of
a vector is at most twice the product of its light-cone components, `v · v ≤ 2 v⁺ v⁻`. -/
theorem bilinForm_self_le_two_mul_plus_mul_minus (hB : B.IsRefl)
    (htr : ∀ w ∈ L.transverse, B w w ≤ 0) (v : V) : B v v ≤ 2 * L.plus v * L.minus v := by
  rw [L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB v]
  exact add_le_of_nonpos_right (htr _ (L.isProj_transverseProj.map_mem v))

/-- For a reflexive form, a vector with no transverse part and negative square `v · v < 0` has
light-cone components of opposite signs, `v⁺ v⁻ < 0`, since then `v · v = 2 v⁺ v⁻`. With
`mul_neg_iff`, a positive minus component forces a negative plus component and vice versa. -/
theorem plus_mul_minus_neg_of_transverseProj_eq_zero (hB : B.IsRefl) {v : V}
    (hT : L.transverseProj v = 0) (hv : B v v < 0) : L.plus v * L.minus v < 0 := by
  rw [L.bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero hB hT] at hv
  linarith

/-- If a vector has transverse mass at least `m ≠ 0`, in the form `m² ≤ 2 v⁺ v⁻`, its light-cone
components are positive together: `v⁺ > 0` exactly when `v⁻ > 0`. This is Mathlib's
`pos_iff_pos_of_mul_pos` for the positive product `v⁺ v⁻`. -/
theorem plus_pos_iff_minus_pos_of_sq_le {v : V} {m : R} (hm : m ≠ 0)
    (h : m ^ 2 ≤ 2 * L.plus v * L.minus v) : 0 < L.plus v ↔ 0 < L.minus v := by
  have hm2 : 0 < m ^ 2 := by positivity
  exact pos_iff_pos_of_mul_pos (by linarith)

/-- A member of a family with non-negative plus components carries at most the plus component of
the sum: `(p j)⁺ ≤ (∑ p)⁺`. -/
theorem plus_le_plus_sum {ι : Type*} {s : Finset ι} {p : ι → V} {j : ι}
    (h : ∀ l ∈ s, 0 ≤ L.plus (p l)) (hj : j ∈ s) : L.plus (p j) ≤ L.plus (∑ l ∈ s, p l) := by
  rw [map_sum]
  exact Finset.single_le_sum h hj

/-- A member of a family with non-negative minus components carries at most the minus component
of the sum: `(p j)⁻ ≤ (∑ p)⁻`. -/
theorem minus_le_minus_sum {ι : Type*} {s : Finset ι} {p : ι → V} {j : ι}
    (h : ∀ l ∈ s, 0 ≤ L.minus (p l)) (hj : j ∈ s) : L.minus (p j) ≤ L.minus (∑ l ∈ s, p l) := by
  rw [map_sum]
  exact Finset.single_le_sum h hj

/-- For a family with non-negative light-cone components, the plus component of one member times
the minus component of another is at most the product of the light-cone components of the sum:
`(p k)⁺ (p j)⁻ ≤ (∑ p)⁺ (∑ p)⁻`. -/
theorem plus_mul_minus_le_plus_sum_mul_minus_sum {ι : Type*} {s : Finset ι} {p : ι → V} {j k : ι}
    (hplus : ∀ l ∈ s, 0 ≤ L.plus (p l)) (hminus : ∀ l ∈ s, 0 ≤ L.minus (p l)) (hk : k ∈ s)
    (hj : j ∈ s) :
    L.plus (p k) * L.minus (p j) ≤ L.plus (∑ l ∈ s, p l) * L.minus (∑ l ∈ s, p l) :=
  mul_le_mul (L.plus_le_plus_sum hplus hk) (L.minus_le_minus_sum hminus hj) (hminus j hj)
    ((hplus k hk).trans (L.plus_le_plus_sum hplus hk))

/-- **A transverse-mass bound passes to a sum.** If every vector `p j`, `j ∈ s`, of a nonempty
family has positive plus component and transverse mass at least `m`, in the form
`m² ≤ 2 (p j)⁺ (p j)⁻`, then so does their sum: `m² ≤ 2 (∑ p)⁺ (∑ p)⁻`. -/
theorem sq_le_two_mul_plus_sum_mul_minus_sum {ι : Type*} {s : Finset ι} {p : ι → V} {m : R}
    (hs : s.Nonempty) (hplus : ∀ j ∈ s, 0 < L.plus (p j))
    (hms : ∀ j ∈ s, m ^ 2 ≤ 2 * L.plus (p j) * L.minus (p j)) :
    m ^ 2 ≤ 2 * L.plus (∑ j ∈ s, p j) * L.minus (∑ j ∈ s, p j) := by
  obtain ⟨j, hj⟩ := hs
  -- `0 ≤ m² ≤ 2 (p l)⁺ (p l)⁻` with `(p l)⁺ > 0` gives `(p l)⁻ ≥ 0`
  have hminus : ∀ l ∈ s, 0 ≤ L.minus (p l) := fun l hl =>
    nonneg_of_mul_nonneg_right ((sq_nonneg m).trans (hms l hl)) (by linarith [hplus l hl])
  have h := L.plus_mul_minus_le_plus_sum_mul_minus_sum (fun l hl => (hplus l hl).le) hminus hj hj
  linarith [hms j hj]

end Ordered

/-! ### The transverse antisymmetric tensor -/

section TransverseEps

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B) (ε : V [⋀^Fin 4]→ₗ[R] R)

/-- The transverse antisymmetric tensor `ε_{T μν} = ε_{μνρσ} n₊^ρ n₋^σ` of a light-cone basis with
respect to an alternating four-form `ε`: the bilinear form `(u, v) ↦ ε(u, v, n₊, n₋)`. -/
def transverseEps : BilinForm R V :=
  ε.bilinMap ![L.nPlus, L.nMinus]

/-- Unfolding lemma for `transverseEps`, whose body is not exposed. -/
theorem transverseEps_def : L.transverseEps ε = ε.bilinMap ![L.nPlus, L.nMinus] :=
  (rfl)

theorem transverseEps_apply (u v : V) :
    L.transverseEps ε u v = ε ![u, v, L.nPlus, L.nMinus] :=
  ε.bilinMap_apply _ u v

/-- The transverse antisymmetric tensor is alternating. -/
theorem isAlt_transverseEps : (L.transverseEps ε).IsAlt :=
  ε.isAlt_bilinMap _

@[simp]
theorem transverseEps_apply_self (u : V) : L.transverseEps ε u u = 0 :=
  L.isAlt_transverseEps ε u

/-- The transverse antisymmetric tensor is antisymmetric. -/
theorem transverseEps_apply_swap (u v : V) :
    L.transverseEps ε u v = -L.transverseEps ε v u :=
  ((L.isAlt_transverseEps ε).neg_eq v u).symm

@[simp]
theorem transverseEps_nPlus_left_eq_zero (v : V) : L.transverseEps ε L.nPlus v = 0 :=
  ε.bilinMap_apply_left_eq_zero ![L.nPlus, L.nMinus] 0 v

@[simp]
theorem transverseEps_nMinus_left_eq_zero (v : V) : L.transverseEps ε L.nMinus v = 0 :=
  ε.bilinMap_apply_left_eq_zero ![L.nPlus, L.nMinus] 1 v

@[simp]
theorem transverseEps_nPlus_right_eq_zero (u : V) : L.transverseEps ε u L.nPlus = 0 :=
  ε.bilinMap_apply_right_eq_zero ![L.nPlus, L.nMinus] 0 u

@[simp]
theorem transverseEps_nMinus_right_eq_zero (u : V) : L.transverseEps ε u L.nMinus = 0 :=
  ε.bilinMap_apply_right_eq_zero ![L.nPlus, L.nMinus] 1 u

/-- The transverse antisymmetric tensor only sees the transverse part of its first argument. -/
@[simp]
theorem transverseEps_transverseProj_left (u v : V) :
    L.transverseEps ε (L.transverseProj u) v = L.transverseEps ε u v := by
  simp [transverseProj_apply, LinearMap.sub_apply]

/-- The transverse antisymmetric tensor only sees the transverse part of its second argument. -/
@[simp]
theorem transverseEps_transverseProj_right (u v : V) :
    L.transverseEps ε u (L.transverseProj v) = L.transverseEps ε u v := by
  simp [transverseProj_apply]

@[simp]
theorem transverseEps_smul (c : R) : L.transverseEps (c • ε) = c • L.transverseEps ε :=
  ε.smul_bilinMap _ c

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V} (L : LightConeBasis B) (ε : V [⋀^Fin 4]→ₗ[K] K) (hB : B.Nondegenerate)

/-- The transverse antisymmetric tensor with its second index raised by a nondegenerate form `B`:
the endomorphism `E` of `V` with `B (E u) v = ε(u, v, n₊, n₋)`, i.e.
`(E u)^μ = ε_{T ν}{}^{μ} u^ν = -ε_T^{μ}{}_{ν} u^ν`. -/
noncomputable def transverseEpsRaise : V →ₗ[K] V :=
  ε.bilinMapRaise ![L.nPlus, L.nMinus] hB

/-- Unfolding lemma for `transverseEpsRaise`, whose body is not exposed. -/
theorem transverseEpsRaise_def :
    L.transverseEpsRaise ε hB = ε.bilinMapRaise ![L.nPlus, L.nMinus] hB :=
  (rfl)

/-- The characteristic property of the raised transverse antisymmetric tensor. -/
@[simp]
theorem bilinForm_transverseEpsRaise_apply (u v : V) :
    B (L.transverseEpsRaise ε hB u) v = L.transverseEps ε u v :=
  ε.bilinForm_bilinMapRaise_apply _ hB u v

/-- `E u` is the unique vector `w` with `B w v = ε(u, v, n₊, n₋)` for all `v`. -/
theorem eq_transverseEpsRaise_iff {u w : V} :
    w = L.transverseEpsRaise ε hB u ↔ ∀ v, B w v = L.transverseEps ε u v :=
  ε.eq_bilinMapRaise_iff _ hB

theorem bilinForm_transverseEpsRaise_apply_swap (u v : V) :
    B (L.transverseEpsRaise ε hB u) v = -B (L.transverseEpsRaise ε hB v) u :=
  ε.bilinForm_bilinMapRaise_apply_swap _ hB u v

@[simp]
theorem transverseEpsRaise_nPlus_eq_zero : L.transverseEpsRaise ε hB L.nPlus = 0 :=
  ε.bilinMapRaise_apply_eq_zero ![L.nPlus, L.nMinus] hB 0

@[simp]
theorem transverseEpsRaise_nMinus_eq_zero : L.transverseEpsRaise ε hB L.nMinus = 0 :=
  ε.bilinMapRaise_apply_eq_zero ![L.nPlus, L.nMinus] hB 1

/-- The raised transverse antisymmetric tensor only sees the transverse part of its argument. -/
@[simp]
theorem transverseEpsRaise_transverseProj (u : V) :
    L.transverseEpsRaise ε hB (L.transverseProj u) = L.transverseEpsRaise ε hB u :=
  ((L.eq_transverseEpsRaise_iff ε hB).2 fun v => by simp).symm

theorem transverseEpsRaise_comp_transverseProj :
    L.transverseEpsRaise ε hB ∘ₗ L.transverseProj = L.transverseEpsRaise ε hB :=
  LinearMap.ext (L.transverseEpsRaise_transverseProj ε hB)

@[simp]
theorem transverseEpsRaise_smul (c : K) :
    L.transverseEpsRaise (c • ε) hB = c • L.transverseEpsRaise ε hB :=
  ε.smul_bilinMapRaise _ hB c

section IsRefl

variable (hB' : B.IsRefl)
include hB'

/-- For a reflexive form the raised transverse antisymmetric tensor takes values in the transverse
subspace. -/
theorem transverseEpsRaise_mem_transverse (u : V) : L.transverseEpsRaise ε hB u ∈ L.transverse := by
  rw [L.mem_transverse_iff_bilinForm_right_eq_zero hB']
  simp

@[simp]
theorem transverseProj_transverseEpsRaise (u : V) :
    L.transverseProj (L.transverseEpsRaise ε hB u) = L.transverseEpsRaise ε hB u :=
  L.isProj_transverseProj.map_id _ (L.transverseEpsRaise_mem_transverse ε hB hB' u)

theorem transverseProj_comp_transverseEpsRaise :
    L.transverseProj ∘ₗ L.transverseEpsRaise ε hB = L.transverseEpsRaise ε hB :=
  LinearMap.ext (L.transverseProj_transverseEpsRaise ε hB hB')

end IsRefl

/-- For a symmetric form the raised transverse antisymmetric tensor is skew-adjoint. -/
theorem isSkewAdjoint_transverseEpsRaise (hB' : B.IsSymm) :
    B.IsSkewAdjoint (L.transverseEpsRaise ε hB) :=
  ε.isSkewAdjoint_bilinMapRaise _ hB hB'

end Field

end TransverseEps

end LightConeBasis

end LinearMap.BilinForm

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo


/-!
# Entrywise bounds, real/complex transfer and block criteria for positive-semidefinite matrices

This file proves entrywise bounds for positive-semidefinite matrices and transfers positive
semidefiniteness from a matrix over `RCLike 𝕜` to its entrywise real part, and between a real
matrix and its image under `ℝ → 𝕜`. It also records that a diagonal entry of a
positive-semidefinite matrix is at most its trace, and that a diagonal matrix unit `single i i r`
is positive semidefinite exactly when `0 ≤ r`; `single i i 1` is the density matrix of a pure
basis state.
A `2 × 2` hermitian matrix with real diagonal `a`, `c` and off-diagonal entry `b` is positive
semidefinite exactly when `0 ≤ a`, `0 ≤ c` and `‖b‖ ^ 2 ≤ a * c`; this tests a single `2 × 2`
block. A matrix `M = c • ∑ i, Vᵢ Nᵢ Vᵢᴴ` with `0 ≤ c`, whose compressions satisfy
`Vᵢᴴ M Vᵢ = d • Nᵢ` with `0 < d`, is positive semidefinite exactly when every block `Nᵢ` is; this
is how the positivity of a block-diagonal spin-density matrix is read off its blocks.

A positive-semidefinite matrix `M` over `RCLike 𝕜` carries two entrywise bounds:

* `Matrix.PosSemidef.re_apply_self_nonneg` (in `TauCeti.Analysis.Matrix.PosSemidef.Basic`):
  `0 ≤ re (M i i)`;
* `Matrix.PosSemidef.two_mul_norm_apply_le`: `2 * ‖M i j‖ ≤ re (M i i) + re (M j j)`.

The second is the arithmetic-mean form of the Cauchy-Schwarz bound `Matrix.PosSemidef.normSq_le`
of `TauCeti.Analysis.Matrix.PosSemidef.Basic`. It is stated multiplied out, with no division, so
that it applies without field side conditions. Its specialisation to `𝕜 = ℝ` is
`Matrix.PosSemidef.two_mul_abs_apply_le`, `2 * |M i j| ≤ M i i + M j j`; over `ℝ` the first bound
is Mathlib's `Matrix.PosSemidef.diag_nonneg`, and the real case of `normSq_le` is
`Matrix.PosSemidef.sq_apply_le`, `(M i j) ^ 2 ≤ M i i * M j j`. This is the form in which
positivity constraints are used in hadronic physics; see
`EpsilonEridani/Particles/Parton/PDF/Positivity.lean` for the Soffer bound on the quark transversity
distribution, which is exactly the arithmetic-mean inequality applied to the parton spin-density
matrix.

The entrywise real part of a positive-semidefinite matrix is positive semidefinite, and a real
matrix is positive semidefinite exactly when its image under the coercion `ℝ → 𝕜` is. This is what
lets a complex positive-semidefinite matrix descend to a real one. Both statements follow from
the quadratic-form characterisation of an arbitrary-index positive-semidefinite matrix,
`TauCeti.posSemidef_iff_finite_sum` of `TauCeti.LinearAlgebra.Matrix.PosSemidef`, through its
principal-submatrix form `Matrix.PosSemidef.of_submatrix_dotProduct_mulVec_nonneg`.

For a Hermitian `M` and a real vector `x`, `xᵀ (Re M) x = Re (xᴴ M x)`. This is how a real
Gaussian kernel `(a, b) ↦ exp (-c ‖a - b‖²)` on a real inner-product space inherits positivity
from its complex counterpart through `Matrix.PosSemidef.map_rclikeRe`; that kernel lemma is
recorded in `EpsilonEridani/Mathematics/DataStructures/Matrix/GaussianKernel.lean`, where it feeds
the admissibility of the Golec-Biernat-Wüsthoff dipole amplitude of
`EpsilonEridani/QFT/SmallX/Dipole/Amplitude.lean`.

## Main results

- `Matrix.PosSemidef.of_submatrix_dotProduct_mulVec_nonneg`: a hermitian matrix whose principal
  submatrices on finite families of indices have nonnegative quadratic forms is positive
  semidefinite.
- `Matrix.PosSemidef.two_mul_norm_apply_le`: the entrywise arithmetic-mean bound over `RCLike`.
- `Matrix.PosSemidef.sq_apply_le`: the entrywise geometric-mean bound over `ℝ`.
- `Matrix.PosSemidef.two_mul_abs_apply_le`: the real specialisation of the arithmetic-mean bound.
- `Matrix.re_star_ofReal_dotProduct_mulVec_ofReal`: the real part of the quadratic form of a
  matrix over `𝕜` on a real vector is the quadratic form of its entrywise real part.
- `Matrix.PosSemidef.map_rclikeRe`: the entrywise real part of a positive-semidefinite matrix is
  positive semidefinite.
- `Matrix.re_star_dotProduct_map_ofReal_mulVec`: the real part of the quadratic form of a real
  matrix on a vector over `𝕜`, split along the real and imaginary parts of the vector.
- `Matrix.posSemidef_map_ofReal_iff`: positive semidefiniteness is unchanged by `ℝ → 𝕜`.
- `Matrix.posSemidef_fin_two_iff`: a `2 × 2` hermitian matrix with real diagonal is positive
  semidefinite exactly when its diagonal is nonnegative and `‖b‖ ^ 2 ≤ a * c`.
- `Matrix.posSemidef_iff_of_eq_smul_sum_mul_mul_conjTranspose`: if `M = c • ∑ i, Vᵢ Nᵢ Vᵢᴴ` with
  `0 ≤ c` and `Vᵢᴴ M Vᵢ = d • Nᵢ` with `0 < d`, then `M` is positive semidefinite exactly when
  every `Nᵢ` is.
- `Matrix.exists_posSemidef_trace_mul_eq`: an eigenvalue of `M` is, up to a positive factor, the
  trace of `M` with a positive-semidefinite matrix.
- `Matrix.PosSemidef.apply_self_le_trace`: a diagonal entry is at most the trace.
- `Matrix.posSemidef_single_self_iff`: positive semidefiniteness of diagonal matrix units.
- `Matrix.posSemidef_fin_three_xz_iff`: positive semidefiniteness of a `3 × 3` matrix with real
  entries coupling only its first and last coordinates.

## Implementation notes

The arithmetic-mean bound is stated over `RCLike 𝕜` because a genuinely complex density matrix
needs it: the off-diagonal entries of a spin density matrix carry the vector polarization in
their imaginary parts.

These lemmas are stated for a general index type rather than for `Fin n`, with one exception:
the `2 × 2` criterion `posSemidef_fin_two_iff` is specific to `Fin 2`. All of them are
candidates for upstreaming: the `RCLike` lemmas (`two_mul_norm_apply_le`, the quadratic-form
identities, `map_rclikeRe`, which generalises Tau Ceti's complex `Matrix.PosSemidef.map_re`,
`posSemidef_map_ofReal_iff`, `posSemidef_iff_of_eq_smul_sum_mul_mul_conjTranspose`) and the real
specialisations `sq_apply_le` and `two_mul_abs_apply_le` to `Mathlib/Analysis/Matrix/PosDef.lean`;
`posSemidef_fin_two_iff` to `TauCeti/Analysis/Matrix/PosSemidef/FinTwo.lean`, beside the
real-off-diagonal `Matrix.posSemidef_fin_two_ofReal_iff` it extends and the
`IsHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg` criterion its proof uses; and the
ring-level lemmas (`of_submatrix_dotProduct_mulVec_nonneg`, `apply_self_le_trace`,
`posSemidef_single_self_iff`) to `Mathlib/LinearAlgebra/Matrix/PosDef.lean`.
-/

public section

namespace Matrix

open scoped ComplexOrder

variable {n : Type*}

/-- A hermitian matrix over an arbitrary index type is positive semidefinite as soon as each of
its principal submatrices on a finite family of indices (repeats allowed) has a nonnegative
quadratic form. This is the arbitrary-index generalisation of
`Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`, in the dot-product form of
`TauCeti.posSemidef_iff_finite_sum`. -/
lemma PosSemidef.of_submatrix_dotProduct_mulVec_nonneg {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] {M : Matrix n n R} (hM : M.IsHermitian)
    (h : ∀ {ι : Type*} [Fintype ι] (v : ι → n) (x : ι → R),
      0 ≤ star x ⬝ᵥ (M.submatrix v v *ᵥ x)) :
    M.PosSemidef :=
  TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b => hM.apply b a, fun v x => by
    simpa only [dotProduct, mulVec, submatrix_apply, Pi.star_apply, Finset.mul_sum, mul_assoc]
      using h v x⟩

section RCLike

open RCLike
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Entrywise arithmetic-mean bound for a positive-semidefinite matrix.**
Twice the norm of an entry is bounded by the sum of the (real) diagonal entries of its row and
column. This is the arithmetic-mean form of the Cauchy-Schwarz bound
`Matrix.PosSemidef.normSq_le`. Stated multiplied out, without a division, so that it applies with
no field side conditions. -/
lemma PosSemidef.two_mul_norm_apply_le {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    (i j : n) : 2 * ‖M i j‖ ≤ re (M i i) + re (M j j) := by
  have hi := hM.re_apply_self_nonneg i
  have hj := hM.re_apply_self_nonneg j
  have hcs := hM.normSq_le i j
  rw [RCLike.normSq_eq_def'] at hcs
  nlinarith [sq_nonneg (re (M i i) - re (M j j)), norm_nonneg (M i j)]

/-- The real part of the quadratic form of a matrix over `𝕜` on a real vector, coerced to `𝕜`,
is the quadratic form of the entrywise real part of the matrix on that vector. -/
lemma re_star_ofReal_dotProduct_mulVec_ofReal [Fintype n] (M : Matrix n n 𝕜) (x : n → ℝ) :
    re (star (fun i => (x i : 𝕜)) ⬝ᵥ (M *ᵥ fun i => (x i : 𝕜))) = x ⬝ᵥ (M.map re *ᵥ x) := by
  simp only [dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero]

/-- The entrywise real part of a positive-semidefinite matrix is positive semidefinite. -/
lemma PosSemidef.map_rclikeRe {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    (M.map re).PosSemidef := by
  -- On a real vector, the quadratic form of `M.map re` is the real part of that of `M`
  -- (`Matrix.re_star_ofReal_dotProduct_mulVec_ofReal`).
  refine PosSemidef.of_submatrix_dotProduct_mulVec_nonneg (hM.1.map re fun z => by simp)
    fun {ι : Type} _ v x => ?_
  have h0 := (hM.submatrix v).re_dotProduct_nonneg (fun i => (x i : 𝕜))
  rwa [re_star_ofReal_dotProduct_mulVec_ofReal] at h0

/-- The real part of the quadratic form of a real matrix, coerced to `𝕜`, is the sum of its real
quadratic forms on the real and imaginary parts of the vector. -/
lemma re_star_dotProduct_map_ofReal_mulVec [Fintype n] (M : Matrix n n ℝ) (x : n → 𝕜) :
    re (star x ⬝ᵥ (M.map ((↑) : ℝ → 𝕜) *ᵥ x)) =
      (fun i => re (x i)) ⬝ᵥ (M *ᵥ fun i => re (x i)) +
        (fun i => im (x i)) ⬝ᵥ (M *ᵥ fun i => im (x i)) := by
  simp only [dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

/-- A real matrix is positive semidefinite if and only if its image under the coercion
`ℝ → 𝕜` is. -/
lemma posSemidef_map_ofReal_iff {M : Matrix n n ℝ} :
    (M.map ((↑) : ℝ → 𝕜)).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h => by simpa [Matrix.map_map, Function.comp_def] using h.map_rclikeRe, fun h => ?_⟩
  refine PosSemidef.of_submatrix_dotProduct_mulVec_nonneg (h.1.map _ fun z => by simp)
    fun {ι : Type} _ v x => ?_
  have hM' := h.submatrix v
  have hH : ((M.submatrix v v).map ((↑) : ℝ → 𝕜)).IsHermitian :=
    hM'.1.map _ fun z => by simp
  rw [Matrix.submatrix_map, RCLike.nonneg_iff, re_star_dotProduct_map_ofReal_mulVec]
  exact ⟨add_nonneg (by simpa using hM'.dotProduct_mulVec_nonneg _)
    (by simpa using hM'.dotProduct_mulVec_nonneg _), hH.im_star_dotProduct_mulVec_self x⟩

/-- **Positive semidefiniteness of a `2 × 2` hermitian matrix.** A `2 × 2` matrix with real
diagonal entries `a`, `c` and off-diagonal entries `b`, `star b` is positive semidefinite exactly
when both diagonal entries are nonnegative and `‖b‖ ^ 2 ≤ a * c`. This extends
`Matrix.posSemidef_fin_two_ofReal_iff`, whose off-diagonal entry is real, to an off-diagonal entry
in `𝕜`. -/
lemma posSemidef_fin_two_iff (a c : ℝ) (b : 𝕜) :
    (!![(a : 𝕜), b; star b, (c : 𝕜)]).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ c ∧ ‖b‖ ^ 2 ≤ a * c := by
  have hH : (!![(a : 𝕜), b; star b, (c : 𝕜)]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hc, hb⟩ ↦ ?_⟩
  · have ha := h.re_apply_self_nonneg 0
    have hc := h.re_apply_self_nonneg 1
    have hb := h.normSq_le 0 1
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, RCLike.ofReal_re]
      at ha hc hb
    exact ⟨ha, hc, by rwa [RCLike.normSq_eq_def'] at hb⟩
  · rw [hH.posSemidef_iff_trace_nonneg_and_det_nonneg, trace_fin_two, det_fin_two]
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, RCLike.star_def,
      RCLike.mul_conj]
    norm_cast
    constructor <;> nlinarith

/-- **Positive semidefiniteness through a block decomposition.** If
`M = c • ∑ i, V i * N i * (V i)ᴴ` and `(V i)ᴴ * M * V i = d • N i` for every `i`, with real
`0 ≤ c` and `0 < d`, then `M` is positive semidefinite exactly when every block `N i` is. This is
how positivity of a matrix is read off its diagonal blocks in a basis adapted to the
decomposition, the columns of the `V i` spanning the block subspaces. -/
lemma posSemidef_iff_of_eq_smul_sum_mul_mul_conjTranspose [Fintype n] {m ι : Type*} [Fintype m]
    [Fintype ι] {M : Matrix n n 𝕜} {V : ι → Matrix n m 𝕜} {N : ι → Matrix m m 𝕜} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 < d) (hM : M = c • ∑ i, V i * N i * (V i)ᴴ)
    (hN : ∀ i, (V i)ᴴ * M * V i = d • N i) :
    M.PosSemidef ↔ ∀ i, (N i).PosSemidef := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have := (h.conjTranspose_mul_mul_same (V i)).smul (inv_nonneg.2 hd.le)
    rwa [hN, smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at this
  · rw [hM]
    exact (posSemidef_sum _ fun i _ ↦ (h i).mul_mul_conjTranspose_same (V i)).smul hc

/-- For an eigenvector `x` of `M` with eigenvalue `a`, the trace of `M` with the
positive-semidefinite matrix `x xᴴ` is a positive multiple of `a`. -/
lemma exists_posSemidef_trace_mul_eq [Fintype n] {M : Matrix n n 𝕜} {a : 𝕜} {x : n → 𝕜}
    (hx : x ≠ 0) (hMx : M *ᵥ x = a • x) :
    ∃ Φ : Matrix n n 𝕜, Φ.PosSemidef ∧ ∃ r : 𝕜, 0 < r ∧ (M * Φ).trace = a * r :=
  ⟨vecMulVec x (star x), posSemidef_vecMulVec_self_star x, x ⬝ᵥ star x,
    dotProduct_self_star_pos_iff.2 hx, by
      rw [mul_vecMulVec, hMx, trace_vecMulVec, smul_dotProduct, smul_eq_mul]⟩

end RCLike

/-- **Entrywise geometric-mean bound for a real positive-semidefinite matrix.**
The square of an entry is bounded by the product of the two diagonal entries of its row and
column: the real form of the scalar Cauchy-Schwarz inequality `Matrix.PosSemidef.normSq_le`. -/
lemma PosSemidef.sq_apply_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    M i j ^ 2 ≤ M i i * M j j := by
  simpa [RCLike.normSq_apply, sq] using hM.normSq_le i j

/-- **Entrywise arithmetic-mean bound for a real positive-semidefinite matrix.**
Twice the absolute value of an entry is bounded by the sum of the two diagonal entries of its
row and column. This is the arithmetic-mean consequence (via AM-GM) of nonnegativity of the
principal `2 × 2` minor on `{i, j}`. It is the case `𝕜 = ℝ` of
`Matrix.PosSemidef.two_mul_norm_apply_le`.

Stated multiplied out, without a division, so that it applies with no field side conditions. -/
lemma PosSemidef.two_mul_abs_apply_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    2 * |M i j| ≤ M i i + M j j := by
  simpa using hM.two_mul_norm_apply_le i j

/-- **The diagonal of a positive-semidefinite matrix is dominated by its trace**, since the other
diagonal entries are nonnegative; this refines Mathlib's `Matrix.PosSemidef.trace_nonneg`. -/
lemma PosSemidef.apply_self_le_trace [Fintype n] {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {M : Matrix n n R} (hM : M.PosSemidef) (i : n) :
    M i i ≤ M.trace :=
  Finset.single_le_sum (f := fun j ↦ M j j) (fun _ _ ↦ hM.diag_nonneg) (Finset.mem_univ i)

/-- A diagonal matrix unit `single i i r` is positive semidefinite exactly when `0 ≤ r`; for
`r = 1` it is the projector onto the `i`-th basis vector, a pure state. -/
@[simp]
lemma posSemidef_single_self_iff {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [DecidableEq n] {i : n} {r : R} :
    (single i i r).PosSemidef ↔ 0 ≤ r := by
  rw [← diagonal_single, posSemidef_diagonal_iff]
  exact Pi.single_nonneg

/-- A symmetric `3 × 3` matrix with real entries, coupling only its first and last coordinates
(its `xz` block, in coordinates `x, y, z`), is positive semidefinite exactly when its diagonal
entries and the minor `p r - q²` of that block are non-negative. It is also valid when the matrix
is regarded as a matrix over any `RCLike` field. -/
lemma posSemidef_fin_three_xz_iff {𝕜 : Type*} [RCLike 𝕜] {p s r q : ℝ} :
    (!![(p : 𝕜), 0, (q : 𝕜); 0, (s : 𝕜), 0; (q : 𝕜), 0, (r : 𝕜)]).PosSemidef ↔
      0 ≤ p ∧ 0 ≤ s ∧ 0 ≤ r ∧ q ^ 2 ≤ p * r := by
  -- reorder the coordinates as `(x, z) ⊕ y`, which makes the matrix block diagonal, and apply
  -- the `2 × 2` criterion to the `xz` block
  have h : (!![(p : 𝕜), 0, (q : 𝕜); 0, (s : 𝕜), 0; (q : 𝕜), 0, (r : 𝕜)]).submatrix
      (finSumFinEquiv.trans (Equiv.swap 1 2)) (finSumFinEquiv.trans (Equiv.swap 1 2)) =
      fromBlocks !![(p : 𝕜), (q : 𝕜); (q : 𝕜), (r : 𝕜)] 0 0 (diagonal ![(s : 𝕜)]) := by
    -- evaluate both sides entrywise, computing the reindexing through `Equiv.swap_apply_def`
    ext (i | i) (j | j) <;>
      simp only [submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right] <;>
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  rw [← posSemidef_submatrix_equiv, h, posSemidef_fromBlocks_zero₁₂_zero₂₁_iff,
    posSemidef_diagonal_iff, Fin.forall_fin_one, posSemidef_fin_two_ofReal_iff,
    Matrix.cons_val_zero, RCLike.ofReal_nonneg]
  tauto

end Matrix

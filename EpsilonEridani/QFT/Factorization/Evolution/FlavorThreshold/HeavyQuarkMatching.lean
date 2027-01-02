/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.SingletDecomposition
public import EpsilonEridani.QFT.Factorization.Convolution.Functional
import TauCeti.Algebra.BigOperators.Pi

/-!
# Leading-order matching of the parton densities at a heavy-quark threshold

The densities with `n_f` and with `n_f + 1` active quark flavours are different objects, related at
the mass threshold of the heavy quark by convolution with matching kernels. At leading order, with
the matching scale equal to the quark mass, the kernels are `δ_{ab} δ(1 - z)` between the light
partons and the gluon and zero into the heavy quark: the light quark, light antiquark and gluon
densities are continuous across the threshold, and the heavy-quark and heavy-antiquark densities
vanish there. Since `δ(1 - z)` convolves to the identity, the kernels `loMatchingKernelMatrix e` act
on the densities at each momentum fraction by a matrix of zeros and ones, `loMatchingMatrix e`.

The light flavours are embedded in the flavours above the threshold by `e : Flavor ↪ Flavor'`; for
one heavy quark this is `Function.Embedding.some : Flavor ↪ Option Flavor`. The matrix extends a
vector on the species of `Flavor` by zero. It keeps the quark singlet and the gluon, so the
two-dimensional singlet system continues across the threshold with the same initial data. Its
transpose restricts a vector of coefficients to the light species and the gluon, so a linear
combination `∑ₛ wₛ fₛ` whose coefficients for these are unchanged takes the same value on both
sides. The continuity of the physical structure functions at the matching scale is not stated here,
nor is the evolution of the densities on either side.

The coupling across thresholds is treated in
`EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.Basic`. No statement here needs the
couplings on the two sides to be matched.

## Main definitions

* `loMatchingMatrix e`: the leading-order matching matrix, the extension by zero.
* `loMatchingKernelMatrix e`: the matrix of leading-order matching kernels, `δ(1 - z)` or zero.

## Main statements

* `loMatchingMatrix_mulVec`: matching is extension by zero along `Species.map e`.
* `loMatchingMatrix_mulVec_map`, `loMatchingMatrix_mulVec_eq_zero_of_notMem_range`: the light
  species and the gluon are kept, and the heavy species are set to zero.
* `vecMul_loMatchingMatrix`: the transpose restricts to the light species and the gluon.
* `singlet_loMatchingMatrix_mulVec`, `singletGluon_loMatchingMatrix_mulVec`: the quark singlet and
  the gluon are continuous across the threshold.
* `loMatchingMatrix_mul_loMatchingMatrix`: matching at two thresholds composes.
* `sum_convolve_loMatchingKernelMatrix`: convolution with the matching kernels acts by the matching
  matrix on the densities at each `x ≤ 1`.
* `sum_convolve_loMatchingKernelMatrix_map`,
  `sum_convolve_loMatchingKernelMatrix_of_notMem_range`: the matched density of a light species or
  the gluon is its density below the threshold at `x ≤ 1`, and that of a heavy species is zero.
* `sum_convolve_loMatchingKernelMatrix_trans`: matching densities by convolution at two thresholds
  is matching along the composite embedding.

## References

* J. C. Collins, F. Wilczek and A. Zee, *Low-energy manifestations of heavy particles: application
  to the neutral current*, Phys. Rev. D **18** (1978) 242.
* J. C. Collins and W.-K. Tung, *Calculating heavy quark distributions*, Nucl. Phys. B **278**
  (1986) 934.
* M. Buza, Y. Matiounine, J. Smith and W. L. van Neerven, *Charm electroproduction viewed in the
  variable-flavour number scheme*, Eur. Phys. J. C **1** (1998) 301.
-/

public section

noncomputable section

open Matrix

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Particles.Parton Particles.Parton.Species

variable {Flavor Flavor' Flavor'' : Type}

/-! ### The leading-order matching matrix -/

section Matching

variable {R : Type*} [DecidableEq Flavor'] (e : Flavor ↪ Flavor')

section Def

variable [Zero R] [One R]

/-- The leading-order matching matrix at a heavy-quark threshold, for the light flavours `Flavor`
embedded by `e` in the flavours `Flavor'` active above the threshold. Its entry in row `s` and
column `t` is one when `s` is the image `t.map e` of `t` and zero otherwise. It extends a vector on
the species of `Flavor` by zero (`loMatchingMatrix_mulVec`): the light species and the gluon are
kept, and the quarks and antiquarks of the flavours outside the range of `e`, the heavy ones, are
set to zero. -/
def loMatchingMatrix : Matrix (Species Flavor') (Species Flavor) R :=
  (1 : Matrix (Species Flavor') (Species Flavor') R).submatrix id (Species.map e)

theorem loMatchingMatrix_def :
    (loMatchingMatrix e : Matrix (Species Flavor') (Species Flavor) R) =
      (1 : Matrix (Species Flavor') (Species Flavor') R).submatrix id (Species.map e) :=
  (rfl)

@[simp]
theorem loMatchingMatrix_apply (s : Species Flavor') (t : Species Flavor) :
    (loMatchingMatrix e s t : R) = if s = t.map e then 1 else 0 := by
  simp only [loMatchingMatrix_def, submatrix_apply, id_eq, Matrix.one_apply]

/-- Matching along the identity of the flavours is the identity. -/
@[simp]
theorem loMatchingMatrix_refl [DecidableEq Flavor] :
    (loMatchingMatrix (Function.Embedding.refl Flavor) :
      Matrix (Species Flavor) (Species Flavor) R) = 1 := by
  rw [loMatchingMatrix_def, Function.Embedding.coe_refl, funext Species.map_id]
  exact submatrix_id_id 1

end Def

section NonAssocSemiring

variable [NonAssocSemiring R]

section Light

variable [Fintype Flavor]

/-- **Matching is extension by zero.** The matched vector is the extension by zero of `v` along
the species map `Species.map e`. -/
theorem loMatchingMatrix_mulVec (v : Species Flavor → R) :
    loMatchingMatrix e *ᵥ v = Function.extend (Species.map e) v 0 := by
  funext s
  simp only [(Species.map_injective e.injective).extend_zero_eq_sum_single, mulVec_apply_eq_sum,
    loMatchingMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_apply, Pi.single_apply]

/-- Matching keeps the light species and the gluon: the matched vector at the image `t.map e` of a
species `t` is the value at `t`. -/
@[simp]
theorem loMatchingMatrix_mulVec_map (v : Species Flavor → R) (t : Species Flavor) :
    (loMatchingMatrix e *ᵥ v) (t.map e) = v t := by
  rw [loMatchingMatrix_mulVec, (Species.map_injective e.injective).extend_apply]

/-- A light quark is continuous across the threshold. -/
@[simp]
theorem loMatchingMatrix_mulVec_quark (v : Species Flavor → R) (i : Flavor) :
    (loMatchingMatrix e *ᵥ v) (quark (e i)) = v (quark i) := by
  simpa using loMatchingMatrix_mulVec_map e v (quark i)

/-- A light antiquark is continuous across the threshold. -/
@[simp]
theorem loMatchingMatrix_mulVec_antiquark (v : Species Flavor → R) (i : Flavor) :
    (loMatchingMatrix e *ᵥ v) (antiquark (e i)) = v (antiquark i) := by
  simpa using loMatchingMatrix_mulVec_map e v (antiquark i)

/-- The gluon is continuous across the threshold. -/
@[simp]
theorem loMatchingMatrix_mulVec_gluon (v : Species Flavor → R) :
    (loMatchingMatrix e *ᵥ v) gluon = v gluon := by
  simpa using loMatchingMatrix_mulVec_map e v gluon

/-- **The heavy species vanish at the matching scale.** The matched vector is zero at every
species outside the image of `Species.map e`, that is at the quarks and antiquarks of the flavours
outside the range of `e` (`Species.quark_mem_range_map_iff`). -/
@[simp]
theorem loMatchingMatrix_mulVec_eq_zero_of_notMem_range (v : Species Flavor → R)
    {s : Species Flavor'} (hs : s ∉ Set.range (Species.map e)) :
    (loMatchingMatrix e *ᵥ v) s = 0 := by
  rw [loMatchingMatrix_mulVec, Function.extend_apply' _ _ _ hs, Pi.zero_apply]

end Light

section Restriction

variable [Fintype Flavor']

/-- The transpose of the matching matrix restricts a vector to the light species and the gluon. -/
@[simp]
theorem vecMul_loMatchingMatrix (w : Species Flavor' → R) :
    w ᵥ* loMatchingMatrix e = w ∘ Species.map e := by
  simpa only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id, vecMul_one,
    ← loMatchingMatrix_def] using
    submatrix_vecMul_equiv (1 : Matrix (Species Flavor') (Species Flavor') R) w
      (Equiv.refl (Species Flavor')) (Species.map e)

/-- **Matching at two thresholds composes.** Matching from `Flavor` to `Flavor'` and then from
`Flavor'` to `Flavor''` is matching along the composite embedding. -/
@[simp]
theorem loMatchingMatrix_mul_loMatchingMatrix [DecidableEq Flavor''] (e' : Flavor' ↪ Flavor'') :
    (loMatchingMatrix e' : Matrix (Species Flavor'') (Species Flavor') R) *
        (loMatchingMatrix e : Matrix (Species Flavor') (Species Flavor) R) =
      loMatchingMatrix (e.trans e') := by
  have hmap : Species.map e' ∘ Species.map e = Species.map (e.trans e') :=
    funext fun t => by rw [Function.comp_apply, Species.map_map, Function.Embedding.coe_trans]
  -- Multiplying by the first matching on the right selects the columns of the light species.
  simpa only [loMatchingMatrix_def, Equiv.coe_refl, Equiv.refl_symm, Function.id_comp,
    submatrix_submatrix, hmap] using
    mul_submatrix_one (Equiv.refl (Species Flavor')) (Species.map e)
      (loMatchingMatrix e' : Matrix (Species Flavor'') (Species Flavor') R)

end Restriction

end NonAssocSemiring

section Singlet

variable [CommSemiring R] [Fintype Flavor] [Fintype Flavor']

/-- The quark singlet is continuous across the threshold. -/
@[simp]
theorem singlet_loMatchingMatrix_mulVec (v : Species Flavor → R) :
    singlet (loMatchingMatrix e *ᵥ v) = singlet v := by
  rw [← singletVector_dotProduct, ← singletVector_dotProduct, loMatchingMatrix_mulVec,
    dotProduct_extend_zero (Species.map_injective e.injective)]
  exact congrArg (· ⬝ᵥ v) (funext (singletVector_map e))

/-- The singlet-gluon pair is continuous across the threshold. -/
@[simp]
theorem singletGluon_loMatchingMatrix_mulVec (v : Species Flavor → R) :
    singletGluon (loMatchingMatrix e *ᵥ v) = singletGluon v := by
  simp [singletGluon_apply]

/-- The matched vector is non-singlet exactly when the vector below the threshold is. -/
theorem loMatchingMatrix_mulVec_mem_nonSingletSector_iff {v : Species Flavor → R} :
    loMatchingMatrix e *ᵥ v ∈ nonSingletSector ↔ v ∈ nonSingletSector := by
  simp only [mem_nonSingletSector, singlet_loMatchingMatrix_mulVec, loMatchingMatrix_mulVec_gluon]

end Singlet

end Matching

/-! ### The matching kernels -/

section Kernel

open CoefficientFunctional

variable [DecidableEq Flavor'] (e : Flavor ↪ Flavor')

/-- The leading-order matching kernels at a heavy-quark threshold: `δ(1 - z)` from each light
species and the gluon to its image under `Species.map e`, and zero into the heavy species. The
density of the species `s` above the threshold is
`∑ t, convolve (loMatchingKernelMatrix e s t) (f t)`, for the densities `f` below it. -/
def loMatchingKernelMatrix : Matrix (Species Flavor') (Species Flavor) CoefficientFunctional :=
  (loMatchingMatrix e).map deltaAtOne

/-- The matrix of matching kernels is the matching matrix with `δ(1 - z)` in place of one. -/
theorem loMatchingKernelMatrix_def :
    loMatchingKernelMatrix e = (loMatchingMatrix e).map deltaAtOne :=
  (rfl)

/-- The entries of the matrix of matching kernels. -/
@[simp]
theorem loMatchingKernelMatrix_apply (s : Species Flavor') (t : Species Flavor) :
    loMatchingKernelMatrix e s t = if s = t.map e then deltaAtOne 1 else 0 := by
  rw [loMatchingKernelMatrix_def, Matrix.map_apply, loMatchingMatrix_apply, apply_ite deltaAtOne,
    deltaAtOne_zero]

-- The evaluations of a matched density below are `simp↓` lemmas: they have to fire before `simp`
-- visits the summands, where `loMatchingKernelMatrix_apply` rewrites the kernels.

variable [Fintype Flavor]

/-- **Matching by convolution is the matching matrix at each momentum fraction.** For `x ≤ 1`, the
convolution of the matching kernels with the densities `f` below the threshold is
`loMatchingMatrix e` applied to the vector of the values of `f` at `x`. -/
@[simp↓]
theorem sum_convolve_loMatchingKernelMatrix (f : Species Flavor → ℝ → ℝ) (s : Species Flavor')
    {x : ℝ} (hx : x ≤ 1) :
    ∑ t, convolve (loMatchingKernelMatrix e s t) (f t) x =
      (loMatchingMatrix e *ᵥ fun t => f t x) s := by
  simpa only [loMatchingKernelMatrix_def, Matrix.map_apply] using
    sum_convolve_deltaAtOne (loMatchingMatrix e) f s hx

/-- The matched densities vanish above `x = 1`. -/
@[simp↓]
theorem sum_convolve_loMatchingKernelMatrix_of_one_lt (f : Species Flavor → ℝ → ℝ)
    (s : Species Flavor') {x : ℝ} (hx : 1 < x) :
    ∑ t, convolve (loMatchingKernelMatrix e s t) (f t) x = 0 := by
  simpa only [loMatchingKernelMatrix_def, Matrix.map_apply] using
    sum_convolve_deltaAtOne_of_one_lt (loMatchingMatrix e) f s hx

/-- **The light densities and the gluon density are continuous across the threshold.** For `x ≤ 1`,
the matched density of the image `t.map e` of a species `t` is the density of `t`. -/
theorem sum_convolve_loMatchingKernelMatrix_map (f : Species Flavor → ℝ → ℝ) (t : Species Flavor)
    {x : ℝ} (hx : x ≤ 1) :
    ∑ u, convolve (loMatchingKernelMatrix e (t.map e) u) (f u) x = f t x := by
  rw [sum_convolve_loMatchingKernelMatrix e f _ hx, loMatchingMatrix_mulVec_map]

/-- **The matched density of a heavy species vanishes** at every `x`, for a species outside the
image of `Species.map e`. -/
@[simp↓]
theorem sum_convolve_loMatchingKernelMatrix_of_notMem_range (f : Species Flavor → ℝ → ℝ)
    {s : Species Flavor'} (hs : s ∉ Set.range (Species.map e)) (x : ℝ) :
    ∑ t, convolve (loMatchingKernelMatrix e s t) (f t) x = 0 := by
  have hst (t : Species Flavor) : s ≠ t.map e := fun h => hs ⟨t, h.symm⟩
  simp only [loMatchingKernelMatrix_apply, hst, ↓reduceIte, convolve_zero, Finset.sum_const_zero]

/-- **Matching densities at two thresholds composes.** Matching the densities `f` by convolution
along `e` and the result along `e'` is matching `f` along the composite embedding, at every `x`. -/
theorem sum_convolve_loMatchingKernelMatrix_trans [Fintype Flavor'] [DecidableEq Flavor'']
    (e' : Flavor' ↪ Flavor'') (f : Species Flavor → ℝ → ℝ) (s : Species Flavor'') (x : ℝ) :
    ∑ u, convolve (loMatchingKernelMatrix e' s u)
        (fun y => ∑ t, convolve (loMatchingKernelMatrix e u t) (f t) y) x =
      ∑ t, convolve (loMatchingKernelMatrix (e.trans e') s t) (f t) x := by
  rcases le_or_gt x 1 with hx | hx
  · simp only [sum_convolve_loMatchingKernelMatrix _ _ _ hx, mulVec_mulVec,
      loMatchingMatrix_mul_loMatchingMatrix]
  · simp only [sum_convolve_loMatchingKernelMatrix_of_one_lt _ _ _ hx]

end Kernel

end Evolution
end Factorization
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.SingletDecomposition
public import EpsilonEridani.QFT.Factorization.Convolution.Matrix
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace
import TauCeti.Algebra.BigOperators.Pi

/-!
# Leading-order matching of the parton densities at a heavy-quark threshold

The parton densities are defined for a fixed set of active quark flavours. Crossing the mass
threshold of a heavy quark adds a flavour, and the densities with `n_f` and with `n_f + 1` active
flavours are different objects, related at the matching scale by convolution with matching
kernels. At leading order, with the matching scale equal to the quark mass, the kernels are
`δ_{ab} δ(1 - z)` between the light partons and the gluon and zero into the heavy quark: the light
quark, light antiquark and gluon densities are continuous across the threshold, and the
heavy-quark and heavy-antiquark densities vanish there. Since `δ(1 - z)` convolves to the identity
(`CoefficientFunctional.convolve_deltaAtOne`) and has every Mellin moment equal to one, this
matching acts on the densities at each momentum fraction, and on their Mellin transforms at each
index, by one and the same matrix of zeros and ones. The kernels are `loMatchingKernelMatrix e`, and
the two actions are `convolveKernelMatrix_loMatchingKernelMatrix` and
`mellinDis_convolveKernelMatrix_loMatchingKernelMatrix`. The second is an identity between values of
`mellinDis`, which is defined at every index and is zero where the integral diverges. The copied
entries are convergent moments exactly where the transforms of the densities below the threshold
converge (`mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff`), and the heavy
entries converge everywhere.

The light flavours are embedded in the flavours above the threshold by an embedding
`e : Flavor ↪ Flavor'`; for one heavy quark this is
`Function.Embedding.some : Flavor ↪ Option Flavor`, and an embedding missing several flavours
matches several heavy quarks at once. The leading-order matching matrix `loMatchingMatrix e` extends
a vector on the species of `Flavor` by zero to the species of `Flavor'` (`loMatchingMatrix_mulVec`).
It keeps the quark singlet and the gluon, so the two-dimensional singlet system continues across the
threshold with the same initial data, and a matched vector is non-singlet exactly when the original
is. Its transpose restricts a vector of coefficients to the light species and the gluon
(`vecMul_loMatchingMatrix`), so a linear combination `∑ₛ wₛ fₛ` whose coefficients for the light
quarks, the light antiquarks and the gluon are all unchanged takes the same value on both sides of
the threshold. No structure function is formalised here: the continuity of the physical structure
functions at the matching scale is not stated in this file. Matching at two thresholds composes
(`loMatchingMatrix_trans`).

The evolution of the moments across a threshold, for any matching matrix, is
`thresholdMomentEvolution` in `EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.Moments`;
at leading order the matching matrix is `loMatchingMatrix e`. There a linear functional `w` of the
moments below the threshold and one `w'` above it, each a left null vector of the
anomalous-dimension matrix of its own system, take the same value on matched solutions when
`w' ᵥ* M = w`. At leading order this last condition says that `w` and `w'` agree on every species
below the threshold, the gluon included. It holds for the constant weights one,
`1 ᵥ* loMatchingMatrix e = 1` by `vecMul_loMatchingMatrix`, so by
`IsMomentSolutionOn.sum_eq_sum_of_eq_mulVec` the total moment is conserved across the threshold when
the anomalous-dimension matrices on both sides have vanishing column sums. At the momentum index
this hypothesis is the momentum sum rule of the splitting kernels. That index has two names: the
Mellin transforms of the kernels, and so the leading-order anomalous dimensions, are evaluated at
`N = 2`, while `momentVector` and `DglapMomentSystem` count powers of `x` and take the index `n = 1`
(`momentumMomentIndex`) for the same moment. For leading-order QCD the hypothesis is
`one_vecMul_flavorBlindMatrix_two_eq_zero`, applied on each side of the threshold with that side's
own QCD parameters `c`, whose number of flavours `c.nF` has to be the number of active flavours
there: the cardinality of `Flavor` below and that of `Flavor'` above. For an arbitrary moment system
it has to be assumed.

The results on evolution across the threshold take the moments as solutions within a set of log
scales on each side, the matching scale included. For densities that solve the DGLAP equation on
one side only, `IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector` in
`EpsilonEridani.QFT.Factorization.Evolution.Generator` supplies this, and
`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_momentVector_loKernelMatrix` is the case of the
leading-order kernels. The same names with `mellinDis` in place of `momentVector` are the forms at a
complex Mellin index, whose matching condition is `mellinDis_eq_loMatchingMatrix_mulVec`.

The couplings below and above the threshold are those with `n_f` and with `n_f + 1` active flavours,
which at leading order are matched continuously
(`EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.Basic`); none of the statements here
needs that.

The heavy-quark moment vanishes at the matching scale
(`loMatchingMatrix_mulVec_eq_zero_of_notMem_range`). The derivatives there are taken within
the set `T'` of log scales on which the system above the threshold is solved, so they are one-sided
when `T'` starts at `τm`. The derivative of the moment of any species is `a' τm / (2π)` times the
columns of the anomalous-dimension matrix for the light species and the gluon, applied to the light
moments (`IsMomentSolutionOn.hasDerivWithinAt_apply_of_eq_loMatchingMatrix_mulVec`). With a
flavour-blind anomalous-dimension matrix, as at leading order, the heavy quark's derivative is
`a' τm / (2π)` times the quark-from-gluon entry `qg` times the gluon moment `v gluon`
(`IsMomentSolutionOn.hasDerivWithinAt_apply_of_notMem_range`): gluon splitting is the only
contribution to it. When this derivative is nonzero, the heavy-quark moment is nonzero at every
scale of `T'` other than `τm` that is close enough to `τm`
(`IsMomentSolutionOn.eventually_apply_ne_zero_of_notMem_range`). If `T'` contains an interval to the
right of `τm`, these include the scales immediately above the threshold.

## Main definitions

* `loMatchingMatrix e`: the leading-order matching matrix, the extension by zero from the species
  of `Flavor` to the species of `Flavor'`.
* `loMatchingKernelMatrix e`: the matrix of leading-order matching kernels, `δ(1 - z)` or zero.

## Main statements

* `loMatchingMatrix_mulVec`: matching is extension by zero along `Species.map e`.
* `loMatchingMatrix_mulVec_map`, `loMatchingMatrix_mulVec_eq_zero_of_notMem_range`: the light
  species and the gluon are kept, and the heavy species are set to zero.
* `vecMul_loMatchingMatrix`: the transpose restricts to the light species and the gluon.
* `singlet_loMatchingMatrix_mulVec`, `singletGluon_loMatchingMatrix_mulVec`: the quark singlet and
  the gluon are continuous across the threshold.
* `loMatchingMatrix_trans`: matching at two thresholds is matching along the composite embedding.
* `convolveKernelMatrix_loMatchingKernelMatrix`,
  `mellinDis_convolveKernelMatrix_loMatchingKernelMatrix`, `mellinDis_eq_loMatchingMatrix_mulVec`,
  `momentVector_eq_loMatchingMatrix_mulVec`: convolution with the matching kernels acts on the
  densities at each `x ≤ 1`, and on the values of the totalized Mellin transform and of
  `momentVector`, by the matching matrix. Whether those values are convergent moments is the subject
  of the next two statements.
* `mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff`,
  `mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_of_notMem_range`: convergence
  of the Mellin transforms of the matched densities.
* `IsMomentSolutionOn.hasDerivWithinAt_apply_of_eq_loMatchingMatrix_mulVec`,
  `IsMomentSolution.hasDerivAt_apply_of_eq_loMatchingMatrix_mulVec`: the derivative of a moment
  at the matching scale involves only the columns of the anomalous-dimension matrix for the light
  species and the gluon.
* `IsMomentSolutionOn.hasDerivWithinAt_apply_of_notMem_range`,
  `IsMomentSolution.hasDerivAt_apply_of_notMem_range`: with a flavour-blind
  anomalous-dimension matrix, gluon splitting is the only contribution to the derivative of the
  heavy-quark moment at the matching scale.
* `IsMomentSolutionOn.eventually_apply_ne_zero_of_notMem_range`: when that derivative is nonzero,
  the heavy-quark moment is nonzero at the scales of `T'` other than `τm` close enough to `τm`.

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

open Matrix MeasureTheory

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
column `t` is one when `s` is the image `t.map e` of `t` and zero otherwise. Since `e` is
injective, it extends a vector on the species of `Flavor` by zero to the species of `Flavor'`
(`loMatchingMatrix_mulVec`): the light quarks and antiquarks and the gluon are kept, and the
quarks and antiquarks of the flavours outside the range of `e`, the heavy ones, are set to
zero. -/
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
species outside the image of `Species.map e`. For a quark or an antiquark of flavour `h` this means
that `h` is outside the range of `e` (`Species.quark_mem_range_map_iff`,
`Species.antiquark_mem_range_map_iff`). -/
@[simp]
theorem loMatchingMatrix_mulVec_eq_zero_of_notMem_range (v : Species Flavor → R)
    {s : Species Flavor'} (hs : s ∉ Set.range (Species.map e)) :
    (loMatchingMatrix e *ᵥ v) s = 0 := by
  rw [loMatchingMatrix_mulVec, Function.extend_apply' _ _ _ hs, Pi.zero_apply]

end Light

section Restriction

variable [Fintype Flavor']

/-- The transpose of the matching matrix restricts a vector on the species of `Flavor'` to the
light quarks, the light antiquarks and the gluon. -/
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
theorem loMatchingMatrix_trans [DecidableEq Flavor''] (e' : Flavor' ↪ Flavor'') :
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
  congr 1
  funext t
  exact singletVector_map e t

/-- The singlet-gluon pair is continuous across the threshold, so the two-dimensional singlet
system continues with the same initial data. -/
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
species and the gluon to its image under `Species.map e`, and zero otherwise, in particular into the
heavy quarks and antiquarks. The densities above the threshold are the convolutions
`convolveKernelMatrix (loMatchingKernelMatrix e) f` of the densities `f` below it. -/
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

variable [Fintype Flavor]

/-- **Matching by convolution is the matching matrix at each momentum fraction.** For `x ≤ 1`, the
convolution of the matching kernels with the densities `f` below the threshold is
`loMatchingMatrix e` applied to the vector of the values of `f` at `x`. -/
@[simp]
theorem convolveKernelMatrix_loMatchingKernelMatrix (f : Species Flavor → ℝ → ℝ)
    (s : Species Flavor') {x : ℝ} (hx : x ≤ 1) :
    convolveKernelMatrix (loMatchingKernelMatrix e) f s x =
      (loMatchingMatrix e *ᵥ fun t => f t x) s := by
  rw [loMatchingKernelMatrix_def, convolveKernelMatrix_map_deltaAtOne _ f s hx]

/-- The matched densities vanish above `x = 1`. -/
@[simp]
theorem convolveKernelMatrix_loMatchingKernelMatrix_of_one_lt (f : Species Flavor → ℝ → ℝ)
    (s : Species Flavor') {x : ℝ} (hx : 1 < x) :
    convolveKernelMatrix (loMatchingKernelMatrix e) f s x = 0 := by
  rw [loMatchingKernelMatrix_def, convolveKernelMatrix_map_deltaAtOne_of_one_lt _ f s hx]

/-- On `(0, 1]` the matched density of a species agrees with the entry of the matching matrix
applied to the densities below the threshold. -/
private theorem convolveKernelMatrix_loMatchingKernelMatrix_ae_eq (f : Species Flavor → ℝ → ℝ)
    (s : Species Flavor') :
    convolveKernelMatrix (loMatchingKernelMatrix e) f s =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun x => (loMatchingMatrix e *ᵥ fun t => f t x) s :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
    convolveKernelMatrix_loMatchingKernelMatrix e f s hx.2

/-- The Mellin transform of the matched density of a light species or the gluon converges exactly
where that of its density below the threshold does. -/
@[simp]
theorem mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff
    {f : Species Flavor → ℝ → ℝ} {N : ℂ} {t : Species Flavor} :
    Convolution.MellinDisConvergent
        (convolveKernelMatrix (loMatchingKernelMatrix e) f (t.map e)) N ↔
      Convolution.MellinDisConvergent (f t) N := by
  rw [Convolution.mellinDisConvergent_congr_ae
    (convolveKernelMatrix_loMatchingKernelMatrix_ae_eq e f (t.map e))]
  simp only [loMatchingMatrix_mulVec_map]

/-- The Mellin transform of the matched density of a light quark converges exactly where that of its
density below the threshold does. -/
@[simp]
theorem mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_quark_iff
    {f : Species Flavor → ℝ → ℝ} {N : ℂ} {i : Flavor} :
    Convolution.MellinDisConvergent
        (convolveKernelMatrix (loMatchingKernelMatrix e) f (quark (e i))) N ↔
      Convolution.MellinDisConvergent (f (quark i)) N := by
  simpa using mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff e
    (f := f) (N := N) (t := quark i)

/-- The Mellin transform of the matched density of a light antiquark converges exactly where that of
its density below the threshold does. -/
@[simp]
theorem mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_antiquark_iff
    {f : Species Flavor → ℝ → ℝ} {N : ℂ} {i : Flavor} :
    Convolution.MellinDisConvergent
        (convolveKernelMatrix (loMatchingKernelMatrix e) f (antiquark (e i))) N ↔
      Convolution.MellinDisConvergent (f (antiquark i)) N := by
  simpa using mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff e
    (f := f) (N := N) (t := antiquark i)

/-- The Mellin transform of the matched gluon density converges exactly where that of the gluon
density below the threshold does. -/
@[simp]
theorem mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_gluon_iff
    {f : Species Flavor → ℝ → ℝ} {N : ℂ} :
    Convolution.MellinDisConvergent
        (convolveKernelMatrix (loMatchingKernelMatrix e) f gluon) N ↔
      Convolution.MellinDisConvergent (f gluon) N := by
  simpa using mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff e
    (f := f) (N := N) (t := gluon)

/-- The Mellin transform of the matched density of a heavy species, which is zero on `(0, 1]`,
converges at every index. -/
@[simp]
theorem mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_of_notMem_range
    (f : Species Flavor → ℝ → ℝ) (N : ℂ) {s : Species Flavor'}
    (hs : s ∉ Set.range (Species.map e)) :
    Convolution.MellinDisConvergent (convolveKernelMatrix (loMatchingKernelMatrix e) f s) N := by
  rw [Convolution.mellinDisConvergent_congr_ae
    (convolveKernelMatrix_loMatchingKernelMatrix_ae_eq e f s)]
  simpa only [loMatchingMatrix_mulVec_eq_zero_of_notMem_range e _ hs] using
    Convolution.mellinDisConvergent_zero N

/-- **The Mellin transform turns the matching kernels into the matching matrix.** At every complex
index `N` the values of `mellinDis` on the matched densities are `loMatchingMatrix e` applied to its
values on the densities below the threshold. This is an identity for the totalized transform, which
is zero where the integral diverges, so it needs no convergence hypothesis. The copied entries are
convergent moments only where the corresponding density below the threshold has one
(`mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff`). -/
@[simp]
theorem mellinDis_convolveKernelMatrix_loMatchingKernelMatrix (f : Species Flavor → ℝ → ℝ) (N : ℂ)
    (s : Species Flavor') :
    Convolution.mellinDis (convolveKernelMatrix (loMatchingKernelMatrix e) f s) N =
      (loMatchingMatrix e *ᵥ fun t => Convolution.mellinDis (f t) N) s := by
  rw [Convolution.mellinDis_congr_ae (convolveKernelMatrix_loMatchingKernelMatrix_ae_eq e f s)]
  by_cases hs : s ∈ Set.range (Species.map e)
  · obtain ⟨t, rfl⟩ := hs
    simp only [loMatchingMatrix_mulVec_map]
  · simp only [loMatchingMatrix_mulVec_eq_zero_of_notMem_range e _ hs, Convolution.mellinDis_zero]

/-- **The Mellin transforms of matched densities.** If the densities `g` above the threshold agree
almost everywhere on `(0, 1]` with the convolutions of the matching kernels with the densities `f`
below it, then at every complex index `N` the vector of the transforms of `g` is
`loMatchingMatrix e` applied to that of `f`. With the transforms at `N` of densities that solve the
evolution equation on each side of the threshold
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolutionOn_mellinDis`), this is the matching condition of
the results on evolution across the threshold. The equality is between totalized values, as in
`mellinDis_convolveKernelMatrix_loMatchingKernelMatrix`. -/
theorem mellinDis_eq_loMatchingMatrix_mulVec {f : Species Flavor → ℝ → ℝ}
    {g : Species Flavor' → ℝ → ℝ}
    (h : ∀ s, g s =ᵐ[volume.restrict (Set.Ioc 0 1)]
      convolveKernelMatrix (loMatchingKernelMatrix e) f s) (N : ℂ) :
    (fun s => Convolution.mellinDis (g s) N) =
      loMatchingMatrix e *ᵥ fun t => Convolution.mellinDis (f t) N :=
  funext fun s => by
    rw [Convolution.mellinDis_congr_ae (h s), mellinDis_convolveKernelMatrix_loMatchingKernelMatrix]

/-- **The moments of matched densities.** If at the log scale `τ` the densities `g` above the
threshold agree almost everywhere on `(0, 1]` with the convolutions of the matching kernels with the
densities `f` below it, then `momentVector g n τ` is `loMatchingMatrix e` applied to
`momentVector f n τ`. This is `mellinDis_eq_loMatchingMatrix_mulVec` at `N = n + 1`. The index `n`
counts powers of `x`, so it is the Mellin index `N = n + 1`. The equality is between totalized
values: the integral defining `momentVector` is zero where it diverges, and the copied entries are
convergent moments exactly where those of `f` are
(`mellinDisConvergent_convolveKernelMatrix_loMatchingKernelMatrix_map_iff`). -/
theorem momentVector_eq_loMatchingMatrix_mulVec {f : Particles.Parton.PDF.Pdf (Species Flavor)}
    {g : Particles.Parton.PDF.Pdf (Species Flavor')} {τ : ℝ}
    (h : ∀ s, (fun x => g s x (Real.exp τ)) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      convolveKernelMatrix (loMatchingKernelMatrix e) (fun t x => f t x (Real.exp τ)) s) (n : ℕ) :
    momentVector g n τ = loMatchingMatrix e *ᵥ momentVector f n τ := by
  simpa only [momentVector_eq_mellinDis] using mellinDis_eq_loMatchingMatrix_mulVec e h (n + 1)

end Kernel

/-! ### The heavy-quark moment at the threshold -/

section Generation

variable [Fintype Flavor] [Fintype Flavor'] [DecidableEq Flavor']
  {S' : DglapMomentSystem (Species Flavor')} {e : Flavor ↪ Flavor'} {N : ℂ}
  {G : ℝ → Species Flavor' → ℂ} {qq qg gq gg : ℂ} {τm : ℝ} {v : Species Flavor → ℂ}
  {γ' : Matrix (Species Flavor') (Species Flavor') ℂ} {a' : ℝ → ℝ} {T' : Set ℝ}

/-- **The derivative at the matching scale, within a set of log scales.** Let `G` solve the system
with matrix `γ'` and coupling `a'` on a set `T'` of log scales containing `τm`, and take at `τm` the
matched value of a vector `v` on the light species. Within `T'` the derivative at `τm` of the moment
of any species `s` is `a' τm / (2π)` times `∑ₜ γ' s (t.map e) * v t`: only the columns of `γ'`
belonging to the light species and the gluon contribute. For an interval `T'` starting at `τm` this
is the right derivative at the threshold, and nothing is assumed below it. -/
theorem IsMomentSolutionOn.hasDerivWithinAt_apply_of_eq_loMatchingMatrix_mulVec
    (hG : IsMomentSolutionOn γ' a' T' G) (hτm : τm ∈ T') (hm : G τm = loMatchingMatrix e *ᵥ v)
    (s : Species Flavor') :
    HasDerivWithinAt (fun τ => G τ s) (((a' τm / (2 * Real.pi) : ℝ) : ℂ) *
      ∑ t, γ' s (t.map e) * v t) T' τm := by
  have hd := hG.hasDerivWithinAt_apply hτm s
  rw [hm, loMatchingMatrix_mulVec, mulVec_extend_zero (Species.map_injective e.injective),
    mulVec_apply_eq_sum] at hd
  simpa only [submatrix_apply, id_eq] using hd

/-- **Gluon splitting is the only contribution to the heavy species at the threshold.** Let `G`
solve on a set `T'` of log scales containing `τm` a system whose matrix is flavour-blind, as at
leading order, and take at `τm` the matched value of a vector `v` on the light species. Within `T'`
the derivative at `τm` of the moment of a heavy species, one outside the range of `Species.map e`,
is `a' τm / (2π)` times `qg`, the quark-from-gluon entry, times the gluon moment. -/
theorem IsMomentSolutionOn.hasDerivWithinAt_apply_of_notMem_range
    (hG : IsMomentSolutionOn (flavorBlindMatrix qq qg gq gg) a' T' G) (hτm : τm ∈ T')
    (hm : G τm = loMatchingMatrix e *ᵥ v) {s : Species Flavor'}
    (hs : s ∉ Set.range (Species.map e)) :
    HasDerivWithinAt (fun τ => G τ s) (((a' τm / (2 * Real.pi) : ℝ) : ℂ) * (qg * v gluon))
      T' τm := by
  have hd := hG.hasDerivWithinAt_apply hτm s
  rw [hm] at hd
  cases s with
  | gluon => exact absurd (Species.gluon_mem_range_map e) hs
  | quark | antiquark =>
    simpa only [flavorBlindMatrix_mulVec_quark, flavorBlindMatrix_mulVec_antiquark,
      loMatchingMatrix_mulVec_eq_zero_of_notMem_range e v hs, loMatchingMatrix_mulVec_gluon,
      mul_zero, zero_add] using hd

/-- **When the heavy species appear.** In the situation of
`IsMomentSolutionOn.hasDerivWithinAt_apply_of_notMem_range`, if the coupling at the matching scale,
the quark-from-gluon entry `qg` and the gluon moment are all nonzero, then the moment of a heavy
species, which vanishes at `τm`, is nonzero at every other log scale of `T'` close enough to
`τm`. -/
theorem IsMomentSolutionOn.eventually_apply_ne_zero_of_notMem_range
    (hG : IsMomentSolutionOn (flavorBlindMatrix qq qg gq gg) a' T' G) (hτm : τm ∈ T')
    (hm : G τm = loMatchingMatrix e *ᵥ v) {s : Species Flavor'}
    (hs : s ∉ Set.range (Species.map e)) (ha : a' τm ≠ 0) (hqg : qg ≠ 0) (hv : v gluon ≠ 0) :
    ∀ᶠ τ in nhdsWithin τm (T' \ {τm}), G τ s ≠ 0 :=
  (hG.hasDerivWithinAt_apply_of_notMem_range hτm hm hs).eventually_ne
    (mul_ne_zero (by exact_mod_cast div_ne_zero ha (by positivity)) (mul_ne_zero hqg hv))

/-- **The derivative at the matching scale.** Let `G` solve the moment-space system `S'` and take
at the log-scale `τm` the matched value of a vector `v` on the light species. At `τm` the
derivative of the moment of any species `s` is the coupling `α_s / (2π)` times
`∑ₜ γ(N) s (t.map e) * v t`: only the columns of `γ(N)` belonging to the light species and the
gluon contribute. -/
theorem IsMomentSolution.hasDerivAt_apply_of_eq_loMatchingMatrix_mulVec
    (hG : IsMomentSolution S' N G) (hm : G τm = loMatchingMatrix e *ᵥ v) (s : Species Flavor') :
    HasDerivAt (fun τ => G τ s) (((S'.alphaSLogScale τm / (2 * Real.pi) : ℝ) : ℂ) *
      ∑ t, S'.gamma N s (t.map e) * v t) τm :=
  hasDerivWithinAt_univ.1 <| (isMomentSolution_iff_isMomentSolutionOn.1
    hG).hasDerivWithinAt_apply_of_eq_loMatchingMatrix_mulVec (Set.mem_univ τm) hm s

/-- **The derivative of the heavy species at the threshold.** Let `G` solve a moment-space system
whose anomalous-dimension matrix at `N` is flavour-blind, as at leading order, and take at the
log-scale `τm` the matched value of a vector `v` on the light species. The derivative at `τm` of the
moment of a heavy species, one outside the range of `Species.map e`, is the coupling `α_s / (2π)`
times `qg`, the quark-from-gluon entry, times the gluon moment: gluon splitting is the only
contribution to it. That the moment itself vanishes at `τm` is
`loMatchingMatrix_mulVec_eq_zero_of_notMem_range`. -/
theorem IsMomentSolution.hasDerivAt_apply_of_notMem_range (hG : IsMomentSolution S' N G)
    (hγ : S'.gamma N = flavorBlindMatrix qq qg gq gg) (hm : G τm = loMatchingMatrix e *ᵥ v)
    {s : Species Flavor'} (hs : s ∉ Set.range (Species.map e)) :
    HasDerivAt (fun τ => G τ s)
      (((S'.alphaSLogScale τm / (2 * Real.pi) : ℝ) : ℂ) * (qg * v gluon)) τm := by
  have h := isMomentSolution_iff_isMomentSolutionOn.1 hG
  rw [hγ] at h
  exact hasDerivWithinAt_univ.1 (h.hasDerivWithinAt_apply_of_notMem_range (Set.mem_univ τm) hm hs)

end Generation

end Evolution
end Factorization
end QFT
end EpsilonEridani

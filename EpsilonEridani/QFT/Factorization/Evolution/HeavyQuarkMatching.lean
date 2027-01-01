/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.Moments
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import Mathlib.Analysis.Calculus.Deriv.Prod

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
the two actions are `dglapGenerator_loMatchingKernelMatrix` and
`mellinDis_dglapGenerator_loMatchingKernelMatrix`. The second is an identity between values of
`mellinDis`, which is defined at every index and is zero where the integral diverges. The copied
entries are convergent moments exactly where the transforms of the densities below the threshold
converge (`mellinDisConvergent_dglapGenerator_loMatchingKernelMatrix_map_iff`), and the heavy
entries converge everywhere.

The light flavours are embedded in the flavours above the threshold by an embedding
`e : Flavor ↪ Flavor'`; for one heavy quark this is `Function.Embedding.some : Flavor ↪ Option
Flavor`, and an embedding missing several flavours matches several heavy quarks at once. The
leading-order matching matrix `loMatchingMatrix e` extends a vector on the species of `Flavor` by
zero to the species of `Flavor'` (`loMatchingMatrix_mulVec`). It keeps the quark singlet and the
gluon, so the two-dimensional singlet system continues across the threshold with the same initial
data, and maps non-singlet vectors to non-singlet vectors. Its transpose restricts a vector of
coefficients to the light species (`vecMul_loMatchingMatrix`), so a linear combination `∑ₛ wₛ fₛ`
whose coefficients for the light species are unchanged takes the same value on both sides of the
threshold. No structure function is formalised here: the continuity of the physical structure
functions at the matching scale is not stated in this file. Matching at two thresholds composes
(`loMatchingMatrix_trans`).

The evolution of the moments across a threshold, for any matching matrix, is
`thresholdMomentEvolution` in `EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold.Moments`;
at leading order the matching matrix is `loMatchingMatrix e`. There a linear functional `w` of the
moments below the threshold and one `w'` above it, each a left null vector of the
anomalous-dimension matrix of its own system, take the same value on matched solutions when
`w' ᵥ* M = w`. At leading order this last condition says that `w` and `w'` agree on the light
species. It holds for the constant weights one, so the total moment is conserved across the
threshold when the anomalous-dimension matrices on both sides have vanishing column sums
(`IsMomentSolutionOn.sum_eq_sum_of_eq_loMatchingMatrix_mulVec`). At the momentum index this
hypothesis is the momentum sum rule of the splitting kernels. It is established for leading-order
QCD (`one_vecMul_flavorBlindMatrix_two_eq_zero`), and has to be assumed for an arbitrary moment
system. The couplings below and above the
threshold are those with `n_f` and with `n_f + 1` active flavours, which at leading order are
matched continuously (`EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold`); none of the
statements here needs that.

The heavy-quark moment vanishes at the matching scale
(`loMatchingMatrix_mulVec_quark_eq_zero_of_notMem_range`). The derivatives there are taken within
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
* `vecMul_loMatchingMatrix`: the transpose restricts to the light species.
* `singlet_loMatchingMatrix_mulVec`, `singletGluon_loMatchingMatrix_mulVec`: the quark singlet and
  the gluon are continuous across the threshold.
* `loMatchingMatrix_trans`: matching at two thresholds is matching along the composite embedding.
* `dglapGenerator_loMatchingKernelMatrix`, `mellinDis_dglapGenerator_loMatchingKernelMatrix`,
  `momentVector_eq_loMatchingMatrix_mulVec`: convolution with the matching kernels acts on the
  densities, and on their moments, by the matching matrix.
* `mellinDisConvergent_dglapGenerator_loMatchingKernelMatrix_map_iff`,
  `mellinDisConvergent_dglapGenerator_loMatchingKernelMatrix_of_notMem_range`: convergence of the
  Mellin transforms of the matched densities.
* `IsMomentSolutionOn.sum_eq_sum_of_eq_loMatchingMatrix_mulVec`,
  `IsMomentSolution.sum_eq_sum_of_eq_loMatchingMatrix_mulVec`: the total moment is conserved across
  the threshold when the anomalous-dimension matrices on both sides have vanishing column sums.
* `IsMomentSolutionOn.hasDerivWithinAt_apply_of_eq_loMatchingMatrix_mulVec`,
  `IsMomentSolution.hasDerivAt_apply_of_eq_loMatchingMatrix_mulVec`: the derivative of a moment
  at the matching scale involves only the columns of the anomalous-dimension matrix for the light
  species and the gluon.
* `IsMomentSolutionOn.hasDerivWithinAt_apply_of_notMem_range`,
  `IsMomentSolution.hasDerivAt_apply_of_notMem_range` (and the quark and antiquark forms): with a
  flavour-blind anomalous-dimension matrix, gluon splitting is the only contribution to the
  derivative of the heavy-quark moment at the matching scale.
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

/-- **Matching at two thresholds composes.** Matching from `Flavor` to `Flavor'` and then from
`Flavor'` to `Flavor''` is matching along the composite embedding. -/
@[simp]
theorem loMatchingMatrix_trans [Fintype Flavor'] [DecidableEq Flavor''] (e' : Flavor' ↪ Flavor'') :
    (loMatchingMatrix e' : Matrix (Species Flavor'') (Species Flavor') R) *
        (loMatchingMatrix e : Matrix (Species Flavor') (Species Flavor) R) =
      loMatchingMatrix (e.trans e') := by
  rw [loMatchingMatrix_def e, ← Equiv.coe_refl, mul_submatrix_one, loMatchingMatrix_def,
    loMatchingMatrix_def, submatrix_submatrix]
  congr 1
  funext t
  exact Species.map_map e e' t

section Light

variable [Fintype Flavor]

/-- **Matching is extension by zero.** The matched vector is the extension by zero of `v` along
the species map `Species.map e`. -/
theorem loMatchingMatrix_mulVec (v : Species Flavor → R) :
    loMatchingMatrix e *ᵥ v = Function.extend (Species.map e) v 0 := by
  have he := Species.map_injective e.injective
  funext s
  simp only [mulVec_apply_eq_sum, loMatchingMatrix_apply, ite_mul, one_mul, zero_mul]
  -- Row `s` has one contributing term when `s` is the image of a light species, and none otherwise.
  by_cases hs : ∃ t, Species.map e t = s
  · obtain ⟨t, rfl⟩ := hs
    rw [he.extend_apply, Finset.sum_eq_single t (fun u _ hu => ite_eq_right (he.ne hu.symm))
      (fun h => absurd (Finset.mem_univ t) h)]
    exact ite_eq_left rfl
  · rw [Function.extend_apply' _ _ _ hs, Pi.zero_apply]
    exact Finset.sum_eq_zero fun t _ => ite_eq_right fun h => hs ⟨t, h.symm⟩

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
species outside the image of `Species.map e`. -/
@[simp]
theorem loMatchingMatrix_mulVec_eq_zero_of_notMem_range (v : Species Flavor → R)
    {s : Species Flavor'} (hs : s ∉ Set.range (Species.map e)) :
    (loMatchingMatrix e *ᵥ v) s = 0 := by
  rw [loMatchingMatrix_mulVec, Function.extend_apply' _ _ _ hs, Pi.zero_apply]

/-- The heavy quark vanishes at the matching scale. -/
theorem loMatchingMatrix_mulVec_quark_eq_zero_of_notMem_range (v : Species Flavor → R) {h : Flavor'}
    (hh : h ∉ Set.range e) : (loMatchingMatrix e *ᵥ v) (quark h) = 0 :=
  loMatchingMatrix_mulVec_eq_zero_of_notMem_range e v (mt Species.quark_mem_range_map_iff.1 hh)

/-- The heavy antiquark vanishes at the matching scale. -/
theorem loMatchingMatrix_mulVec_antiquark_eq_zero_of_notMem_range (v : Species Flavor → R)
    {h : Flavor'} (hh : h ∉ Set.range e) : (loMatchingMatrix e *ᵥ v) (antiquark h) = 0 :=
  loMatchingMatrix_mulVec_eq_zero_of_notMem_range e v (mt Species.antiquark_mem_range_map_iff.1 hh)

end Light

section Restriction

variable [Fintype Flavor']

/-- The transpose of the matching matrix restricts a vector on the species of `Flavor'` to the
light species. -/
@[simp]
theorem vecMul_loMatchingMatrix (w : Species Flavor' → R) :
    w ᵥ* loMatchingMatrix e = w ∘ Species.map e := by
  rw [loMatchingMatrix_def, ← Equiv.coe_refl, submatrix_vecMul_equiv, vecMul_one, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_id]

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

/-- Matching maps non-singlet vectors to non-singlet vectors. -/
theorem loMatchingMatrix_mulVec_mem_nonSingletSector {v : Species Flavor → R}
    (hv : v ∈ nonSingletSector) : loMatchingMatrix e *ᵥ v ∈ nonSingletSector := by
  rw [mem_nonSingletSector] at hv ⊢
  simpa using hv

end Singlet

end Matching

/-! ### The matching kernels -/

section Kernel

open CoefficientFunctional

variable [DecidableEq Flavor'] (e : Flavor ↪ Flavor')

/-- The leading-order matching kernels at a heavy-quark threshold: `δ(1 - z)` from each light
species and the gluon to its image under `Species.map e`, and zero otherwise, in particular into the
heavy quarks and antiquarks. The densities above the threshold are the convolutions
`dglapGenerator (loMatchingKernelMatrix e) f` of the densities `f` below it. -/
def loMatchingKernelMatrix : Matrix (Species Flavor') (Species Flavor) CoefficientFunctional :=
  (loMatchingMatrix e).map deltaAtOne

/-- The entries of the matrix of matching kernels. -/
theorem loMatchingKernelMatrix_apply (s : Species Flavor') (t : Species Flavor) :
    loMatchingKernelMatrix e s t = if s = t.map e then deltaAtOne 1 else 0 := by
  rw [loMatchingKernelMatrix, Matrix.map_apply, loMatchingMatrix_apply, apply_ite deltaAtOne,
    deltaAtOne_zero]

variable [Fintype Flavor]

/-- **Matching by convolution is the matching matrix at each momentum fraction.** For `x ≤ 1`, the
convolution of the matching kernels with the densities `f` below the threshold is
`loMatchingMatrix e` applied to the vector of the values of `f` at `x`. -/
theorem dglapGenerator_loMatchingKernelMatrix (f : Species Flavor → ℝ → ℝ) (s : Species Flavor')
    {x : ℝ} (hx : x ≤ 1) :
    dglapGenerator (loMatchingKernelMatrix e) f s x = (loMatchingMatrix e *ᵥ fun t => f t x) s := by
  simp only [dglapGenerator_apply, loMatchingKernelMatrix, Matrix.map_apply,
    convolve_deltaAtOne _ _ hx, mulVec, dotProduct]

/-- On `(0, 1]` the matched density of a species agrees with the entry of the matching matrix
applied to the densities below the threshold. -/
private theorem dglapGenerator_loMatchingKernelMatrix_ae_eq (f : Species Flavor → ℝ → ℝ)
    (s : Species Flavor') :
    dglapGenerator (loMatchingKernelMatrix e) f s =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun x => (loMatchingMatrix e *ᵥ fun t => f t x) s :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
    dglapGenerator_loMatchingKernelMatrix e f s hx.2

/-- The Mellin transform of the matched density of a light species or the gluon converges exactly
where that of its density below the threshold does. -/
@[simp]
theorem mellinDisConvergent_dglapGenerator_loMatchingKernelMatrix_map_iff
    {f : Species Flavor → ℝ → ℝ} {N : ℂ} {t : Species Flavor} :
    Convolution.MellinDisConvergent (dglapGenerator (loMatchingKernelMatrix e) f (t.map e)) N ↔
      Convolution.MellinDisConvergent (f t) N := by
  rw [Convolution.mellinDisConvergent_congr_ae
    (dglapGenerator_loMatchingKernelMatrix_ae_eq e f (t.map e))]
  simp only [loMatchingMatrix_mulVec_map]

/-- The Mellin transform of the matched density of a heavy species, which is zero on `(0, 1]`,
converges at every index. -/
theorem mellinDisConvergent_dglapGenerator_loMatchingKernelMatrix_of_notMem_range
    (f : Species Flavor → ℝ → ℝ) (N : ℂ) {s : Species Flavor'}
    (hs : s ∉ Set.range (Species.map e)) :
    Convolution.MellinDisConvergent (dglapGenerator (loMatchingKernelMatrix e) f s) N := by
  rw [Convolution.mellinDisConvergent_congr_ae (dglapGenerator_loMatchingKernelMatrix_ae_eq e f s)]
  simpa only [loMatchingMatrix_mulVec_eq_zero_of_notMem_range e _ hs] using
    Convolution.mellinDisConvergent_zero N

/-- **The Mellin transform turns the matching kernels into the matching matrix.** At every complex
index `N` the values of `mellinDis` on the matched densities are `loMatchingMatrix e` applied to its
values on the densities below the threshold. This is an identity for the totalized transform, which
is zero where the integral diverges, so it needs no convergence hypothesis. The copied entries are
convergent moments only where the corresponding density below the threshold has one
(`mellinDisConvergent_dglapGenerator_loMatchingKernelMatrix_map_iff`). -/
theorem mellinDis_dglapGenerator_loMatchingKernelMatrix (f : Species Flavor → ℝ → ℝ) (N : ℂ)
    (s : Species Flavor') :
    Convolution.mellinDis (dglapGenerator (loMatchingKernelMatrix e) f s) N =
      (loMatchingMatrix e *ᵥ fun t => Convolution.mellinDis (f t) N) s := by
  rw [Convolution.mellinDis_congr_ae (dglapGenerator_loMatchingKernelMatrix_ae_eq e f s)]
  by_cases hs : s ∈ Set.range (Species.map e)
  · obtain ⟨t, rfl⟩ := hs
    simp only [loMatchingMatrix_mulVec_map]
  · simp only [loMatchingMatrix_mulVec_eq_zero_of_notMem_range e _ hs, Convolution.mellinDis_zero]

/-- **The moments of matched densities.** If at the log scale `τ` the densities `g` above the
threshold agree almost everywhere on `(0, 1]` with the convolutions of the matching kernels with the
densities `f` below it, then the vector of `n`-th moments of `g` at `τ` is `loMatchingMatrix e`
applied to that of `f`. This is the matching condition on moments in the results on evolution across
the threshold. -/
theorem momentVector_eq_loMatchingMatrix_mulVec {f : Particles.Parton.PDF.Pdf (Species Flavor)}
    {g : Particles.Parton.PDF.Pdf (Species Flavor')} {τ : ℝ}
    (h : ∀ s, (fun x => g s x (Real.exp τ)) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      dglapGenerator (loMatchingKernelMatrix e) (fun t x => f t x (Real.exp τ)) s) (n : ℕ) :
    momentVector g n τ = loMatchingMatrix e *ᵥ momentVector f n τ := by
  have hf : momentVector f n τ =
      fun t => Convolution.mellinDis (fun x => f t x (Real.exp τ)) ((n : ℂ) + 1) :=
    funext fun t => by rw [momentVector_apply, Convolution.mellinDis_eq_mellinMoment]
  funext s
  rw [momentVector_apply, ← Convolution.mellinDis_eq_mellinMoment,
    Convolution.mellinDis_congr_ae (h s), mellinDis_dglapGenerator_loMatchingKernelMatrix, hf]

end Kernel

/-! ### The sum rule across a heavy-quark threshold -/

section LeadingOrder

variable [Fintype Flavor] [Fintype Flavor'] [DecidableEq Flavor']
  {S : DglapMomentSystem (Species Flavor)} {S' : DglapMomentSystem (Species Flavor')}
  {e : Flavor ↪ Flavor'} {N : ℂ}

/-- **The sum rule across a heavy-quark threshold.** Let a solution `G` above the threshold be
matched at leading order at `τm` to a solution `F` below it. If the anomalous-dimension matrices of
`S` and `S'` both have vanishing column sums at `N`, the total moment of `G` equals the total moment
of `F`. At the momentum index the column-sum condition is the momentum sum rule of the splitting
kernels, a hypothesis on both systems; leading-order QCD satisfies it
(`one_vecMul_flavorBlindMatrix_two_eq_zero`). -/
theorem IsMomentSolution.sum_eq_sum_of_eq_loMatchingMatrix_mulVec {F : ℝ → Species Flavor → ℂ}
    {G : ℝ → Species Flavor' → ℂ} (hF : IsMomentSolution S N F) (hG : IsMomentSolution S' N G)
    {τm : ℝ} (hm : G τm = loMatchingMatrix e *ᵥ F τm) (hcol : ∀ j, ∑ i, S.gamma N i j = 0)
    (hcol' : ∀ j, ∑ i, S'.gamma N i j = 0) (τ₀ τ : ℝ) :
    ∑ s, G τ s = ∑ t, F τ₀ t :=
  hF.sum_eq_sum_of_eq_mulVec hG hm hcol hcol'
    (by simp only [vecMul_loMatchingMatrix, Pi.one_comp]) τ₀ τ

/-- **The sum rule across a heavy-quark threshold on intervals.** Let `F` solve the system with
matrix `γ` on an interval `T` of log scales and `G` the system with `γ'` on an interval `T'`, both
containing the matching scale `τm`, where `G τm = loMatchingMatrix e *ᵥ F τm`. If `γ` and `γ'` both
have vanishing column sums, the total moment of `G` at any scale in `T'` equals that of `F` at any
scale in `T`. At the momentum index the column-sum condition is the momentum sum rule of the
splitting kernels, a hypothesis on both systems; leading-order QCD satisfies it
(`one_vecMul_flavorBlindMatrix_two_eq_zero`). -/
theorem IsMomentSolutionOn.sum_eq_sum_of_eq_loMatchingMatrix_mulVec
    {γ : Matrix (Species Flavor) (Species Flavor) ℂ}
    {γ' : Matrix (Species Flavor') (Species Flavor') ℂ} {a a' : ℝ → ℝ} {T T' : Set ℝ}
    {F : ℝ → Species Flavor → ℂ} {G : ℝ → Species Flavor' → ℂ}
    (hF : IsMomentSolutionOn γ a T F) (hG : IsMomentSolutionOn γ' a' T' G) (hT : T.OrdConnected)
    (hT' : T'.OrdConnected) {τm : ℝ} (hτm : τm ∈ T) (hτm' : τm ∈ T')
    (hm : G τm = loMatchingMatrix e *ᵥ F τm) (hcol : ∀ j, ∑ i, γ i j = 0)
    (hcol' : ∀ j, ∑ i, γ' i j = 0) {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T') :
    ∑ s, G τ s = ∑ t, F τ₀ t :=
  hF.sum_eq_sum_of_eq_mulVec hG hT hT' hτm hτm' hm hcol hcol'
    (by simp only [vecMul_loMatchingMatrix, Pi.one_comp]) hτ₀ hτ

end LeadingOrder

/-! ### The heavy-quark moment at the threshold -/

section Generation

variable [Fintype Flavor] [Fintype Flavor'] [DecidableEq Flavor']
  {S' : DglapMomentSystem (Species Flavor')} {e : Flavor ↪ Flavor'} {N : ℂ}
  {G : ℝ → Species Flavor' → ℂ} {qq qg gq gg : ℂ} {τm : ℝ} {v : Species Flavor → ℂ} {h : Flavor'}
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
  have hd := hasDerivWithinAt_pi.1 (isMomentSolutionOn_iff.1 hG τm hτm) s
  rw [hm, loMatchingMatrix_mulVec, mulVec_extend_zero (Species.map_injective e.injective)] at hd
  simpa only [Pi.smul_apply, smul_eq_mul, mulVec_apply_eq_sum, submatrix_apply, id_eq] using hd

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
  have hd := hasDerivWithinAt_pi.1 (isMomentSolutionOn_iff.1 hG τm hτm) s
  rw [hm] at hd
  cases s
  case gluon => exact absurd ⟨gluon, Species.map_gluon _⟩ hs
  all_goals
    simpa [-Matrix.mulVec_mulVec, loMatchingMatrix_mulVec_eq_zero_of_notMem_range e v hs] using hd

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

/-- **The derivative of the heavy quark at the threshold.** With a flavour-blind anomalous-dimension
matrix, the derivative at the matching scale of the moment of a heavy quark is the coupling
`α_s / (2π)` times `qg` times the gluon moment. That the moment itself vanishes at `τm` is
`loMatchingMatrix_mulVec_quark_eq_zero_of_notMem_range`. -/
theorem IsMomentSolution.hasDerivAt_apply_quark_of_notMem_range (hG : IsMomentSolution S' N G)
    (hγ : S'.gamma N = flavorBlindMatrix qq qg gq gg) (hm : G τm = loMatchingMatrix e *ᵥ v)
    (hh : h ∉ Set.range e) :
    HasDerivAt (fun τ => G τ (quark h))
      (((S'.alphaSLogScale τm / (2 * Real.pi) : ℝ) : ℂ) * (qg * v gluon)) τm :=
  hG.hasDerivAt_apply_of_notMem_range hγ hm (mt Species.quark_mem_range_map_iff.1 hh)

/-- The moment of a heavy antiquark has at the threshold the same derivative as that of the heavy
quark. That the moment itself vanishes at `τm` is
`loMatchingMatrix_mulVec_antiquark_eq_zero_of_notMem_range`. -/
theorem IsMomentSolution.hasDerivAt_apply_antiquark_of_notMem_range
    (hG : IsMomentSolution S' N G) (hγ : S'.gamma N = flavorBlindMatrix qq qg gq gg)
    (hm : G τm = loMatchingMatrix e *ᵥ v) (hh : h ∉ Set.range e) :
    HasDerivAt (fun τ => G τ (antiquark h))
      (((S'.alphaSLogScale τm / (2 * Real.pi) : ℝ) : ℂ) * (qg * v gluon)) τm :=
  hG.hasDerivAt_apply_of_notMem_range hγ hm (mt Species.antiquark_mem_range_map_iff.1 hh)

end Generation

end Evolution
end Factorization
end QFT
end EpsilonEridani

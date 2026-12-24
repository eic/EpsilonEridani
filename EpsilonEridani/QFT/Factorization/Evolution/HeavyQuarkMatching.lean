/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.SingletDecomposition
public import EpsilonEridani.QFT.Factorization.Evolution.MomentSpace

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
matching acts on the densities at each momentum fraction, and on their moments at each Mellin
index, by one and the same matrix of zeros and ones.

The light flavours are embedded in the flavours above the threshold by a map
`e : Flavor → Flavor'`; for one heavy quark this is `some : Flavor → Option Flavor`, and an
embedding missing several flavours matches several heavy quarks at once. The leading-order
matching matrix `loMatchingMatrix e` extends a vector on the species of `Flavor` by zero to the
species of `Flavor'`. It keeps the quark singlet and the gluon, so the two-dimensional singlet
system continues across the threshold with the same initial data, and maps non-singlet vectors to
non-singlet vectors. Its transpose restricts a vector of coefficients to the light species, so a
linear observable `∑ₛ wₛ fₛ` whose coefficients for the light species are unchanged takes the same
value on both sides of the threshold (`dotProduct_loMatchingMatrix_mulVec`). This is the
leading-order case of the principle that fixes the matching conditions, the continuity of the
physical structure functions at the matching scale. Matching at two thresholds composes
(`loMatchingMatrix_mul`).

In moment space the evolution across a threshold at the log-scale `τm` is
`thresholdMomentEvolution S S' e N τ₀ τm τ`: evolve with the `n_f`-flavour system `S` from `τ₀`
to `τm`, match, and evolve with the `n_f + 1`-flavour system `S'` from `τm` to `τ`. The couplings
of `S` and `S'` are the couplings with `n_f` and with `n_f + 1` active flavours, which at leading
order are matched continuously (`EpsilonEridani.QFT.Factorization.Evolution.FlavorThreshold`);
none of the statements here needs that. Every solution of the `n_f + 1`-flavour system whose value
at `τm` is the matched value of a solution of the `n_f`-flavour system is this composite flow
applied to the initial moments (`IsMomentSolution.eq_thresholdMomentEvolution_mulVec`). A
conserved linear functional of the moments below the threshold continues to one above it when the
two agree on the light species, so the momentum sum rule holds across the threshold
(`IsMomentSolution.sum_eq_sum_of_eq_loMatchingMatrix_mulVec`). The heavy-quark density, zero at
the matching scale, does not stay zero: with a flavour-blind leading-order anomalous-dimension
matrix, it is generated from the gluon at the rate `a γ_qg M[g]`
(`IsMomentSolution.hasDerivAt_apply_quark_of_notMem_range`).

## Main definitions

* `loMatchingMatrix e`: the leading-order matching matrix, the extension by zero from the species
  of `Flavor` to the species of `Flavor'`.
* `thresholdMomentEvolution S S' e N τ₀ τm τ`: the moment-space evolution across a threshold at
  `τm`.

## Main statements

* `loMatchingMatrix_mulVec_map`, `loMatchingMatrix_mulVec_of_notMem_range`: the light species and
  the gluon are kept, and the heavy species are set to zero.
* `vecMul_loMatchingMatrix`, `dotProduct_loMatchingMatrix_mulVec`: the transpose restricts to the
  light species, and linear observables with unchanged light coefficients are continuous.
* `singlet_loMatchingMatrix_mulVec`, `singletGluon_loMatchingMatrix_mulVec`: the quark singlet and
  the gluon are continuous across the threshold.
* `loMatchingMatrix_mul`: matching at two thresholds is matching along the composite embedding.
* `IsMomentSolution.eq_thresholdMomentEvolution_mulVec` and
  `isMomentSolution_thresholdMomentEvolution_mulVec`: the composite flow is the unique continuation
  of a moment-space solution across the threshold.
* `vecMul_thresholdMomentEvolution_of_vecMul_eq_zero`,
  `IsMomentSolution.sum_eq_sum_of_eq_loMatchingMatrix_mulVec`: conserved functionals, the momentum
  sum rule among them, are conserved across the threshold.
* `IsMomentSolution.hasDerivAt_apply_quark_of_notMem_range` (and the antiquark form): the
  heavy-quark moment starts at zero and is generated from the gluon.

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

variable {R : Type*} [CommSemiring R] [DecidableEq Flavor'] (e : Flavor → Flavor')

/-- The leading-order matching matrix at a heavy-quark threshold, for the light flavours `Flavor`
embedded by `e` in the flavours `Flavor'` active above the threshold. Its entry in row `s` and
column `t` is one when `s` is the image `t.map e` of `t` and zero otherwise, so it extends a
vector on the species of `Flavor` by zero to the species of `Flavor'`: the light quarks and
antiquarks and the gluon are kept, and the quarks and antiquarks of the flavours outside the range
of `e`, the heavy ones, are set to zero. -/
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
theorem loMatchingMatrix_id [DecidableEq Flavor] :
    (loMatchingMatrix (id : Flavor → Flavor) : Matrix (Species Flavor) (Species Flavor) R) = 1 := by
  ext s t
  simp [Matrix.one_apply]

/-- **Matching at two thresholds composes.** Matching from `Flavor` to `Flavor'` and then from
`Flavor'` to `Flavor''` is matching along the composite embedding. -/
theorem loMatchingMatrix_mul [Fintype Flavor'] [DecidableEq Flavor''] (e' : Flavor' → Flavor'') :
    (loMatchingMatrix e' : Matrix (Species Flavor'') (Species Flavor') R) *
        (loMatchingMatrix e : Matrix (Species Flavor') (Species Flavor) R) =
      loMatchingMatrix (e' ∘ e) := by
  ext s t
  simp [Matrix.mul_apply]

section Light

variable [Fintype Flavor]

/-- Matching keeps the light species and the gluon: the matched vector at the image `t.map e` of a
species `t` is the value at `t`. -/
theorem loMatchingMatrix_mulVec_map (he : Function.Injective e) (v : Species Flavor → R)
    (t : Species Flavor) : (loMatchingMatrix e *ᵥ v) (t.map e) = v t := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.sum_eq_single t (fun u _ hu => ?_) (by simp)).trans (by simp)
  simp [(Species.map_injective he).ne hu.symm]

/-- A light quark is continuous across the threshold. -/
theorem loMatchingMatrix_mulVec_quark (he : Function.Injective e) (v : Species Flavor → R)
    (i : Flavor) : (loMatchingMatrix e *ᵥ v) (quark (e i)) = v (quark i) := by
  simpa using loMatchingMatrix_mulVec_map e he v (quark i)

/-- A light antiquark is continuous across the threshold. -/
theorem loMatchingMatrix_mulVec_antiquark (he : Function.Injective e) (v : Species Flavor → R)
    (i : Flavor) : (loMatchingMatrix e *ᵥ v) (antiquark (e i)) = v (antiquark i) := by
  simpa using loMatchingMatrix_mulVec_map e he v (antiquark i)

/-- The gluon is continuous across the threshold. -/
@[simp]
theorem loMatchingMatrix_mulVec_gluon (v : Species Flavor → R) :
    (loMatchingMatrix e *ᵥ v) gluon = v gluon := by
  simp [mulVec, dotProduct, Species.sum_univ]

/-- **The heavy species vanish at the matching scale.** The matched vector is zero at every
species outside the image of `Species.map e`. -/
theorem loMatchingMatrix_mulVec_of_notMem_range (v : Species Flavor → R) {s : Species Flavor'}
    (hs : s ∉ Set.range (Species.map e)) : (loMatchingMatrix e *ᵥ v) s = 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hst : s ≠ t.map e := fun h => hs ⟨t, h.symm⟩
  simp [hst]

/-- The heavy quark vanishes at the matching scale. -/
theorem loMatchingMatrix_mulVec_quark_of_notMem_range (v : Species Flavor → R) {h : Flavor'}
    (hh : h ∉ Set.range e) : (loMatchingMatrix e *ᵥ v) (quark h) = 0 :=
  loMatchingMatrix_mulVec_of_notMem_range e v fun ⟨t, ht⟩ => by cases t <;> simp_all

/-- The heavy antiquark vanishes at the matching scale. -/
theorem loMatchingMatrix_mulVec_antiquark_of_notMem_range (v : Species Flavor → R)
    {h : Flavor'} (hh : h ∉ Set.range e) : (loMatchingMatrix e *ᵥ v) (antiquark h) = 0 :=
  loMatchingMatrix_mulVec_of_notMem_range e v fun ⟨t, ht⟩ => by cases t <;> simp_all

end Light

section Observable

variable [Fintype Flavor']

/-- The transpose of the matching matrix restricts a vector on the species of `Flavor'` to the
light species. -/
@[simp]
theorem vecMul_loMatchingMatrix (w : Species Flavor' → R) :
    w ᵥ* loMatchingMatrix e = w ∘ Species.map e := by
  ext t
  simp [vecMul, dotProduct]

/-- Matching preserves column sums: every column of the matching matrix sums to one. -/
@[simp]
theorem one_vecMul_loMatchingMatrix : (1 : Species Flavor' → R) ᵥ* loMatchingMatrix e = 1 := by
  rw [vecMul_loMatchingMatrix, Pi.one_comp]

variable [Fintype Flavor]

/-- **Continuity of linear observables at leading order.** A linear observable `∑ₛ wₛ fₛ` of the
`Flavor'` species, evaluated on the matched vector, equals the observable of the `Flavor` species
with the same coefficients for the light species, `w ∘ Species.map e`. For the leading-order
structure functions, whose coefficients are the squared quark charges, this is their continuity at
the matching scale. -/
theorem dotProduct_loMatchingMatrix_mulVec (w : Species Flavor' → R) (v : Species Flavor → R) :
    w ⬝ᵥ (loMatchingMatrix e *ᵥ v) = (w ∘ Species.map e) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_loMatchingMatrix]

/-- The quark singlet is continuous across the threshold. -/
@[simp]
theorem singlet_loMatchingMatrix_mulVec (v : Species Flavor → R) :
    singlet (loMatchingMatrix e *ᵥ v) = singlet v := by
  rw [← singletVector_dotProduct, ← singletVector_dotProduct, dotProduct_loMatchingMatrix_mulVec]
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

end Observable

end Matching

/-! ### Moment-space evolution across a threshold -/

section Threshold

variable [Fintype Flavor] [DecidableEq Flavor] [Fintype Flavor'] [DecidableEq Flavor']
  (S : DglapMomentSystem (Species Flavor)) (S' : DglapMomentSystem (Species Flavor'))
  (e : Flavor → Flavor') (N : ℂ)

/-- The moment-space evolution across a heavy-quark threshold at the log-scale `τm`, at Mellin
index `N`: evolution from `τ₀` to `τm` with the system `S` of the light flavours, leading-order
matching along `e`, and evolution from `τm` to `τ` with the system `S'` of the flavours active
above the threshold. -/
def thresholdMomentEvolution (τ₀ τm τ : ℝ) : Matrix (Species Flavor') (Species Flavor) ℂ :=
  momentEvolution S' N τm τ * (loMatchingMatrix e : Matrix _ _ ℂ) * momentEvolution S N τ₀ τm

theorem thresholdMomentEvolution_def (τ₀ τm τ : ℝ) :
    thresholdMomentEvolution S S' e N τ₀ τm τ =
      momentEvolution S' N τm τ * (loMatchingMatrix e : Matrix _ _ ℂ) * momentEvolution S N τ₀ τm :=
  (rfl)

/-- At the matching scale the evolution across the threshold is the matched evolution below it. -/
@[simp]
theorem thresholdMomentEvolution_self (τ₀ τm : ℝ) :
    thresholdMomentEvolution S S' e N τ₀ τm τm =
      (loMatchingMatrix e : Matrix _ _ ℂ) * momentEvolution S N τ₀ τm := by
  rw [thresholdMomentEvolution_def, momentEvolution_self, Matrix.one_mul]

/-- The cocycle law above the threshold: evolving across the threshold to `τ₁` and then with `S'`
from `τ₁` to `τ₂` is evolving across the threshold to `τ₂`. -/
theorem momentEvolution_mul_thresholdMomentEvolution (τ₀ τm τ₁ τ₂ : ℝ) :
    momentEvolution S' N τ₁ τ₂ * thresholdMomentEvolution S S' e N τ₀ τm τ₁ =
      thresholdMomentEvolution S S' e N τ₀ τm τ₂ := by
  rw [thresholdMomentEvolution_def, thresholdMomentEvolution_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, momentEvolution_mul_adjacent]

/-- The cocycle law below the threshold: evolving with `S` from `τ₀` to `τ₁` and then across the
threshold from `τ₁` is evolving across the threshold from `τ₀`. -/
theorem thresholdMomentEvolution_mul_momentEvolution (τ₀ τ₁ τm τ : ℝ) :
    thresholdMomentEvolution S S' e N τ₁ τm τ * momentEvolution S N τ₀ τ₁ =
      thresholdMomentEvolution S S' e N τ₀ τm τ := by
  rw [thresholdMomentEvolution_def, thresholdMomentEvolution_def, Matrix.mul_assoc,
    momentEvolution_mul_adjacent]

/-- The evolution across the threshold applied to initial moments solves the moment-space system
of the flavours active above the threshold. -/
theorem isMomentSolution_thresholdMomentEvolution_mulVec (τ₀ τm : ℝ) (F₀ : Species Flavor → ℂ) :
    IsMomentSolution S' N fun τ => thresholdMomentEvolution S S' e N τ₀ τm τ *ᵥ F₀ := by
  simpa only [thresholdMomentEvolution_def, ← Matrix.mulVec_mulVec] using
    isMomentSolution_momentEvolution_mulVec S' N τm
      (loMatchingMatrix e *ᵥ (momentEvolution S N τ₀ τm *ᵥ F₀))

variable {S S' e N}

/-- **Uniqueness of the evolution across a threshold.** If `F` solves the system `S` of the light
flavours and `G` solves the system `S'` of the flavours active above the threshold, with the
leading-order matching condition `G τm = loMatchingMatrix e *ᵥ F τm` at the log-scale `τm`, then
`G` is the evolution across the threshold applied to the value of `F` at any reference scale. -/
theorem IsMomentSolution.eq_thresholdMomentEvolution_mulVec {F : ℝ → Species Flavor → ℂ}
    {G : ℝ → Species Flavor' → ℂ} (hF : IsMomentSolution S N F) (hG : IsMomentSolution S' N G)
    {τm : ℝ} (hm : G τm = loMatchingMatrix e *ᵥ F τm) (τ₀ τ : ℝ) :
    G τ = thresholdMomentEvolution S S' e N τ₀ τm τ *ᵥ F τ₀ := by
  rw [hG.eq_momentEvolution_mulVec τm τ, hm, hF.eq_momentEvolution_mulVec τ₀ τm,
    thresholdMomentEvolution_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Conserved functionals continue across a threshold.** If `w` and `w'` are left null vectors
of the anomalous-dimension matrices of `S` and `S'` at `N`, and `w'` restricts to `w` on the light
species, then `w'` composed with the evolution across the threshold is `w`. -/
theorem vecMul_thresholdMomentEvolution_of_vecMul_eq_zero {w : Species Flavor → ℂ}
    {w' : Species Flavor' → ℂ} (hw : w ᵥ* S.gamma N = 0) (hw' : w' ᵥ* S'.gamma N = 0)
    (hww' : w' ∘ Species.map e = w) (τ₀ τm τ : ℝ) :
    w' ᵥ* thresholdMomentEvolution S S' e N τ₀ τm τ = w := by
  rw [thresholdMomentEvolution_def, ← vecMul_vecMul, ← vecMul_vecMul,
    vecMul_momentEvolution_of_vecMul_eq_zero S' N hw', vecMul_loMatchingMatrix, hww',
    vecMul_momentEvolution_of_vecMul_eq_zero S N hw]

omit [DecidableEq Flavor] in
/-- **Conserved functionals of solutions across a threshold.** Under the hypotheses of
`vecMul_thresholdMomentEvolution_of_vecMul_eq_zero`, for solutions `F` of `S` and `G` of `S'`
matched at `τm`, the value of `w'` on `G` at any scale equals the value of `w` on `F` at any
scale. -/
theorem IsMomentSolution.dotProduct_eq_dotProduct_of_eq_loMatchingMatrix_mulVec
    {F : ℝ → Species Flavor → ℂ} {G : ℝ → Species Flavor' → ℂ} (hF : IsMomentSolution S N F)
    (hG : IsMomentSolution S' N G) {τm : ℝ} (hm : G τm = loMatchingMatrix e *ᵥ F τm)
    {w : Species Flavor → ℂ} {w' : Species Flavor' → ℂ} (hw : w ᵥ* S.gamma N = 0)
    (hw' : w' ᵥ* S'.gamma N = 0) (hww' : w' ∘ Species.map e = w) (τ₀ τ : ℝ) :
    w' ⬝ᵥ G τ = w ⬝ᵥ F τ₀ := by
  classical
  rw [hF.eq_thresholdMomentEvolution_mulVec hG hm τ₀ τ, dotProduct_mulVec,
    vecMul_thresholdMomentEvolution_of_vecMul_eq_zero hw hw' hww']

omit [DecidableEq Flavor] in
/-- **The sum rule across a threshold.** If the anomalous-dimension matrices of `S` and `S'` both
have vanishing column sums at `N`, as they do at the momentum index, then the total moment of a
solution `G` above the threshold, matched at `τm` to a solution `F` below it, equals the total
moment of `F`: the momentum sum rule holds across the threshold. -/
theorem IsMomentSolution.sum_eq_sum_of_eq_loMatchingMatrix_mulVec {F : ℝ → Species Flavor → ℂ}
    {G : ℝ → Species Flavor' → ℂ} (hF : IsMomentSolution S N F) (hG : IsMomentSolution S' N G)
    {τm : ℝ} (hm : G τm = loMatchingMatrix e *ᵥ F τm) (hcol : ∀ j, ∑ i, S.gamma N i j = 0)
    (hcol' : ∀ j, ∑ i, S'.gamma N i j = 0) (τ₀ τ : ℝ) :
    ∑ s, G τ s = ∑ t, F τ₀ t := by
  classical
  have hw : (1 : Species Flavor → ℂ) ᵥ* S.gamma N = 0 :=
    funext fun j => by simpa [vecMul, dotProduct] using hcol j
  have hw' : (1 : Species Flavor' → ℂ) ᵥ* S'.gamma N = 0 :=
    funext fun j => by simpa [vecMul, dotProduct] using hcol' j
  simpa [one_dotProduct] using
    hF.dotProduct_eq_dotProduct_of_eq_loMatchingMatrix_mulVec hG hm hw hw' (Pi.one_comp _) τ₀ τ

end Threshold

/-! ### Generation of the heavy quark above the threshold -/

section Generation

variable [Fintype Flavor] [Fintype Flavor'] [DecidableEq Flavor']
  {S' : DglapMomentSystem (Species Flavor')} {e : Flavor → Flavor'} {N : ℂ}
  {G : ℝ → Species Flavor' → ℂ} {qq qg gq gg : ℂ} {τm : ℝ} {v : Species Flavor → ℂ} {h : Flavor'}

/-- **The heavy quark is generated from the gluon.** Let `G` solve a moment-space system whose
anomalous-dimension matrix at `N` is flavour-blind, as at leading order, and take at the log-scale
`τm` the matched value of a vector `v` on the light species. The moment of a heavy quark is zero at
`τm`, and its derivative there is the coupling `α_s / (2π)` times `qg`, the quark-from-gluon entry,
times the gluon moment: above the threshold the heavy-quark density is produced by gluon
splitting. -/
theorem IsMomentSolution.hasDerivAt_apply_quark_of_notMem_range (hG : IsMomentSolution S' N G)
    (hγ : S'.gamma N = flavorBlindMatrix qq qg gq gg) (hm : G τm = loMatchingMatrix e *ᵥ v)
    (hh : h ∉ Set.range e) :
    HasDerivAt (fun τ => G τ (quark h))
      (((S'.alphaSLogScale τm / (2 * Real.pi) : ℝ) : ℂ) * (qg * v gluon)) τm := by
  have hd := hG (quark h) τm
  rwa [momentRhs_eq_smul_mulVec, hγ, hm, Pi.smul_apply, flavorBlindMatrix_mulVec_quark,
    loMatchingMatrix_mulVec_quark_of_notMem_range e v hh, loMatchingMatrix_mulVec_gluon, mul_zero,
    zero_add, smul_eq_mul] at hd

/-- The heavy antiquark is generated from the gluon at the same rate as the heavy quark. -/
theorem IsMomentSolution.hasDerivAt_apply_antiquark_of_notMem_range
    (hG : IsMomentSolution S' N G) (hγ : S'.gamma N = flavorBlindMatrix qq qg gq gg)
    (hm : G τm = loMatchingMatrix e *ᵥ v) (hh : h ∉ Set.range e) :
    HasDerivAt (fun τ => G τ (antiquark h))
      (((S'.alphaSLogScale τm / (2 * Real.pi) : ℝ) : ℂ) * (qg * v gluon)) τm := by
  have hd := hG (antiquark h) τm
  rwa [momentRhs_eq_smul_mulVec, hγ, hm, Pi.smul_apply, flavorBlindMatrix_mulVec_antiquark,
    loMatchingMatrix_mulVec_antiquark_of_notMem_range e v hh, loMatchingMatrix_mulVec_gluon,
    mul_zero, zero_add, smul_eq_mul] at hd

end Generation

end Evolution
end Factorization
end QFT
end EpsilonEridani

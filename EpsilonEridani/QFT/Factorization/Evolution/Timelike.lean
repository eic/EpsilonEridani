/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.FragmentationSumRule
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Leading-order timelike evolution of fragmentation functions

The fragmentation functions `D_h^i(z, Q²)` of the parton species `i` into a hadron `h` evolve in
the log scale `τ = log Q²` by the timelike DGLAP equation

  `∂_τ D_h^i(z) = (α_s / 2π) ∑_j (P^T_ij ⊗ D_h^j)(z)`,

where the timelike kernel `P^T_ij` describes a parton `i` that produces a parton `j` carrying
the fraction `z` of its momentum, `j` then fragmenting into `h`. The equation is linear in the
family at fixed `h`, and the hadron is a spectator.

At leading order each timelike splitting kernel is the spacelike kernel of the same splitting
(Gribov–Lipatov): the kernel for `i` to produce `j` is the kernel `P_ji` for finding `j` inside
`i`. The timelike equation sums over the produced parton `j` at fixed parent `i`, whereas the
spacelike one sums over the parent at fixed produced parton, so the timelike kernel matrix is
the *transpose* of the spacelike `loKernelMatrix`. This file does not derive that coincidence:
it imposes it by defining `loTimelikeKernelMatrix` as that transpose, and
`loTimelikeKernelMatrix_eq_transpose` is the unfolding lemma. On the
parton species its flavour-blind channels are exchanged: a quark fragments through a gluon by
`P_gq`, and the gluon fragments through each quark and antiquark by `P_qg`. The difference
between the two directions lives entirely in the kernel. So the timelike equation is the
direction-free generator equation `IsDGLAPGeneratorLogScaleEquation` of `Generator`, applied to
the fragmentation functions of each hadron with the kernel matrix `loTimelikeKernelMatrix`.

The Mellin transform intertwines the leading-order timelike generator with the transpose of the
leading-order anomalous-dimension matrix
(`mellinDis_dglapGenerator_loTimelikeKernelMatrix`). Integrating the generator equation
of `loTimelikeKernelMatrix` against `z ^ n` near a log scale `τ` therefore gives the evolution
equation at `τ` of the `n`-th moments of a solution, such as the fragmentation functions into one
hadron, with the matrix `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`
(`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector_loTimelikeKernelMatrix`), the instance of
the direction-free `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector` at the timelike
kernels. For a solution at all log scales, the `n`-th moments solve the moment-space system of
`MomentSpace` at index `n` with that matrix
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix`). The step
under the integral sign is
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_ofReal_mellinMoment`, so the hypotheses are a
domination of the right-hand side, almost everywhere in `z` and locally uniformly in the scale,
the integrability of the moment integrands, and the absolute convergence of the Mellin integrands
of the plus distribution.

A family solving the leading-order timelike equation in `z` on an open interval of log scales, with
a coupling continuous there, satisfies the momentum sum rule at every scale of the interval once it
does at one (`sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation`). The interval may be
the half-line above a Landau pole.

A non-singlet combination of a solution decouples already in `z`: the gluon drops out of the
right-hand side before any integral is evaluated, and the combination solves the scalar equation
of `P_qq` (`IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loTimelikeKernelMatrix`). Every moment
`n ≥ 0` of the combination therefore evolves by `γ_qq(n + 1)`, with no hypothesis on the
fragmentation of the gluon. The favoured-minus-unfavoured combination of a net valence flavour is
such a combination.

The equations in `z` are stated on a set `T` of log scales, such as the half-line above the Landau
pole of the coupling. The moment-space system concerns all log scales, so the statement that the
moments solve it takes `T = Set.univ`.

The equation is imposed for `0 < z ≤ 1`, the interval on which the moments integrate and on
which `CoefficientFunctional.convolve` is the collinear convolution `∫_z^1 (dy / y) P(y) D(z / y)`;
at `z ≤ 0` its value is not that of a convolution.

## Main definitions

* `loTimelikeKernelMatrix c`: the leading-order timelike kernel matrix on the parton species.
* `IsLOTimelikeDGLAPLogScaleEquation c αs T D`: for every hadron `h`, the fragmentation functions
  `D h` solve the generator equation with the kernel matrix `loTimelikeKernelMatrix c` on
  `0 < z ≤ 1` and on the set `T` of log scales.

## Main statements

* `loTimelikeKernelMatrix_eq_flavorBlindMatrix`: the channels of the leading-order timelike
  kernel matrix.
* `map_pairing_flavorBlindMatrix_eq_loTimelikeKernelMatrix`,
  `map_complexMoment_flavorBlindMatrix_timelike`: the timelike kernels as a matrix of kernels in
  normal form, and its complex moments.
* `mellinDis_dglapGenerator_loTimelikeKernelMatrix`: at a complex index with `1 < Re N` and
  the required convergence, the Mellin transform of the timelike generator is
  `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` applied to the transforms of the family.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector_loTimelikeKernelMatrix`: the evolution
  equation at one log scale of the `n`-th moments, `n ≥ 1`, of a solution near that scale.
* `IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix`: the
  `n`-th moments, `n ≥ 1`, of a solution of the generator equation of `loTimelikeKernelMatrix`
  solve the transposed leading-order moment-space system.
* `sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation`: the momentum sum rule is conserved
  by the leading-order timelike evolution in `z` on an open interval of log scales on which the
  coupling is continuous.
* `IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loTimelikeKernelMatrix`: a non-singlet
  combination of a solution solves the scalar equation of `P_qq` in `z`.
* `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_dotProduct_mellinMoment_of_loTimelikeKernelMatrix`:
  the `n`-th moment of a non-singlet combination, `n ≥ 0`, evolves with `γ_qq(n + 1)` alone.
* `IsLOTimelikeDGLAPLogScaleEquation.favored_sub_unfavored`: at a net valence flavour, the
  difference of the favoured and the unfavoured combination solves the scalar equation of `P_qq`.
* `IsLOTimelikeDGLAPLogScaleEquation.hasDerivAt_zMoment_favored_sub_zMoment_unfavored`: the `n`-th
  moment of that difference, `n ≥ 0`, evolves with the anomalous dimension `γ_qq(n + 1)` alone.

## References

* V. N. Gribov and L. N. Lipatov, *e+e- pair annihilation and deep inelastic ep scattering in
  perturbation theory*, Sov. J. Nucl. Phys. **15** (1972) 675.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. **81** (1982) 1, §4 and §6.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §9.2.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §12.4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix Filter QCD Particles.Fragmentation Particles.Parton
  Particles.Parton.Species

/-! ### The leading-order timelike kernel matrix -/

section KernelMatrix

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order timelike splitting-kernel matrix on the parton species. The entry in row
`i` and column `j` is the kernel for the parton `i` to produce the parton `j`, which at leading
order is the spacelike kernel for finding `j` inside `i`. The matrix is defined as the transpose
of `loKernelMatrix`, which imposes that leading-order coincidence rather than deriving it. Its
flavour-blind channels are `P_qq` between a quark (or antiquark) and itself, `P_gq` from each
quark and antiquark to the gluon, the per-flavour `P_qg` from the gluon to each quark and
antiquark, `P_gg` from the gluon to itself, and zero between different quark species
(`loTimelikeKernelMatrix_eq_flavorBlindMatrix`). -/
noncomputable def loTimelikeKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  (loKernelMatrix c)ᵀ

/-- The unfolding lemma for `loTimelikeKernelMatrix`, whose body is not exposed: by definition,
the leading-order timelike kernel matrix is the transpose of the spacelike one. -/
theorem loTimelikeKernelMatrix_eq_transpose :
    loTimelikeKernelMatrix (Flavor := Flavor) c = (loKernelMatrix c)ᵀ :=
  (rfl)

/-- The leading-order timelike kernel matrix in channel form: the flavour-blind matrix of the
kernels `P_qq`, `P_gq`, `P_qg`, `P_gg`, each acting on test functions by `KernelForm.pairing`. -/
theorem loTimelikeKernelMatrix_eq_flavorBlindMatrix :
    loTimelikeKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pgq c).pairing (pqg c).pairing (pgg c).pairing := by
  rw [loTimelikeKernelMatrix_eq_transpose, loKernelMatrix_def, transpose_flavorBlindMatrix]

/-- The leading-order timelike kernel matrix is the matrix of the pairings of the four splitting
kernels in normal form. -/
theorem map_pairing_flavorBlindMatrix_eq_loTimelikeKernelMatrix :
    (flavorBlindMatrix (pqq c) (pgq c) (pqg c) (pgg c)).map KernelForm.pairing =
      loTimelikeKernelMatrix (Flavor := Flavor) c := by
  rw [loTimelikeKernelMatrix_eq_flavorBlindMatrix, map_flavorBlindMatrix _ _ _ _
    KernelForm.pairing_zero]

/-- At an index with `1 < Re N` the moments of the timelike kernels are the leading-order anomalous
dimensions, with the two off-diagonal channels exchanged relative to the spacelike matrix. -/
theorem map_complexMoment_flavorBlindMatrix_timelike (hN : 1 < N.re) :
    (flavorBlindMatrix (pqq c) (pgq c) (pqg c) (pgg c)).map (·.complexMoment N) =
      (flavorBlindMatrix (gammaQQ c N) (gammaGQ c N) (gammaQG c N) (gammaGG c N) :
        Matrix (Species Flavor) (Species Flavor) ℂ) := by
  rw [map_flavorBlindMatrix _ _ _ _ (KernelForm.complexMoment_zero N),
    gammaQQ_eq_complexMoment c (by linarith), gammaGQ_eq_complexMoment c hN,
    gammaQG_eq_complexMoment c (by linarith), gammaGG_eq_complexMoment c hN]

/-- Entrywise form of `loTimelikeKernelMatrix_eq_transpose`. -/
@[simp]
theorem loTimelikeKernelMatrix_apply (i j : Species Flavor) :
    loTimelikeKernelMatrix c i j = loKernelMatrix c j i := by
  rw [loTimelikeKernelMatrix_eq_transpose, transpose_apply]

variable [Fintype Flavor]

/-- The moment transform intertwines the leading-order timelike generator with the transposed
anomalous-dimension matrix at every index with `1 < Re N` where the density transforms converge
and, for each entry with a nonzero plus coefficient, the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_t` is absolutely integrable on the unit square. -/
theorem mellinDis_dglapGenerator_loTimelikeKernelMatrix {f : Species Flavor → ℝ → ℝ} {N : ℂ}
    (hN : 1 < N.re) (hf : ∀ t, Convolution.MellinDisConvergent (f t) N)
    (hint : ∀ s t,
      flavorBlindMatrix (pqq c).plusCoeff (pgq c).plusCoeff (pqg c).plusCoeff (pgg c).plusCoeff
        s t = 0 ∨ IntegrableOn
          (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) N)
          (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loTimelikeKernelMatrix c) f s) N) =
      flavorBlindMatrix (gammaQQ c N) (gammaGQ c N) (gammaQG c N) (gammaGG c N) *ᵥ
        fun t => Convolution.mellinDis (f t) N := by
  have hN0 : 0 < N.re := by linarith
  rw [loTimelikeKernelMatrix_eq_flavorBlindMatrix, gammaQQ_eq_complexMoment c hN0,
    gammaGQ_eq_complexMoment c hN, gammaQG_eq_complexMoment c hN0, gammaGG_eq_complexMoment c hN]
  exact mellinDis_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hN0) (mellinDisConvergent_pgq_regular c hN)
    (mellinDisConvergent_pqg_regular c hN0) (mellinDisConvergent_pgg_regular c hN) hf hint

end KernelMatrix

/-! ### The leading-order timelike evolution equation -/

section LeadingOrder

variable (c : ColorFactors) {Hadron Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]

/-- The leading-order timelike DGLAP evolution equation on a set `T` of log scales `τ = log Q²`: for
every hadron `h`, the fragmentation functions `D_h^i` of the partons into `h` solve the generator
equation `IsDGLAPGeneratorLogScaleEquation` with the kernel matrix `loTimelikeKernelMatrix c` on
`T`. That is, for `0 < z ≤ 1` and `τ ∈ T`,

`∂_τ D_h^i(z, e^τ) = (α_s(e^τ) / 2π) ∑_j (P^T_ij ⊗ D_h^j)(z, e^τ)`,

the kernel `P^T_ij` being that for the parton `i` to produce the parton `j`. The hadron is a
spectator, and the equation is that of the spacelike evolution with the kernel matrix
transposed. -/
def IsLOTimelikeDGLAPLogScaleEquation (αs : RunningCoupling) (T : Set ℝ)
    (D : Frag Hadron (Species Flavor)) : Prop :=
  ∀ h, IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs T (D h)

variable {c} in
/-- Characterisation of `IsLOTimelikeDGLAPLogScaleEquation`, whose body is not exposed. -/
theorem isLOTimelikeDGLAPLogScaleEquation_iff {αs : RunningCoupling} {T : Set ℝ}
    {D : Frag Hadron (Species Flavor)} :
    IsLOTimelikeDGLAPLogScaleEquation c αs T D ↔
      ∀ h, IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs T (D h) :=
  Iff.rfl

variable {c} in
/-- For each hadron `h`, a solution of the leading-order timelike equation solves the generator
equation of `loTimelikeKernelMatrix c` in its parton index, on the same set of log scales. -/
theorem IsLOTimelikeDGLAPLogScaleEquation.isDGLAPGeneratorLogScaleEquation
    {αs : RunningCoupling} {T : Set ℝ} {D : Frag Hadron (Species Flavor)}
    (hD : IsLOTimelikeDGLAPLogScaleEquation c αs T D) (h : Hadron) :
    IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs T (D h) :=
  isLOTimelikeDGLAPLogScaleEquation_iff.mp hD h

variable {c} in
/-- A solution of the leading-order timelike equation on a set of log scales is a solution on every
subset. -/
theorem IsLOTimelikeDGLAPLogScaleEquation.mono {αs : RunningCoupling} {T T' : Set ℝ}
    {D : Frag Hadron (Species Flavor)} (hD : IsLOTimelikeDGLAPLogScaleEquation c αs T D)
    (h : T' ⊆ T) : IsLOTimelikeDGLAPLogScaleEquation c αs T' D :=
  fun h' => (hD h').mono h

variable {c} in
/-- **The moments of a solution of the leading-order timelike generator equation evolve by the
transposed anomalous-dimension matrix.** Let `f` solve the generator equation of
`loTimelikeKernelMatrix c` with running coupling `αs` on a neighbourhood `T` of the log scale `τ`,
and let `n ≥ 1`. Suppose that the moment integrands `z ^ n f_j(z)` are measurable at log scales near
`τ` and integrable on `(0, 1]` at `τ`, that the Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_j` converge
absolutely at `n + 1` at `τ`, and that the moment integrand of the right-hand side is dominated, at
almost every `z ∈ (0, 1]`, by an integrable bound uniformly in the log scale near `τ`. Then the
`n`-th moment vector `M` satisfies `M'(τ) = (α_s(e^τ) / 2π) γ M(τ)`, where `γ` is
`flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`. -/
theorem IsDGLAPGeneratorLogScaleEquation.hasDerivAt_momentVector_loTimelikeKernelMatrix
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs T f) {n : ℕ}
    (hn : 1 ≤ n) {τ : ℝ} (hT : T ∈ nhds τ)
    (hmeas : ∀ j, ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun z => z ^ n * f j z (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : ∀ j, IntegrableOn (fun z => z ^ n * f j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ j, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => f j z (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z ^ n * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs f i z s| ≤ bound z) :
    HasDerivAt (momentVector f n)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) •
        (flavorBlindMatrix (gammaQQ c (n + 1)) (gammaGQ c (n + 1)) (gammaQG c (n + 1))
          (gammaGG c (n + 1)) *ᵥ momentVector f n τ)) τ := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact hf.hasDerivAt_momentVector hT hmeas hint hbound
    (mellinDis_dglapGenerator_loTimelikeKernelMatrix c (by simpa using hnReal)
      (fun t => Convolution.mellinDisConvergent_natCast_add_one_iff.mpr (hint t))
      fun _ t => Or.inr (hplus t))

variable {c} in
/-- **The moments of a solution of the leading-order timelike generator equation solve the
transposed moment-space system.** Let `f` solve the generator equation of
`loTimelikeKernelMatrix c` with running coupling `αs` at all log scales, for instance the
fragmentation functions `D h` into one hadron of a solution of `IsLOTimelikeDGLAPLogScaleEquation`,
and let `S` be a moment-space system with log-scale coupling `τ ↦ αs(e^τ)` whose matrix at the index
`n ≥ 1` is `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`. Suppose that
at every log scale the moment integrands `z ^ n f_j(z)` are integrable on `(0, 1]`, the Mellin
integrands of `[1 / (1 - z)]₊ ⊗ f_j` converge absolutely at `n + 1`, and the moment integrand of the
right-hand side is dominated, at almost every `z ∈ (0, 1]`, by an integrable bound locally uniformly
in the scale. Then the `n`-th moment vector `momentVector f n`, `τ ↦ (mellinMoment f n j (e^τ))_j`,
solves `S` at index `n`. -/
theorem IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix
    {αs : RunningCoupling} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs univ f) {n : ℕ}
    (hn : 1 ≤ n) {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (gammaQQ c (n + 1)) (gammaGQ c (n + 1))
      (gammaQG c (n + 1)) (gammaGG c (n + 1)))
    (hint : ∀ j τ, IntegrableOn (fun z => z ^ n * f j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => f j z (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z ^ n * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs f i z s| ≤ bound z) :
    IsMomentSolution S n (momentVector f n) := by
  intro i τ
  rw [momentRhs_eq_smul_mulVec, hα, hS]
  exact hasDerivAt_pi.1 (hf.hasDerivAt_momentVector_loTimelikeKernelMatrix hn univ_mem
    (fun j => .of_forall fun s => (hint j s).aestronglyMeasurable) (fun j => hint j τ)
    (fun j => hplus j τ) (fun j => hbound j τ)) i

variable {c} in
/-- **The momentum sum rule is conserved by the leading-order timelike evolution in `z`.** Let
`D` solve the leading-order timelike equation on an open interval `T` of log scales, stated as an
open preconnected set, with a running coupling `αs` continuous in the log scale on `T` and with
`n_f` the number of quark flavours. Suppose that for every hadron `h`, at every log scale in `T`,
the first-moment integrands `z D_h^j(z)` are integrable on `(0, 1]`, the Mellin integrands of
`[1 / (1 - z)]₊ ⊗ D_h^j` converge absolutely at `N = 2`, and the first-moment integrand of the
right-hand side is dominated, at almost every `z ∈ (0, 1]`, by an integrable bound locally uniformly
in the scale. Then the momentum sum rule `∑_h ∫₀¹ z D_h^i(z, Q²) dz = 1` for every parton `i` at one
positive squared scale `Q2₀` with logarithm in `T` gives it at every positive squared scale `Q2`
with logarithm in `T`, above or below `Q2₀`. -/
theorem sum_zMoment_one_eq_one_of_isLOTimelikeDGLAPLogScaleEquation [Fintype Hadron]
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {αs : RunningCoupling} {T : Set ℝ}
    (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T) {D : Frag Hadron (Species Flavor)}
    (hD : IsLOTimelikeDGLAPLogScaleEquation c αs T D)
    (hint : ∀ h j, ∀ τ ∈ T, IntegrableOn (fun z => z * D h j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ h j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => D h j z (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ h i, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs (D h) i z s| ≤ bound z)
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) (hT₀ : Real.log Q2₀ ∈ T)
    (hT : Real.log Q2 ∈ T) (h₀ : ∀ i, ∑ h, zMoment D 1 h i Q2₀ = 1) (i : Species Flavor) :
    ∑ h, zMoment D 1 h i Q2 = 1 := by
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  set γ := flavorBlindMatrix (Flavor := Flavor) (gammaQQ c 2) (gammaGQ c 2) (gammaQG c 2)
    (gammaGG c 2) with hγ
  -- The first moments of the fragmentation functions into one hadron evolve by `γ = γ(2)ᵀ`.
  have hd (h : Hadron) (τ : ℝ) (hτ : τ ∈ T) : HasDerivAt (momentVector (D h) 1)
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) • (γ *ᵥ momentVector (D h) 1 τ)) τ := by
    have hmoment := (hD.isDGLAPGeneratorLogScaleEquation h)
      |>.hasDerivAt_momentVector_loTimelikeKernelMatrix le_rfl (hTo.mem_nhds hτ)
        (fun j => eventually_of_mem (hTo.mem_nhds hτ) fun s hs => by
          simpa only [pow_one] using (hint h j s hs).aestronglyMeasurable)
        (fun j => by simpa only [pow_one] using hint h j τ hτ)
        (fun j => by simpa only [h2] using hplus h j τ hτ)
        (fun j => by simpa only [pow_one] using hbound h j τ hτ)
    rwa [h2] at hmoment
  -- The constant vector one is in the kernel of `γ`, whose rows sum to zero.
  have hone : γ *ᵥ (1 : Species Flavor → ℂ) = 0 := by
    rw [hγ, ← transpose_flavorBlindMatrix, mulVec_transpose,
      one_vecMul_flavorBlindMatrix_two_eq_zero c hnf]
  have key := sum_eq_of_hasDerivAt_smul_mulVec_of_mulVec_eq_zero hTo hTc (hα.div_const _) hd hone
    hT₀ hT (funext fun j => by
      simpa [Real.exp_log hQ2₀, zMoment_eq_mellinMoment] using congrArg Complex.ofReal (h₀ j))
  have hi := congrFun key i
  simp only [Finset.sum_apply, momentVector_apply, Real.exp_log hQ2, Pi.one_apply] at hi
  exact_mod_cast hi

/-! ### Non-singlet combinations -/

variable {c} in
/-- **Non-singlet combinations of fragmentation functions evolve with `P_qq` alone.** Let `f`
solve the generator equation of `loTimelikeKernelMatrix c` on a set `T` of log scales. For a
non-singlet `w`, the combination `w ⬝ᵥ f` solves the scalar equation of `P_qq` on `T` at every
`0 < z ≤ 1`, provided that the integral of the plus distribution `[1 / (1 - z)]₊` in the convolution
converges at every `0 < z < 1` and every log scale in `T` for every member of the family with a
non-zero weight. The fragmentation function of the gluon has weight
zero, so nothing is required of it.

At `z = 1` that integral diverges unless the density vanishes there. Both the equation of `f` and
that of the combination then take it to be zero, the value of a divergent integral in Mathlib, so
at this endpoint the theorem relates two equations with the same convention and does not assert
that the convolution converges. -/
theorem IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loTimelikeKernelMatrix
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs T
      fun _ z Q2 => w ⬝ᵥ fun s => f s z Q2 := by
  rw [loTimelikeKernelMatrix_eq_flavorBlindMatrix] at hf
  exact hf.dotProduct_of_mem_nonSingletSector_of_pqq hw hplus

variable {c} in
/-- **The moments of a non-singlet combination evolve with `γ_qq` alone.** Let `f` solve the
generator equation of `loTimelikeKernelMatrix c` on a neighbourhood `T` of the log scale `τ`. For a
non-singlet `w`, the combination of the `n`-th moments of `f` has at `τ` the derivative `α_s / 2π`
times `γ_qq(n + 1)` times itself. This holds at every `n`, including `n = 0`, where `γ_qq(1) = 0`
and the combination is stationary; the full moment system
(`IsDGLAPGeneratorLogScaleEquation.isMomentSolution_momentVector_loTimelikeKernelMatrix`) needs
`1 ≤ n`, because the moments of `P_gq` and `P_gg` diverge at `n = 0`. The convergence and domination
hypotheses concern the species with a non-zero weight only, never the gluon. -/
theorem
    IsDGLAPGeneratorLogScaleEquation.hasDerivAt_dotProduct_mellinMoment_of_loTimelikeKernelMatrix
    {αs : RunningCoupling} {T : Set ℝ} {f : Species Flavor → ℝ → ℝ → ℝ}
    (hf : IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs T f)
    {w : Species Flavor → ℝ} (hw : w ∈ nonSingletSector) {n : ℕ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hplus : ∀ s, w s ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => f s y (Real.exp τ)) x z - f s x (Real.exp τ)))
      volume 0 1)
    (hint : ∀ s, w s ≠ 0 → ∀ᶠ σ in nhds τ,
      IntegrableOn (fun z => z ^ n * f s z (Real.exp σ)) (Ioc 0 1))
    (hplusN : IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun z => w ⬝ᵥ fun s => f s z (Real.exp τ)) ((n : ℂ) + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |z ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
        (fun _ z Q2 => w ⬝ᵥ fun s => f s z Q2) () z s| ≤ bound z) :
    HasDerivAt (fun τ => ((w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp τ) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * gammaQQ c (n + 1) *
        ((w ⬝ᵥ fun s => PDF.mellinMoment f n s (Real.exp τ) : ℝ) : ℂ)) τ := by
  have hN : 0 < ((n : ℂ) + 1).re := by
    simpa using n.cast_add_one_pos (α := ℝ)
  rw [gammaQQ_eq_complexMoment c hN]
  exact (hf.dotProduct_of_loTimelikeKernelMatrix hw hplus
    ).hasDerivAt_ofReal_dotProduct_mellinMoment_of_pairing hT
      (mellinDisConvergent_pqq_regular c hN) hint (Or.inr hplusN) hε hb hbound

variable {c} in
/-- **The favoured-minus-unfavoured combination evolves with `P_qq` alone.** Let `D` solve the
leading-order timelike equation on a set `T` of log scales. At a net valence flavour `i` of the
hadron `h`, the difference of the favoured and the unfavoured combination solves the scalar equation
of `P_qq` on `T` at every `0 < z ≤ 1`, with no contribution from the fragmentation of the gluon. The
only convergence required is that of the plus distribution, at `0 < z < 1` and at the log scales in
`T`, against the fragmentation functions of the quark and the antiquark of the flavour `i`. The
meaning of the endpoint `z = 1` is that in
`IsDGLAPGeneratorLogScaleEquation.dotProduct_of_loTimelikeKernelMatrix`. -/
theorem IsLOTimelikeDGLAPLogScaleEquation.favored_sub_unfavored {αs : RunningCoupling}
    {T : Set ℝ} {D : Frag Hadron (Species Flavor)}
    (hD : IsLOTimelikeDGLAPLogScaleEquation c αs T D)
    {valence : Hadron → Finset (Species Flavor)} {h : Hadron} {i : Flavor}
    (hi : IsNetValenceFlavor valence h i)
    (hplus : ∀ s ∈ flavorPair i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => D h s y (Real.exp τ)) x z - D h s x (Real.exp τ)))
      volume 0 1) :
    IsDGLAPGeneratorLogScaleEquation (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs T
      fun _ z Q2 => favored valence D h i z Q2 - unfavored valence D h i z Q2 := by
  simp only [favored_sub_unfavored_eq_favoredSubUnfavoredVector_dotProduct]
  exact (hD.isDGLAPGeneratorLogScaleEquation h).dotProduct_of_loTimelikeKernelMatrix
    (favoredSubUnfavoredVector_mem_nonSingletSector hi)
    fun s hs => hplus s (mem_flavorPair_of_favoredSubUnfavoredVector_ne_zero hs)

variable {c} in
/-- **The moments of the favoured-minus-unfavoured combination evolve with `γ_qq` alone.** Let `D`
solve the leading-order timelike equation on a neighbourhood `T` of the log scale `τ`. At a net
valence flavour `i` of the hadron `h`, the difference of the `n`-th moments of the favoured and the
unfavoured combination has at `τ` the derivative `α_s / 2π` times `γ_qq(n + 1)` times the difference
itself, at every `n ≥ 0`. This is
`IsDGLAPGeneratorLogScaleEquation.hasDerivAt_dotProduct_mellinMoment_of_loTimelikeKernelMatrix` for
the vector `favoredSubUnfavoredVector`. The convergence and domination hypotheses concern the quark
and the antiquark of the flavour `i` only, never the fragmentation of the gluon. -/
theorem IsLOTimelikeDGLAPLogScaleEquation.hasDerivAt_zMoment_favored_sub_zMoment_unfavored
    {αs : RunningCoupling} {T : Set ℝ} {D : Frag Hadron (Species Flavor)}
    (hD : IsLOTimelikeDGLAPLogScaleEquation c αs T D)
    {valence : Hadron → Finset (Species Flavor)} {h : Hadron} {i : Flavor}
    (hi : IsNetValenceFlavor valence h i) {n : ℕ} {τ : ℝ} (hT : T ∈ nhds τ)
    (hplus : ∀ s ∈ flavorPair i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable
      (fun z => (1 - z)⁻¹ *
        (Convolution.mellinTestFunction (fun y => D h s y (Real.exp τ)) x z - D h s x (Real.exp τ)))
      volume 0 1)
    (hint : ∀ s ∈ flavorPair i, ∀ᶠ σ in nhds τ,
      IntegrableOn (fun z => z ^ n * D h s z (Real.exp σ)) (Ioc 0 1))
    (hplusN : IntegrableOn (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹)
      (fun z => favored valence D h i z (Real.exp τ) - unfavored valence D h i z (Real.exp τ))
      ((n : ℂ) + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    {ε : ℝ} (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |z ^ n * dglapGeneratorRhsLogScale (Matrix.of fun _ _ : Unit => (pqq c).pairing) αs
        (fun _ z Q2 => favored valence D h i z Q2 - unfavored valence D h i z Q2) () z s| ≤
          bound z) :
    HasDerivAt (fun τ => ((zMoment (favored valence D) n h i (Real.exp τ) -
        zMoment (unfavored valence D) n h i (Real.exp τ) : ℝ) : ℂ))
      (((αs (Real.exp τ) / (2 * Real.pi) : ℝ) : ℂ) * gammaQQ c (n + 1) *
        ((zMoment (favored valence D) n h i (Real.exp τ) -
          zMoment (unfavored valence D) n h i (Real.exp τ) : ℝ) : ℂ)) τ := by
  simp only [favored_sub_unfavored_eq_favoredSubUnfavoredVector_dotProduct] at hplusN hbound
  simp only [zMoment_favored_sub_zMoment_unfavored_of_isNetValenceFlavor hi]
  simp only [zMoment_eq_mellinMoment]
  exact (hD.isDGLAPGeneratorLogScaleEquation h
    ).hasDerivAt_dotProduct_mellinMoment_of_loTimelikeKernelMatrix
      (favoredSubUnfavoredVector_mem_nonSingletSector hi) hT
      (fun s hs => hplus s (mem_flavorPair_of_favoredSubUnfavoredVector_ne_zero hs))
      (fun s hs => hint s (mem_flavorPair_of_favoredSubUnfavoredVector_ne_zero hs))
      hplusN hε hb hbound

end LeadingOrder

end Evolution
end Factorization
end QFT
end EpsilonEridani

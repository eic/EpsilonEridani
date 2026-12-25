/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.FragmentationSumRule
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
public import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Leading-order timelike evolution of fragmentation functions

The fragmentation functions `D_h^i(z, Q²)` of the parton species `i` into a hadron `h` evolve in
the log scale `τ = log Q²` by the timelike DGLAP equation

  `∂_τ D_h^i(z) = (α_s / 2π) ∑_j (P^T_ij ⊗ D_h^j)(z)`,

where the timelike kernel `P^T_ij` describes a parton `i` that produces a parton `j` carrying
the fraction `z` of its momentum, `j` then fragmenting into `h`. The equation is linear in the
family at fixed `h`, and the hadron is a spectator.

At leading order each timelike splitting kernel is the spacelike kernel of the same splitting:
the kernel for `i` to produce `j` is the kernel `P_ji` for finding `j` inside `i`. The
timelike equation sums over the produced parton `j` at fixed parent `i`, whereas the spacelike
one sums over the parent at fixed produced parton, so the timelike kernel matrix is the
*transpose* of the spacelike `loKernelMatrix` (`loTimelikeKernelMatrix_eq_transpose`). On the
parton species its flavour-blind channels are exchanged: a quark fragments through a gluon by
`P_gq`, and the gluon fragments through each quark and antiquark by `P_qg`. The difference
between the two directions lives entirely in the kernel, which is why the generator
`dglapGenerator` of a matrix of coefficient functionals serves both.

The Mellin transform intertwines the leading-order timelike generator with the transpose of the
leading-order anomalous-dimension matrix
(`mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast`). Integrating the evolution equation
against `z ^ n` therefore turns the `n`-th `z`-moments of the family into a solution of the
moment-space system of `MomentSpace`, at index `n`, with the matrix
`flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`
(`isMomentSolution_zMoment_of_isTimelikeDGLAPLogScaleEquation`). The step under the integral sign
is Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, so the hypotheses are a
domination of the right-hand side, almost everywhere in `z` and locally uniformly in the scale,
the integrability of the moment integrands, and the absolute convergence of the Mellin integrands
of the plus distribution. At the momentum index this discharges the moment-space hypothesis of
`sum_zMoment_one_eq_one_of_gamma_eq_flavorBlindMatrix_two`: a family solving the leading-order
timelike equation in `z` satisfies the momentum sum rule at every positive scale once it does at
one (`sum_zMoment_one_eq_one_of_isTimelikeDGLAPLogScaleEquation`).

The equation is imposed for `0 < z ≤ 1`, the interval on which the moments integrate and on
which `CoefficientFunctional.convolve` is the collinear convolution `∫_z^1 (dy / y) P(y) D(z / y)`;
at `z ≤ 0` its value is not that of a convolution.

## Main definitions

* `loTimelikeKernelMatrix c`: the leading-order timelike kernel matrix on the parton species.
* `timelikeRhsLogScale A αs D h i z τ`: the right-hand side of the timelike equation for the
  kernel matrix `A`, `(α_s(e^τ) / 2π) ∑_j (A_ij ⊗ D_h^j)(z, e^τ)`.
* `IsTimelikeDGLAPLogScaleEquation A αs D`: the family `D` solves the timelike equation with
  kernel matrix `A` on `0 < z ≤ 1`.

## Main statements

* `loTimelikeKernelMatrix_eq_transpose`: the leading-order timelike kernels are the spacelike
  ones, with the kernel matrix transposed.
* `mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast`: at a natural index `n ≥ 2` the Mellin
  transform of the timelike generator is `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` applied
  to the transforms of the family.
* `IsTimelikeDGLAPLogScaleEquation.hasDerivAt_zMoment`: under a local domination of the
  right-hand side, the `z`-moments of a solution are differentiable in the log scale with
  derivative the moment of the right-hand side.
* `isMomentSolution_zMoment_of_isTimelikeDGLAPLogScaleEquation`: the `n`-th `z`-moments, `n ≥ 1`,
  of a solution of the leading-order timelike equation solve the transposed leading-order
  moment-space system.
* `sum_zMoment_one_eq_one_of_isTimelikeDGLAPLogScaleEquation`: the momentum sum rule is conserved
  by the leading-order timelike evolution in `z`.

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
order is the spacelike kernel for finding `j` inside `i`; so the matrix is the transpose of
`loKernelMatrix`. Its flavour-blind channels are `P_qq` between a quark (or antiquark) and
itself, `P_gq` from each quark and antiquark to the gluon, the per-flavour `P_qg` from the gluon
to each quark and antiquark, `P_gg` from the gluon to itself, and zero between different quark
species (`loTimelikeKernelMatrix_eq_flavorBlindMatrix`). -/
noncomputable def loTimelikeKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  (loKernelMatrix c)ᵀ

/-- **The leading-order timelike kernels are the spacelike ones.** The timelike kernel for a
parton `i` to produce a parton `j` is the spacelike kernel for finding `j` inside `i`, so the
timelike kernel matrix is the transpose of the spacelike one. This is the unfolding lemma for
`loTimelikeKernelMatrix`, whose body is not exposed. -/
theorem loTimelikeKernelMatrix_eq_transpose :
    loTimelikeKernelMatrix (Flavor := Flavor) c = (loKernelMatrix c)ᵀ :=
  (rfl)

/-- The leading-order timelike kernel matrix in channel form: the flavour-blind matrix of the
kernels `P_qq`, `P_gq`, `P_qg`, `P_gg`, each acting on test functions by `KernelForm.pairing`. -/
theorem loTimelikeKernelMatrix_eq_flavorBlindMatrix :
    loTimelikeKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pgq c).pairing (pqg c).pairing (pgg c).pairing := by
  rw [loTimelikeKernelMatrix_eq_transpose, loKernelMatrix_def, transpose_flavorBlindMatrix]

/-- Entrywise form of `loTimelikeKernelMatrix_eq_transpose`. -/
@[simp]
theorem loTimelikeKernelMatrix_apply (i j : Species Flavor) :
    loTimelikeKernelMatrix c i j = loKernelMatrix c j i := by
  rw [loTimelikeKernelMatrix_eq_transpose, transpose_apply]

variable [Fintype Flavor]

/-- **The leading-order timelike generator in moment space, at a real index.** For `σ > 1`, if
the transforms of the densities converge at `σ` and the Mellin integrands of
`[1 / (1 - z)]₊ ⊗ f_t` converge absolutely, then `M[A^T f](σ)` is the flavour-blind matrix of
the kernel moments `M[P_qq](σ)`, `M[P_gq](σ)`, `M[P_qg](σ)`, `M[P_gg](σ)` applied to
`M[f](σ)`. -/
theorem mellinDis_dglapGenerator_loTimelikeKernelMatrix {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hσ : 1 < σ) (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loTimelikeKernelMatrix c) f s) σ) =
      flavorBlindMatrix ((pqq c).moment σ : ℂ) ((pgq c).moment σ) ((pqg c).moment σ)
          ((pgg c).moment σ) *ᵥ
        fun t => Convolution.mellinDis (f t) σ := by
  have hσ0 : (0 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hσ1 : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  rw [loTimelikeKernelMatrix_eq_flavorBlindMatrix]
  exact mellinDis_dglapGenerator_flavorBlindMatrix
    (mellinDisConvergent_pqq_regular c hσ0) (mellinDisConvergent_pgq_regular c hσ1)
    (mellinDisConvergent_pqg_regular c hσ0) (mellinDisConvergent_pgg_regular c hσ1) hf
    fun _ t => Or.inr (hint t)

/-- **The moment transform intertwines the leading-order timelike generator with the transposed
anomalous-dimension matrix.** At a natural index `n ≥ 2`, under the hypotheses of
`mellinDis_dglapGenerator_loTimelikeKernelMatrix`, `M[A^T f](n) = γ(n)ᵀ M[f](n)`, where `γ(n)ᵀ`
is the flavour-blind matrix of `γ_qq(n)`, `γ_gq(n)`, `γ_qg(n)` and `γ_gg(n)`. -/
theorem mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast {f : Species Flavor → ℝ → ℝ}
    {n : ℕ} (hn : 2 ≤ n) (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loTimelikeKernelMatrix c) f s) n) =
      flavorBlindMatrix (gammaQQ c n) (gammaGQ c n) (gammaQG c n) (gammaGG c n) *ᵥ
        fun t => Convolution.mellinDis (f t) n := by
  have hn0ℕ : 0 < n := by omega
  have hn1ℕ : 1 < n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn0ℕ
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1ℕ
  have h := mellinDis_dglapGenerator_loTimelikeKernelMatrix c (σ := n) hn1
    (by simpa only [Complex.ofReal_natCast] using hf)
    (by simpa only [Complex.ofReal_natCast] using hint)
  have hqg := gammaQG_ofReal_eq_moment c hn0
  have hgq := gammaGQ_ofReal_eq_moment c hn1
  simp only [Complex.ofReal_natCast] at h hqg hgq
  rw [h, ← gammaQQ_natCast_eq_moment c (by omega), ← hqg, ← hgq,
    ← gammaGG_natCast_eq_moment c hn]

end KernelMatrix

/-! ### The timelike evolution equation -/

section Equation

variable {Hadron ι : Type} [Fintype ι]

/-- The right-hand side of the timelike DGLAP equation in the log scale `τ = log Q²`, for the
fragmentation functions of the partons `i` into the hadron `h` and the kernel matrix `A`:

`timelikeRhsLogScale A αs D h i z τ = (αs(e^τ) / 2π) ∑_j (A_ij ⊗ D_h^j)(z, e^τ)`.

The entry `A_ij` is the kernel for the parton `i` to produce the parton `j`, which then fragments
into `h`; the prefactor follows `dglapRhsLogScale`. -/
noncomputable def timelikeRhsLogScale (A : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (D : Frag Hadron ι) (h : Hadron) (i : ι) (z τ : ℝ) : ℝ :=
  αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator A (fun j w => D h j w (Real.exp τ)) i z

/-- Unfolding lemma for `timelikeRhsLogScale`, whose body is not exposed. -/
theorem timelikeRhsLogScale_def (A : Matrix ι ι CoefficientFunctional) (αs : RunningCoupling)
    (D : Frag Hadron ι) (h : Hadron) (i : ι) (z τ : ℝ) :
    timelikeRhsLogScale A αs D h i z τ =
      αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator A (fun j w => D h j w (Real.exp τ)) i z :=
  (rfl)

/-- The timelike DGLAP evolution equation in the log scale `τ = log Q²`, with kernel matrix `A`:
for every hadron `h`, parton `i` and momentum fraction `0 < z ≤ 1`, the function
`s ↦ D h i z (exp s)` has derivative `timelikeRhsLogScale A αs D h i z τ` at every `τ`. With
`A = loTimelikeKernelMatrix c` this is the leading-order evolution of fragmentation functions.
`isTimelikeDGLAPLogScaleEquation_iff` states it, and `IsTimelikeDGLAPLogScaleEquation.hasDerivAt`
and `IsTimelikeDGLAPLogScaleEquation.deriv_eq` read off the derivative at a point. -/
def IsTimelikeDGLAPLogScaleEquation (A : Matrix ι ι CoefficientFunctional)
    (αs : RunningCoupling) (D : Frag Hadron ι) : Prop :=
  ∀ h i, ∀ z ∈ Ioc (0 : ℝ) 1, ∀ τ,
    HasDerivAt (fun s => D h i z (Real.exp s)) (timelikeRhsLogScale A αs D h i z τ) τ

/-- Characterisation of `IsTimelikeDGLAPLogScaleEquation`, whose body is not exposed. -/
theorem isTimelikeDGLAPLogScaleEquation_iff {A : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {D : Frag Hadron ι} :
    IsTimelikeDGLAPLogScaleEquation A αs D ↔ ∀ h i, ∀ z ∈ Ioc (0 : ℝ) 1, ∀ τ,
      HasDerivAt (fun s => D h i z (Real.exp s)) (timelikeRhsLogScale A αs D h i z τ) τ :=
  Iff.rfl

/-- A solution of the timelike equation has, at every `0 < z ≤ 1` and every log scale `τ`, the
right-hand side of the equation as its derivative in the log scale. -/
theorem IsTimelikeDGLAPLogScaleEquation.hasDerivAt {A : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {D : Frag Hadron ι} (hD : IsTimelikeDGLAPLogScaleEquation A αs D)
    (h : Hadron) (i : ι) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (τ : ℝ) :
    HasDerivAt (fun s => D h i z (Real.exp s)) (timelikeRhsLogScale A αs D h i z τ) τ :=
  isTimelikeDGLAPLogScaleEquation_iff.mp hD h i z hz τ

/-- The `deriv` form of the timelike equation at `0 < z ≤ 1`. -/
theorem IsTimelikeDGLAPLogScaleEquation.deriv_eq {A : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {D : Frag Hadron ι} (hD : IsTimelikeDGLAPLogScaleEquation A αs D)
    (h : Hadron) (i : ι) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (τ : ℝ) :
    deriv (fun s => D h i z (Real.exp s)) τ = timelikeRhsLogScale A αs D h i z τ :=
  (hD.hasDerivAt h i hz τ).deriv

/-- **Differentiation of the `z`-moments under the integral sign.** Let `D` solve the timelike
equation with kernel matrix `A`. If the moment integrands `z ^ n D_h^i(z, e^s)` are almost
everywhere strongly measurable on `(0, 1]` at every scale `s` near `τ` and integrable at `τ`, and
for almost every `z ∈ (0, 1]` the moment integrand `z ^ n` times the right-hand side is dominated
by an integrable `bound z`, uniformly for `s` in a ball around `τ`, then the `n`-th `z`-moment is
differentiable in the log scale at `τ` with derivative the `n`-th moment of the right-hand
side. -/
theorem IsTimelikeDGLAPLogScaleEquation.hasDerivAt_zMoment {A : Matrix ι ι CoefficientFunctional}
    {αs : RunningCoupling} {D : Frag Hadron ι} (hD : IsTimelikeDGLAPLogScaleEquation A αs D)
    {n : ℕ} {h : Hadron} {i : ι} {τ : ℝ}
    (hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun z => z ^ n * D h i z (Real.exp s))
      (volume.restrict (Ioc 0 1)))
    (hint : IntegrableOn (fun z => z ^ n * D h i z (Real.exp τ)) (Ioc 0 1)) {ε : ℝ}
    (hε : 0 < ε) {bound : ℝ → ℝ} (hb : IntegrableOn bound (Ioc 0 1))
    (hbound : ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
      |z ^ n * timelikeRhsLogScale A αs D h i z s| ≤ bound z) :
    HasDerivAt (fun s => zMoment D n h i (Real.exp s))
      (∫ z in Ioc (0 : ℝ) 1, z ^ n * timelikeRhsLogScale A αs D h i z τ) τ := by
  classical
  set F : ℝ → ℝ → ℝ := fun s z => z ^ n * D h i z (Real.exp s) with hF_def
  have hdiff (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
      HasDerivAt (fun s => F s z) (z ^ n * timelikeRhsLogScale A αs D h i z s) s :=
    (hD.hasDerivAt h i hz s).const_mul _
  -- The derivative at `τ` is a limit of difference quotients at scales near `τ`, hence
  -- measurable. Off the neighbourhood where `F s` is measurable, replace `F s` by `F τ`.
  set U : Set ℝ := {s | AEStronglyMeasurable (F s) (volume.restrict (Ioc 0 1))} with hU_def
  have hU : U ∈ nhds τ := hmeas
  let G : ℝ → ℝ → ℝ := fun s => if s ∈ U then F s else F τ
  have hG (s : ℝ) : AEStronglyMeasurable (G s) (volume.restrict (Ioc 0 1)) := by
    by_cases hs : s ∈ U
    · have hGs : G s = F s := by simp only [G, hs, ↓reduceIte]
      exact hGs ▸ hs
    · simpa only [G, hs, ↓reduceIte] using hint.aestronglyMeasurable
  have hGF (z : ℝ) : (fun s => G s z) =ᶠ[nhds τ] fun s => F s z := by
    filter_upwards [hU] with s hs
    simp only [G, hs, ↓reduceIte]
  have hF'meas : AEStronglyMeasurable (fun z => z ^ n * timelikeRhsLogScale A αs D h i z τ)
      (volume.restrict (Ioc 0 1)) := by
    refine (TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt (θ := τ) hG ?_).congr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz using
        ((hdiff z hz τ).congr_of_eventuallyEq (hGF z)).differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz using
        ((hdiff z hz τ).congr_of_eventuallyEq (hGF z)).deriv
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun s z => z ^ n * timelikeRhsLogScale A αs D h i z s)
    (Metric.ball_mem_nhds τ hε) hmeas hint hF'meas
    (hbound.mono fun z hz s hs => by
      rw [Real.norm_eq_abs]
      exact hz s hs) hb
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz s _ => hdiff z hz s)
  simpa only [hF_def, zMoment_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one]
    using key.2

end Equation

/-! ### Leading-order timelike evolution in moment space -/

section LeadingOrder

variable (c : ColorFactors) {Hadron Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]

/-- **The `z`-moments of a leading-order timelike solution solve the transposed moment-space
system.** Let `D` solve the leading-order timelike equation with running coupling `αs`, and let
`S` be a moment-space system with log-scale coupling `τ ↦ αs(e^τ)` whose matrix at the index
`n ≥ 1` is `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`. Fix a
hadron `h` and suppose that at every log scale the moment integrands `z ^ n D_h^j(z)` are
integrable on `(0, 1]`, the Mellin integrands of `[1 / (1 - z)]₊ ⊗ D_h^j` converge absolutely
at `n + 1`, and the moment integrand of the right-hand side is dominated, at almost every
`z ∈ (0, 1]`, by an integrable bound locally uniformly in the scale. Then the `n`-th
`z`-moments `τ ↦ (zMoment D n h j (e^τ))_j` solve `S` at index `n`. -/
theorem isMomentSolution_zMoment_of_isTimelikeDGLAPLogScaleEquation {αs : RunningCoupling}
    {D : Frag Hadron (Species Flavor)}
    (hD : IsTimelikeDGLAPLogScaleEquation (loTimelikeKernelMatrix c) αs D) {n : ℕ} (hn : 1 ≤ n)
    {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (gammaQQ c (n + 1)) (gammaGQ c (n + 1))
      (gammaQG c (n + 1)) (gammaGG c (n + 1))) (h : Hadron)
    (hint : ∀ j τ, IntegrableOn (fun z => z ^ n * D h j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => D h j z (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z ^ n * timelikeRhsLogScale (loTimelikeKernelMatrix c) αs D h i z s| ≤ bound z) :
    IsMomentSolution S n fun τ j => ((zMoment D n h j (Real.exp τ) : ℝ) : ℂ) := by
  intro i τ
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i τ
  have hA := hD.hasDerivAt_zMoment
    (Eventually.of_forall fun s => (hint i s).aestronglyMeasurable) (hint i τ) hε hb hbd
  set f : Species Flavor → ℝ → ℝ := fun j w => D h j w (Real.exp τ) with hf_def
  have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have hfconv (t : Species Flavor) : Convolution.MellinDisConvergent (f t) ((n + 1 : ℕ) : ℂ) := by
    rw [Convolution.mellinDisConvergent_iff_integrableOn_rpow_mul]
    simpa [hf_def, Real.rpow_natCast] using hint t τ
  have hmellin := congrFun (mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast c
    (n := n + 1) (by omega) hfconv (fun t => by rw [hcast]; exact hplus t τ)) i
  rw [hcast] at hmellin
  have hzm (t : Species Flavor) :
      Convolution.mellinDis (f t) ((n : ℂ) + 1) = ((zMoment D n h t (Real.exp τ) : ℝ) : ℂ) := by
    simpa only [zMoment, PDF.mellinMoment] using
      Convolution.mellinDis_eq_mellinMoment (D h) n t (Real.exp τ)
  -- The moment of the right-hand side is the coupling times the Mellin transform of the generator.
  have hvalue : ((∫ z in Ioc (0 : ℝ) 1,
      z ^ n * timelikeRhsLogScale (loTimelikeKernelMatrix c) αs D h i z τ : ℝ) : ℂ) =
      momentRhs S n τ (fun j => ((zMoment D n h j (Real.exp τ) : ℝ) : ℂ)) i := by
    simp_rw [timelikeRhsLogScale_def, mul_left_comm _ (αs (Real.exp τ) / (2 * Real.pi)),
      integral_const_mul]
    rw [momentRhs_eq_smul_mulVec, Pi.smul_apply, smul_eq_mul, hα, hS, Complex.ofReal_mul,
      ← Convolution.mellinDis_natCast_add_one_eq_ofReal, hmellin]
    simp only [hzm]
  rw [← hvalue]
  exact hA.ofReal_comp

/-- **The momentum sum rule is conserved by the leading-order timelike evolution in `z`.** Let
`D` solve the leading-order timelike equation with a running coupling `αs` continuous in the log
scale, with `n_f` the number of quark flavours. Suppose that for every hadron `h`, at every log
scale, the first-moment integrands `z D_h^j(z)` are integrable on `(0, 1]`, the Mellin integrands
of `[1 / (1 - z)]₊ ⊗ D_h^j` converge absolutely at `N = 2`, and the first-moment integrand of the
right-hand side is dominated, at almost every `z ∈ (0, 1]`, by an integrable bound locally
uniformly in the scale. Then the momentum sum rule
`∑_h ∫₀¹ z D_h^i(z, Q²) dz = 1` at one positive squared scale `Q2₀` gives it at every positive
squared scale `Q2`. -/
theorem sum_zMoment_one_eq_one_of_isTimelikeDGLAPLogScaleEquation [Fintype Hadron]
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {αs : RunningCoupling}
    (hα : Continuous fun τ => αs (Real.exp τ)) {D : Frag Hadron (Species Flavor)}
    (hD : IsTimelikeDGLAPLogScaleEquation (loTimelikeKernelMatrix c) αs D)
    (hint : ∀ h j τ, IntegrableOn (fun z => z * D h j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ h j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => D h j z (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ h i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z * timelikeRhsLogScale (loTimelikeKernelMatrix c) αs D h i z s| ≤ bound z)
    {Q2₀ Q2 : ℝ} (hQ2₀ : 0 < Q2₀) (hQ2 : 0 < Q2) (h₀ : ∀ i, ∑ h, zMoment D 1 h i Q2₀ = 1)
    (i : Species Flavor) :
    ∑ h, zMoment D 1 h i Q2 = 1 := by
  let S : DglapMomentSystem (Species Flavor) :=
    ⟨fun _ => flavorBlindMatrix (gammaQQ c 2) (gammaGQ c 2) (gammaQG c 2) (gammaGG c 2),
      fun τ => αs (Real.exp τ), hα⟩
  have h2 : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  refine sum_zMoment_one_eq_one_of_gamma_eq_flavorBlindMatrix_two c hnf (S := S) rfl
    (fun h => ?_) hQ2₀ hQ2 h₀ i
  have key := isMomentSolution_zMoment_of_isTimelikeDGLAPLogScaleEquation c hD le_rfl (S := S)
    rfl (by rw [h2]) h (by simpa only [pow_one] using hint h) (by rw [h2]; exact hplus h)
    (by simpa only [pow_one] using hbound h)
  simpa only [Nat.cast_one, momentumMomentIndex] using key

end LeadingOrder

end Evolution
end Factorization
end QFT
end EpsilonEridani

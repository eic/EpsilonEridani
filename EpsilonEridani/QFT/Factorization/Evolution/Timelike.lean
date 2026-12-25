/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.FragmentationSumRule
public import EpsilonEridani.QFT.Factorization.Evolution.Generator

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
between the two directions lives entirely in the kernel. So the timelike equation is the
direction-free generator equation `IsDGLAPGeneratorLogScaleEquation` of `Generator`, applied to
the fragmentation functions of each hadron with the kernel matrix `loTimelikeKernelMatrix`.

The Mellin transform intertwines the leading-order timelike generator with the transpose of the
leading-order anomalous-dimension matrix
(`mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast`). Integrating the evolution equation
against `z ^ n` therefore turns the `n`-th `z`-moments of the family into a solution of the
moment-space system of `MomentSpace`, at index `n`, with the matrix
`flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` at the Mellin index `n + 1`
(`isMomentSolution_zMoment_of_isTimelikeDGLAPLogScaleEquation`). The step under the integral sign
is `IsDGLAPGeneratorLogScaleEquation.hasDerivAt_mellinMoment`, so the hypotheses are a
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
* `IsTimelikeDGLAPLogScaleEquation c αs D`: for every hadron `h`, the fragmentation functions
  `D h` solve the generator equation with the kernel matrix `loTimelikeKernelMatrix c` on
  `0 < z ≤ 1`.

## Main statements

* `loTimelikeKernelMatrix_eq_transpose`: the leading-order timelike kernels are the spacelike
  ones, with the kernel matrix transposed; `loTimelikeKernelMatrix_eq_flavorBlindMatrix` gives
  its channels.
* `mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast`: at a natural index `n ≥ 2` the Mellin
  transform of the timelike generator is `flavorBlindMatrix (γ_qq) (γ_gq) (γ_qg) (γ_gg)` applied
  to the transforms of the family.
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
  have hn1ℕ : 1 < n := by omega
  have h := mellinDis_dglapGenerator_loTimelikeKernelMatrix c (σ := n) (Nat.one_lt_cast.mpr hn1ℕ)
    (by simpa only [Complex.ofReal_natCast] using hf)
    (by simpa only [Complex.ofReal_natCast] using hint)
  simp only [Complex.ofReal_natCast] at h
  rw [h, ← transpose_flavorBlindMatrix ((pqq c).moment n : ℂ),
    flavorBlindMatrix_moment_natCast_eq_gamma c hn, transpose_flavorBlindMatrix]

end KernelMatrix

/-! ### The leading-order timelike evolution equation -/

section LeadingOrder

variable (c : ColorFactors) {Hadron Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]

/-- The leading-order timelike DGLAP evolution equation in the log scale `τ = log Q²`: for every
hadron `h`, the fragmentation functions `D_h^i` of the partons into `h` solve the generator
equation `IsDGLAPGeneratorLogScaleEquation` with the kernel matrix `loTimelikeKernelMatrix c`.
That is, for `0 < z ≤ 1`,

`∂_τ D_h^i(z, e^τ) = (α_s(e^τ) / 2π) ∑_j (P^T_ij ⊗ D_h^j)(z, e^τ)`,

the kernel `P^T_ij` being that for the parton `i` to produce the parton `j`. The hadron is a
spectator, and the equation is that of the spacelike evolution with the kernel matrix
transposed. -/
def IsTimelikeDGLAPLogScaleEquation (αs : RunningCoupling) (D : Frag Hadron (Species Flavor)) :
    Prop :=
  ∀ h, IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs (D h)

/-- Characterisation of `IsTimelikeDGLAPLogScaleEquation`, whose body is not exposed. -/
theorem isTimelikeDGLAPLogScaleEquation_iff {αs : RunningCoupling}
    {D : Frag Hadron (Species Flavor)} :
    IsTimelikeDGLAPLogScaleEquation c αs D ↔
      ∀ h, IsDGLAPGeneratorLogScaleEquation (loTimelikeKernelMatrix c) αs (D h) :=
  Iff.rfl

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
    (hD : IsTimelikeDGLAPLogScaleEquation c αs D) {n : ℕ} (hn : 1 ≤ n)
    {S : DglapMomentSystem (Species Flavor)}
    (hα : S.alphaSLogScale = fun τ => αs (Real.exp τ))
    (hS : S.gamma n = flavorBlindMatrix (gammaQQ c (n + 1)) (gammaGQ c (n + 1))
      (gammaQG c (n + 1)) (gammaGG c (n + 1))) (h : Hadron)
    (hint : ∀ j τ, IntegrableOn (fun z => z ^ n * D h j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => D h j z (Real.exp τ)) (n + 1)) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z ^ n * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs (D h) i z s| ≤ bound z) :
    IsMomentSolution S n fun τ j => ((zMoment D n h j (Real.exp τ) : ℝ) : ℂ) := by
  intro i τ
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hbound i τ
  -- The `z`-moments of `D h` are its moments `mellinMoment (D h)` as a family in the partons.
  have hzmoment (j : Species Flavor) (Q2 : ℝ) :
      zMoment D n h j Q2 = PDF.mellinMoment (D h) n j Q2 := by
    rw [zMoment_eq_intervalIntegral, PDF.mellinMoment_eq_intervalIntegral]
  have hA := ((isTimelikeDGLAPLogScaleEquation_iff c).mp hD h).hasDerivAt_mellinMoment
    (Eventually.of_forall fun s => (hint i s).aestronglyMeasurable) (hint i τ) hε hb hbd
  simp only [← hzmoment] at hA
  set f : Species Flavor → ℝ → ℝ := fun j w => D h j w (Real.exp τ) with hf_def
  have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have hfconv (t : Species Flavor) : Convolution.MellinDisConvergent (f t) ((n + 1 : ℕ) : ℂ) := by
    have hre : ((n + 1 : ℕ) : ℂ).re - 1 = n := by
      rw [Complex.natCast_re, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [Convolution.mellinDisConvergent_iff_integrableOn_rpow_mul, hre]
    simpa only [hf_def, Real.rpow_natCast] using hint t τ
  have hmellin := congrFun (mellinDis_dglapGenerator_loTimelikeKernelMatrix_natCast c
    (n := n + 1) (by omega) hfconv (fun t => by rw [hcast]; exact hplus t τ)) i
  rw [hcast] at hmellin
  have hzm (t : Species Flavor) :
      Convolution.mellinDis (f t) ((n : ℂ) + 1) = ((zMoment D n h t (Real.exp τ) : ℝ) : ℂ) := by
    rw [hzmoment]
    exact Convolution.mellinDis_eq_mellinMoment (D h) n t (Real.exp τ)
  -- The moment of the right-hand side is the coupling times the Mellin transform of the generator.
  have hvalue : ((∫ z in Ioc (0 : ℝ) 1,
      z ^ n * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs (D h) i z τ : ℝ) : ℂ) =
      momentRhs S n τ (fun j => ((zMoment D n h j (Real.exp τ) : ℝ) : ℂ)) i := by
    simp_rw [dglapGeneratorRhsLogScale_def, mul_left_comm _ (αs (Real.exp τ) / (2 * Real.pi)),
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
    (hD : IsTimelikeDGLAPLogScaleEquation c αs D)
    (hint : ∀ h j τ, IntegrableOn (fun z => z * D h j z (Real.exp τ)) (Ioc 0 1))
    (hplus : ∀ h j τ, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun z => D h j z (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hbound : ∀ h i τ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioc 0 1) ∧
      ∀ᵐ z ∂volume.restrict (Ioc 0 1), ∀ s ∈ Metric.ball τ ε,
        |z * dglapGeneratorRhsLogScale (loTimelikeKernelMatrix c) αs (D h) i z s| ≤ bound z)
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
  rwa [Nat.cast_one, ← momentumMomentIndex_eq_one] at key

end LeadingOrder

end Evolution
end Factorization
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension

/-!
# The DGLAP generator and its moment-space form

The right-hand side of the DGLAP system is the operator `A : f ↦ P ⊗ f`, acting on a vector of
densities `f = (f_t)` indexed by the parton species through a matrix `P = (P_st)` of kernels,

  `(A f)_s (x) = ∑_t (P_st ⊗ f_t) (x)`.

The leading-order kernels are distributions, not functions: `P_qq` and `P_gg` carry a plus
distribution `[1 / (1 - z)]₊` and a `δ(1 - z)` term. So the entries of `P` are coefficient
functionals (`EpsilonEridani.QFT.Factorization.CoefficientFunctional`), each acting on a density
by the collinear convolution `CoefficientFunctional.convolve`. For integrable kernels this is the
`dglapOperator` of `EpsilonEridani.QFT.Factorization.Evolution.Basic`
(`dglapGenerator_ofRegular_eq_dglapOperator`); for the leading-order kernels it is the operator
that the function-valued `dglapOperator` cannot express.

The Mellin transform intertwines `A` with multiplication by the matrix of kernel moments:

  `M[A f](N) = γ(N) M[f](N)`.

This is the convolution theorem of `KernelForm.mellinDis_convolve_pairing_ofReal` applied entry
by entry, and it is what turns the integro-differential DGLAP system into the linear ordinary
differential equations of `Evolution/MomentSpace.lean`. For the leading-order kernel matrix
`loKernelMatrix`, whose flavour structure is `Particles.Parton.Species.flavorBlindMatrix`, the
moment matrix at a real index `σ > 1` is the flavour-blind matrix of the four kernel moments; at
natural indices `n ≥ 2` it is that of the four anomalous dimensions `gammaQQ`, `gammaQG`,
`gammaGQ` and `gammaGG`. Through the singlet decomposition of
`EpsilonEridani.Particles.Parton.SingletDecomposition`, the quark singlet and gluon moments of
`A f` are `γ^S(n)` (`gammaS`) applied to those of `f`, and every non-singlet combination of the
moments of `A f` is `γ_qq(n)` times the same combination of the moments of `f`.

The hypotheses are those of the convolution theorem: the transforms of the densities converge at
the index, and, for the entries with a plus part, the Mellin integrand of `[1 / (1 - z)]₊ ⊗ f_t`
converges absolutely as a double integral over the unit square. That holds for every density
`x ^ (-α) g x` with `g` Lipschitz on `(0, 1]` and `α < σ`
(`integrableOn_plusConvolveIntegrand_inv_one_sub_of_rpow_neg_mul_lipschitzOnWith` in
`CoefficientFunctional`).

## Main definitions

* `dglapGenerator C f`: the action `(C ⊗ f)_s = ∑_t C_st ⊗ f_t` of a matrix of coefficient
  functionals on a vector of densities.
* `loKernelMatrix c`: the leading-order kernel matrix on the parton species, with the per-flavour
  kernels `P_qq`, `P_qg`, `P_gq` and `P_gg` in its four flavour-blind channels.

## Main results

* `dglapGenerator_ofRegular_eq_dglapOperator`: for integrable kernels the generator is
  `dglapOperator`.
* `mellinDis_dglapGenerator`, `mellinDisConvergent_dglapGenerator`: entrywise convolution
  theorems assemble into `M[C ⊗ f](N) = m *ᵥ M[f](N)`.
* `mellinDis_dglapGenerator_loKernelMatrix`: at a real index `σ > 1`, `M[A f](σ)` is the
  flavour-blind matrix of the moments `M[P_qq](σ)`, `M[P_qg](σ)`, `M[P_gq](σ)`, `M[P_gg](σ)`
  applied to `M[f](σ)`; `mellinDisConvergent_dglapGenerator_loKernelMatrix` gives its
  convergence.
* `mellinDis_dglapGenerator_loKernelMatrix_natCast`: at natural `n ≥ 2` that matrix is the
  flavour-blind matrix of `γ_qq(n)`, `γ_qg(n)`, `γ_gq(n)`, `γ_gg(n)`.
* `singletGluon_mellinDis_dglapGenerator_loKernelMatrix`: the singlet sector evolves by `γ^S(n)`.
* `dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector`: every non-singlet
  combination evolves by `γ_qq(n)`, with no gluon mixing.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* G. Altarelli, *Partons in quantum chromodynamics*, Phys. Rep. 81 (1982) 1, §4.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Parton.Species

/-! ### The generator of a matrix of coefficient functionals -/

section General

variable {ι : Type*} [Fintype ι]

/-- The action of a matrix `C = (C_st)` of coefficient functionals on a vector `f = (f_t)` of
densities: `(C ⊗ f)_s (x) = ∑_t (C_st ⊗ f_t) (x)`, with each entry acting by the collinear
convolution `CoefficientFunctional.convolve`. For the matrix of splitting kernels this is the
right-hand side of the DGLAP system, without the coupling. -/
noncomputable def dglapGenerator (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ι)
    (x : ℝ) : ℝ :=
  ∑ t, CoefficientFunctional.convolve (C s t) (f t) x

/-- Unfolding lemma for `dglapGenerator`, whose body is not exposed. -/
theorem dglapGenerator_apply (C : Matrix ι ι CoefficientFunctional) (f : ι → ℝ → ℝ) (s : ι)
    (x : ℝ) : dglapGenerator C f s x = ∑ t, CoefficientFunctional.convolve (C s t) (f t) x :=
  (rfl)

/-- If every entry `C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N`, so does
the component `(C ⊗ f)_s`. -/
theorem mellinDisConvergent_dglapGenerator {C : Matrix ι ι CoefficientFunctional}
    {f : ι → ℝ → ℝ} {N : ℂ} (s : ι)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N) :
    Convolution.MellinDisConvergent (dglapGenerator C f s) N := by
  rw [Convolution.mellinDisConvergent_def]
  refine (integrable_finsetSum Finset.univ fun t _ => (hconv t :)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [dglapGenerator_apply, Complex.ofReal_sum, Finset.mul_sum]

/-- **The moment transform intertwines the generator with a moment matrix.** If every entry
`C_st ⊗ f_t` of the row `s` has a convergent Mellin transform at `N` equal to `m_st M[f_t](N)`,
then `M[(C ⊗ f)_s](N) = (m *ᵥ M[f](N))_s`. -/
theorem mellinDis_dglapGenerator {C : Matrix ι ι CoefficientFunctional} {f : ι → ℝ → ℝ} {N : ℂ}
    {m : Matrix ι ι ℂ} (s : ι)
    (hconv : ∀ t,
      Convolution.MellinDisConvergent (CoefficientFunctional.convolve (C s t) (f t)) N)
    (hmul : ∀ t, Convolution.mellinDis (CoefficientFunctional.convolve (C s t) (f t)) N =
      m s t * Convolution.mellinDis (f t) N) :
    Convolution.mellinDis (dglapGenerator C f s) N =
      (m *ᵥ fun t => Convolution.mellinDis (f t) N) s := by
  have h := Convolution.mellinDis_finsetSum Finset.univ
    (fun t => CoefficientFunctional.convolve (C s t) (f t)) N fun t _ => hconv t
  simp only [mulVec, dotProduct, ← hmul]
  exact h

end General

/-- **Integrable kernels.** For a matrix of integrable splitting functions `P_st` at the scale
`Q2`, acting through `CoefficientFunctional.ofRegular`, the generator is the DGLAP operator
`dglapOperator P f` of `EpsilonEridani.QFT.Factorization.Evolution.Basic` at every positive
momentum fraction. -/
theorem dglapGenerator_ofRegular_eq_dglapOperator {Flavor : Type} [Fintype Flavor]
    (P : SplittingKernel Flavor) (f : Particles.Parton.PDF.Pdf Flavor) (Q2 : ℝ) (s : Flavor)
    {x : ℝ} (hx : 0 < x) :
    dglapGenerator (Matrix.of fun s t => CoefficientFunctional.ofRegular fun y => P s t y Q2)
        (fun t z => f t z Q2) s x =
      dglapOperator P f s x Q2 := by
  rw [dglapGenerator_apply, dglapOperator]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.of_apply]
  exact ((Convolution.isCollinearKernel_collinearKernel _).convolveAt_eq_convolve_ofRegular _
    hx).symm

/-! ### The leading-order generator -/

section LeadingOrder

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order splitting-kernel matrix on the parton species: `P_qq` between a quark (or
antiquark) and itself, the per-flavour `P_qg` from the gluon to each quark and antiquark, `P_gq`
from each quark and antiquark to the gluon, `P_gg` from the gluon to itself, and zero between
different quark species. The entry in row `s` and column `t` is the kernel for finding `s` inside
`t`, acting on test functions by `KernelForm.pairing`. -/
noncomputable def loKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing

/-- Unfolding lemma for `loKernelMatrix`, whose body is not exposed. -/
theorem loKernelMatrix_def :
    loKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing :=
  (rfl)

/-- The zero entries of the kernel matrix contribute nothing to the moment-space form. -/
private theorem mellinDis_convolve_zero (g : ℝ → ℝ) (N : ℂ) :
    Convolution.MellinDisConvergent (CoefficientFunctional.convolve 0 g) N ∧
      Convolution.mellinDis (CoefficientFunctional.convolve 0 g) N =
        0 * Convolution.mellinDis g N := by
  have h : CoefficientFunctional.convolve 0 g = fun _ => 0 :=
    funext (CoefficientFunctional.convolve_zero g)
  rw [h, Convolution.mellinDis_zero, zero_mul]
  exact ⟨Convolution.mellinDisConvergent_zero N, rfl⟩

/-- The convolution theorem for one kernel entry, at a real index, in the form consumed by
`mellinDis_dglapGenerator`. -/
private theorem mellinDis_convolve_pairing_entry (P : KernelForm) {g : ℝ → ℝ} {σ : ℝ}
    (hr : Convolution.MellinDisConvergent P.regular σ) (hg : Convolution.MellinDisConvergent g σ)
    (hint : IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) g σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    Convolution.MellinDisConvergent (CoefficientFunctional.convolve P.pairing g) σ ∧
      Convolution.mellinDis (CoefficientFunctional.convolve P.pairing g) σ =
        (P.moment σ : ℂ) * Convolution.mellinDis g σ :=
  ⟨P.mellinDisConvergent_convolve_pairing hr hg (Or.inr hint),
    P.mellinDis_convolve_pairing_ofReal hr hg (Or.inr hint)⟩

/-- Every entry of `loKernelMatrix` satisfies the convolution theorem at a real index `σ > 1`,
with the flavour-blind matrix of the kernel moments as moment matrix. -/
private theorem mellinDis_convolve_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hσ : 1 < σ) (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) (s t : Species Flavor) :
    Convolution.MellinDisConvergent
        (CoefficientFunctional.convolve (loKernelMatrix c s t) (f t)) σ ∧
      Convolution.mellinDis (CoefficientFunctional.convolve (loKernelMatrix c s t) (f t)) σ =
        flavorBlindMatrix ((pqq c).moment σ : ℂ) ((pqg c).moment σ) ((pgq c).moment σ)
          ((pgg c).moment σ) s t * Convolution.mellinDis (f t) σ := by
  have hσ0 : (0 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hσ1 : (1 : ℝ) < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  have hqq := mellinDis_convolve_pairing_entry (pqq c)
    (mellinDisConvergent_pqq_regular c hσ0) (hf t) (hint t)
  have hqg := mellinDis_convolve_pairing_entry (pqg c)
    (mellinDisConvergent_pqg_regular c hσ0) (hf t) (hint t)
  have hgq := mellinDis_convolve_pairing_entry (pgq c)
    (mellinDisConvergent_pgq_regular c hσ1) (hf t) (hint t)
  have hgg := mellinDis_convolve_pairing_entry (pgg c)
    (mellinDisConvergent_pgg_regular c hσ1) (hf t) (hint t)
  have h0 := mellinDis_convolve_zero (f t) σ
  rw [loKernelMatrix_def]
  rcases s with i | i | _ <;> rcases t with j | j | _
  · simp only [flavorBlindMatrix_quark_quark]
    split_ifs
    exacts [hqq, h0]
  · simpa only [flavorBlindMatrix_quark_antiquark] using h0
  · simpa only [flavorBlindMatrix_quark_gluon] using hqg
  · simpa only [flavorBlindMatrix_antiquark_quark] using h0
  · simp only [flavorBlindMatrix_antiquark_antiquark]
    split_ifs
    exacts [hqq, h0]
  · simpa only [flavorBlindMatrix_antiquark_gluon] using hqg
  · simpa only [flavorBlindMatrix_gluon_quark] using hgq
  · simpa only [flavorBlindMatrix_gluon_antiquark] using hgq
  · simpa only [flavorBlindMatrix_gluon_gluon] using hgg

variable [Fintype Flavor]

/-- At a real index `σ > 1`, at which the transforms of the densities converge and the Mellin
integrands of `[1 / (1 - z)]₊ ⊗ f_t` converge absolutely, every component of the leading-order
generator `A f` has a convergent Mellin transform. -/
theorem mellinDisConvergent_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hσ : 1 < σ) (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) (s : Species Flavor) :
    Convolution.MellinDisConvergent (dglapGenerator (loKernelMatrix c) f s) σ :=
  mellinDisConvergent_dglapGenerator s
    fun t => (mellinDis_convolve_loKernelMatrix c hσ hf hint s t).1

/-- **The leading-order generator in moment space, at a real index.** For `σ > 1`, if the
transforms of the densities converge at `σ` and the Mellin integrands of `[1 / (1 - z)]₊ ⊗ f_t`
converge absolutely, then `M[A f](σ)` is the flavour-blind matrix of the kernel moments
`M[P_qq](σ)`, `M[P_qg](σ)`, `M[P_gq](σ)`, `M[P_gg](σ)` applied to `M[f](σ)`. -/
theorem mellinDis_dglapGenerator_loKernelMatrix {f : Species Flavor → ℝ → ℝ} {σ : ℝ}
    (hσ : 1 < σ) (hf : ∀ t, Convolution.MellinDisConvergent (f t) σ)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) σ)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) σ) =
      flavorBlindMatrix ((pqq c).moment σ : ℂ) ((pqg c).moment σ) ((pgq c).moment σ)
          ((pgg c).moment σ) *ᵥ
        fun t => Convolution.mellinDis (f t) σ :=
  funext fun s => mellinDis_dglapGenerator s
    (fun t => (mellinDis_convolve_loKernelMatrix c hσ hf hint s t).1)
    (fun t => (mellinDis_convolve_loKernelMatrix c hσ hf hint s t).2)

/-- **The moment transform intertwines the leading-order generator with the anomalous-dimension
matrix.** At a natural index `n ≥ 2`, under the hypotheses of
`mellinDis_dglapGenerator_loKernelMatrix`, `M[A f](n) = γ(n) M[f](n)`, with `γ(n)` the
flavour-blind matrix of the anomalous dimensions `γ_qq(n)`, `γ_qg(n)`, `γ_gq(n)` and `γ_gg(n)`. -/
theorem mellinDis_dglapGenerator_loKernelMatrix_natCast {f : Species Flavor → ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) n) =
      flavorBlindMatrix (gammaQQ c n) (gammaQG c n) (gammaGQ c n) (gammaGG c n) *ᵥ
        fun t => Convolution.mellinDis (f t) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h := mellinDis_dglapGenerator_loKernelMatrix c (σ := n) hn1
    (by simpa only [Complex.ofReal_natCast] using hf)
    (by simpa only [Complex.ofReal_natCast] using hint)
  have hqg := gammaQG_ofReal_eq_moment c hn0
  have hgq := gammaGQ_ofReal_eq_moment c hn1
  simp only [Complex.ofReal_natCast] at h hqg hgq
  rw [h, ← gammaQQ_natCast_eq_moment c (by omega), ← hqg, ← hgq,
    ← gammaGG_natCast_eq_moment c hn]

/-- **The singlet sector evolves by `γ^S`.** When `n_f` is the number of quark flavours, at a
natural index `n ≥ 2` and under the hypotheses of `mellinDis_dglapGenerator_loKernelMatrix`, the
quark singlet and gluon moments of `A f` are the singlet anomalous-dimension matrix `γ^S(n)`
applied to those of `f`. -/
theorem singletGluon_mellinDis_dglapGenerator_loKernelMatrix
    (hnf : (Fintype.card Flavor : ℂ) = c.nF) {f : Species Flavor → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    singletGluon (fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) n) =
      gammaS c n *ᵥ singletGluon fun t => Convolution.mellinDis (f t) n := by
  rw [mellinDis_dglapGenerator_loKernelMatrix_natCast c hn hf hint,
    singletGluon_flavorBlindMatrix_mulVec_eq_gammaS_mulVec c hnf]

/-- **Non-singlet combinations evolve by `γ_qq`.** At a natural index `n ≥ 2` and under the
hypotheses of `mellinDis_dglapGenerator_loKernelMatrix`, for every non-singlet `w` (such as a
valence combination `q_i - qbar_i` of a quark and its antiquark, or a flavour difference) the
combination `w ⬝ᵥ M[A f](n)` of the moments of `A f` is `γ_qq(n)` times the same combination of
the moments of `f`: the gluon does not mix with it. -/
theorem dotProduct_mellinDis_dglapGenerator_loKernelMatrix_of_mem_nonSingletSector
    {w : Species Flavor → ℂ} (hw : w ∈ nonSingletSector) {f : Species Flavor → ℝ → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hf : ∀ t, Convolution.MellinDisConvergent (f t) n)
    (hint : ∀ t, IntegrableOn
      (CoefficientFunctional.plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f t) n)
      (Ioc 0 1 ×ˢ Ioc 0 1)) :
    (w ⬝ᵥ fun s => Convolution.mellinDis (dglapGenerator (loKernelMatrix c) f s) n) =
      gammaQQ c n * (w ⬝ᵥ fun t => Convolution.mellinDis (f t) n) := by
  rw [mellinDis_dglapGenerator_loKernelMatrix_natCast c hn hf hint,
    dotProduct_flavorBlindMatrix_mulVec_of_mem_nonSingletSector _ _ _ _ hw]

end LeadingOrder

end Evolution
end Factorization
end QFT
end EpsilonEridani

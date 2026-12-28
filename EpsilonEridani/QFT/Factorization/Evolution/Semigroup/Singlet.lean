/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.Analysis.Semigroups.FiniteProduct
public import EpsilonEridani.QFT.Factorization.Evolution.Generator
public import EpsilonEridani.QFT.Factorization.Evolution.Semigroup.NonSinglet
public import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

/-!
# The leading-order singlet evolution semigroup

On pairs of weighted integrable densities in the order `(Σ, g)`, the diagonal quark kernel and
the gluon plus term generate independent contraction semigroups. The other entries are bounded
operators: convolution with the regular parts of `P_qg^S`, `P_gq` and `P_gg`, and the local
delta term of `P_gg`. Their Mellin moments converge for `1 < σ`, which is the weight restriction
in the construction. TauCeti's bounded perturbation theorem combines these operators into a
strongly continuous singlet evolution semigroup in the integrated coupling.

The generator graph is characterised by multiplication by `gammaS` on the line `Re N = σ`.
For densities with absolutely convergent plus convolutions it acts by the leading-order matrix
of splitting kernels.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer (2000), Theorem III.1.3.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups Matrix
open scoped NNReal

namespace EpsilonEridani.QFT.Factorization.Evolution

open EpsilonEridani.QFT.Factorization.Convolution CoefficientFunctional QCD

variable (c : ColorFactors) {σ : ℝ} {N : ℂ}

private theorem convergent_qg (hN : 0 < N.re) :
    MellinDisConvergent (pqgSinglet c).regular N := by
  rw [pqgSinglet_def, KernelForm.smul_regular]
  exact (mellinDisConvergent_pqg_regular c hN).const_mul _

private theorem ae_nonneg_gluonPlus (hcA : 0 ≤ c.cA) :
    ∀ᵐ z ∂volume.restrict (Ioc 0 1), 0 ≤ (pgg c).plusCoeff * (1 - z)⁻¹ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [pgg_plusCoeff]
  exact mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hz.2))

private theorem integrableOn_gluonPlus :
    IntegrableOn (fun z => (pgg c).plusCoeff * (1 - z)⁻¹ * (1 - z)) (Ioc 0 1) := by
  refine (integrableOn_const (C := (pgg c).plusCoeff) (by simp)).congr ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz1
  rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hz1.symm), mul_one]

private def singletDiagonal (hcF : 0 ≤ c.cF) (hcA : 0 ≤ c.cA) (hσ : 1 ≤ σ) :
    ContractionSemigroup (Fin 2 → DensitySpace σ) :=
  piContractionSemigroup ![nonSingletSemigroup c hcF hσ,
    plusSemigroup (ae_nonneg_gluonPlus c hcA) (integrableOn_gluonPlus c) hσ]

private def singletBounded (hσ : 1 < σ) :
    (Fin 2 → DensitySpace σ) →L[ℝ] (Fin 2 → DensitySpace σ) :=
  ContinuousLinearMap.pi ![
    (mellinConvL (convergent_qg c (N := σ) (by simpa using zero_lt_one.trans hσ))).comp
      (ContinuousLinearMap.proj 1),
    (mellinConvL (mellinDisConvergent_pgq_regular c (N := σ) (by simpa))).comp
      (ContinuousLinearMap.proj 0) +
    (mellinConvL (mellinDisConvergent_pgg_regular c (N := σ) (by simpa)) +
      (pgg c).deltaCoeff • 1).comp (ContinuousLinearMap.proj 1)]

variable (hcF : 0 ≤ c.cF) (hcA : 0 ≤ c.cA) (hσ : 1 < σ)

/-- The leading-order singlet semigroup on the weighted density vector `(Σ, g)`, in the
integrated coupling. Its generator is the bounded perturbation of the diagonal semigroup by
the regular off-diagonal kernels and the regular and delta terms of the gluon kernel. -/
def singletSemigroup : StronglyContinuousSemigroup (Fin 2 → DensitySpace σ) :=
  ((singletDiagonal c hcF hcA hσ.le).exists_generator_eq_vadd (singletBounded c hσ)).choose

private theorem generator_singletSemigroup :
    (singletSemigroup c hcF hcA hσ).generator =
      (singletBounded c hσ : (Fin 2 → DensitySpace σ) →ₗ[ℝ] (Fin 2 → DensitySpace σ)) +ᵥ
        (singletDiagonal c hcF hcA hσ.le).generator :=
  ((singletDiagonal c hcF hcA hσ.le).exists_generator_eq_vadd (singletBounded c hσ)).choose_spec.1

private theorem mem_graph_diagonal_iff (hσ₀ : 1 ≤ σ) {f g : Fin 2 → DensitySpace σ} :
    (f, g) ∈ (singletDiagonal c hcF hcA hσ₀).generator.graph ↔
      (∀ (N : ℂ) (hN : N.re = σ),
        mellinDisL hN.ge (g 0) = gammaQQ c N * mellinDisL hN.ge (f 0)) ∧
      (∀ (N : ℂ) (hN : N.re = σ),
        mellinDisL hN.ge (g 1) =
          ((pgg c).plusCoeff * (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z))) *
            mellinDisL hN.ge (f 1)) := by
  rw [singletDiagonal, mem_graph_generator_piContractionSemigroup_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_graph_generator_nonSingletSemigroup_iff, mem_graph_generator_plusSemigroup_iff]
  apply and_congr_right
  intro _
  refine forall₂_congr fun N hN => ?_
  have hm :
      (∫ z in (0 : ℝ)..1, ((pgg c).plusCoeff * (1 - z)⁻¹ : ℝ) *
          ((z : ℂ) ^ (N - 1) - 1)) =
        (pgg c).plusCoeff * (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    push_cast
    ring
  rw [hm]

private theorem mellinDisL_singletBounded_zero (hN : σ ≤ N.re) (f : Fin 2 → DensitySpace σ) :
    mellinDisL hN (singletBounded c hσ f 0) = gammaQGSinglet c N * mellinDisL hN (f 1) := by
  simp only [singletBounded, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mellinDisL_mellinConvL]
  rw [gammaQGSinglet_eq_complexMoment c (by linarith),
    KernelForm.complexMoment_eq_mellinDis_regular
      (pqgSinglet_plusCoeff c) (pqgSinglet_deltaCoeff c)]

private theorem mellinDisL_singletBounded_one (hN : σ ≤ N.re) (f : Fin 2 → DensitySpace σ) :
    mellinDisL hN (singletBounded c hσ f 1) =
      gammaGQ c N * mellinDisL hN (f 0) +
        (mellinDis (pgg c).regular N + (pgg c).deltaCoeff) * mellinDisL hN (f 1) := by
  calc
    _ = mellinDis (pgq c).regular N * mellinDisL hN (f 0) +
        (mellinDis (pgg c).regular N * mellinDisL hN (f 1) +
          (pgg c).deltaCoeff * mellinDisL hN (f 1)) := by
      simp [singletBounded, ContinuousLinearMap.one_def, Complex.real_smul,
        -pgq_regular, -pgg_regular, -pgg_deltaCoeff]
    _ = _ := by
      rw [gammaGQ_eq_complexMoment c (hσ.trans_le hN),
        KernelForm.complexMoment_eq_mellinDis_regular (pgq_plusCoeff c) (pgq_deltaCoeff c)]
      ring

/-- The singlet generator is multiplication by the singlet anomalous dimension in moment space.
This characterises its graph, including the domain, using only the line `Re N = σ`. -/
theorem mem_graph_generator_singletSemigroup_iff {f g : Fin 2 → DensitySpace σ} :
    (f, g) ∈ (singletSemigroup c hcF hcA hσ).generator.graph ↔
      ∀ (N : ℂ) (hN : N.re = σ),
        (fun i => mellinDisL hN.ge (g i)) = gammaS c N *ᵥ (fun i => mellinDisL hN.ge (f i)) := by
  rw [generator_singletSemigroup]
  have hgraph : (f, g) ∈ ((singletBounded c hσ :
        (Fin 2 → DensitySpace σ) →ₗ[ℝ] (Fin 2 → DensitySpace σ)) +ᵥ
        (singletDiagonal c hcF hcA hσ.le).generator).graph ↔
      (f, g - singletBounded c hσ f) ∈ (singletDiagonal c hcF hcA hσ.le).generator.graph := by
    simp only [LinearPMap.mem_graph_iff, LinearPMap.vadd_apply,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, eq_sub_of_add_eq (by simpa [add_comm] using hx)⟩
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, by simpa [add_comm] using (eq_sub_iff_add_eq.mp hx)⟩
  rw [hgraph, mem_graph_diagonal_iff]
  simp only [Pi.sub_apply, map_sub, mellinDisL_singletBounded_zero, mellinDisL_singletBounded_one,
    funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    gammaS_zero_zero, gammaS_zero_one, gammaS_one_zero, gammaS_one_one]
  rw [← forall_and]
  refine forall_congr' fun N => ?_
  rw [← forall_and]
  refine forall_congr' fun hN => ?_
  rw [gammaGG_eq_complexMoment c (hσ.trans_le hN.ge), KernelForm.complexMoment_def]
  constructor <;> rintro ⟨hq, hg⟩ <;> constructor
  · linear_combination hq
  · linear_combination hg
  · linear_combination hq
  · linear_combination hg

/-- The leading-order splitting kernels in the basis `(Σ, g)`. The upper right entry includes
the quark and antiquark multiplicity `2 n_f`. -/
def loSingletKernelMatrix : Matrix (Fin 2) (Fin 2) KernelForm :=
  !![pqq c, pqgSinglet c; pgq c, pgg c]

/-- The entries of the singlet kernel matrix in daughter-by-parent order. -/
@[simp]
theorem loSingletKernelMatrix_def :
    loSingletKernelMatrix c = !![pqq c, pqgSinglet c; pgq c, pgg c] :=
  (rfl)

private theorem convergent_loSingletKernelMatrix_regular (hN : 1 < N.re) (i j : Fin 2) :
    MellinDisConvergent (loSingletKernelMatrix c i j).regular N := by
  have hN0 := zero_lt_one.trans hN
  fin_cases i <;> fin_cases j <;>
    simp only [loSingletKernelMatrix_def, Matrix.of_apply]
  · exact mellinDisConvergent_pqq_regular c hN0
  · exact convergent_qg c hN0
  · exact mellinDisConvergent_pgq_regular c hN
  · exact mellinDisConvergent_pgg_regular c hN

private theorem complexMoment_loSingletKernelMatrix (hN : 1 < N.re) (i j : Fin 2) :
    (loSingletKernelMatrix c i j).complexMoment N = gammaS c N i j := by
  have hN0 := zero_lt_one.trans hN
  fin_cases i <;> fin_cases j <;>
    simp [gammaQQ_eq_complexMoment c hN0, gammaQGSinglet_eq_complexMoment c hN0,
      gammaGQ_eq_complexMoment c hN, gammaGG_eq_complexMoment c hN]

/-- On densities for which the plus convolutions converge absolutely, the singlet generator acts
by the convolution of the leading-order splitting matrix with the density vector. An entry with
zero plus coefficient requires only convergence of the density's Mellin transform. -/
theorem toDensitySpace_mem_graph_generator_singletSemigroup {f : Fin 2 → ℝ → ℝ}
    (hf : ∀ i, MellinDisConvergent (f i) σ)
    (hint : ∀ i j, (loSingletKernelMatrix c i j).plusCoeff = 0 ∨
      IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f j) σ)
        (Ioc 0 1 ×ˢ Ioc 0 1)) :
    ∃ hP : ∀ i, MellinDisConvergent
      (dglapGenerator ((loSingletKernelMatrix c).map KernelForm.pairing) f i) σ,
      ((fun i => (hf i).toDensitySpace), (fun i => (hP i).toDensitySpace)) ∈
        (singletSemigroup c hcF hcA hσ).generator.graph := by
  let P := loSingletKernelMatrix c
  have hintN {N : ℂ} (hN : N.re = σ) (i j : Fin 2) :
      (P i j).plusCoeff = 0 ∨ IntegrableOn
        (plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f j) N) (Ioc 0 1 ×ˢ Ioc 0 1) :=
    (hint i j).imp_right fun hj =>
      integrableOn_plusConvolveIntegrand_of_re_le_re hj (by simp [hN])
  have hconv {N : ℂ} (hN : N.re = σ) (i j : Fin 2) :
      MellinDisConvergent (convolve (P i j).pairing (f j)) N :=
    (P i j).mellinDisConvergent_convolve_pairing
      (convergent_loSingletKernelMatrix_regular c (by rwa [hN]) i j)
      ((hf j).of_re_le_re (by simp [hN]))
      (hintN hN i j)
  refine ⟨fun i => mellinDisConvergent_dglapGenerator i (hconv (Complex.ofReal_re σ) i),
    (mem_graph_generator_singletSemigroup_iff c hcF hcA hσ).2 fun N hN => ?_⟩
  funext i
  simp only [mellinDisL_toDensitySpace]
  refine mellinDis_dglapGenerator i (hconv hN i) fun j => ?_
  rw [← complexMoment_loSingletKernelMatrix c (by rwa [hN]) i j]
  exact (P i j).mellinDis_convolve_pairing
    (convergent_loSingletKernelMatrix_regular c (by rwa [hN]) i j)
    ((hf j).of_re_le_re (by simp [hN]))
    (hintN hN i j)

end EpsilonEridani.QFT.Factorization.Evolution

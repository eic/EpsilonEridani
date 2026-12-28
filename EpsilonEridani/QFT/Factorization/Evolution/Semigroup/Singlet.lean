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

The generator graph is characterised by multiplication by `gammaS` on the line `Re N = σ`,
with the same moment identity throughout `σ ≤ Re N`. This is the singlet block of the
full-flavour moment generator described by `singletGluon_mellinDis_dglapGenerator_loKernelMatrix`.
For densities with absolutely convergent plus convolutions the generator acts by the
leading-order matrix of splitting kernels.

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

private def singletDiagonal (hcF : 0 ≤ c.cF) (hcA : 0 ≤ c.cA) (hσ : 1 ≤ σ) :
    ContractionSemigroup (Fin 2 → DensitySpace σ) :=
  piContractionSemigroup ![nonSingletSemigroup c hcF hσ,
    plusSemigroup (ae_nonneg_pgg_plusWeight c hcA)
      (integrableOn_pgg_plusWeight_mul_one_sub c) hσ]

/-- The bounded part of the singlet generator: regular off-diagonal convolutions and the
regular and delta contributions of the gluon diagonal entry. -/
def singletBoundedPerturbation (hσ : 1 < σ) :
    (Fin 2 → DensitySpace σ) →L[ℝ] (Fin 2 → DensitySpace σ) :=
  ContinuousLinearMap.pi ![
    (mellinConvL (mellinDisConvergent_pqgSinglet_regular c (N := σ)
      (by simpa using zero_lt_one.trans hσ))).comp (ContinuousLinearMap.proj 1),
    (mellinConvL (mellinDisConvergent_pgq_regular c (N := σ) (by simpa))).comp
      (ContinuousLinearMap.proj 0) +
    (mellinConvL (mellinDisConvergent_pgg_regular c (N := σ) (by simpa)) +
      (pgg c).deltaCoeff • 1).comp (ContinuousLinearMap.proj 1)]

/-- The singlet-quark coordinate of the bounded perturbation is the regular quark-from-gluon
convolution. -/
@[simp] theorem singletBoundedPerturbation_apply_zero (hσ : 1 < σ)
    (f : Fin 2 → DensitySpace σ) :
    singletBoundedPerturbation c hσ f 0 =
      mellinConvL (mellinDisConvergent_pqgSinglet_regular c (N := σ)
        (by simpa using zero_lt_one.trans hσ)) (f 1) := by
  simp only [singletBoundedPerturbation, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- The gluon coordinate of the bounded perturbation is the sum of the regular gluon-from-quark
convolution and the regular and delta contributions of the gluon diagonal kernel. -/
@[simp] theorem singletBoundedPerturbation_apply_one (hσ : 1 < σ)
    (f : Fin 2 → DensitySpace σ) :
    singletBoundedPerturbation c hσ f 1 =
      mellinConvL (mellinDisConvergent_pgq_regular c (N := σ) (by simpa)) (f 0) +
        (mellinConvL (mellinDisConvergent_pgg_regular c (N := σ) (by simpa)) (f 1) +
          (pgg c).deltaCoeff • f 1) := by
  simp [singletBoundedPerturbation, ContinuousLinearMap.one_def,
    -pgq_regular, -pgg_regular, -pgg_deltaCoeff]

variable (hcF : 0 ≤ c.cF) (hcA : 0 ≤ c.cA) (hσ : 1 < σ)

/-- The leading-order singlet semigroup on the weighted density vector `(Σ, g)`, in the
integrated coupling. Its generator is the bounded perturbation of the diagonal semigroup by
the regular off-diagonal kernels and the regular and delta terms of the gluon kernel. -/
def singletSemigroup : StronglyContinuousSemigroup (Fin 2 → DensitySpace σ) :=
  ((singletDiagonal c hcF hcA hσ.le).exists_generator_eq_vadd
    (singletBoundedPerturbation c hσ)).choose

/-- The singlet semigroup has growth rate bounded by the norm of the bounded perturbation,
with prefactor one. -/
theorem hasGrowthBound_singletSemigroup :
    (singletSemigroup c hcF hcA hσ).HasGrowthBound ‖singletBoundedPerturbation c hσ‖ 1 :=
  ((singletDiagonal c hcF hcA hσ.le).exists_generator_eq_vadd
    (singletBoundedPerturbation c hσ)).choose_spec.2

private theorem generator_singletSemigroup :
    (singletSemigroup c hcF hcA hσ).generator =
      (singletBoundedPerturbation c hσ :
        (Fin 2 → DensitySpace σ) →ₗ[ℝ] (Fin 2 → DensitySpace σ)) +ᵥ
        (singletDiagonal c hcF hcA hσ.le).generator :=
  ((singletDiagonal c hcF hcA hσ.le).exists_generator_eq_vadd
    (singletBoundedPerturbation c hσ)).choose_spec.1

private theorem mellinDisL_singletBoundedPerturbation_zero (hN : σ ≤ N.re)
    (f : Fin 2 → DensitySpace σ) :
    mellinDisL hN (singletBoundedPerturbation c hσ f 0) =
      gammaQGSinglet c N * mellinDisL hN (f 1) := by
  simp only [singletBoundedPerturbation_apply_zero, mellinDisL_mellinConvL]
  rw [gammaQGSinglet_eq_complexMoment c (by linarith),
    KernelForm.complexMoment_eq_mellinDis_regular
      (pqgSinglet_plusCoeff c) (pqgSinglet_deltaCoeff c)]

private theorem mellinDisL_singletBoundedPerturbation_one (hN : σ ≤ N.re)
    (f : Fin 2 → DensitySpace σ) :
    mellinDisL hN (singletBoundedPerturbation c hσ f 1) =
      gammaGQ c N * mellinDisL hN (f 0) +
        (mellinDis (pgg c).regular N + (pgg c).deltaCoeff) * mellinDisL hN (f 1) := by
  calc
    _ = mellinDis (pgq c).regular N * mellinDisL hN (f 0) +
        (mellinDis (pgg c).regular N * mellinDisL hN (f 1) +
          (pgg c).deltaCoeff * mellinDisL hN (f 1)) := by
      simp [Complex.real_smul, -pgq_regular, -pgg_regular, -pgg_deltaCoeff]
    _ = _ := by
      rw [gammaGQ_eq_complexMoment c (hσ.trans_le hN),
        KernelForm.complexMoment_eq_mellinDis_regular (pgq_plusCoeff c) (pgq_deltaCoeff c)]
      ring

private theorem mem_graph_singletSemigroup_iff_diagonal {f g : Fin 2 → DensitySpace σ} :
    (f, g) ∈ (singletSemigroup c hcF hcA hσ).generator.graph ↔
      (f 0, g 0 - singletBoundedPerturbation c hσ f 0) ∈
        (nonSingletSemigroup c hcF hσ.le).generator.graph ∧
      (f 1, g 1 - singletBoundedPerturbation c hσ f 1) ∈
        (plusSemigroup (ae_nonneg_pgg_plusWeight c hcA)
          (integrableOn_pgg_plusWeight_mul_one_sub c) hσ.le).generator.graph := by
  rw [generator_singletSemigroup]
  have hgraph : (f, g) ∈ ((singletBoundedPerturbation c hσ :
        (Fin 2 → DensitySpace σ) →ₗ[ℝ] (Fin 2 → DensitySpace σ)) +ᵥ
        (singletDiagonal c hcF hcA hσ.le).generator).graph ↔
      (f, g - singletBoundedPerturbation c hσ f) ∈
        (singletDiagonal c hcF hcA hσ.le).generator.graph := by
    simp only [LinearPMap.mem_graph_iff, LinearPMap.vadd_apply,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, eq_sub_of_add_eq (by simpa [add_comm] using hx)⟩
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, by simpa [add_comm] using (eq_sub_iff_add_eq.mp hx)⟩
  rw [hgraph, singletDiagonal, piContractionSemigroup_toStronglyContinuousSemigroup,
    mem_graph_generator_piStronglyContinuousSemigroup_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]

private theorem mellinDisL_singlet_eq_iff (hN : σ ≤ N.re) (f g : Fin 2 → DensitySpace σ) :
    (fun i => mellinDisL hN (g i)) = gammaS c N *ᵥ (fun i => mellinDisL hN (f i)) ↔
      mellinDisL hN (g 0 - singletBoundedPerturbation c hσ f 0) =
        gammaQQ c N * mellinDisL hN (f 0) ∧
      mellinDisL hN (g 1 - singletBoundedPerturbation c hσ f 1) =
        (∫ z in (0 : ℝ)..1, ((pgg c).plusCoeff * (1 - z)⁻¹ : ℝ) *
          ((z : ℂ) ^ (N - 1) - 1)) * mellinDisL hN (f 1) := by
  have hm :
      (∫ z in (0 : ℝ)..1, ((pgg c).plusCoeff * (1 - z)⁻¹ : ℝ) *
          ((z : ℂ) ^ (N - 1) - 1)) =
        (pgg c).plusCoeff * (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    push_cast
    ring
  simp only [map_sub, mellinDisL_singletBoundedPerturbation_zero,
    mellinDisL_singletBoundedPerturbation_one,
    funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    gammaS_zero_zero, gammaS_zero_one, gammaS_one_zero, gammaS_one_one]
  rw [gammaGG_eq_complexMoment c (hσ.trans_le hN), KernelForm.complexMoment_def, hm]
  constructor <;> rintro ⟨hq, hg⟩ <;> constructor
  · linear_combination hq
  · linear_combination hg
  · linear_combination hq
  · linear_combination hg

/-- On the generator graph, the Mellin transform intertwines the singlet generator with
the singlet anomalous-dimension matrix at every index with `σ ≤ Re N`. -/
theorem mellinDisL_eq_of_mem_graph_generator_singletSemigroup {f g : Fin 2 → DensitySpace σ}
    (hfg : (f, g) ∈ (singletSemigroup c hcF hcA hσ).generator.graph) (hN : σ ≤ N.re) :
    (fun i => mellinDisL hN (g i)) = gammaS c N *ᵥ (fun i => mellinDisL hN (f i)) := by
  obtain ⟨hq, hg⟩ := (mem_graph_singletSemigroup_iff_diagonal c hcF hcA hσ).1 hfg
  exact (mellinDisL_singlet_eq_iff c hσ hN f g).2
    ⟨mellinDisL_eq_of_mem_graph_generator_nonSingletSemigroup c hcF hσ.le hq hN,
      mellinDisL_eq_of_mem_graph_generator_plusSemigroup _ _ hσ.le hg hN⟩

/-- The singlet generator is multiplication by the singlet anomalous dimension in moment space.
This characterises its graph, including the domain, using only the line `Re N = σ`. -/
theorem mem_graph_generator_singletSemigroup_iff {f g : Fin 2 → DensitySpace σ} :
    (f, g) ∈ (singletSemigroup c hcF hcA hσ).generator.graph ↔
      ∀ (N : ℂ) (hN : N.re = σ),
        (fun i => mellinDisL hN.ge (g i)) = gammaS c N *ᵥ (fun i => mellinDisL hN.ge (f i)) := by
  refine ⟨fun hfg _ hN =>
    mellinDisL_eq_of_mem_graph_generator_singletSemigroup c hcF hcA hσ hfg hN.ge, ?_⟩
  intro hfg
  have hdiag N (hN : N.re = σ) := (mellinDisL_singlet_eq_iff c hσ hN.ge f g).1 (hfg N hN)
  rw [mem_graph_singletSemigroup_iff_diagonal, mem_graph_generator_nonSingletSemigroup_iff,
    mem_graph_generator_plusSemigroup_iff]
  exact ⟨fun N hN => (hdiag N hN).1, fun N hN => (hdiag N hN).2⟩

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
      (mellinDisConvergent_loSingletKernelMatrix_regular c (by rwa [hN]) i j)
      ((hf j).of_re_le_re (by simp [hN]))
      (hintN hN i j)
  refine ⟨fun i => mellinDisConvergent_dglapGenerator i (hconv (Complex.ofReal_re σ) i),
    (mem_graph_generator_singletSemigroup_iff c hcF hcA hσ).2 fun N hN => ?_⟩
  funext i
  simp only [mellinDisL_toDensitySpace]
  refine mellinDis_dglapGenerator i (hconv hN i) fun j => ?_
  rw [← complexMoment_loSingletKernelMatrix c (by rwa [hN]) i j]
  exact (P i j).mellinDis_convolve_pairing
    (mellinDisConvergent_loSingletKernelMatrix_regular c (by rwa [hN]) i j)
    ((hf j).of_re_le_re (by simp [hN]))
    (hintN hN i j)

end EpsilonEridani.QFT.Factorization.Evolution

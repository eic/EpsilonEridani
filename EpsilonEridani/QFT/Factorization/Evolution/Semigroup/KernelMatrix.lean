/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Generator.Bounded
public import EpsilonEridani.QFT.Factorization.Evolution.Semigroup.PlusFunctional
public import TauCeti.Analysis.Semigroups.Identity
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import EpsilonEridani.Mathematics.Analysis.Semigroups.CauchyProblem.UniquenessExtensions
import EpsilonEridani.Mathematics.Analysis.Semigroups.FiniteProduct
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The evolution semigroup of a matrix of splitting kernels

Let `P = (P_ij)` be a finite matrix of splitting kernels in normal form, a regular part, a multiple
of the plus distribution `[1 / (1 - z)]₊` and a multiple of `δ(1 - z)`. In QCD the soft singularity
at `z = 1` occurs only on the diagonal, where a parton radiates a soft gluon and keeps its identity,
and its coefficient there is non-negative. For `1 ≤ σ` such that the Mellin transforms of the
regular parts converge at `σ`, this file shows that the evolution equation `∂_τ f = A f` of a
vector of densities, for the abstract generator `A` of the evolution, is solved by a strongly
continuous semigroup `S` on `ι → DensitySpace σ`: every orbit `τ ↦ S τ f` is a mild solution of
the equation, and for initial data `f` in the domain of `A` it is a classical one. The
hypotheses of `toDensitySpace_mem_graph_generator_kernelMatrixSemigroup` are sufficient for `A f`
to be the convolution `P ⊗ f`; for general `f` in the domain the generator is described by its
action on Mellin transforms (`mem_graph_generator_kernelMatrixSemigroup_iff`).

The plus distributions on the diagonal generate a contraction semigroup in each component
(`plusSemigroup`). Every other term of `P ⊗ f` is a bounded operator, a convolution with a regular
part or a multiple of the identity, and TauCeti's bounded perturbation theorem
(`TauCeti.Semigroups.ContractionSemigroup.exists_generator_eq_vadd`) adds it to the generator and
gives the growth bound.
The Mellin transform turns the generator into multiplication by the matrix of kernel moments
`P_ij.complexMoment N`, the matrix of anomalous dimensions, and the semigroup into multiplication by
its exponential.

The construction and its proofs generalise those given by witeg4 for the `2 × 2` matrix of the
leading-order singlet kernels, whose semigroup `singletSemigroup`
(`EpsilonEridani/QFT/Factorization/Evolution/Semigroup/Singlet.lean`) is an instance.

Nothing here refers to the direction of the evolution. A matrix of spacelike kernels, whose entry
`P_ij` is the kernel for finding `i` in `j`, evolves parton densities, and a matrix of timelike
kernels, whose entry is the kernel for `i` to produce `j`, evolves fragmentation functions.

## Main definitions

* `IsEvolutionKernelMatrix P σ`: the conditions on the matrix `P` and the weight `σ`.
* `piPlusSemigroup p hσ hp`: the contraction semigroup of the plus distributions
  `p_i [1 / (1 - z)]₊`, one in each component.
* `kernelMatrixSemigroup hP`: the semigroup whose generator is that of the plus distributions on the
  diagonal of `P` plus the bounded operator `kernelMatrixBoundedPart` of the remaining terms
  (`Evolution/Generator/Bounded.lean`). On densities that satisfy the joint plus-integrability
  condition of `toDensitySpace_mem_graph_generator_kernelMatrixSemigroup` this generator is the
  convolution `P ⊗ f`.

## Main results

* `generator_kernelMatrixSemigroup`, `hasGrowthBound_kernelMatrixSemigroup`,
  `mem_graph_generator_kernelMatrixSemigroup_iff_plusSemigroup`: the generator is a bounded
  perturbation of that of the plus distributions, the resulting growth bound, and the componentwise
  form of its graph.
* `mem_graph_generator_kernelMatrixSemigroup_iff`: the generator is multiplication by the matrix of
  kernel moments on the line `Re N = σ`.
* `mellinDisL_kernelMatrixSemigroup`: `M[S τ f](N) = exp (τ γ(N)) M[f](N)` for `σ ≤ Re N`.
* `eq_kernelMatrixSemigroup_apply_iff`: `S τ f` is the only vector of densities with these
  transforms on the line `Re N = σ`.
* `mellinInv_exp_smul_complexMoment_mulVec_ae_eq`: every component of the moment-space solution
  that is integrable along the line `Re N = σ` recovers the corresponding component of the
  semigroup orbit by inverse Mellin transform, almost everywhere on `(0, 1]`.
* `dotProduct_mellinDisL_kernelMatrixSemigroup_of_vecMul_eq_smul`: a left eigenvector of `γ(N)`
  gives a combination of moments that evolves alone, at every index with `σ ≤ Re N`. A vector of
  moments that is itself an eigenvector evolves by a factor
  (`mellinDisL_kernelMatrixSemigroup_of_mulVec_eq_smul`).
* `toDensitySpace_mem_graph_generator_kernelMatrixSemigroup`: on densities whose Mellin transforms
  converge at `σ`, and whose plus-convolution integrand with every nonzero diagonal plus
  coefficient is absolutely integrable on the unit square, the generator is `dglapGenerator`,
  convolution with the kernels.
* `IsEvolutionKernelMatrix.zero`, `kernelMatrixSemigroup_zero_apply`: the zero kernel matrix is
  admissible, and its evolution leaves every density fixed.
* `piPlusSemigroup_eq_id_of_eq_zero`, `generator_kernelMatrixSemigroup_of_plusCoeff_eq_zero`: when
  every diagonal plus coefficient vanishes, the plus semigroup is the identity and the generator is
  the bounded part on the whole space.

## References

* W. Furmanski and R. Petronzio, *Lepton-hadron processes beyond leading order in quantum
  chromodynamics*, Z. Phys. C 11 (1982) 293, for the matrix solution in moment space.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Theorem III.1.3, for the bounded perturbation theorem,
  formalised in `TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups Matrix
open scoped NNReal

namespace EpsilonEridani.QFT.Factorization.Evolution

open EpsilonEridani.QFT.Factorization.Convolution CoefficientFunctional

variable {ι : Type*} {P : Matrix ι ι KernelForm} {σ : ℝ} {N : ℂ}

/-- The conditions under which convolution with a matrix `P` of splitting kernels in normal form
generates an evolution semigroup on the densities integrable against `x ^ (σ - 1)`: the weight does
not enhance `x = 0`, plus distributions occur on the diagonal only and with non-negative
coefficients, and the Mellin transforms of the regular parts converge at `σ`. -/
structure IsEvolutionKernelMatrix (P : Matrix ι ι KernelForm) (σ : ℝ) : Prop where
  /-- The weight `x ^ (σ - 1)` is bounded on `(0, 1]`. -/
  one_le : 1 ≤ σ
  /-- The plus coefficients on the diagonal are non-negative. -/
  diag_plusCoeff_nonneg : ∀ i, 0 ≤ (P i i).plusCoeff
  /-- There is no plus distribution off the diagonal. -/
  plusCoeff_eq_zero_of_ne : ∀ i j, i ≠ j → (P i j).plusCoeff = 0
  /-- The Mellin transforms of the regular parts converge at `σ`. -/
  mellinDisConvergent_regular : ∀ i j, MellinDisConvergent (P i j).regular σ

/-- The conditions persist when the weight exponent is increased. -/
theorem IsEvolutionKernelMatrix.mono (hP : IsEvolutionKernelMatrix P σ) {σ' : ℝ} (h : σ ≤ σ') :
    IsEvolutionKernelMatrix P σ' where
  one_le := hP.one_le.trans h
  diag_plusCoeff_nonneg := hP.diag_plusCoeff_nonneg
  plusCoeff_eq_zero_of_ne := hP.plusCoeff_eq_zero_of_ne
  mellinDisConvergent_regular i j :=
    (hP.mellinDisConvergent_regular i j).of_re_le_re (by simpa using h)

/-- Transposition preserves the conditions. For example, on the individual parton species the
leading-order timelike kernel matrix is the transpose of the spacelike one; beyond leading order
the spacelike and timelike kernels are different functions. -/
theorem IsEvolutionKernelMatrix.transpose (hP : IsEvolutionKernelMatrix P σ) :
    IsEvolutionKernelMatrix Pᵀ σ where
  one_le := hP.one_le
  diag_plusCoeff_nonneg i := by
    simpa only [Matrix.transpose_apply] using hP.diag_plusCoeff_nonneg i
  plusCoeff_eq_zero_of_ne i j h := by
    simpa only [Matrix.transpose_apply] using hP.plusCoeff_eq_zero_of_ne j i h.symm
  mellinDisConvergent_regular i j := by
    simpa only [Matrix.transpose_apply] using hP.mellinDisConvergent_regular j i

/-- The zero matrix of kernels is an evolution kernel matrix at every weight that does not enhance
`x = 0`: it has no plus distributions, no regular parts and no delta terms. -/
theorem IsEvolutionKernelMatrix.zero (hσ : 1 ≤ σ) :
    IsEvolutionKernelMatrix (0 : Matrix ι ι KernelForm) σ where
  one_le := hσ
  diag_plusCoeff_nonneg i := by simp
  plusCoeff_eq_zero_of_ne i j _ := by simp
  mellinDisConvergent_regular i j := by
    simpa only [Matrix.zero_apply, KernelForm.zero_regular, Pi.zero_def] using
      Convolution.mellinDisConvergent_zero (σ : ℂ)

/-! ### The semigroup -/

variable [Fintype ι]

/-- The evolution by plus distributions alone: in each component `i` the contraction semigroup
`plusSemigroup` of `p_i [1 / (1 - z)]₊`, for non-negative coefficients `p_i`. For a matrix of
splitting kernels, `p_i` is the plus coefficient of the diagonal kernel `P_ii`. -/
def piPlusSemigroup (p : ι → ℝ) (hσ : 1 ≤ σ) (hp : ∀ i, 0 ≤ p i) :
    ContractionSemigroup (ι → DensitySpace σ) :=
  piContractionSemigroup fun i =>
    plusSemigroup (ae_nonneg_plusWeight (hp i)) (integrableOn_plusWeight_mul_one_sub (p i)) hσ

/-- The plus distributions evolve each component by itself. -/
@[simp]
theorem piPlusSemigroup_apply (p : ι → ℝ) (hσ : 1 ≤ σ) (hp : ∀ i, 0 ≤ p i) (τ : ℝ≥0)
    (f : ι → DensitySpace σ) (i : ι) :
    piPlusSemigroup p hσ hp τ f i =
      plusSemigroup (ae_nonneg_plusWeight (hp i)) (integrableOn_plusWeight_mul_one_sub (p i)) hσ τ
        (f i) := by
  rw [piPlusSemigroup, piContractionSemigroup_apply]

/-- **Without plus distributions the plus semigroup is the identity.** When every plus coefficient
vanishes there is no plus distribution to evolve by, and every vector of densities stays fixed. -/
theorem piPlusSemigroup_eq_id_of_eq_zero {p : ι → ℝ} (hσ : 1 ≤ σ) (hp : ∀ i, 0 ≤ p i)
    (h0 : ∀ i, p i = 0) :
    piPlusSemigroup p hσ hp = ContractionSemigroup.id (ι → DensitySpace σ) := by
  ext τ f i : 3
  refine DensitySpace.ext_mellinDisL fun N hN => ?_
  simp [h0 i]

/-- **The evolution semigroup of a matrix of splitting kernels.** The strongly continuous semigroup
of the splitting kernels `P` on vectors of densities integrable against `x ^ (σ - 1)`. Its
generator `A` is the closed operator of `generator_kernelMatrixSemigroup`, that of the plus
distributions plus a bounded one. Every orbit `τ ↦ S τ f` is a mild solution of the evolution
equation `∂_τ f = A f`, and for initial data `f` in the domain of `A` it is a classical one. The
convolution formula `A f = P ⊗ f` holds under the joint plus-integrability condition of
`toDensitySpace_mem_graph_generator_kernelMatrixSemigroup`. In moment space the generator is
identified by `mem_graph_generator_kernelMatrixSemigroup_iff`. -/
def kernelMatrixSemigroup (hP : IsEvolutionKernelMatrix P σ) :
    StronglyContinuousSemigroup (ι → DensitySpace σ) :=
  ((piPlusSemigroup (fun i => (P i i).plusCoeff) hP.one_le
    hP.diag_plusCoeff_nonneg).exists_generator_eq_vadd
      (kernelMatrixBoundedPart hP.mellinDisConvergent_regular)).choose

/-- The two properties for which the bounded perturbation theorem selects the semigroup
`kernelMatrixSemigroup`: its generator and its growth bound. -/
private theorem kernelMatrixSemigroup_spec (hP : IsEvolutionKernelMatrix P σ) :
    (kernelMatrixSemigroup hP).generator =
        (kernelMatrixBoundedPart hP.mellinDisConvergent_regular :
          (ι → DensitySpace σ) →ₗ[ℝ] (ι → DensitySpace σ)) +ᵥ
          (piPlusSemigroup (fun i => (P i i).plusCoeff) hP.one_le
            hP.diag_plusCoeff_nonneg).generator ∧
      (kernelMatrixSemigroup hP).HasGrowthBound
        ‖kernelMatrixBoundedPart hP.mellinDisConvergent_regular‖ 1 :=
  ((piPlusSemigroup (fun i => (P i i).plusCoeff) hP.one_le
    hP.diag_plusCoeff_nonneg).exists_generator_eq_vadd
      (kernelMatrixBoundedPart hP.mellinDisConvergent_regular)).choose_spec

/-- **The generator is a bounded perturbation of that of the plus distributions.** The generator of
the evolution is the generator of `piPlusSemigroup` at the plus coefficients of the diagonal
kernels, with the same domain, plus the bounded operator `kernelMatrixBoundedPart`. -/
theorem generator_kernelMatrixSemigroup (hP : IsEvolutionKernelMatrix P σ) :
    (kernelMatrixSemigroup hP).generator =
      (kernelMatrixBoundedPart hP.mellinDisConvergent_regular :
        (ι → DensitySpace σ) →ₗ[ℝ] (ι → DensitySpace σ)) +ᵥ
        (piPlusSemigroup (fun i => (P i i).plusCoeff) hP.one_le
          hP.diag_plusCoeff_nonneg).generator :=
  (kernelMatrixSemigroup_spec hP).1

/-- **Without plus distributions the generator is bounded.** When every diagonal plus coefficient of
`P` vanishes, the generator of the evolution is the bounded operator `kernelMatrixBoundedPart`,
defined on the whole density space. -/
theorem generator_kernelMatrixSemigroup_of_plusCoeff_eq_zero (hP : IsEvolutionKernelMatrix P σ)
    (h0 : ∀ i, (P i i).plusCoeff = 0) :
    (kernelMatrixSemigroup hP).generator =
      (kernelMatrixBoundedPart hP.mellinDisConvergent_regular :
        (ι → DensitySpace σ) →ₗ[ℝ] (ι → DensitySpace σ)).toPMap ⊤ := by
  rw [generator_kernelMatrixSemigroup, piPlusSemigroup_eq_id_of_eq_zero _ _ h0,
    ContractionSemigroup.id_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.id_generator_eq_zero, LinearPMap.vadd_eq_add_toPMap_top, zero_add]

/-- The evolution semigroup of a matrix of splitting kernels is quasi-contractive: it grows at most
like `exp (τ ‖B‖)`, for the bounded part `B` of the generator, with prefactor one. -/
theorem hasGrowthBound_kernelMatrixSemigroup (hP : IsEvolutionKernelMatrix P σ) :
    (kernelMatrixSemigroup hP).HasGrowthBound
      ‖kernelMatrixBoundedPart hP.mellinDisConvergent_regular‖ 1 :=
  (kernelMatrixSemigroup_spec hP).2

/-- **The generator, componentwise.** A pair `(f, g)` lies in the graph of the generator of the
evolution exactly when, in every component `i`, the pair `(f i, g i - (B f) i)` lies in the graph
of the generator of the plus semigroup of the diagonal entry `P_ii`, for the bounded part
`B = kernelMatrixBoundedPart hP.mellinDisConvergent_regular` of the evolution. -/
theorem mem_graph_generator_kernelMatrixSemigroup_iff_plusSemigroup
    (hP : IsEvolutionKernelMatrix P σ) {f g : ι → DensitySpace σ} :
    (f, g) ∈ (kernelMatrixSemigroup hP).generator.graph ↔
      ∀ i, (f i, g i -
          kernelMatrixBoundedPart hP.mellinDisConvergent_regular f i) ∈ (plusSemigroup
        (ae_nonneg_plusWeight (hP.diag_plusCoeff_nonneg i))
        (integrableOn_plusWeight_mul_one_sub (P i i).plusCoeff) hP.one_le).generator.graph := by
  have hgraph : (f, g) ∈ (kernelMatrixSemigroup hP).generator.graph ↔
      (f, g - kernelMatrixBoundedPart hP.mellinDisConvergent_regular f) ∈
        (piPlusSemigroup (fun i => (P i i).plusCoeff) hP.one_le
          hP.diag_plusCoeff_nonneg).generator.graph := by
    simp only [generator_kernelMatrixSemigroup, ← LinearPMap.exists_apply_eq_iff_mem_graph,
      LinearPMap.vadd_domain, LinearPMap.vadd_apply, eq_sub_iff_add_eq',
      ContinuousLinearMap.coe_coe]
  rw [hgraph, piPlusSemigroup, piContractionSemigroup_toStronglyContinuousSemigroup,
    mem_graph_generator_piStronglyContinuousSemigroup_iff]
  simp only [Pi.sub_apply]

/-- In a row of the matrix of kernel moments the plus distribution contributes on the diagonal
only. -/
private theorem sum_complexMoment_mul (hP : IsEvolutionKernelMatrix P σ) (i : ι) (m : ι → ℂ) :
    ∑ j, (P i j).complexMoment N * m j =
      (∫ z in (0 : ℝ)..1, ((P i i).plusCoeff * (1 - z)⁻¹ : ℝ) * ((z : ℂ) ^ (N - 1) - 1)) * m i +
        ∑ j, (mellinDis (P i j).regular N + (P i j).deltaCoeff) * m j := by
  have hint : ∫ z in (0 : ℝ)..1, ((P i i).plusCoeff * (1 - z)⁻¹ : ℝ) * ((z : ℂ) ^ (N - 1) - 1) =
      (P i i).plusCoeff * ∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    push_cast
    ring
  have hdiag : ∑ j, (P i j).plusCoeff * (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) *
      m j = (P i i).plusCoeff * (∫ z in (0 : ℝ)..1, ((z : ℂ) ^ (N - 1) - 1) / (1 - z)) * m i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
      rw [hP.plusCoeff_eq_zero_of_ne i j hj.symm, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [hint, ← hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [KernelForm.complexMoment_def]
  ring

private theorem mellinDisL_eq_mulVec_iff (hP : IsEvolutionKernelMatrix P σ) (hN : σ ≤ N.re)
    (f g : ι → DensitySpace σ) :
    (fun i => mellinDisL hN (g i)) =
        P.map (·.complexMoment N) *ᵥ (fun i => mellinDisL hN (f i)) ↔
      ∀ i, mellinDisL hN (g i - kernelMatrixBoundedPart hP.mellinDisConvergent_regular f i) =
        (∫ z in (0 : ℝ)..1, ((P i i).plusCoeff * (1 - z)⁻¹ : ℝ) * ((z : ℂ) ^ (N - 1) - 1)) *
          mellinDisL hN (f i) := by
  simp only [funext_iff, mulVec, dotProduct, map_apply, map_sub, mellinDisL_kernelMatrixBoundedPart,
    sum_complexMoment_mul hP, sub_eq_iff_eq_add]

/-- **The Mellin transform intertwines the generator with the matrix of kernel moments**: if
`g = A f` for the generator `A` of the evolution, then `M[g](N) = γ(N) M[f](N)` at every index with
`σ ≤ Re N`, where `γ_ij(N)` is the complex moment of `P_ij`. -/
theorem mellinDisL_eq_of_mem_graph_generator_kernelMatrixSemigroup
    (hP : IsEvolutionKernelMatrix P σ) {f g : ι → DensitySpace σ}
    (hfg : (f, g) ∈ (kernelMatrixSemigroup hP).generator.graph) (hN : σ ≤ N.re) :
    (fun i => mellinDisL hN (g i)) =
      P.map (·.complexMoment N) *ᵥ (fun i => mellinDisL hN (f i)) :=
  (mellinDisL_eq_mulVec_iff hP hN f g).2 fun i =>
    mellinDisL_eq_of_mem_graph_generator_plusSemigroup _ _ _
      ((mem_graph_generator_kernelMatrixSemigroup_iff_plusSemigroup hP).1 hfg i) hN

/-- **The generator is multiplication by the matrix of kernel moments.** A pair `(f, g)` lies in the
graph of the generator exactly when `M[g](N) = γ(N) M[f](N)` on the line `Re N = σ`. In particular
the domain consists of all `f` for which `γ(N) M[f](N)` is again the transform of a vector of
densities. -/
theorem mem_graph_generator_kernelMatrixSemigroup_iff (hP : IsEvolutionKernelMatrix P σ)
    {f g : ι → DensitySpace σ} :
    (f, g) ∈ (kernelMatrixSemigroup hP).generator.graph ↔
      ∀ (N : ℂ) (hN : N.re = σ), (fun i => mellinDisL hN.ge (g i)) =
        P.map (·.complexMoment N) *ᵥ (fun i => mellinDisL hN.ge (f i)) := by
  refine ⟨fun hfg N hN =>
    mellinDisL_eq_of_mem_graph_generator_kernelMatrixSemigroup hP hfg hN.ge, fun hfg => ?_⟩
  rw [mem_graph_generator_kernelMatrixSemigroup_iff_plusSemigroup]
  exact fun i => (mem_graph_generator_plusSemigroup_iff _ _ _).2 fun N hN =>
    (mellinDisL_eq_mulVec_iff hP hN.ge f g).1 (hfg N hN) i

/-! ### The moment-space solution -/

variable [DecidableEq ι]

/-- **The moment-space solution is the transform of the semigroup orbit.** The Mellin transforms of
the evolved densities are `exp (τ γ(N))` applied to those of the initial densities, at every index
with `σ ≤ Re N`. -/
@[simp]
theorem mellinDisL_kernelMatrixSemigroup (hP : IsEvolutionKernelMatrix P σ) (hN : σ ≤ N.re)
    (τ : ℝ≥0) (f : ι → DensitySpace σ) (i : ι) :
    mellinDisL hN (kernelMatrixSemigroup hP τ f i) =
      (NormedSpace.exp ((τ : ℂ) • P.map (·.complexMoment N)) *ᵥ
        fun j => mellinDisL hN (f j)) i := by
  have hcoe (h : ι → DensitySpace σ) :
      ContinuousLinearMap.piMap (fun _ => mellinDisL hN) h = fun j => mellinDisL hN (h j) :=
    funext fun j => by rw [ContinuousLinearMap.coe_piMap', Pi.map_apply]
  have h := (kernelMatrixSemigroup hP).map_apply_eq_exp_smul_mulVec
    (ContinuousLinearMap.piMap fun _ => mellinDisL hN) (M := P.map (·.complexMoment N))
    (fun _ _ hfg => by
      simpa only [hcoe] using
        mellinDisL_eq_of_mem_graph_generator_kernelMatrixSemigroup hP hfg hN) τ f
  simp only [hcoe] at h
  exact congrFun h i

omit [DecidableEq ι] in
/-- **Moments in an eigenvector evolve by a factor.** If the vector of the Mellin transforms of the
densities at an index `N` with `σ ≤ Re N` is an eigenvector of the matrix of kernel moments with
eigenvalue `κ`, the evolution multiplies these transforms by `exp (τ κ)`. For a null vector,
`κ = 0`, they are conserved. -/
theorem mellinDisL_kernelMatrixSemigroup_of_mulVec_eq_smul (hP : IsEvolutionKernelMatrix P σ)
    (hN : σ ≤ N.re) {f : ι → DensitySpace σ} {κ : ℂ}
    (h : P.map (·.complexMoment N) *ᵥ (fun i => mellinDisL hN (f i)) =
      κ • fun i => mellinDisL hN (f i)) (τ : ℝ≥0) (i : ι) :
    mellinDisL hN (kernelMatrixSemigroup hP τ f i) =
      Complex.exp (τ * κ) * mellinDisL hN (f i) := by
  classical
  rw [mellinDisL_kernelMatrixSemigroup, exp_smul_mulVec_of_mulVec_eq_smul h, Pi.smul_apply,
    smul_eq_mul, Complex.exp_eq_exp_ℂ]

/-- **The evolved densities are determined by the moment-space solution.** A vector `g` of densities
is the evolution of `f` exactly when its Mellin transforms on the line `Re N = σ` are
`exp (τ γ(N))` applied to those of `f`. -/
theorem eq_kernelMatrixSemigroup_apply_iff (hP : IsEvolutionKernelMatrix P σ) {τ : ℝ≥0}
    {f g : ι → DensitySpace σ} :
    g = kernelMatrixSemigroup hP τ f ↔
      ∀ (N : ℂ) (hN : N.re = σ), (fun i => mellinDisL hN.ge (g i)) =
        NormedSpace.exp ((τ : ℂ) • P.map (·.complexMoment N)) *ᵥ
          fun i => mellinDisL hN.ge (f i) := by
  simp only [funext_iff (β := fun _ => ℂ), ← mellinDisL_kernelMatrixSemigroup hP]
  exact ⟨fun h _ _ _ => by rw [h], fun h => funext fun i =>
    DensitySpace.ext_mellinDisL fun N hN => h N hN i⟩

omit [DecidableEq ι] in
/-- Evolution by the zero kernel matrix is the identity: without splitting, every vector of
densities is a fixed point of the evolution. -/
@[simp]
theorem kernelMatrixSemigroup_zero_apply
    (hP : IsEvolutionKernelMatrix (0 : Matrix ι ι KernelForm) σ) (τ : ℝ≥0)
    (f : ι → DensitySpace σ) :
    kernelMatrixSemigroup hP τ f = f := by
  classical
  have key : f = kernelMatrixSemigroup hP τ f := by
    refine (eq_kernelMatrixSemigroup_apply_iff hP).2 fun N hN => ?_
    rw [Matrix.map_zero (fun K : KernelForm => K.complexMoment N) (KernelForm.complexMoment_zero N),
      smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
  exact key.symm

/-- **The evolved densities as an inverse Mellin transform.** If a component of the moment-space
solution `exp (τ γ(N)) M[f](N)` is integrable along the line `Re N = σ`, then its inverse Mellin
transform along that line is the same component of the semigroup orbit, almost everywhere on
`(0, 1]`. -/
theorem mellinInv_exp_smul_complexMoment_mulVec_ae_eq (hP : IsEvolutionKernelMatrix P σ) (τ : ℝ≥0)
    (f : ι → DensitySpace σ) (i : ι)
    (hF : Complex.VerticalIntegrable (fun N => (NormedSpace.exp ((τ : ℂ) •
      P.map (·.complexMoment N)) *ᵥ fun j => mellinDis (f j) N) i) σ) :
    mellinInv σ (fun N => (NormedSpace.exp ((τ : ℂ) • P.map (·.complexMoment N)) *ᵥ
        fun j => mellinDis (f j) N) i)
      =ᵐ[volume.restrict (Ioc 0 1)] fun x => (kernelMatrixSemigroup hP τ f i x : ℂ) :=
  ((kernelMatrixSemigroup hP τ f i).mellinDisConvergent (N := σ)
    (by simp)).mellinInv_ae_eq_of_eqOn_verticalLine
      (fun N hN => by
        simpa only [mellinDisL_apply] using
          (mellinDisL_kernelMatrixSemigroup hP (Eq.ge hN) τ f i).symm) hF

omit [DecidableEq ι] in
/-- **A left eigenvector of the matrix of kernel moments evolves alone.** If `w ᵥ* γ(N) = κ w` at an
index `N` with `σ ≤ Re N`, the combination `w ⬝ᵥ M[f](N)` of the moments of the densities is
multiplied by `exp (τ κ)`. For a left null vector, `κ = 0`, it is conserved. The bound `σ ≤ Re N`
is what makes the moments converge on all of `DensitySpace σ`. -/
theorem dotProduct_mellinDisL_kernelMatrixSemigroup_of_vecMul_eq_smul
    (hP : IsEvolutionKernelMatrix P σ) {w : ι → ℂ} {κ : ℂ}
    (hw : w ᵥ* P.map (·.complexMoment N) = κ • w) (hN : σ ≤ N.re) (τ : ℝ≥0)
    (f : ι → DensitySpace σ) :
    (w ⬝ᵥ fun i => mellinDisL hN (kernelMatrixSemigroup hP τ f i)) =
      Complex.exp (τ * κ) * (w ⬝ᵥ fun i => mellinDisL hN (f i)) := by
  classical
  -- `w` is an eigenvector of the transposed matrix, on which its exponential acts by a scalar.
  have hexp := exp_smul_mulVec_of_mulVec_eq_smul ((mulVec_transpose _ w).trans hw) τ
  rw [← transpose_smul, Matrix.exp_transpose, mulVec_transpose] at hexp
  simp only [mellinDisL_kernelMatrixSemigroup]
  rw [dotProduct_mulVec, hexp, smul_dotProduct, smul_eq_mul, Complex.exp_eq_exp_ℂ]

/-! ### The action on densities -/

omit [Fintype ι] [DecidableEq ι] in
/-- If every diagonal entry `P_jj` has no plus part or an absolutely integrable Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_j` at `σ`, then the same alternative holds for every entry `P_ij` at every index
with `Re N = σ`. -/
private theorem plusCoeff_eq_zero_or_integrableOn_plusConvolveIntegrand_of_diag
    (hP : IsEvolutionKernelMatrix P σ)
    {f : ι → ℝ → ℝ} (hint : ∀ j, (P j j).plusCoeff = 0 ∨
      IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f j) σ) (Ioc 0 1 ×ˢ Ioc 0 1))
    (hN : N.re = σ) (i j : ι) : (P i j).plusCoeff = 0 ∨
      IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f j) N) (Ioc 0 1 ×ˢ Ioc 0 1) := by
  rcases eq_or_ne i j with rfl | hij
  · exact (hint i).imp_right fun h =>
      integrableOn_plusConvolveIntegrand_of_re_le_re h (by simp [hN])
  · exact .inl (hP.plusCoeff_eq_zero_of_ne i j hij)

omit [DecidableEq ι] in
/-- **The generator is convolution with the kernels.** If the Mellin transforms of the densities
`f_j` converge at `σ`, and for every diagonal entry `P_jj` with a plus part the Mellin integrand of
`[1 / (1 - z)]₊ ⊗ f_j` is absolutely integrable on the unit square there, then `f` lies in the
domain of the generator, which maps it to `P ⊗ f`. -/
theorem toDensitySpace_mem_graph_generator_kernelMatrixSemigroup
    (hP : IsEvolutionKernelMatrix P σ) {f : ι → ℝ → ℝ} (hf : ∀ i, MellinDisConvergent (f i) σ)
    (hint : ∀ j, (P j j).plusCoeff = 0 ∨
      IntegrableOn (plusConvolveIntegrand (fun z => (1 - z)⁻¹) (f j) σ) (Ioc 0 1 ×ˢ Ioc 0 1)) :
    ∃ hPf : ∀ i, MellinDisConvergent (dglapGenerator (P.map KernelForm.pairing) f i) σ,
      ((fun i => (hf i).toDensitySpace), (fun i => (hPf i).toDensitySpace)) ∈
        (kernelMatrixSemigroup hP).generator.graph := by
  refine ⟨fun i => mellinDisConvergent_dglapGenerator_map_pairing i
      (hP.mellinDisConvergent_regular i) hf
      (plusCoeff_eq_zero_or_integrableOn_plusConvolveIntegrand_of_diag hP hint
        (Complex.ofReal_re σ) i),
    (mem_graph_generator_kernelMatrixSemigroup_iff hP).2 fun N hN => funext fun i => ?_⟩
  simp only [mellinDisL_toDensitySpace]
  exact mellinDis_dglapGenerator_map_pairing i
    (fun j => (hP.mellinDisConvergent_regular i j).of_re_le_re (by simp [hN]))
    (fun j => (hf j).of_re_le_re (by simp [hN]))
    (plusCoeff_eq_zero_or_integrableOn_plusConvolveIntegrand_of_diag hP hint hN i)

end EpsilonEridani.QFT.Factorization.Evolution

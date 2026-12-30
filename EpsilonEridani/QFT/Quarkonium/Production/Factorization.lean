/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import EpsilonEridani.QFT.Quarkonium.Production.MatrixElements
public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Group.ConstantGenerator
public import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# NRQCD production factorisation

At a fixed process, kinematic point, quarkonium state and factorisation scale, the production
hypothesis compares the cross section with a finite pairing of short-distance coefficients and
long-distance matrix elements. The remainder is bounded jointly in the relative velocity and
the hard coupling. The cut on operator degree specifies which channels enter the pairing,
while the error orders specify the accuracy with which that pairing describes the cross section.

`ProductionFactorisation` is the finite-channel hypothesis of the QuarkoniaAndExotics roadmap
§2.1. `NRQCDProductionFactorisation` specializes it as in §2.3 to the channels selected by
`PowerCounting.productionChannels` and the real parts of `longDistanceMatrixElement`.
These entries have no spin or colour average, and the hadron polarizations are specified by the
insertion. Any conversion to the normalization of the cross section belongs in the short-distance
coefficients. The vacuum functional can depend on the process, so universality is a separate
hypothesis.

The finite pairing is invariant under dual renormalisation-group evolution of the two vectors.
The scale transfer theorem treats a constant anomalous-dimension matrix on the retained channels.
It uses `constantRenormalizationGroup_apply` and Mathlib's `Matrix.exp_add_of_commute`.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive
annihilation and production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125,
Sections III and VI, arXiv:hep-ph/9407339.
-/

public section

open scoped Asymptotics ComplexOrder Matrix Topology
open Filter NormedSpace
open EpsilonEridani.QFT.PerturbationTheory.Renormalization

namespace EpsilonEridani.QFT.Quarkonium

namespace PowerCounting

variable {B : Type*} (P : PowerCounting B)

/-- Retain the members of the chosen production operator basis through total degree `n`.
The basis is indexed by composite operators and may be infinite before truncation. -/
noncomputable def productionChannels (basis : Set (FreeMonoid B)) (n : ℕ) :
    Finset (FreeMonoid B) := by
  classical
  exact (P.truncation n).filter (· ∈ basis)

/-- An operator is retained exactly when it belongs to the basis and meets the degree cutoff. -/
@[simp]
theorem mem_productionChannels {basis : Set (FreeMonoid B)} {n : ℕ} {o : FreeMonoid B} :
    o ∈ P.productionChannels basis n ↔
      o ∈ basis ∧ totalDegree (compositeDeg P.deg o) ≤ n := by
  classical
  simp [productionChannels, and_comm]

/-- Raising the degree cutoff retains every previously retained production channel. -/
theorem productionChannels_mono (basis : Set (FreeMonoid B)) :
    Monotone (P.productionChannels basis) := by
  classical
  exact (Finset.monotone_filter_left (· ∈ basis)).comp P.truncation_mono

end PowerCounting

section Factorisation

variable {Process State ι : Type*}

/-- The finite-channel production hypothesis at process and kinematic point `p`, state `H`, and
logarithmic factorisation scale `L = log μF`. The inputs to `σ`, `C`, and `M` include the
pair `(v, αs)`. The error is uniformly of order `v^(n + 1) + αs^(k + 1)` as both parameters
approach zero from above, with the point, state and scale fixed. -/
def ProductionFactorisation
    (σ : Process → State → ℝ × ℝ → ℝ)
    (C : Process → ℝ → ℝ × ℝ → ι → ℝ)
    (M : Process → State → ℝ → ℝ × ℝ → ι → ℝ)
    (channels : Finset ι) (p : Process) (H : State) (L : ℝ) (n k : ℕ) : Prop :=
  (fun x ↦ σ p H x - ∑ i ∈ channels, C p L x i * M p H L x i)
    =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1))

variable {σ : Process → State → ℝ × ℝ → ℝ}
  {C : Process → ℝ → ℝ × ℝ → ι → ℝ}
  {M : Process → State → ℝ → ℝ × ℝ → ι → ℝ}
  {channels : Finset ι} {p : Process} {H : State} {L L₀ : ℝ} {n k : ℕ}

/-- Factorisation is equivalent to an eventual absolute error bound on the predicted
cross section, with a single constant for the two expansion parameters. -/
theorem productionFactorisation_iff :
    ProductionFactorisation σ C M channels p H L n k ↔
      ∃ K : ℝ, ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
        ‖σ p H x - ∑ i ∈ channels, C p L x i * M p H L x i‖ ≤
          K * ‖x.1 ^ (n + 1) + x.2 ^ (k + 1)‖ :=
  Asymptotics.isBigO_iff

/-- Given factorisation on the larger channel set, passing to a subset preserves the stated
accuracy exactly when the sum of omitted channel contributions satisfies the error bound.
Use `PowerCounting.productionChannels_mono` when the subset comes from a lower degree cutoff. -/
theorem ProductionFactorisation.iff_isBigO_sum_sdiff [DecidableEq ι] {retained : Finset ι}
    (h : ProductionFactorisation σ C M channels p H L n k) (hsub : retained ⊆ channels) :
    ProductionFactorisation σ C M retained p H L n k ↔
      (fun x ↦ ∑ i ∈ channels \ retained, C p L x i * M p H L x i)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
  unfold ProductionFactorisation at h ⊢
  refine (Asymptotics.isBigO_congr ?_ .rfl).trans h.add_iff_right
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [← Finset.sum_sdiff hsub (f := fun i ↦ C p L x i * M p H L x i)]
    ring

/-- If the short-distance coefficients evolve by `γ` and the long-distance entries by
`-γᵀ` on the retained channels, factorisation to the stated orders holds at either scale
exactly when it holds at the other. The evolution assumptions are for the scale separation
`L - L₀`, and `γ x` may depend on the expansion parameters but is constant in log scale. -/
theorem productionFactorisation_iff_of_dualRenormalizationGroup
    (γ : ℝ × ℝ → Matrix channels channels ℝ)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (fun i : channels ↦ C p L x i) =
        constantRenormalizationGroup (γ x) (L - L₀) (fun i : channels ↦ C p L₀ x i) ∧
      (fun i : channels ↦ M p H L x i) =
        constantRenormalizationGroup (-(γ x)ᵀ) (L - L₀) (fun i : channels ↦ M p H L₀ x i)) :
    ProductionFactorisation σ C M channels p H L n k ↔
      ProductionFactorisation σ C M channels p H L₀ n k := by
  classical
  have pairing :
      (fun x ↦ ∑ i ∈ channels, C p L x i * M p H L x i)
        =ᶠ[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)]
        (fun x ↦ ∑ i ∈ channels, C p L₀ x i * M p H L₀ x i) := by
    filter_upwards [hRun] with x hx
    let A : Matrix channels channels ℝ := (L - L₀) • γ x
    have hneg : (L - L₀) • -(γ x)ᵀ = (-A)ᵀ := by simp [A]
    have hinv : exp (-A) * exp A = 1 := by
      simpa using (Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left).symm
    simp only [← Finset.sum_coe_sort channels]
    calc
      (fun i : channels ↦ C p L x i) ⬝ᵥ (fun i : channels ↦ M p H L x i) =
          (exp A *ᵥ (fun i : channels ↦ C p L₀ x i)) ⬝ᵥ
            ((exp (-A))ᵀ *ᵥ (fun i : channels ↦ M p H L₀ x i)) := by
        rw [hx.1, hx.2, constantRenormalizationGroup_apply, constantRenormalizationGroup_apply,
          hneg, Matrix.exp_transpose]
      _ = (fun i : channels ↦ C p L₀ x i) ⬝ᵥ (fun i : channels ↦ M p H L₀ x i) := by
        rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
        simp only [hinv, Matrix.one_mulVec, dotProduct_comm]
  unfold ProductionFactorisation
  exact Asymptotics.isBigO_congr (pairing.mono fun _ hx ↦ congrArg (_ - ·) hx) .rfl

end Factorisation

/-- The colour and two matched kernel families of a production operator. The families coincide
for a diagonal channel and share a finite multiplet index for an interference term. -/
structure ProductionChannel where
  /-- The singlet or octet colour contraction. -/
  color : ColorChannel
  /-- The common spin and orbital multiplet index of the kernels. -/
  Index : Type*
  /-- The multiplet is finite. -/
  fintypeIndex : Fintype Index
  /-- The kernel family on the left of the hadron insertion. -/
  leftKernel : Index → PairKernel
  /-- The kernel family on the right of the hadron insertion. -/
  rightKernel : Index → PairKernel

/-- The graded NRQCD production hypothesis with real short-distance coefficients. The sum uses
every production basis label through total degree `d`, independent of the velocity and coupling
error orders `n` and `k`. Each label selects a normalized production matrix element evaluated at
the nonnegative hadron insertion for `H`, and the sum uses its real part. For star-ordered `A`,
`longDistanceMatrixElement_self_nonneg` shows that diagonal matrix elements are real and
nonnegative. -/
@[expose] def NRQCDProductionFactorisation {B Process State A : Type*} {N : ℕ}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [PartialOrder A]
    (P : PowerCounting B) (basis : Set (FreeMonoid B)) (channel : FreeMonoid B → ProductionChannel)
    (σ : Process → State → ℝ × ℝ → ℝ)
    (C : Process → ℝ → ℝ × ℝ → FreeMonoid B → ℝ)
    (vev : Process → ℝ → ℝ × ℝ → (A →ₚ[ℂ] ℂ))
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (insertion : State → Set.Ici (0 : A)) (p : Process) (H : State) (L : ℝ) (d n k : ℕ) : Prop :=
  ProductionFactorisation σ C (fun p H L x o ↦
    let c := channel o
    letI := c.fintypeIndex
    (longDistanceMatrixElement (vev p L x) DL DR χdag ψ c.color (insertion H)
      c.leftKernel c.rightKernel).re) (P.productionChannels basis d) p H L n k

end EpsilonEridani.QFT.Quarkonium

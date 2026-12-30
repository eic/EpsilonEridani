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
import Mathlib.Data.Finset.Preimage

/-!
# NRQCD production factorisation

At a fixed process, kinematic point, quarkonium state and factorisation scale, the production
hypothesis compares the cross section with a finite pairing of short-distance coefficients and
long-distance matrix elements. The remainder is bounded jointly in the relative velocity and
the hard coupling. The cut on operator degree specifies which channels enter the pairing,
while the error orders specify the accuracy with which that pairing describes the cross section.

`ProductionFactorisation` is the finite-channel hypothesis of the QuarkoniaAndExotics roadmap
§2.1. `NRQCDProductionFactorisation` specializes it as in §2.3 to the channels selected by
`ProductionBasis.truncation` and the real parts of `longDistanceMatrixElement`.
The basis identifies the operators with graded words whose velocity degrees count the relative
momenta in their kernels. The hadron insertion sums the orthogonal out-state projections for the
selected polarizations. These entries have no spin or colour average. Any conversion to the
normalization of the cross section belongs in the short-distance coefficients. The vacuum
functional can depend on the process, so universality is a separate hypothesis.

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
accuracy exactly when the sum of omitted channel contributions satisfies the error bound. -/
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

universe u

/-- The colour and two matched kernel families of a homogeneous production operator. The families
coincide for a diagonal channel and share a finite multiplet index for an interference term.
Each relative momentum contributes one velocity power. The remaining velocity and inverse-mass
orders are supplied by the power counting for the channel. -/
structure ProductionChannel where
  /-- The singlet or octet colour contraction. -/
  color : ColorChannel
  /-- The common spin and orbital multiplet index of the kernels. -/
  Index : Type u
  /-- The multiplet is finite. -/
  fintypeIndex : Fintype Index
  /-- The kernel family on the left of the hadron insertion. -/
  leftKernel : Index → PairKernel
  /-- The kernel family on the right of the hadron insertion. -/
  rightKernel : Index → PairKernel
  /-- The velocity and inverse-mass orders before counting the explicit relative momenta. -/
  baseDegree : ℕ × ℕ
  /-- The combined number of relative momenta in the two kernels of a summand. -/
  momentumOrder : ℕ
  /-- Every supported product of momentum words has the declared derivative order. -/
  length_add_length_eq : ∀ i u v,
    u ∈ (leftKernel i).support → v ∈ (rightKernel i).support →
      u.length + v.length = momentumOrder

/-- The velocity and inverse-mass orders of the production operator. -/
def ProductionChannel.degree (c : ProductionChannel) : ℕ × ℕ :=
  c.baseDegree + (c.momentumOrder, 0)

/-- A basis of production operators represented by distinct composite words of the same grading.
The coefficients and matrix elements are indexed by the production operators in this basis. -/
structure ProductionBasis {B : Type*} (P : PowerCounting B) where
  /-- The production operators of the basis. -/
  channels : Set ProductionChannel.{u}
  /-- The composite word representing each operator in the basis. -/
  word : channels ↪ FreeMonoid B
  /-- The grading of the word agrees with that of the production operator it represents. -/
  degree_word : ∀ c : channels, compositeDeg P.deg (word c) = c.val.degree

namespace ProductionBasis

variable {B : Type*} {P : PowerCounting B} (basis : ProductionBasis P)

/-- The production operators through total degree `d`, pulled back from the finite truncation
of the composite words. -/
noncomputable def truncation (d : ℕ) : Finset basis.channels :=
  (P.truncation d).preimage basis.word basis.word.injective.injOn

/-- A production operator is retained exactly when its degree meets the cutoff. -/
@[simp]
theorem mem_truncation {d : ℕ} {c : basis.channels} :
    c ∈ basis.truncation d ↔ totalDegree c.val.degree ≤ d := by
  rw [truncation, Finset.mem_preimage, PowerCounting.mem_truncation, basis.degree_word]

/-- Raising the degree cutoff retains every previously retained production operator. -/
theorem truncation_mono : Monotone basis.truncation :=
  (Finset.monotone_preimage basis.word.injective).comp P.truncation_mono

end ProductionBasis

/-- In a model of the field algebra, the projections onto out states containing a given hadron
in each polarization. Distinct polarizations of the same hadron are orthogonal. -/
structure HadronOutProjectors (Hadron Polarization A : Type*) [Semiring A] [StarRing A] where
  /-- The out-state projection for a hadron with a resolved polarization. -/
  projector : Hadron → Polarization → A
  /-- Each polarization projection is self-adjoint. -/
  isSelfAdjoint : ∀ H a, IsSelfAdjoint (projector H a)
  /-- The polarization projections of a hadron are orthogonal idempotents. -/
  orthogonalIdempotents : ∀ H, OrthogonalIdempotents (projector H)

/-- The projection onto out states containing the hadron in one of the selected polarizations.
A singleton resolves one polarization. Selecting all polarizations gives the inclusive sum. -/
def HadronOutProjectors.insertion {Hadron Polarization A : Type*} [Semiring A] [StarRing A]
    (out : HadronOutProjectors Hadron Polarization A) (H : Hadron) (pol : Finset Polarization) :
    {a : A // IsStarProjection a} :=
  ⟨∑ a ∈ pol, out.projector H a, (out.orthogonalIdempotents H).isIdempotentElem_sum,
    isSelfAdjoint_sum pol fun a _ ↦ out.isSelfAdjoint H a⟩

section NRQCD

variable {B Process Hadron Polarization A : Type*} {N : ℕ}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [PartialOrder A]
  {P : PowerCounting B} (basis : ProductionBasis P)
  (σ : Process → Hadron × Finset Polarization → ℝ × ℝ → ℝ)
  (C : Process → ℝ → ℝ × ℝ → basis.channels → ℝ)
  (vev : Process → ℝ → ℝ × ℝ → (A →ₚ[ℂ] ℂ))
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (out : HadronOutProjectors Hadron Polarization A)

/-- The real part of the production matrix element for a channel and the selected hadron
polarizations, with the normalization of `longDistanceMatrixElement`. -/
noncomputable def ProductionChannel.matrixElementRe (c : ProductionChannel) (p : Process)
    (H : Hadron × Finset Polarization) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  letI := c.fintypeIndex
  (longDistanceMatrixElement (vev p L x) DL DR χdag ψ c.color (out.insertion H.1 H.2).val
    c.leftKernel c.rightKernel).re

/-- The graded NRQCD production hypothesis with real short-distance coefficients. The sum uses
every production operator through total degree `d`, independent of the velocity and coupling
error orders `n` and `k`. The selection `H` specifies the hadron and its polarizations.
In the star-ordered algebra the diagonal matrix elements are nonnegative by
`longDistanceMatrixElement_self_nonneg`. -/
@[expose] def NRQCDProductionFactorisation [StarOrderedRing A]
    (p : Process) (H : Hadron × Finset Polarization) (L : ℝ) (d n k : ℕ) : Prop :=
  ProductionFactorisation σ C
    (fun p H L x c ↦ c.val.matrixElementRe vev DL DR χdag ψ out p H L x)
    (basis.truncation d) p H L n k

variable [StarOrderedRing A]

/-- At fixed error orders, lowering the total-degree cutoff preserves NRQCD factorisation exactly
when the omitted production matrix elements, weighted by their coefficients, obey the same bound. -/
theorem NRQCDProductionFactorisation.iff_isBigO_sum_sdiff
    [DecidableEq basis.channels] {p : Process} {H : Hadron × Finset Polarization}
    {L : ℝ} {d₁ d₂ n k : ℕ}
    (h : NRQCDProductionFactorisation basis σ C vev DL DR χdag ψ out p H L d₂ n k)
    (hd : d₁ ≤ d₂) :
    NRQCDProductionFactorisation basis σ C vev DL DR χdag ψ out p H L d₁ n k ↔
      (fun x ↦ ∑ c ∈ basis.truncation d₂ \ basis.truncation d₁,
        C p L x c * c.val.matrixElementRe vev DL DR χdag ψ out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) :=
  ProductionFactorisation.iff_isBigO_sum_sdiff h (basis.truncation_mono hd)

end NRQCD

end EpsilonEridani.QFT.Quarkonium

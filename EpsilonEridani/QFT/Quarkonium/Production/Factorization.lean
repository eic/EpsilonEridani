/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import EpsilonEridani.QFT.Quarkonium.Production.MatrixElements
public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Group.ConstantGenerator
public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
public import Mathlib.Analysis.Asymptotics.Arith
public import PhyslibAlpha.QuantumMechanics.AngularMomentum.NormalizedBasis
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Finset.Preimage
import Physlib.Mathematics.LeviCivita.Basic

/-!
# NRQCD production factorisation

At a fixed process, kinematic point, quarkonium state and factorisation scale, the production
hypothesis compares the cross section with a finite pairing of short-distance coefficients and
long-distance matrix elements. The remainder is bounded jointly in the relative velocity and
the hard coupling. The cut on operator degree specifies which channels enter the pairing,
while the error orders specify the accuracy with which that pairing describes the cross section.

`ProductionFactorisation` is the finite-channel hypothesis of the QuarkoniaAndExotics roadmap
§2.1. `LocalNRQCDProductionFactorisation` uses its graded channel set and the local matrix
elements of §2.3. The operative octet hypothesis of §2.3 requires Wilson-line-completed
matrix elements. The local predicate leaves their construction and the relation between the
two prescriptions to that prerequisite.

The channel degree is the sum of the degrees of the two colour-labelled bilinears whose
kernels are contracted over a common angular-momentum basis. The hadron insertion sums the
orthogonal out-state projections for the selected polarizations. These entries have no spin
or colour average. Any conversion to the normalization of the cross section belongs in the
short-distance coefficients. The vacuum functional can depend on the process, so universality
is a separate hypothesis.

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

open PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation

/-- The Cartesian generator on a pair kernel. Its orbital part replaces each momentum
component in turn by `i εᵢⱼₖ pₖ`. Its spin part commutes the Pauli coefficient with
the spin-half generator `σᵢ / 2`. -/
noncomputable def PairKernel.angularMomentum (i : Fin 3) : Module.End ℂ PairKernel :=
  let S := (2 : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix i
  Finsupp.lsum ℂ fun w ↦
    (Finsupp.lsingle w).comp (LinearMap.mulLeft ℂ S - LinearMap.mulRight ℂ S) +
    ∑ a : Fin w.length, ∑ k : Fin 3,
      (Complex.I * (leviCivitaSymbol ![i, w.get a, k] : ℂ)) •
        Finsupp.lsingle (w.set a k)

/-- A pair-kernel multiplet of integer total angular momentum `J`. The embedding
intertwines all three physical spin-orbital generators with the standard spin-`J` action. -/
structure PairMultiplet (J : ℕ) where
  /-- The map from the spin-`J` representation to kernels. -/
  toLinearMap : StandardSl2Module ℂ (2 * J) →ₗ[ℂ] PairKernel
  /-- The map embeds the full multiplet. -/
  injective : Function.Injective toLinearMap
  /-- The map preserves each Cartesian angular momentum generator. -/
  intertwines : ∀ i : Fin 3, (PairKernel.angularMomentum i).comp toLinearMap =
    toLinearMap.comp ((standard (2 * J)).Jalong (Pi.single i 1))

/-- The kernel in the normalized magnetic basis, with magnetic number `J - a`. -/
noncomputable def PairMultiplet.kernel {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    PairKernel :=
  K.toLinearMap (fun b ↦ (normVec (2 * J) a b : ℂ))

/-- The colour-labelled bilinears whose products are graded by velocity power counting. -/
abbrev ProductionBilinear := ColorChannel × (Σ J : ℕ, PairMultiplet J)

variable {bilinears : Set ProductionBilinear}

/-- The colour and the two multiplets of a local production operator from the chosen
bilinears. The two sides use the same spin-`J` representation and normalized basis
for their contraction. -/
structure ProductionChannel (bilinears : Set ProductionBilinear) where
  /-- The singlet or octet colour contraction. -/
  color : ColorChannel
  /-- The common total angular momentum of the two bilinears. -/
  J : ℕ
  /-- The multiplet on the left of the hadron insertion. -/
  left : PairMultiplet J
  /-- The multiplet on the right of the hadron insertion. -/
  right : PairMultiplet J
  /-- The left bilinear belongs to the power-counted family. -/
  left_mem : (color, ⟨J, left⟩) ∈ bilinears
  /-- The right bilinear belongs to the power-counted family. -/
  right_mem : (color, ⟨J, right⟩) ∈ bilinears

/-- The production word consists of the same two bilinears used in the matrix element. -/
def ProductionChannel.word (c : ProductionChannel bilinears) : FreeMonoid bilinears :=
  FreeMonoid.ofList [⟨(c.color, ⟨c.J, c.left⟩), c.left_mem⟩,
    ⟨(c.color, ⟨c.J, c.right⟩), c.right_mem⟩]

/-- The Hermitian kernel coefficients of the channel, before evaluating the fields.
A coefficient index consists of a momentum word and two Pauli matrix indices. The
sum with the adjoint accounts for taking the real part of the matrix element. -/
noncomputable def ProductionChannel.hermitianCoefficients (c : ProductionChannel bilinears)
    (color : ColorChannel) (a b : List (Fin 3) × Fin 2 × Fin 2) : ℂ :=
  if color = c.color then
    ∑ m, ((c.left.kernel m a.1 a.2.1 a.2.2) * star (c.right.kernel m b.1 b.2.1 b.2.2) +
      (c.right.kernel m a.1 a.2.1 a.2.2) * star (c.left.kernel m b.1 b.2.1 b.2.2))
  else 0

/-- A basis of homogeneous local production operators for a power counting on their
bilinears. Linear independence of the Hermitian coefficients excludes duplicate real
contributions, including the two orderings of a single interference term. -/
structure ProductionBasis (P : PowerCounting bilinears) where
  /-- The production operators of the basis. -/
  channels : Set (ProductionChannel bilinears)
  /-- The Hermitian kernel coefficients form an independent family over the reals. -/
  independent : LinearIndependent ℝ (fun c : channels ↦ c.val.hermitianCoefficients)
  /-- Each bilinear occurring in the basis has a homogeneous momentum order, included
  in its velocity degree. Any remaining degree comes from the chosen power counting. -/
  homogeneous : ∀ c ∈ channels, ∀ b ∈ c.word, ∃ n ≤ (P.deg b).1,
    ∀ a w, w ∈ (b.val.2.2.kernel a).support → w.length = n

namespace ProductionBasis

variable {P : PowerCounting bilinears} (basis : ProductionBasis P)

private theorem word_injective :
    Function.Injective (ProductionChannel.word (bilinears := bilinears)) := by
  rintro ⟨c, j, l, r, _, _⟩ ⟨c', j', l', r', _, _⟩ h
  have hw := FreeMonoid.ofList.inj h
  simp only [List.cons.injEq, Subtype.mk.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at hw
  obtain ⟨⟨rfl, hj, hl⟩, ⟨_, _, hr⟩, _⟩ := hw
  subst j'
  cases eq_of_heq hl
  cases eq_of_heq hr
  rfl

/-- The production operators through total degree `d`, pulled back from the finite truncation
of the composite words. -/
noncomputable def truncation (d : ℕ) : Finset basis.channels :=
  (P.truncation d).preimage (fun c : basis.channels ↦ c.val.word)
    (word_injective.comp Subtype.val_injective).injOn

/-- A production operator is retained exactly when its word meets the cutoff. -/
@[simp]
theorem mem_truncation {d : ℕ} {c : basis.channels} :
    c ∈ basis.truncation d ↔ totalDegree (compositeDeg P.deg c.val.word) ≤ d := by
  rw [truncation, Finset.mem_preimage, PowerCounting.mem_truncation]

/-- Raising the degree cutoff retains every previously retained production operator. -/
theorem truncation_mono : Monotone basis.truncation :=
  (Finset.monotone_preimage (word_injective.comp Subtype.val_injective)).comp P.truncation_mono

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

variable {Process Hadron Polarization A : Type*} {N : ℕ}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [PartialOrder A]
  {P : PowerCounting bilinears} (basis : ProductionBasis P)
  (σ : Process → Hadron × Finset Polarization → ℝ × ℝ → ℝ)
  (C : Process → ℝ → ℝ × ℝ → basis.channels → ℝ)
  (vev : Process → ℝ → ℝ × ℝ → (A →ₚ[ℂ] ℂ))
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (out : HadronOutProjectors Hadron Polarization A)

/-- The real part of the local production matrix element for a channel and the selected hadron
polarizations, with the normalization of `longDistanceMatrixElement`. -/
noncomputable def ProductionChannel.matrixElementRe [StarOrderedRing A]
    (c : ProductionChannel bilinears) (p : Process) (H : Hadron × Finset Polarization)
    (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  (longDistanceMatrixElement (vev p L x) DL DR χdag ψ c.color (out.insertion H.1 H.2).val
    c.left.kernel c.right.kernel).re

variable [StarOrderedRing A]

/-- For a diagonal channel the real matrix element of the hadron projection is nonnegative. -/
theorem ProductionChannel.matrixElementRe_nonneg (c : ProductionChannel bilinears)
    (hc : c.left = c.right) (p : Process) (H : Hadron × Finset Polarization) (L : ℝ) (x : ℝ × ℝ) :
    0 ≤ c.matrixElementRe vev DL DR χdag ψ out p H L x := by
  unfold ProductionChannel.matrixElementRe
  rw [← hc]
  exact (Complex.nonneg_iff.mp (longDistanceMatrixElement_self_nonneg (vev p L x)
    DL DR χdag ψ (out.insertion H.1 H.2).property.nonneg c.color c.left.kernel)).1

/-- The graded NRQCD production hypothesis for local operators, with real short-distance
coefficients. The octet terms use the local matrix elements of `longDistanceMatrixElement`.
The sum uses every basis operator through total degree `d`, independent of the velocity
and coupling error orders `n` and `k`. The selection `H` specifies the hadron
and its polarizations. -/
@[expose] def LocalNRQCDProductionFactorisation
    (p : Process) (H : Hadron × Finset Polarization) (L : ℝ) (d n k : ℕ) : Prop :=
  ProductionFactorisation σ C
    (fun p H L x c ↦ c.val.matrixElementRe vev DL DR χdag ψ out p H L x)
    (basis.truncation d) p H L n k

/-- At fixed error orders, lowering the total-degree cutoff preserves NRQCD factorisation exactly
when the omitted production matrix elements, weighted by their coefficients, obey the same bound. -/
theorem LocalNRQCDProductionFactorisation.iff_isBigO_sum_sdiff
    [DecidableEq basis.channels] {p : Process} {H : Hadron × Finset Polarization}
    {L : ℝ} {d₁ d₂ n k : ℕ}
    (h : LocalNRQCDProductionFactorisation basis σ C vev DL DR χdag ψ out p H L d₂ n k)
    (hd : d₁ ≤ d₂) :
    LocalNRQCDProductionFactorisation basis σ C vev DL DR χdag ψ out p H L d₁ n k ↔
      (fun x ↦ ∑ c ∈ basis.truncation d₂ \ basis.truncation d₁,
        C p L x c * c.val.matrixElementRe vev DL DR χdag ψ out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) :=
  ProductionFactorisation.iff_isBigO_sum_sdiff h (basis.truncation_mono hd)

end NRQCD

end EpsilonEridani.QFT.Quarkonium

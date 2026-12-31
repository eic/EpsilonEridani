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
elements of §2.3. `LocalNRQCDPolarizedProductionFactorisation` retains both magnetic indices
for polarization-resolved production. The operative octet hypothesis requires Wilson-line-completed
matrix elements. The local predicate leaves their construction and the relation between the
two prescriptions to that prerequisite.

The channel degree is the sum of the degrees of the two colour-labelled bilinears. The
spin-summed channel contracts a common angular-momentum basis. For a polarization selection,
the long-distance spin block is paired with the corresponding short-distance block. The hadron
insertion sums orthogonal out-state projections for the selected polarizations of one tagged
hadron. These entries have no spin or colour average. Any conversion to the normalization
of the cross section belongs in the short-distance coefficients. The vacuum functional can
depend on the process, so universality is a separate hypothesis.

The finite pairing is invariant under dual renormalisation-group evolution of the two vectors.
The scale transfer theorem treats a constant anomalous-dimension matrix on the retained channels.
It uses `constantRenormalizationGroup_apply` and Mathlib's `Matrix.exp_add_of_commute`.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive
annihilation and production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125,
Sections III and VI, arXiv:hep-ph/9407339.

Y.-Q. Ma, J.-W. Qiu and H. Zhang, *Fragmentation functions of polarized heavy quarkonium*,
JHEP 06 (2015) 021, section 2.1, arXiv:1501.04556.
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
  /-- The homogeneous relative momentum order of the multiplet. -/
  momentumOrder : ℕ
  /-- Every momentum word with nonzero coefficient has the declared order. -/
  homogeneous : ∀ a : Fin (2 * J + 1), ∀ w,
    w ∈ (toLinearMap (fun b ↦ (normVec (2 * J) a b : ℂ))).support → w.length = momentumOrder

/-- The kernel in the normalized magnetic basis, with magnetic number `J - a`. -/
noncomputable def PairMultiplet.kernel {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    PairKernel :=
  K.toLinearMap (fun b ↦ (normVec (2 * J) a b : ℂ))

/-- A colour-labelled pair bilinear for velocity power counting. -/
structure ProductionBilinear where
  /-- The singlet or octet colour channel. -/
  color : ColorChannel
  /-- The total angular momentum. -/
  J : ℕ
  /-- The spin-orbital multiplet in the bilinear. -/
  multiplet : PairMultiplet J

variable {bilinears : Set ProductionBilinear}

/-- An ordered pair of power-counted bilinears of the same colour and parity. A homogeneous
quark-antiquark bilinear of momentum order `n` has parity `(-1)^(n + 1)`. -/
structure ProductionChannel (P : PowerCounting bilinears) where
  /-- The bilinear on the left of the hadron insertion. -/
  left : bilinears
  /-- The bilinear on the right of the hadron insertion. -/
  right : bilinears
  /-- Both sides of the production operator contract the same colour channel. -/
  sameColor : left.val.color = right.val.color
  /-- The product of the two bilinears is parity even. -/
  sameParity : left.val.multiplet.momentumOrder % 2 = right.val.multiplet.momentumOrder % 2
  /-- The left bilinear's velocity degree includes its momentum order. -/
  leftOrder : left.val.multiplet.momentumOrder ≤ (P.deg left).1
  /-- The right bilinear's velocity degree includes its momentum order. -/
  rightOrder : right.val.multiplet.momentumOrder ≤ (P.deg right).1

variable {P : PowerCounting bilinears}

/-- The production word consists of the same two bilinears used in the matrix element. -/
def ProductionChannel.word (c : ProductionChannel P) : FreeMonoid bilinears :=
  FreeMonoid.ofList [c.left, c.right]

private theorem ProductionChannel.word_injective :
    Function.Injective (ProductionChannel.word (P := P)) := by
  rintro ⟨l, r, _, _, _, _⟩ ⟨l', r', _, _, _, _⟩ h
  have hw := FreeMonoid.ofList.inj h
  simp only [List.cons.injEq] at hw
  obtain ⟨rfl, rfl, _⟩ := hw
  rfl

/-- All ordered production channels through total degree `d`, pulled back from the finite
truncation of the composite words. -/
noncomputable def ProductionChannel.truncation (P : PowerCounting bilinears) (d : ℕ) :
    Finset (ProductionChannel P) :=
  (P.truncation d).preimage ProductionChannel.word ProductionChannel.word_injective.injOn

/-- A production channel is retained exactly when its word meets the cutoff. -/
@[simp]
theorem ProductionChannel.mem_truncation {d : ℕ} {c : ProductionChannel P} :
    c ∈ ProductionChannel.truncation P d ↔ totalDegree (compositeDeg P.deg c.word) ≤ d := by
  rw [truncation, Finset.mem_preimage, PowerCounting.mem_truncation]

/-- A channel for spin-summed production has the same total angular momentum on both sides. -/
abbrev ScalarProductionChannel (P : PowerCounting bilinears) :=
  {c : ProductionChannel P // c.left.val.J = c.right.val.J}

/-- The Hermitian kernel coefficients of a scalar channel, before evaluating the fields.
A coefficient index consists of a momentum word and two Pauli matrix indices. The
sum with the adjoint accounts for taking the real part of the matrix element. -/
noncomputable def ScalarProductionChannel.hermitianCoefficients (c : ScalarProductionChannel P)
    (color : ColorChannel) (a b : List (Fin 3) × Fin 2 × Fin 2) : ℂ :=
  let K := c.val.left.val.multiplet
  let K' : PairMultiplet c.val.left.val.J := c.property.symm ▸ c.val.right.val.multiplet
  if color = c.val.left.val.color then
    ∑ m, (K.kernel m a.1 a.2.1 a.2.2 * star (K'.kernel m b.1 b.2.1 b.2.2) +
      K'.kernel m a.1 a.2.1 a.2.2 * star (K.kernel m b.1 b.2.1 b.2.2))
  else 0

/-- A basis for the real scalar local production operators for a power counting on their
bilinears. The basis spans the admissible scalar operators at each degree cutoff.
Independence excludes duplicate contributions such as the two orderings of a real
interference term. -/
structure ProductionBasis (P : PowerCounting bilinears) where
  /-- The scalar production channels representing the basis operators. -/
  channels : Set (ScalarProductionChannel P)
  /-- The Hermitian kernel coefficients form an independent family over the reals. -/
  independent : LinearIndependent ℝ (fun c : channels ↦ c.val.hermitianCoefficients)
  /-- Each scalar operator through a cutoff is in the span of basis operators through that
  same cutoff. -/
  spanning : ∀ d (c : ScalarProductionChannel P), c.val ∈ ProductionChannel.truncation P d →
    c.hermitianCoefficients ∈ Submodule.span ℝ (ScalarProductionChannel.hermitianCoefficients ''
      {b ∈ channels | b.val ∈ ProductionChannel.truncation P d})

namespace ProductionBasis

variable (basis : ProductionBasis P)

/-- The scalar basis operators through total degree `d`. -/
noncomputable def truncation (d : ℕ) : Finset basis.channels :=
  (ProductionChannel.truncation P d).preimage (fun c : basis.channels ↦ c.val.val)
    (Subtype.val_injective.comp Subtype.val_injective).injOn

/-- A scalar basis operator is retained exactly when its word meets the cutoff. -/
@[simp]
theorem mem_truncation {d : ℕ} {c : basis.channels} :
    c ∈ basis.truncation d ↔ totalDegree (compositeDeg P.deg c.val.val.word) ≤ d := by
  rw [truncation, Finset.mem_preimage, ProductionChannel.mem_truncation]

/-- Raising the degree cutoff retains every previously retained scalar basis operator. -/
theorem truncation_mono : Monotone basis.truncation :=
  fun _ _ hd _ hc ↦ basis.mem_truncation.mpr ((basis.mem_truncation.mp hc).trans hd)

end ProductionBasis

/-- Out-state projections for one tagged hadron. Each `H : Hadron` identifies an occurrence
to observe, so its polarization alternatives are orthogonal even in multi-hadron out states. -/
structure HadronOutProjectors (Hadron Polarization A : Type*) [Semiring A] [StarRing A] where
  /-- The out-state projection for the tagged hadron with a resolved polarization. -/
  projector : Hadron → Polarization → A
  /-- Each polarization projection is self-adjoint. -/
  isSelfAdjoint : ∀ H a, IsSelfAdjoint (projector H a)
  /-- The polarization projections of a hadron are orthogonal idempotents. -/
  orthogonalIdempotents : ∀ H, OrthogonalIdempotents (projector H)

/-- The nonnegative star projection for the tagged hadron in one of the selected polarizations.
A singleton resolves one polarization. Selecting all polarizations gives the spin sum. -/
def HadronOutProjectors.insertion {Hadron Polarization A : Type*} [Semiring A] [StarRing A]
    [PartialOrder A] [StarOrderedRing A]
    (out : HadronOutProjectors Hadron Polarization A) (H : Hadron) (pol : Finset Polarization) :
    {a : A // IsStarProjection a ∧ 0 ≤ a} :=
  let h : IsStarProjection (∑ a ∈ pol, out.projector H a) :=
    ⟨(out.orthogonalIdempotents H).isIdempotentElem_sum,
      isSelfAdjoint_sum pol fun a _ ↦ out.isSelfAdjoint H a⟩
  ⟨_, h, h.nonneg⟩

section NRQCD

variable {Process Hadron Polarization A : Type*} {N : ℕ}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [PartialOrder A] [StarOrderedRing A]
  (vev : Process → ℝ → ℝ × ℝ → (A →ₚ[ℂ] ℂ))
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (out : HadronOutProjectors Hadron Polarization A)

/-- The local long-distance matrix element with both magnetic indices open. The row indexes
the left bilinear and the column indexes the right bilinear. The unit-index families retain
the colour sum of `longDistanceMatrixElement` without any magnetic sum. -/
@[expose] noncomputable def ProductionChannel.spinMatrix
    (c : ProductionChannel P) (p : Process) (H : Hadron × Finset Polarization)
    (L : ℝ) (x : ℝ × ℝ) :
    Matrix (Fin (2 * c.left.val.J + 1)) (Fin (2 * c.right.val.J + 1)) ℂ :=
  fun m n ↦ longDistanceMatrixElement (κ := Unit) (vev p L x) DL DR χdag ψ c.left.val.color
    (out.insertion H.1 H.2).val (fun _ ↦ c.left.val.multiplet.kernel m)
    (fun _ ↦ c.right.val.multiplet.kernel n)

/-- The graded local NRQCD hypothesis for a polarization selection on the tagged hadron.
Each short-distance spin block has the reverse index order so that the trace of its product
with the long-distance block contracts the two magnetic indices. The sum runs over all
admissible ordered pairs through total degree `d`. -/
@[expose] def LocalNRQCDPolarizedProductionFactorisation
    (σ : Process → Hadron × Finset Polarization → ℝ × ℝ → ℝ)
    (C : Process → ℝ → ℝ × ℝ → (c : ProductionChannel P) →
      Matrix (Fin (2 * c.right.val.J + 1)) (Fin (2 * c.left.val.J + 1)) ℂ)
    (p : Process) (H : Hadron × Finset Polarization) (L : ℝ) (d n k : ℕ) : Prop :=
  ProductionFactorisation σ (fun _ _ _ _ ↦ 1)
    (fun p H L x c ↦ (Matrix.trace (C p L x c * c.spinMatrix vev DL DR χdag ψ out p H L x)).re)
    (ProductionChannel.truncation P d) p H L n k

variable [Fintype Polarization]

/-- The real part of the spin-summed local production matrix element for a scalar channel,
with the normalization of `longDistanceMatrixElement`. -/
noncomputable def ScalarProductionChannel.matrixElementRe
    (c : ScalarProductionChannel P) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  let K' : PairMultiplet c.val.left.val.J := c.property.symm ▸ c.val.right.val.multiplet
  (longDistanceMatrixElement (vev p L x) DL DR χdag ψ c.val.left.val.color
    (out.insertion H Finset.univ).val c.val.left.val.multiplet.kernel K'.kernel).re

/-- For a diagonal channel the real matrix element of the hadron projection is nonnegative. -/
theorem ScalarProductionChannel.matrixElementRe_nonneg
    (c : ScalarProductionChannel P)
    (hc : c.val.left = c.val.right) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    0 ≤ c.matrixElementRe vev DL DR χdag ψ out p H L x := by
  obtain ⟨⟨b, b', _, _, _, _⟩, _⟩ := c
  change b = b' at hc
  subst b'
  exact (Complex.nonneg_iff.mp (longDistanceMatrixElement_self_nonneg (vev p L x)
    DL DR χdag ψ (out.insertion H Finset.univ).property.2
    b.val.color b.val.multiplet.kernel)).1

variable (basis : ProductionBasis P) (σ : Process → Hadron → ℝ × ℝ → ℝ)
  (C : Process → ℝ → ℝ × ℝ → basis.channels → ℝ)

/-- The spin-summed graded NRQCD production hypothesis for local operators, with real
short-distance coefficients. The sum uses every scalar basis operator through total degree
`d`, independent of the velocity and coupling error orders `n` and `k`. -/
@[expose] def LocalNRQCDProductionFactorisation
    (p : Process) (H : Hadron) (L : ℝ) (d n k : ℕ) : Prop :=
  ProductionFactorisation σ C
    (fun p H L x c ↦ c.val.matrixElementRe vev DL DR χdag ψ out p H L x)
    (basis.truncation d) p H L n k

/-- At fixed error orders, lowering the total-degree cutoff preserves NRQCD factorisation exactly
when the omitted production matrix elements, weighted by their coefficients, obey the same bound. -/
theorem LocalNRQCDProductionFactorisation.iff_isBigO_sum_sdiff
    [DecidableEq basis.channels] {p : Process} {H : Hadron} {L : ℝ} {d₁ d₂ n k : ℕ}
    (h : LocalNRQCDProductionFactorisation vev DL DR χdag ψ out basis σ C p H L d₂ n k)
    (hd : d₁ ≤ d₂) :
    LocalNRQCDProductionFactorisation vev DL DR χdag ψ out basis σ C p H L d₁ n k ↔
      (fun x ↦ ∑ c ∈ basis.truncation d₂ \ basis.truncation d₁,
        C p L x c * c.val.matrixElementRe vev DL DR χdag ψ out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) :=
  ProductionFactorisation.iff_isBigO_sum_sdiff h (basis.truncation_mono hd)

end NRQCD

end EpsilonEridani.QFT.Quarkonium

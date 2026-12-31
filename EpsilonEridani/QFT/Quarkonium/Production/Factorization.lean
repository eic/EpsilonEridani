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
public import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
spin-summed channel contracts a common angular-momentum basis and retains both Hermitian
interference components. For a polarization selection, the long-distance spin block is paired
with the corresponding short-distance block. The selected out-state projections are orthogonal
and resolve the full tagged-hadron projection. Parity eliminates opposite-parity terms in both
colour channels when the insertion and vacuum are parity invariant. Charge conjugation eliminates
mixed-sign singlet terms when the local bilinears transform by momentum reversal and spin
adjugation and the insertion and vacuum are invariant. The polarized hypothesis gives the scalar
one after summing the selected rates, given rotational covariance of the full blocks and
coefficient matching.
These entries have no spin or colour average. Any conversion to the normalization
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

/-- The normalized magnetic basis of the complex spin-`J` representation. -/
noncomputable def magneticBasis (J : ℕ) :
    Module.Basis (Fin (2 * J + 1)) ℂ (StandardSl2Module ℂ (2 * J)) :=
  (Pi.basisFun ℂ _).isUnitSMul (w := fun a ↦ ((Real.sqrt (normSq (2 * J) a) : ℝ) : ℂ)⁻¹)
    fun a ↦ isUnit_iff_ne_zero.mpr <| inv_ne_zero <| Complex.ofReal_ne_zero.mpr <|
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ a.isLt))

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
    w ∈ (toLinearMap (magneticBasis J a)).support → w.length = momentumOrder
  /-- Whether the spin-orbital kernel is odd under charge conjugation. -/
  chargeOdd : Bool
  /-- Charge conjugation reverses the relative momentum and adjugates the Pauli coefficient. -/
  chargeConjugation : ∀ (a : Fin (2 * J + 1)) (w : List (Fin 3)),
    let S := toLinearMap (magneticBasis J a) w
    (-1 : ℂ) ^ w.length • S.adjugate = (if chargeOdd then (-1 : ℂ) else 1) • S

/-- The kernel in the normalized magnetic basis, with magnetic number `J - a`. -/
noncomputable def PairMultiplet.kernel {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    PairKernel :=
  K.toLinearMap (magneticBasis J a)

private theorem kernelBilinear_eq_sum {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (C : Matrix (Fin N) (Fin N) ℂ) (K : PairKernel) :
    kernelBilinear DL DR χdag ψ C K =
      K.sum (fun w S ↦ pairAnnihilationBilinear DL DR χdag ψ w C S) := by
  conv_lhs => rw [← Finsupp.sum_single K]
  rw [map_finsuppSum]
  simp only [kernelBilinear_single]

section ChargeConjugation

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (θ : A →⋆ₐ[ℂ] A)

/-- If charge conjugation reverses the relative momenta and adjugates the spin matrix of
each monomial singlet bilinear, a multiplet bilinear transforms by its charge sign. -/
theorem PairMultiplet.map_singletKernelBilinear {J : ℕ} (K : PairMultiplet J)
    (hθ : ∀ w S, θ (pairAnnihilationBilinear DL DR χdag ψ w 1 S) =
      pairAnnihilationBilinear DL DR χdag ψ w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (m : Fin (2 * J + 1)) :
    θ (kernelBilinear DL DR χdag ψ 1 (K.kernel m)) =
      (if K.chargeOdd then (-1 : ℂ) else 1) • kernelBilinear DL DR χdag ψ 1 (K.kernel m) := by
  simp only [kernelBilinear_eq_sum, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hθ, show (-1 : ℂ) ^ w.length • (K.kernel m w).adjugate =
    (if K.chargeOdd then (-1 : ℂ) else 1) • K.kernel m w from K.chargeConjugation m w, map_smul]

variable [StarModule ℂ A] [PartialOrder A] (vev : A →ₚ[ℂ] ℂ)

/-- The singlet interference of opposite charge signs vanishes when charge conjugation
preserves the insertion and the vacuum expectation. Singleton index families give the open
spin entries, while the full magnetic family gives the spin-summed matrix element. -/
theorem longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne
    {J J' : ℕ} (K : PairMultiplet J) (K' : PairMultiplet J') {κ : Type*} [Fintype κ]
    (m : κ → Fin (2 * J + 1)) (n : κ → Fin (2 * J' + 1)) (P : A)
    (hθ : ∀ w S, θ (pairAnnihilationBilinear DL DR χdag ψ w 1 S) =
      pairAnnihilationBilinear DL DR χdag ψ w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (hP : θ P = P) (hV : ∀ a, vev (θ a) = vev a) (hC : K.chargeOdd ≠ K'.chargeOdd) :
    longDistanceMatrixElement vev DL DR χdag ψ .singlet P
      (fun i ↦ K.kernel (m i)) (fun i ↦ K'.kernel (n i)) = 0 := by
  rw [longDistanceMatrixElement_apply]
  set X := kernelProduction DL DR χdag ψ .singlet P
    (fun i ↦ K.kernel (m i)) (fun i ↦ K'.kernel (n i))
  have hX : θ X = -X := by
    simp only [X, kernelProduction_apply, ColorChannel.bilinearMatrix_singlet, map_sum, map_mul,
      map_star, K.map_singletKernelBilinear DL DR χdag ψ θ hθ,
      K'.map_singletKernelBilinear DL DR χdag ψ θ hθ, hP]
    cases h₁ : K.chargeOdd <;> cases h₂ : K'.chargeOdd <;>
      simp_all [Finset.sum_neg_distrib]
  have h := hV X
  rw [hX, map_neg] at h
  linear_combination -h / 2

end ChargeConjugation

section Parity

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (θ : A →⋆ₐ[ℂ] A) (c : ColorChannel)
  (hθ : ∀ (a : c.BilinearIndex N) w S,
    θ (pairAnnihilationBilinear DL DR χdag ψ w (c.bilinearMatrix N a) S) =
      (-1 : ℂ) ^ (w.length + 1) •
        pairAnnihilationBilinear DL DR χdag ψ w (c.bilinearMatrix N a) S)

include hθ in
private theorem map_kernelBilinear_parity {J : ℕ} (K : PairMultiplet J)
    (a : c.BilinearIndex N) (m : Fin (2 * J + 1)) :
    θ (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K.kernel m)) =
      (-1 : ℂ) ^ (K.momentumOrder + 1) •
        kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K.kernel m) := by
  simp only [kernelBilinear_eq_sum, Finsupp.sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [hθ, K.homogeneous m w hw]

variable [StarModule ℂ A] [PartialOrder A] (vev : A →ₚ[ℂ] ℂ)

include hθ in
/-- In either colour channel, opposite-parity interference vanishes if parity acts on the
monomial bilinears with their momentum-dependent intrinsic sign and preserves the insertion
and vacuum expectation. This applies to both open spin entries and spin contractions. -/
theorem longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne
    {J J' : ℕ} (K : PairMultiplet J) (K' : PairMultiplet J') {κ : Type*} [Fintype κ]
    (m : κ → Fin (2 * J + 1)) (n : κ → Fin (2 * J' + 1)) (Q : A)
    (hQ : θ Q = Q) (hV : ∀ a, vev (θ a) = vev a)
    (hParity : K.momentumOrder % 2 ≠ K'.momentumOrder % 2) :
    longDistanceMatrixElement vev DL DR χdag ψ c Q
      (fun i ↦ K.kernel (m i)) (fun i ↦ K'.kernel (n i)) = 0 := by
  rw [longDistanceMatrixElement_apply]
  set X := kernelProduction DL DR χdag ψ c Q (fun i ↦ K.kernel (m i)) (fun i ↦ K'.kernel (n i))
  have hX : θ X = -X := by
    simp only [X, kernelProduction_apply, map_sum, map_mul, map_star, hQ,
      map_kernelBilinear_parity DL DR χdag ψ θ c hθ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hOrders : ((K.momentumOrder + 1) % 2 = 0 ∧ (K'.momentumOrder + 1) % 2 = 1) ∨
        ((K.momentumOrder + 1) % 2 = 1 ∧ (K'.momentumOrder + 1) % 2 = 0) := by omega
    rw [neg_one_pow_eq_pow_mod_two (K.momentumOrder + 1),
      neg_one_pow_eq_pow_mod_two (K'.momentumOrder + 1)]
    rcases hOrders with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [hl, hr]
  have h := hV X
  rw [hX, map_neg] at h
  linear_combination -h / 2

end Parity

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
quark-antiquark bilinear of momentum order `n` has parity `(-1)^(n + 1)`.
`longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne` justifies the parity restriction
for a parity-invariant insertion and vacuum. In the singlet, a charge-invariant insertion and
vacuum retain pairs with matching charge conjugation. -/
structure ProductionChannel (P : PowerCounting bilinears) where
  /-- The bilinear on the left of the hadron insertion. -/
  left : bilinears
  /-- The bilinear on the right of the hadron insertion. -/
  right : bilinears
  /-- Both sides of the production operator contract the same colour channel. -/
  sameColor : left.val.color = right.val.color
  /-- The product of the two bilinears is parity even. -/
  sameParity : left.val.multiplet.momentumOrder % 2 = right.val.multiplet.momentumOrder % 2
  /-- A singlet product must be even under charge conjugation. -/
  sameCharge : left.val.color = .singlet →
    left.val.multiplet.chargeOdd = right.val.multiplet.chargeOdd
  /-- The left bilinear's velocity degree includes its momentum order. -/
  leftOrder : left.val.multiplet.momentumOrder ≤ (P.deg left).1
  /-- The right bilinear's velocity degree includes its momentum order. -/
  rightOrder : right.val.multiplet.momentumOrder ≤ (P.deg right).1

variable {P : PowerCounting bilinears}

/-- Exchange the two bilinears on either side of the insertion. -/
def ProductionChannel.swap (c : ProductionChannel P) : ProductionChannel P where
  left := c.right
  right := c.left
  sameColor := c.sameColor.symm
  sameParity := c.sameParity.symm
  sameCharge := fun h ↦ (c.sameCharge (c.sameColor.trans h)).symm
  leftOrder := c.rightOrder
  rightOrder := c.leftOrder

/-- The production word consists of the same two bilinears used in the matrix element. -/
def ProductionChannel.word (c : ProductionChannel P) : FreeMonoid bilinears :=
  FreeMonoid.ofList [c.left, c.right]

private theorem ProductionChannel.word_injective :
    Function.Injective (ProductionChannel.word (P := P)) := by
  rintro ⟨l, r, _, _, _, _, _⟩ ⟨l', r', _, _, _, _, _⟩ h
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

/-- A spin-summed production channel, with a choice of real or imaginary interference. -/
structure ScalarProductionChannel (P : PowerCounting bilinears) where
  /-- The ordered bilinears contracted in the scalar operator. -/
  channel : ProductionChannel P
  /-- A scalar contraction pairs equal total angular momenta. -/
  sameJ : channel.left.val.J = channel.right.val.J
  /-- Whether to extract the imaginary part of the ordered matrix element. -/
  imaginary : Bool

/-- The factor whose product with the ordered matrix element has the desired real part. -/
def ScalarProductionChannel.phase (c : ScalarProductionChannel P) : ℂ :=
  if c.imaginary then -Complex.I else 1

/-- The kernel coefficients of the Hermitian part of the phase-weighted scalar operator, before
evaluating the fields. Each index consists of a momentum word and two Pauli matrix indices. -/
noncomputable def ScalarProductionChannel.hermitianCoefficients (c : ScalarProductionChannel P)
    (color : ColorChannel) (a b : List (Fin 3) × Fin 2 × Fin 2) : ℂ :=
  let K := c.channel.left.val.multiplet
  let K' : PairMultiplet c.channel.left.val.J := c.sameJ.symm ▸ c.channel.right.val.multiplet
  if color = c.channel.left.val.color then
    ∑ m, (c.phase * K.kernel m a.1 a.2.1 a.2.2 * star (K'.kernel m b.1 b.2.1 b.2.2) +
      star c.phase * K'.kernel m a.1 a.2.1 a.2.2 * star (K.kernel m b.1 b.2.1 b.2.2)) / 2
  else 0

/-- A real basis of Hermitian scalar local production operators for a power counting on their
bilinears. The basis spans both interference components at each degree cutoff.
Independence excludes zero operators and redundant orderings. -/
structure ProductionBasis (P : PowerCounting bilinears) where
  /-- The scalar production channels representing the basis operators. -/
  channels : Set (ScalarProductionChannel P)
  /-- The Hermitian kernel coefficients form an independent family over the reals. -/
  independent : LinearIndependent ℝ (fun c : channels ↦ c.val.hermitianCoefficients)
  /-- Each scalar operator through a cutoff is in the span of basis operators through that
  same cutoff. -/
  spanning : ∀ d (c : ScalarProductionChannel P), c.channel ∈ ProductionChannel.truncation P d →
    c.hermitianCoefficients ∈ Submodule.span ℝ (ScalarProductionChannel.hermitianCoefficients ''
      {b ∈ channels | b.channel ∈ ProductionChannel.truncation P d})

namespace ProductionBasis

variable (basis : ProductionBasis P)

/-- The scalar basis operators through total degree `d`. -/
noncomputable def truncation (d : ℕ) : Finset basis.channels :=
  ((ProductionChannel.truncation P d) ×ˢ (Finset.univ : Finset Bool)).preimage
    (fun c ↦ (c.val.channel, c.val.imaginary))
    (fun ⟨⟨_, _, _⟩, _⟩ _ ⟨⟨_, _, _⟩, _⟩ _ h ↦ by
      injection h with h₁ h₂
      subst_vars
      rfl)

/-- A scalar basis operator is retained exactly when its word meets the cutoff. -/
@[simp]
theorem mem_truncation {d : ℕ} {c : basis.channels} :
    c ∈ basis.truncation d ↔ totalDegree (compositeDeg P.deg c.val.channel.word) ≤ d := by
  simp [truncation]

/-- Raising the degree cutoff retains every previously retained scalar basis operator. -/
theorem truncation_mono : Monotone basis.truncation :=
  fun _ _ hd _ hc ↦ basis.mem_truncation.mpr ((basis.mem_truncation.mp hc).trans hd)

end ProductionBasis

/-- Out-state projections for one tagged hadron. Each `H : Hadron` identifies an occurrence
to observe, so its polarization alternatives are orthogonal even in multi-hadron out states. -/
structure HadronOutProjectors (Hadron Polarization A : Type*) [Semiring A] [StarRing A]
    [Fintype Polarization] where
  /-- The projection onto the full out-state sector of the tagged hadron. -/
  fullProjector : Hadron → A
  /-- The out-state projection for the tagged hadron with a resolved polarization. -/
  projector : Hadron → Polarization → A
  /-- Each polarization projection is self-adjoint. -/
  isSelfAdjoint : ∀ H a, IsSelfAdjoint (projector H a)
  /-- The polarization projections of a hadron are orthogonal idempotents. -/
  orthogonalIdempotents : ∀ H, OrthogonalIdempotents (projector H)
  /-- The resolved projections exhaust the full tagged-hadron sector. -/
  sum_projector : ∀ H, ∑ a, projector H a = fullProjector H

/-- The star projection for the tagged hadron in one of the selected polarizations.
A singleton resolves one polarization. Selecting all polarizations gives the spin sum. -/
def HadronOutProjectors.insertion {Hadron Polarization A : Type*} [Semiring A] [StarRing A]
    [Fintype Polarization]
    (out : HadronOutProjectors Hadron Polarization A) (H : Hadron) (pol : Finset Polarization) :
    {a : A // IsStarProjection a} :=
  ⟨_, (out.orthogonalIdempotents H).isIdempotentElem_sum,
    isSelfAdjoint_sum pol fun a _ ↦ out.isSelfAdjoint H a⟩

/-- Inserting all polarizations gives the full tagged-hadron projection. -/
@[simp]
theorem HadronOutProjectors.insertion_univ {Hadron Polarization A : Type*} [Semiring A]
    [StarRing A] [Fintype Polarization]
    (out : HadronOutProjectors Hadron Polarization A) (H : Hadron) :
    (out.insertion H Finset.univ).val = out.fullProjector H :=
  out.sum_projector H

section NRQCD

variable {Process Hadron Polarization A : Type*} {N : ℕ}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [PartialOrder A]
  (vev : Process → ℝ → ℝ × ℝ → (A →ₚ[ℂ] ℂ))
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  [Fintype Polarization] (out : HadronOutProjectors Hadron Polarization A)

private noncomputable def pairSpinMatrix {J J' : ℕ} (K : PairMultiplet J) (K' : PairMultiplet J')
    (c : ColorChannel) (p : Process) (L : ℝ) (x : ℝ × ℝ) :
    A →ₗ[ℂ] Matrix (Fin (2 * J + 1)) (Fin (2 * J' + 1)) ℂ :=
  LinearMap.toMatrix₂Aux ℂ (fun m (_ : Unit) ↦ K.kernel m) (fun n (_ : Unit) ↦ K'.kernel n) ∘ₗ
    longDistanceMatrixElement (vev p L x) DL DR χdag ψ c

private theorem pairSpinMatrix_apply {J J' : ℕ} (K : PairMultiplet J) (K' : PairMultiplet J')
    (c : ColorChannel) (p : Process) (L : ℝ) (x : ℝ × ℝ) (Q : A)
    (m : Fin (2 * J + 1)) (n : Fin (2 * J' + 1)) :
    pairSpinMatrix vev DL DR χdag ψ K K' c p L x Q m n =
      longDistanceMatrixElement (κ := Unit) (vev p L x) DL DR χdag ψ c Q
        (fun _ ↦ K.kernel m) (fun _ ↦ K'.kernel n) := rfl

/-- The local long-distance matrix element with both magnetic indices open. The row indexes
the left bilinear and the column indexes the right bilinear. The unit-index families retain
the colour sum of `longDistanceMatrixElement` without any magnetic sum. -/
noncomputable def ProductionChannel.spinMatrix
    (c : ProductionChannel P) (p : Process) (H : Hadron × Finset Polarization)
    (L : ℝ) (x : ℝ × ℝ) :
    Matrix (Fin (2 * c.left.val.J + 1)) (Fin (2 * c.right.val.J + 1)) ℂ :=
  pairSpinMatrix vev DL DR χdag ψ c.left.val.multiplet c.right.val.multiplet c.left.val.color
    p L x (out.insertion H.1 H.2).val

/-- The sum of the resolved spin blocks equals the spin block for the full selection. -/
theorem ProductionChannel.sum_spinMatrix_singleton (c : ProductionChannel P)
    (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    ∑ a, c.spinMatrix vev DL DR χdag ψ out p (H, {a}) L x =
      c.spinMatrix vev DL DR χdag ψ out p (H, Finset.univ) L x := by
  simp only [spinMatrix, HadronOutProjectors.insertion, Finset.sum_singleton, ← map_sum]

/-- The graded local NRQCD hypothesis for a polarization selection on the tagged hadron.
Each short-distance spin block has the reverse index order so that the trace of its product
with the long-distance block contracts the two magnetic indices. The sum runs over all
admissible ordered pairs through total degree `d`. The parity and singlet charge restrictions
use `longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne` and
`longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne`, respectively, when the insertion
for the selected polarizations and the vacuum have the corresponding symmetry. -/
@[expose] def LocalNRQCDPolarizedProductionFactorisation
    (σ : Process → Hadron × Finset Polarization → ℝ × ℝ → ℝ)
    (C : Process → ℝ → ℝ × ℝ → (c : ProductionChannel P) →
      Matrix (Fin (2 * c.right.val.J + 1)) (Fin (2 * c.left.val.J + 1)) ℂ)
    (p : Process) (H : Hadron × Finset Polarization) (L : ℝ) (d n k : ℕ) : Prop :=
  ProductionFactorisation σ (fun _ _ _ _ ↦ 1)
    (fun p H L x c ↦ (Matrix.trace (C p L x c * c.spinMatrix vev DL DR χdag ψ out p H L x)).re)
    (ProductionChannel.truncation P d) p H L n k

/-- The ordered spin-summed matrix element, before taking its Hermitian component. -/
noncomputable def ScalarProductionChannel.matrixElement
    (c : ScalarProductionChannel P) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : ℂ :=
  let K' : PairMultiplet c.channel.left.val.J := c.sameJ.symm ▸ c.channel.right.val.multiplet
  longDistanceMatrixElement (vev p L x) DL DR χdag ψ c.channel.left.val.color
    (out.fullProjector H) c.channel.left.val.multiplet.kernel K'.kernel

private theorem matrixElement_eq_sum_diagonal {J J' : ℕ} (h : J = J')
    (K : PairMultiplet J) (K' : PairMultiplet J') (col : ColorChannel)
    (p : Process) (L : ℝ) (x : ℝ × ℝ) (Q : A) :
    longDistanceMatrixElement (vev p L x) DL DR χdag ψ col Q K.kernel
      (h.symm ▸ K' : PairMultiplet J).kernel =
      ∑ m, pairSpinMatrix vev DL DR χdag ψ K K' col p L x Q m
        (Fin.cast (congrArg (fun j ↦ 2 * j + 1) h) m) := by
  subst J'
  simp only [pairSpinMatrix_apply, Fin.cast_eq_self,
    longDistanceMatrixElement_apply, kernelProduction_apply, Finset.univ_unique,
    Finset.sum_singleton, ← map_sum]
  rw [Finset.sum_comm]

/-- The ordered scalar matrix element is the trace of the full-selection spin block, with
the column indices identified using the equality of total angular momenta. -/
theorem ScalarProductionChannel.matrixElement_eq_sum_spinMatrix (c : ScalarProductionChannel P)
    (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    c.matrixElement vev DL DR χdag ψ out p H L x =
      ∑ m, c.channel.spinMatrix vev DL DR χdag ψ out p (H, Finset.univ) L x m
        (Fin.cast (congrArg (fun j ↦ 2 * j + 1) c.sameJ) m) := by
  simp only [matrixElement, ProductionChannel.spinMatrix, out.insertion_univ]
  exact matrixElement_eq_sum_diagonal vev DL DR χdag ψ c.sameJ _ _ _ p L x _

/-- The matrix element of the chosen Hermitian scalar operator, with the normalization of
`longDistanceMatrixElement`. -/
noncomputable def ScalarProductionChannel.matrixElementRe
    (c : ScalarProductionChannel P) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  (c.phase * c.matrixElement vev DL DR χdag ψ out p H L x).re

/-- For a diagonal channel the real component is nonnegative and the imaginary component
vanishes, so either choice gives a nonnegative matrix element. -/
theorem ScalarProductionChannel.matrixElementRe_nonneg
    [StarOrderedRing A] (c : ScalarProductionChannel P)
    (hc : c.channel.left = c.channel.right) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    0 ≤ c.matrixElementRe vev DL DR χdag ψ out p H L x := by
  obtain ⟨⟨b, b', _, _, _, _, _⟩, _, im⟩ := c
  change b = b' at hc
  subst b'
  have hP : 0 ≤ out.fullProjector H := by
    rw [← out.insertion_univ]
    exact (out.insertion H Finset.univ).property.nonneg
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp
    (longDistanceMatrixElement_self_nonneg (vev p L x) DL DR χdag ψ hP
      b.val.color b.val.multiplet.kernel)
  cases im
  · simpa [matrixElementRe, matrixElement, phase] using hre
  · change 0 ≤ (-Complex.I * (longDistanceMatrixElement (vev p L x) DL DR χdag ψ
      b.val.color (out.fullProjector H) b.val.multiplet.kernel b.val.multiplet.kernel)).re
    simp [Complex.mul_re, ← him]

/-- The matrix with ones at matching magnetic indices. For equal spin this is the identity
after identifying the two index types. -/
def ProductionChannel.magneticIdentity (c : ProductionChannel P) :
    Matrix (Fin (2 * c.left.val.J + 1)) (Fin (2 * c.right.val.J + 1)) ℂ :=
  Matrix.of fun m n ↦ if m.val = n.val then 1 else 0

private theorem toMatrix_eq_smul_magneticIdentity {j j' : ℕ}
    {T : StandardSl2Module ℂ (2 * j') →ₗ[ℂ] StandardSl2Module ℂ (2 * j)}
    (hT : IsIntertwiner T) :
    ∃ z : ℂ, (j ≠ j' → z = 0) ∧ T.toMatrix (magneticBasis j') (magneticBasis j) =
      z • Matrix.of (fun m n ↦ if m.val = n.val then (1 : ℂ) else 0) := by
  by_cases h : j = j'
  · subst j'
    refine ⟨T (StandardSl2Module.vNat (2 * j) 0) 0, fun hn ↦ (hn rfl).elim, ?_⟩
    nth_rw 1 [hT.eq_smul_id]
    rw [map_smul, LinearMap.toMatrix_id]
    congr 1
    ext m n
    simp [Matrix.one_apply, Fin.ext_iff]
  · have hzero := hT.eq_zero_of_ne (by omega)
    exact ⟨0, fun _ ↦ rfl, by simp [hzero]⟩

variable (basis : ProductionBasis P) (σ : Process → Hadron → ℝ × ℝ → ℝ)
  (C : Process → ℝ → ℝ × ℝ → basis.channels → ℝ)

/-- The spin-summed graded NRQCD production hypothesis for local operators, with real
short-distance coefficients. The sum uses every scalar basis operator through total degree
`d`, independent of the velocity and coupling error orders `n` and `k`. The parity and singlet
charge restrictions use `longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne` and
`longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne`, respectively, when the full tagged
projection and vacuum have the corresponding symmetry. -/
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

/-- Summing the singleton polarization rates yields scalar factorisation at the same orders.
Rotational covariance is expressed by the full-selection spin blocks being matrices of
intertwiners in the normalized magnetic bases. Coefficient matching equates the two short-distance
pairings on scalar block entries that vanish for unequal spins and are conjugate under exchange
of the bilinears. The factor `2J + 1` accounts for the trace in each scalar matrix element. -/
theorem LocalNRQCDPolarizedProductionFactorisation.sum_polarizations
    [StarOrderedRing A]
    {σpol : Process → Hadron × Finset Polarization → ℝ × ℝ → ℝ}
    {Cpol : Process → ℝ → ℝ × ℝ → (c : ProductionChannel P) →
      Matrix (Fin (2 * c.right.val.J + 1)) (Fin (2 * c.left.val.J + 1)) ℂ}
    {p : Process} {H : Hadron} {L : ℝ} {d n k : ℕ}
    (hPol : ∀ a, LocalNRQCDPolarizedProductionFactorisation vev DL DR χdag ψ out
      σpol Cpol p (H, {a}) L d n k)
    (hRot : ∀ x (c : ProductionChannel P), ∃ T :
      StandardSl2Module ℂ (2 * c.right.val.J) →ₗ[ℂ] StandardSl2Module ℂ (2 * c.left.val.J),
      IsIntertwiner T ∧ T.toMatrix (magneticBasis c.right.val.J) (magneticBasis c.left.val.J) =
        c.spinMatrix vev DL DR χdag ψ out p (H, Finset.univ) L x)
    (hMatch : ∀ x (z : ProductionChannel P → ℂ),
      (∀ c, c.left.val.J ≠ c.right.val.J → z c = 0) →
      (∀ c, z c.swap = starRingEnd ℂ (z c)) →
      (∑ c ∈ ProductionChannel.truncation P d,
        (z c * Matrix.trace (Cpol p L x c * c.magneticIdentity)).re) =
      ∑ b ∈ basis.truncation d, C p L x b *
        (b.val.phase * ((2 * b.val.channel.left.val.J + 1 : ℕ) * z b.val.channel)).re) :
    LocalNRQCDProductionFactorisation vev DL DR χdag ψ out basis
      (fun p H x ↦ ∑ a, σpol p (H, {a}) x) C p H L d n k := by
  classical
  have pairing (x : ℝ × ℝ) :
      (∑ a : Polarization, ∑ c ∈ ProductionChannel.truncation P d,
        (Matrix.trace (Cpol p L x c * c.spinMatrix vev DL DR χdag ψ out p (H, {a}) L x)).re) =
      ∑ b ∈ basis.truncation d, C p L x b * b.val.matrixElementRe vev DL DR χdag ψ out p H L x := by
    choose T hT hmatrix using hRot x
    choose z hz hblock using fun c ↦ toMatrix_eq_smul_magneticIdentity (hT c)
    have hspin (c : ProductionChannel P) :
        c.spinMatrix vev DL DR χdag ψ out p (H, Finset.univ) L x = z c • c.magneticIdentity :=
      (hmatrix c).symm.trans (hblock c)
    have hconj (c : ProductionChannel P) : z c.swap = starRingEnd ℂ (z c) := by
      have hentry (b : ProductionChannel P) :
          b.spinMatrix vev DL DR χdag ψ out p (H, Finset.univ) L x 0 0 = z b := by
        rw [hspin]
        simp [ProductionChannel.magneticIdentity, Matrix.smul_apply]
      rw [← hentry c.swap, ← hentry c]
      simp only [ProductionChannel.spinMatrix, ProductionChannel.swap]
      simp only [pairSpinMatrix_apply, conj_longDistanceMatrixElement, c.sameColor,
        (out.insertion H Finset.univ).property.isSelfAdjoint.star_eq]
      rfl
    have hscalar (b : ScalarProductionChannel P) :
        b.matrixElement vev DL DR χdag ψ out p H L x =
          (2 * b.channel.left.val.J + 1 : ℕ) * z b.channel := by
      rw [b.matrixElement_eq_sum_spinMatrix, hspin]
      simp [ProductionChannel.magneticIdentity, Matrix.smul_apply, nsmul_eq_mul]
    simp_rw [ScalarProductionChannel.matrixElementRe, hscalar]
    rw [← hMatch x z hz hconj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      c.sum_spinMatrix_singleton, hspin, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  unfold LocalNRQCDPolarizedProductionFactorisation ProductionFactorisation at hPol
  unfold LocalNRQCDProductionFactorisation ProductionFactorisation
  refine (Asymptotics.IsBigO.sum (s := Finset.univ) fun a _ ↦ hPol a).congr_left fun x ↦ ?_
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, one_mul, pairing]

end NRQCD

end EpsilonEridani.QFT.Quarkonium

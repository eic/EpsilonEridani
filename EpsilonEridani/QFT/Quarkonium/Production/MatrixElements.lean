/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Pair.Multiplet
public import EpsilonEridani.Mathematics.Algebra.Star.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.UnitaryGroup
public import EpsilonEridani.QuantumMechanics.AngularMomentum.Rotation
import EpsilonEridani.Mathematics.Analysis.Matrix.PosDefExtensions
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# Long-distance matrix elements of NRQCD

In the velocity expansion of inclusive quarkonium production, the formation of the observed
hadron from a heavy pair in a given colour, spin and orbital channel is described by the vacuum
expectation value of a four-fermion operator `∑ (χ† C K_k ψ) P_H (χ† C K_k ψ)†`. Here `P_H`
is the projection onto the out states that contain the hadron `H`. This module defines these
long-distance matrix elements, together with the interference terms between two kernel families,
and proves the constraints that positivity imposes on them. The definition needs only that the two
families share a finite index type. It gives the interference of two channels of the same total
angular momentum when the families are matching bases of two multiplets with that angular momentum.

The vacuum expectation value enters as a positive linear functional `vev` on the star-ordered
algebra of field operators, and `P_H` as a nonnegative element `P` of that algebra. The
constraints use nothing else about the vacuum, the fields or the hadron, so they hold in both
colour channels and for kernels with any number of relative momenta.

`TaggedHadronProjection` represents the insertion onto the physical outgoing hadron sector.
The outgoing vectors with the hadron tag must span this sector densely.
`NRQCDProductionRepresentation` adds the fields, spatial rotations and a normalized
rotation-invariant vacuum for each process in a specified vacuum sector. Every hadron
insertion annihilates this vacuum. Its `vacuumExpectation` supplies the positive
functional used to evaluate long-distance matrix elements.

## Normalization

The matrix elements follow Bodwin, Braaten and Lepage. The colour matrices are the identity in
the singlet and the generators with `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2` in the octet. There is no average over
the colours or spins of the pair. The polarizations of the hadron are summed over exactly when `P`
contains that sum. No factor `1 / (2 N_c)` or `1 / (2 J + 1)` is included. For the colour-octet
channels the bilinears are the local ones, without the Wilson lines of the gauge-invariant
operators.

## Main results

* `NRQCDProductionRepresentation.rotation_vacuumExpectation`: rotating a represented operator
  leaves its vacuum expectation invariant.
* `NRQCDProductionRepresentation.rotation_kernelProduction`: the magnetic contraction of
  two spin multiplets of the same total angular momentum is invariant under spatial rotations.
* `longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne` and
  `longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne`: parity and singlet charge
  conjugation force the corresponding odd interference terms to vanish under their covariance
  and invariance hypotheses.

* `posSemidef_longDistanceMatrix`: for any family of channels with the same colour and the same
  kernel index type, the matrix of long-distance matrix elements is positive semidefinite.
* `longDistanceMatrixElement_self_nonneg`: the diagonal matrix elements are nonnegative.
* `conj_longDistanceMatrixElement`: conjugation exchanges the two kernel families and adjoints the
  insertion, for every insertion.
* `norm_longDistanceMatrixElement_sq_le` and `norm_longDistanceMatrixElement_le_sqrt`: an
  interference matrix element is bounded by the geometric mean of the two diagonal ones.
* `norm_sum_vev_fourFermionProduction_sq_le`: the bound for an S-wave channel and its first
  relativistic correction, an inequality among three matrix elements.
* `sum_longDistanceMatrixElement_tripletP`: the `³P₀`, `³P₁` and `³P₂` matrix elements add up to
  the spin-triplet P-wave one with uncoupled momentum and spin.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, Section VI,
arXiv:hep-ph/9407339.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace EpsilonEridani.QFT.Quarkonium

/-- The insertion in the field algebra for each inclusive tagged-hadron sector.
`outState` gives the outgoing state vectors, and `contains H s` identifies states containing
the observed hadron `H`. The tagged vectors must span the independently specified physical
sector `hadronSector H` densely, and the insertion projects onto that sector. -/
structure TaggedHadronProjection {Hadron OutState V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A]
    (outState : OutState → V) (contains : Hadron → OutState → Prop)
    (hadronSector : Hadron → Submodule ℂ V) where
  /-- The action of the field algebra on the outgoing Hilbert space. -/
  representation : A →⋆ₐ[ℂ] (V →L[ℂ] V)
  /-- The projection operator in the field algebra for each hadron tag. -/
  insertion : Hadron → {a : A // IsStarProjection a}
  /-- The projection has the physical outgoing hadron sector as its range. -/
  range_eq (H : Hadron) :
    LinearMap.range (representation (insertion H).val).toLinearMap = hadronSector H
  /-- The supplied tagged vectors span the full physical outgoing sector densely. -/
  span_eq (H : Hadron) :
    (Submodule.span ℂ (outState '' {s | contains H s})).topologicalClosure = hadronSector H
  /-- The projection removes each outgoing state without the tag. -/
  annihilates_untagged (H : Hadron) (s : OutState) (hs : ¬ contains H s) :
    representation (insertion H).val (outState s) = 0

/-- The projection acts as the identity on each outgoing state with the tag. -/
theorem TaggedHadronProjection.fixes_tagged {Hadron OutState V A : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Ring A] [Algebra ℂ A] [StarRing A]
    {outState : OutState → V} {contains : Hadron → OutState → Prop}
    {hadronSector : Hadron → Submodule ℂ V}
    (out : TaggedHadronProjection A outState contains hadronSector) (H : Hadron) (s : OutState)
    (hs : contains H s) :
    out.representation (out.insertion H).val (outState s) = outState s := by
  have hp := ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr
    ((out.insertion H).property.isIdempotentElem.map out.representation)
  apply (LinearMap.IsIdempotentElem.mem_range_iff hp).mp
  rw [out.range_eq, ← out.span_eq]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, hs, rfl⟩)

/-- An NRQCD field representation with a normalized vacuum for each process, the inclusive
hadron insertions, and the spatial rotations of the theory. The vacuum lies in the
independently specified `vacuumSector` and is annihilated by every hadron insertion.
The field covariance uses the integer-spin action in the normalized magnetic basis. -/
structure NRQCDProductionRepresentation (Process : Type*) {Hadron OutState V A : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Ring A] [Algebra ℂ A] [StarRing A] {N : ℕ}
    (outState : OutState → V) (contains : Hadron → OutState → Prop)
    (hadronSector : Hadron → Submodule ℂ V) (vacuumSector : Submodule ℂ V)
    extends TaggedHadronProjection A outState contains hadronSector where
  /-- The vacuum supplied by the represented theory for each process. -/
  vacuum : Process → V
  /-- The process vacuum belongs to the specified vacuum sector. -/
  vacuum_mem (p : Process) : vacuum p ∈ vacuumSector
  /-- The insertion for any observed hadron removes the vacuum. -/
  insertion_vacuum (H : Hadron) (p : Process) :
    representation (insertion H).val (vacuum p) = 0
  /-- The vacuum vector has unit norm. -/
  norm_vacuum (p : Process) : ‖vacuum p‖ = 1
  /-- Covariant derivatives on the conjugate antiquark field χ† at log scale and expansion
  parameters. -/
  DL : ℝ → ℝ × ℝ → Fin 3 → Module.End ℂ (PauliField N A)
  /-- Covariant derivatives on the quark field ψ at log scale and expansion parameters. -/
  DR : ℝ → ℝ × ℝ → Fin 3 → Module.End ℂ (PauliField N A)
  /-- The conjugate antiquark field χ† at log scale and expansion parameters. -/
  χdag : ℝ → ℝ × ℝ → PauliField N A
  /-- The quark field at log scale and expansion parameters. -/
  ψ : ℝ → ℝ × ℝ → PauliField N A
  /-- Spatial rotations acting unitarily on the Hilbert space. -/
  rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ →* unitary (V →L[ℂ] V)
  /-- The vacuum is invariant under spatial rotations. -/
  rotation_vacuum (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Process) :
    (rotation g : V →L[ℂ] V) (vacuum p) = vacuum p
  /-- The full inclusive hadron insertion is invariant under spatial rotations. -/
  rotation_insertion (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (H : Hadron) :
    Unitary.conjStarAlgAut ℂ _ (rotation g) (representation (insertion H).val) =
      representation (insertion H).val
  /-- The evaluated pair bilinears transform by the spin matrices, with a rotation acting
  on the magnetic index and leaving the colour index fixed. -/
  rotation_kernelBilinear (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (L : ℝ) (x : ℝ × ℝ)
      (c : ColorChannel) (a : c.BilinearIndex N)
      {J : ℕ} (K : PairMultiplet J) (m : Fin (2 * J + 1)) :
    Unitary.conjStarAlgAut ℂ _ (rotation g)
        (representation (kernelBilinear (DL L x) (DR L x) (χdag L x) (ψ L x)
          (c.bilinearMatrix N a) (K.kernel m))) =
      ∑ n, (magneticRotation J g).val n m •
        representation (kernelBilinear (DL L x) (DR L x) (χdag L x) (ψ L x)
          (c.bilinearMatrix N a) (K.kernel n))

section Rotations

variable {Process Hadron OutState V A : Type*} {N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {outState : OutState → V} {contains : Hadron → OutState → Prop}
  {hadronSector : Hadron → Submodule ℂ V} {vacuumSector : Submodule ℂ V}

/-- Contracting matching magnetic components of two spin-`J` bilinears with the full
hadron insertion yields a rotation-invariant represented operator. -/
theorem NRQCDProductionRepresentation.rotation_kernelProduction
    (out : NRQCDProductionRepresentation Process (A := A) (N := N)
      outState contains hadronSector vacuumSector)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (c : ColorChannel) {J : ℕ} (K K' : PairMultiplet J) :
    Unitary.conjStarAlgAut ℂ _ (out.rotation g)
        (out.representation (kernelProduction (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
          c (out.insertion H).val K.kernel K'.kernel)) =
      out.representation (kernelProduction (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        c (out.insertion H).val K.kernel K'.kernel) := by
  let rot := (Unitary.conjStarAlgAut ℂ _ (out.rotation g)).toStarAlgHom.comp out.representation
  exact map_kernelProduction_eq_of_unitary (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
    rot out.representation c _ _ _
    (magneticRotation J g) (fun a m ↦ out.rotation_kernelBilinear g L x c a K m)
    (fun a m ↦ out.rotation_kernelBilinear g L x c a K' m) (out.rotation_insertion g H)

end Rotations

section VacuumExpectation

open scoped InnerProductSpace

variable {Process Hadron OutState V A : Type*} {N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [Ring A] [Algebra ℂ A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
  {outState : OutState → V} {contains : Hadron → OutState → Prop}
  {hadronSector : Hadron → Submodule ℂ V} {vacuumSector : Submodule ℂ V}
  (out : NRQCDProductionRepresentation Process (A := A) (N := N)
    outState contains hadronSector vacuumSector)

/-- The vector expectation of the normalized vacuum of the represented theory. -/
noncomputable def NRQCDProductionRepresentation.vacuumExpectation (p : Process) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ((TauCeti.vectorFunctional (out.vacuum p) (out.vacuum p)).toLinearMap.comp
      out.representation.toLinearMap)
    (fun a ha ↦ by
      have hrep : 0 ≤ out.representation a := map_nonneg out.representation ha
      simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, AlgHom.toLinearMap_apply,
        StarAlgHom.coe_toAlgHom, TauCeti.vectorFunctional_apply] using
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hrep).inner_nonneg_right (out.vacuum p))

/-- Evaluate an operator in the vacuum of the tagged out-state representation. -/
theorem NRQCDProductionRepresentation.vacuumExpectation_apply (p : Process) (a : A) :
    out.vacuumExpectation p a = ⟪out.vacuum p, out.representation a (out.vacuum p)⟫_ℂ := by
  apply TauCeti.vectorFunctional_apply

/-- The normalized vacuum evaluates the identity to one. -/
@[simp]
theorem NRQCDProductionRepresentation.vacuumExpectation_one (p : Process) :
    out.vacuumExpectation p 1 = 1 := by
  simp [out.vacuumExpectation_apply, ContinuousLinearMap.one_def,
    inner_self_eq_norm_sq_to_K, out.norm_vacuum]

/-- Spatial rotations leave the expectation of a represented operator in the vacuum invariant. -/
theorem NRQCDProductionRepresentation.rotation_vacuumExpectation
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Process) (a : A) :
    ⟪out.vacuum p, Unitary.conjStarAlgAut ℂ _ (out.rotation g)
      (out.representation a) (out.vacuum p)⟫_ℂ = out.vacuumExpectation p a := by
  have hstar : (star (out.rotation g : V →L[ℂ] V)) (out.vacuum p) = out.vacuum p := by
    have h := congrArg (fun T : V →L[ℂ] V ↦ T (out.vacuum p))
      (Unitary.star_mul_self_of_mem (out.rotation g).property)
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, out.rotation_vacuum] using h
  simp only [Unitary.conjStarAlgAut_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, hstar, out.vacuumExpectation_apply]
  simpa only [out.rotation_vacuum] using
    Unitary.inner_map_map (out.rotation g) (out.vacuum p) (out.representation a (out.vacuum p))

end VacuumExpectation

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [PartialOrder A] (vev : A →ₚ[ℂ] ℂ)
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  {ι ι' κ : Type*} [Fintype κ]

/-- The long-distance matrix element of two kernel families in the colour channel `c`: the vacuum
expectation value `vev` of the production operator `kernelProduction` with the insertion `P` for
the observed hadron. When `K` is the normalized kernel family of the channel `²ˢ⁺¹L_J`, for example
`tripletP0Kernel` for `³P₀`, the diagonal value `K = K'` is the matrix element `⟨𝒪(²ˢ⁺¹L_J)⟩`.
The values at `K ≠ K'` are interference terms. The normalization has no average over colour or
spin. The matrix element is linear in `P`, so a sum over the polarizations of the hadron can be
taken inside or outside. -/
def longDistanceMatrixElement (c : ColorChannel) :
    A →ₗ[ℂ] (κ → PairKernel) →ₗ[ℂ] (κ → PairKernel) →ₗ⋆[ℂ] ℂ where
  toFun P := (kernelProduction DL DR χdag ψ c P).compr₂ₛₗ vev.toLinearMap
  map_add' P Q := LinearMap.ext₂ fun K K' ↦ by simp
  map_smul' z P := LinearMap.ext₂ fun K K' ↦ by simp

theorem longDistanceMatrixElement_apply (c : ColorChannel) (P : A) (K K' : κ → PairKernel) :
    longDistanceMatrixElement vev DL DR χdag ψ c P K K' =
      vev (kernelProduction DL DR χdag ψ c P K K') := (rfl)

/-- For single momentum words and the spin matrices of a spin channel, the long-distance matrix
element is the vacuum expectation value of `fourFermionProduction`. -/
@[simp]
theorem longDistanceMatrixElement_monomialKernel (c : ColorChannel) (P : A) (s : SpinChannel)
    (u v : List (Fin 3)) :
    longDistanceMatrixElement vev DL DR χdag ψ c P (monomialKernel s u) (monomialKernel s v) =
      vev (fourFermionProduction DL DR χdag ψ c s u v P) := by
  rw [longDistanceMatrixElement_apply, kernelProduction_monomialKernel]

/-- The `³P₀`, `³P₁` and `³P₂` matrix elements add up to the vacuum expectation value of the
spin-triplet operators with one momentum on each bilinear, summed over the momentum direction. -/
theorem sum_longDistanceMatrixElement_tripletP (c : ColorChannel) (P : A) :
    longDistanceMatrixElement vev DL DR χdag ψ c P tripletP0Kernel tripletP0Kernel +
        longDistanceMatrixElement vev DL DR χdag ψ c P tripletP1Kernel tripletP1Kernel +
        longDistanceMatrixElement vev DL DR χdag ψ c P tripletP2Kernel tripletP2Kernel =
      ∑ i, vev (fourFermionProduction DL DR χdag ψ c .triplet [i] [i] P) := by
  simp only [longDistanceMatrixElement_apply, ← map_add, ← map_sum,
    sum_kernelProduction_tripletP]

section SelectionRules

variable (θ : A →⋆ₐ[ℂ] A)

/-- A matrix element with an invariant insertion and vacuum vanishes if its two bilinears
transform by scalars whose product, conjugating the second scalar, is different from one. -/
theorem longDistanceMatrixElement_eq_zero_of_map_kernelBilinear (c : ColorChannel)
    (Q : A) (K K' : κ → PairKernel) (ε ε' : ℂ)
    (hK : ∀ a i, θ (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K i)) =
      ε • kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K i))
    (hK' : ∀ a i, θ (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' i)) =
      ε' • kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K' i))
    (hQ : θ Q = Q) (hV : ∀ a, vev (θ a) = vev a) (hε : ε * star ε' ≠ 1) :
    longDistanceMatrixElement vev DL DR χdag ψ c Q K K' = 0 := by
  rw [longDistanceMatrixElement_apply]
  set X := kernelProduction DL DR χdag ψ c Q K K'
  have hX : θ X = (ε * star ε') • X := by
    simp only [X, kernelProduction_apply, map_sum, map_mul, map_star, hK, hK', hQ,
      star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.smul_sum, mul_comm (star ε') ε]
  have h := hV X
  rw [hX, map_smul, smul_eq_mul] at h
  have hzero : (ε * star ε' - 1) * vev X = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hε)

/-- The singlet interference of opposite charge signs vanishes when charge conjugation
preserves the insertion and the vacuum expectation. Singleton index families give the open
spin entries, while the full magnetic family gives the spin-summed matrix element. -/
theorem longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne
    {J J' : ℕ} (K : PairMultiplet J) (K' : PairMultiplet J')
    (m : κ → Fin (2 * J + 1)) (n : κ → Fin (2 * J' + 1)) (P : A)
    (hθ : ∀ w S, θ (pairAnnihilationBilinear DL DR χdag ψ w 1 S) =
      pairAnnihilationBilinear DL DR χdag ψ w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (hP : θ P = P) (hV : ∀ a, vev (θ a) = vev a) (hC : K.chargeOdd ≠ K'.chargeOdd) :
    longDistanceMatrixElement vev DL DR χdag ψ .singlet P
      (fun i ↦ K.kernel (m i)) (fun i ↦ K'.kernel (n i)) = 0 := by
  refine longDistanceMatrixElement_eq_zero_of_map_kernelBilinear vev DL DR χdag ψ θ .singlet P
    _ _ (if K.chargeOdd then -1 else 1) (if K'.chargeOdd then -1 else 1)
    (fun a i ↦ ?_) (fun a i ↦ ?_) hP hV ?_
  · simpa only [ColorChannel.bilinearMatrix_singlet] using
      K.map_kernelBilinear_one DL DR χdag ψ θ hθ (m i)
  · simpa only [ColorChannel.bilinearMatrix_singlet] using
      K'.map_kernelBilinear_one DL DR χdag ψ θ hθ (n i)
  · cases h₁ : K.chargeOdd <;> cases h₂ : K'.chargeOdd <;> simp_all <;> norm_num

/-- In either colour channel, opposite-parity interference vanishes if parity acts on the
monomial bilinears with their momentum-dependent intrinsic sign and preserves the insertion
and vacuum expectation. This applies to both open spin entries and spin contractions. -/
theorem longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne
    (c : ColorChannel)
    (hθ : ∀ (a : c.BilinearIndex N) w S,
      θ (pairAnnihilationBilinear DL DR χdag ψ w (c.bilinearMatrix N a) S) =
        (-1 : ℂ) ^ (w.length + 1) •
          pairAnnihilationBilinear DL DR χdag ψ w (c.bilinearMatrix N a) S)
    {J J' : ℕ} (K : PairMultiplet J) (K' : PairMultiplet J')
    (m : κ → Fin (2 * J + 1)) (n : κ → Fin (2 * J' + 1)) (Q : A)
    (hQ : θ Q = Q) (hV : ∀ a, vev (θ a) = vev a)
    (hParity : K.momentumOrder % 2 ≠ K'.momentumOrder % 2) :
    longDistanceMatrixElement vev DL DR χdag ψ c Q
      (fun i ↦ K.kernel (m i)) (fun i ↦ K'.kernel (n i)) = 0 := by
  refine longDistanceMatrixElement_eq_zero_of_map_kernelBilinear vev DL DR χdag ψ θ c Q
    _ _ ((-1) ^ (K.momentumOrder + 1)) ((-1) ^ (K'.momentumOrder + 1))
    (fun a i ↦ K.map_kernelBilinear_of_parity DL DR χdag ψ θ c hθ a (m i))
    (fun a i ↦ K'.map_kernelBilinear_of_parity DL DR χdag ψ θ c hθ a (n i)) hQ hV ?_
  have hOrders : ((K.momentumOrder + 1) % 2 = 0 ∧ (K'.momentumOrder + 1) % 2 = 1) ∨
      ((K.momentumOrder + 1) % 2 = 1 ∧ (K'.momentumOrder + 1) % 2 = 0) := by omega
  rw [neg_one_pow_eq_pow_mod_two (K.momentumOrder + 1),
    neg_one_pow_eq_pow_mod_two (K'.momentumOrder + 1)]
  rcases hOrders with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> norm_num [hl, hr]

end SelectionRules

/-- The matrix of long-distance matrix elements for row and column families `K` and `K'`
with common colour and kernel index type. It is linear in the insertion. -/
def longDistanceMatrix (c : ColorChannel) (K : ι → κ → PairKernel) (K' : ι' → κ → PairKernel) :
    A →ₗ[ℂ] Matrix ι ι' ℂ :=
  LinearMap.toMatrix₂Aux ℂ K K' ∘ₗ longDistanceMatrixElement vev DL DR χdag ψ c

/-- The entry at row `m` and column `n` pairs the corresponding kernel families. -/
@[simp]
theorem longDistanceMatrix_apply (c : ColorChannel) (K : ι → κ → PairKernel)
    (K' : ι' → κ → PairKernel) (P : A) (m : ι) (n : ι') :
    longDistanceMatrix vev DL DR χdag ψ c K K' P m n =
      longDistanceMatrixElement vev DL DR χdag ψ c P (K m) (K' n) := (rfl)

variable [StarOrderedRing A]

/-- Conjugating a long-distance matrix element exchanges the two kernel families and adjoints the
insertion. The insertion need not be nonnegative. -/
@[simp]
theorem conj_longDistanceMatrixElement (c : ColorChannel) (P : A) (K K' : κ → PairKernel) :
    starRingEnd ℂ (longDistanceMatrixElement vev DL DR χdag ψ c P K K') =
      longDistanceMatrixElement vev DL DR χdag ψ c (star P) K' K := by
  rw [longDistanceMatrixElement_apply, starRingEnd_apply, ← PositiveLinearMap.map_star,
    star_kernelProduction, longDistanceMatrixElement_apply]

section Positivity

variable {P : A} (hP : 0 ≤ P) (c : ColorChannel)

include hP

/-- **The diagonal long-distance matrix elements are nonnegative.** -/
theorem longDistanceMatrixElement_self_nonneg (K : κ → PairKernel) :
    0 ≤ longDistanceMatrixElement vev DL DR χdag ψ c P K K :=
  vev.map_nonneg (kernelProduction_self_nonneg DL DR χdag ψ hP c K)

/-- **The matrix of long-distance matrix elements is positive semidefinite** for every family of
channels that share the colour channel and the kernel index type. The family may be infinite. -/
theorem posSemidef_longDistanceMatrix (K : ι → κ → PairKernel) :
    (longDistanceMatrix vev DL DR χdag ψ c K K P).PosSemidef := by
  -- The matrix element is linear in its first family, so its flip is the form that is
  -- conjugate-linear in the first argument.
  have hB : (longDistanceMatrixElement vev DL DR χdag ψ c P (κ := κ)).flip.IsNonneg :=
    ⟨longDistanceMatrixElement_self_nonneg vev DL DR χdag ψ hP c⟩
  convert (hB.posSemidef_toMatrix₂Aux K).transpose using 1
  ext
  simp

/-- **The Cauchy–Schwarz bound.** The squared modulus of the matrix element between two kernel
families is at most the product of their diagonal matrix elements. -/
theorem norm_longDistanceMatrixElement_sq_le (K K' : κ → PairKernel) :
    ‖longDistanceMatrixElement vev DL DR χdag ψ c P K K'‖ ^ 2 ≤
      (longDistanceMatrixElement vev DL DR χdag ψ c P K K).re *
        (longDistanceMatrixElement vev DL DR χdag ψ c P K' K').re := by
  simpa [RCLike.normSq_eq_def'] using
    (posSemidef_longDistanceMatrix vev DL DR χdag ψ hP c ![K, K']).normSq_le 0 1

/-- **The geometric-mean bound.** The matrix element between two channels is at most the geometric
mean of their diagonal matrix elements. -/
theorem norm_longDistanceMatrixElement_le_sqrt (K K' : κ → PairKernel) :
    ‖longDistanceMatrixElement vev DL DR χdag ψ c P K K'‖ ≤
      √((longDistanceMatrixElement vev DL DR χdag ψ c P K K).re *
        (longDistanceMatrixElement vev DL DR χdag ψ c P K' K').re) :=
  Real.le_sqrt_of_sq_le (norm_longDistanceMatrixElement_sq_le vev DL DR χdag ψ hP c K K')

/-- The bound for an S-wave channel and its first relativistic correction. In the colour channel
`c` and the spin channel `s`, the matrix element with the squared relative momentum `p²` inserted
on one of the two bilinears is controlled by the leading matrix element and the one with `p²` on
both. -/
theorem norm_sum_vev_fourFermionProduction_sq_le (s : SpinChannel) :
    ‖∑ j, vev (fourFermionProduction DL DR χdag ψ c s [] [j, j] P)‖ ^ 2 ≤
      (vev (fourFermionProduction DL DR χdag ψ c s [] [] P)).re *
        (∑ i, ∑ j, vev (fourFermionProduction DL DR χdag ψ c s [j, j] [i, i] P)).re := by
  simpa [LinearMap.sum_apply] using norm_longDistanceMatrixElement_sq_le vev DL DR χdag ψ hP c
    (monomialKernel s []) (∑ j, monomialKernel s [j, j])

end Positivity

end EpsilonEridani.QFT.Quarkonium

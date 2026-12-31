/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Pair.Kernel
public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
public import EpsilonEridani.QuantumMechanics.AngularMomentum.NormalizedBasisExtensions
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Physlib.Mathematics.LeviCivita.Basic

/-!
# Pair-kernel angular momentum multiplets

The Cartesian generators act on the orbital word and the Pauli coefficient. A pair multiplet
embeds an integer-spin representation into this kernel space with a fixed momentum order and
charge sign. The bilinear transformation lemmas lift the actions on individual momentum words
to the magnetic components of a multiplet.
-/

public section

open PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation

namespace EpsilonEridani.QFT.Quarkonium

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

/-- The angular momentum generator on a single momentum word and spin matrix. -/
@[simp]
theorem PairKernel.angularMomentum_single (i : Fin 3) (w : List (Fin 3))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    PairKernel.angularMomentum i (Finsupp.single w M) =
      Finsupp.single w (((2 : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix i) * M -
        M * ((2 : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix i)) +
        ∑ a : Fin w.length, ∑ k : Fin 3,
          (Complex.I * (leviCivitaSymbol ![i, w.get a, k] : ℂ)) • Finsupp.single (w.set a k) M := by
  simp [PairKernel.angularMomentum, LinearMap.sub_apply]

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
  length_eq_of_mem_support : ∀ a : Fin (2 * J + 1), ∀ w,
    w ∈ (toLinearMap (magneticBasis (2 * J) a)).support → w.length = momentumOrder
  /-- Whether the spin-orbital kernel is odd under charge conjugation. -/
  chargeOdd : Bool
  /-- Charge conjugation reverses the relative momentum and adjugates the Pauli coefficient. -/
  smul_adjugate_eq : ∀ (a : Fin (2 * J + 1)) (w : List (Fin 3)),
    let S := toLinearMap (magneticBasis (2 * J) a) w
    (-1 : ℂ) ^ w.length • S.adjugate = (if chargeOdd then (-1 : ℂ) else 1) • S

/-- The kernel in the normalized magnetic basis, with magnetic number `J - a`. -/
noncomputable def PairMultiplet.kernel {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    PairKernel :=
  K.toLinearMap (magneticBasis (2 * J) a)

/-- The kernel is the image of the corresponding normalized magnetic basis vector. -/
theorem PairMultiplet.kernel_apply {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    K.kernel a = K.toLinearMap (magneticBasis (2 * J) a) := (rfl)

/-- The charge sign of each momentum-word coefficient in the magnetic kernel. -/
theorem PairMultiplet.kernel_smul_adjugate_eq {J : ℕ} (K : PairMultiplet J)
    (a : Fin (2 * J + 1)) (w : List (Fin 3)) :
    (-1 : ℂ) ^ w.length • (K.kernel a w).adjugate =
      (if K.chargeOdd then (-1 : ℂ) else 1) • K.kernel a w :=
  K.smul_adjugate_eq a w

/-- Each supported momentum word in a magnetic kernel has the declared momentum order. -/
theorem PairMultiplet.length_eq_of_mem_support_kernel {J : ℕ} (K : PairMultiplet J)
    (a : Fin (2 * J + 1)) {w : List (Fin 3)} (hw : w ∈ (K.kernel a).support) :
    w.length = K.momentumOrder :=
  K.length_eq_of_mem_support a w hw

/-- The embedding determines the momentum order and charge sign of the multiplet. -/
@[ext]
theorem PairMultiplet.ext {J : ℕ} {K K' : PairMultiplet J}
    (h : K.toLinearMap = K'.toLinearMap) : K = K' := by
  let m : Fin (2 * J + 1) := 0
  have hk : K.kernel m ≠ 0 := by
    intro hm
    exact (magneticBasis (2 * J)).ne_zero m (K.injective (hm.trans (map_zero _).symm))
  have he : K.kernel m = K'.kernel m := by simp only [kernel_apply, h]
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hk
  have hOrder : K.momentumOrder = K'.momentumOrder :=
    (K.length_eq_of_mem_support_kernel m hw).symm.trans
      (K'.length_eq_of_mem_support_kernel m (he ▸ hw))
  have hSign := (K.kernel_smul_adjugate_eq m w).symm.trans
    ((congrArg (fun S : PairKernel ↦ (-1 : ℂ) ^ w.length • (S w).adjugate) he).trans
      (K'.kernel_smul_adjugate_eq m w))
  rw [← he] at hSign
  have hScalar := smul_left_injective ℂ (Finsupp.mem_support_iff.mp hw) hSign
  have hCharge : K.chargeOdd = K'.chargeOdd := by
    cases h₁ : K.chargeOdd <;> cases h₂ : K'.chargeOdd <;> norm_num [h₁, h₂] at hScalar <;> rfl
  cases K
  cases K'
  cases h
  cases hOrder
  cases hCharge
  rfl

section ChargeConjugation

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (θ : A →⋆ₐ[ℂ] A)

/-- If charge conjugation reverses the relative momenta and adjugates the spin matrix of
each monomial singlet bilinear, a multiplet bilinear transforms by its charge sign. -/
theorem PairMultiplet.map_kernelBilinear_one {J : ℕ} (K : PairMultiplet J)
    (hθ : ∀ w S, θ (pairAnnihilationBilinear DL DR χdag ψ w 1 S) =
      pairAnnihilationBilinear DL DR χdag ψ w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (m : Fin (2 * J + 1)) :
    θ (kernelBilinear DL DR χdag ψ 1 (K.kernel m)) =
      (if K.chargeOdd then (-1 : ℂ) else 1) • kernelBilinear DL DR χdag ψ 1 (K.kernel m) := by
  simp only [kernelBilinear_apply, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hθ, K.kernel_smul_adjugate_eq, map_smul]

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
/-- A homogeneous multiplet bilinear transforms by its intrinsic parity sign when parity
acts with that sign on each momentum word. -/
theorem PairMultiplet.map_kernelBilinear_of_parity {J : ℕ} (K : PairMultiplet J)
    (a : c.BilinearIndex N) (m : Fin (2 * J + 1)) :
    θ (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K.kernel m)) =
      (-1 : ℂ) ^ (K.momentumOrder + 1) •
        kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K.kernel m) := by
  simp only [kernelBilinear_apply, Finsupp.sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [hθ, K.length_eq_of_mem_support_kernel m hw]

end Parity

end EpsilonEridani.QFT.Quarkonium

/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.StructureFunctions

/-!
# Inclusive dimensionless structure functions

An unpolarised inclusive target is described by three dimensionless functions of the Bjorken
variable and virtuality. At each kinematic point the three values give the invariant coefficients
of the real hadronic tensor via `Hadronic.fromF1F2F3`. The tensor determines those values
uniquely under the non-degeneracy conditions of the three-coefficient decomposition.
The coefficient of the supplied parity-odd form `A` is `F₃/(p·q)`. For the inclusive
leptonic–hadronic contraction, choose `A` to be half the standard volume form contraction;
this gives the physical coefficient `F₃/(2 p·q)` of the full volume form contraction.

For the structure function conventions see Devenish and Cooper-Sarkar,
*Deep Inelastic Scattering* (2004), chapter 3.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Inclusive

open Kinematics Tensors.Hadronic
open LinearMap.BilinForm (linMulLin)

/-- The three dimensionless structure functions of an unpolarised inclusive target. -/
@[ext]
structure StructureFunctions where
  /-- The transverse function `F₁(x, Q²)`. -/
  F1 : ℝ → ℝ → ℝ
  /-- The parity-even function `F₂(x, Q²)`. -/
  F2 : ℝ → ℝ → ℝ
  /-- The parity-odd function `F₃(x, Q²)`. -/
  F3 : ℝ → ℝ → ℝ

namespace StructureFunctions

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The real hadronic tensor at the specified DIS kinematics, for the chosen parity-odd
structure `A` (half the standard volume form contraction for the cross-section convention).
The structure functions are evaluated at the Bjorken variable and virtuality of those
kinematics. -/
def hadronicTensor (S : StructureFunctions) (g : Bilin V) (K : DisKinematics V)
    (A : Bilin V) : Bilin V :=
  fromF1F2F3 g K A (S.F1 (K.xBj g) (K.Q2 g)) (S.F2 (K.xBj g) (K.Q2 g))
    (S.F3 (K.xBj g) (K.Q2 g))

/-- The tensor at the given kinematics in terms of the three dimensionless structure function
values. -/
lemma hadronicTensor_def (S : StructureFunctions) (g : Bilin V) (K : DisKinematics V)
    (A : Bilin V) :
    S.hadronicTensor g K A =
      fromF1F2F3 g K A (S.F1 (K.xBj g) (K.Q2 g)) (S.F2 (K.xBj g) (K.Q2 g))
        (S.F3 (K.xBj g) (K.Q2 g)) := (rfl)

/-- Pointwise value of the tensor in terms of the structure functions at the given kinematics. -/
lemma hadronicTensor_apply (S : StructureFunctions) (g : Bilin V) (K : DisKinematics V)
    (A : Bilin V) (v w : V) :
    S.hadronicTensor g K A v w = S.F1 (K.xBj g) (K.Q2 g) * transverseMetric g K v w
      + (S.F2 (K.xBj g) (K.Q2 g) / g K.p K.q) *
        (g (pTransverse g K) v * g (pTransverse g K) w)
      + (S.F3 (K.xBj g) (K.Q2 g) / g K.p K.q) * A v w := by
  rw [hadronicTensor_def, fromF1F2F3_apply]

/-- Two sets of structure functions give the same tensor at non-degenerate kinematics exactly
when their three values agree there. -/
theorem hadronicTensor_eq_iff (S T : StructureFunctions) {g : Bilin V} {K : DisKinematics V}
    {A : Bilin V} (hpq : g K.p K.q ≠ 0)
    (hLI : LinearIndependent ℝ ![transverseMetric g K,
      linMulLin (g (pTransverse g K)) (g (pTransverse g K))]) {e e' : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (hee' : g e e' = 0)
    (hA : A e e' ≠ 0) :
    S.hadronicTensor g K A = T.hadronicTensor g K A ↔
      S.F1 (K.xBj g) (K.Q2 g) = T.F1 (K.xBj g) (K.Q2 g) ∧
      S.F2 (K.xBj g) (K.Q2 g) = T.F2 (K.xBj g) (K.Q2 g) ∧
      S.F3 (K.xBj g) (K.Q2 g) = T.F3 (K.xBj g) (K.Q2 g) := by
  simp only [hadronicTensor_def]
  constructor
  · intro h
    have hinj := fromF1F2F3_injective hpq hLI heq heT hee' hA
    have hvalues : (S.F1 (K.xBj g) (K.Q2 g), S.F2 (K.xBj g) (K.Q2 g),
        S.F3 (K.xBj g) (K.Q2 g)) = (T.F1 (K.xBj g) (K.Q2 g), T.F2 (K.xBj g) (K.Q2 g),
        T.F3 (K.xBj g) (K.Q2 g)) := hinj h
    simpa only [Prod.mk.injEq] using hvalues
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]

end StructureFunctions

/-! ## Four-dimensional example -/

section

open Kinematics.Witness (gFour gFour_isSymm)
open Tensors.Hadronic.Witness (kFour aFour spectatorPlaneFour parityOddAssumptions_aFour)

-- On the non-degenerate witness kinematics, all three dimensionless coefficients can be nonzero
-- and recovered by their respective measurements. The tensor is conserved and properly covariant.
-- The mixed component also checks the normalisation relative to `aFour`.
example :
    let S : StructureFunctions := ⟨fun _ _ => 2, fun _ _ => 3, fun _ _ => 1⟩
    let W := S.hadronicTensor gFour kFour aFour
    IsProperLorentzCovariant gFour kFour W ∧
      (∀ v, W kFour.q v = 0) ∧ (∀ v, W v kFour.q = 0) ∧
      projectedF1 gFour spectatorPlaneFour.e₁ W = 2 ∧
      projectedF2 gFour kFour spectatorPlaneFour.e₁ W = 3 ∧
      W spectatorPlaneFour.e₁ spectatorPlaneFour.e₂ = 5 / 4 ∧
      projectedF3 gFour kFour aFour spectatorPlaneFour.e₁ spectatorPlaneFour.e₂ W = 1 := by
  simp only [StructureFunctions.hadronicTensor_def]
  have hpq : gFour kFour.p kFour.q ≠ 0 := by norm_num
  have hQ2 : gFour kFour.q kFour.q ≠ 0 := by simp
  have hTT : gFour (pTransverse gFour kFour) (pTransverse gFour kFour) ≠ 0 := by simp
  have hA := parityOddAssumptions_aFour
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fromF1F2F3_isProperLorentzCovariant hA.proper_covariant _ _ _
  · exact fromF1F2F3_conserved_left hQ2 hA.conserved_left _ _ _
  · exact fromF1F2F3_conserved_right gFour_isSymm hQ2 hA.conserved_right _ _ _
  · exact projectedF1_fromF1F2F3 hA.isAlt spectatorPlaneFour.q_orthogonal_e₁
      spectatorPlaneFour.pT_orthogonal_e₁ spectatorPlaneFour.e₁_self_ne_zero
  · exact projectedF2_fromF1F2F3 gFour_isSymm hQ2 hpq hTT hA.isAlt
      spectatorPlaneFour.q_orthogonal_e₁ spectatorPlaneFour.pT_orthogonal_e₁
      spectatorPlaneFour.e₁_self_ne_zero
  · rw [fromF1F2F3_def, fromF1F2_add_smul_apply_of_spectator aFour
      spectatorPlaneFour.q_orthogonal_e₁ spectatorPlaneFour.pT_orthogonal_e₁
      spectatorPlaneFour.e₁_orthogonal_e₂]
    norm_num
  · exact projectedF3_fromF1F2F3 hpq spectatorPlaneFour.q_orthogonal_e₁
      spectatorPlaneFour.pT_orthogonal_e₁ spectatorPlaneFour.e₁_orthogonal_e₂ (by simp)

end

end EpsilonEridani.QFT.Scattering.DIS.Inclusive

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Decomposition

/-!
# The hadronic tensor of a spin-zero target

A spin-zero target, such as a pion or a kaon, supplies no vector to the hadronic tensor besides
its momentum `p`; the momentum transfer `q` is the only other vector available. A hadronic tensor
built from `g`, `p` and `q` alone, for a parity-conserving (electromagnetic) current, is invariant
under every `g`-isometry fixing `p` and `q`, reflections included: this is
`IsLorentzCovariant` of `Tensors.Basic`. The same holds for the spin average of the tensor of any
target, which is why the unpolarized tensor of a nucleon has the same structure.

`SpinZeroAssumptions g K W` records covariance in this sense and current conservation in both
slots, and nothing else. In particular it does **not** require `W` to be symmetric, unlike the
assumption bundle `Assumptions` of `Tensors.Basic`, whose `symm` field asks for it. The main
result of this file is that, for a spin-zero target under parity, this field is not an extra
assumption but a consequence (`SpinZeroAssumptions.isSymm`). The argument: the antisymmetric part
`W - Wᵀ` of a conserved, covariant tensor is a parity-odd tensor in the sense of
`ParityOddAssumptions` (`parityOddAssumptions_sub_flip`), the only candidate for which is a
multiple of the pseudotensor `ε^{μναβ} p_α q_β`; that pseudotensor changes sign under the
reflection in a spectator direction, a kinematic stabilizer element, so full covariance forces
the antisymmetric part to vanish (`ParityOddAssumptions.eq_zero_of_isLorentzCovariant`).

The two kinematic inputs are those of `ParityOddAssumptions.eq_zero_of_isLorentzCovariant`: every
vector splits into components along `p_T`, `q` and a spectator `g`-orthogonal to both
(`LinearMap.BilinForm.IsSpanningWithOrthogonalCompl`), and no non-zero spectator is null
(`LinearMap.BilinForm.IsAnisotropicOrthogonalCompl`). Both hold on Minkowski space for timelike
`p` and spacelike `q`, and both are part of `SpectatorAssumptions`. No dimension enters.

Consequently a spin-zero target has exactly the two structure functions `F₁`, `F₂` of the
transverse basis and no parity-odd structure: under `SpectatorAssumptions` it has an
`F₁`/`F₂` decomposition (`SpinZeroAssumptions.exists_isF1F2Decomposition`), whose coefficients
are unique once `p_T` and some spectator direction are non-zero
(`SpinZeroAssumptions.existsUnique_isF1F2Decomposition`). In the three-coefficient form
`fromF1F2 g K F₁ F₂ + c • A` of `Tensors.Decomposition`, with `A` a non-zero parity-odd structure,
covariance under the full stabilizer is exactly the vanishing of the pseudotensor coefficient `c`
(`isLorentzCovariant_fromF1F2_add_smul_iff`). For a parity-violating (neutral- or
charged-current) probe that coefficient is, up to normalization, the structure function `F₃` of
the target, and the exclusion above does not apply.

## Main definitions

* `SpinZeroAssumptions g K W`: `W` is covariant under every `g`-isometry fixing `p` and `q`, and
  conserved in both slots.

## Main results

* `SpinZeroAssumptions.isSymm`: the hadronic tensor of a spin-zero target is symmetric.
* `spinZeroAssumptions_iff_assumptions`: under the same kinematic inputs, `SpinZeroAssumptions`,
  which is `Assumptions` with the symmetry field dropped, is equivalent to `Assumptions`.
* `SpinZeroAssumptions.exists_isF1F2Decomposition`,
  `SpinZeroAssumptions.existsUnique_isF1F2Decomposition`: two structure functions and no more.
* `isLorentzCovariant_fromF1F2_add_smul_iff`: the pseudotensor coefficient of a fully covariant
  tensor vanishes.
* `Witness.existsUnique_isF1F2Decomposition_kWit`: the hypotheses of the uniqueness statement are
  met on the three-dimensional witness kinematics of `Tensors.Basic`.
* `Witness.isLorentzCovariant_fromF1F2_add_smul_aFour_iff`: on Minkowski space `ℝ⁴`, the tensor
  `fromF1F2 gFour kFour F₁ F₂ + c • ε(·, ·, p, q)` with `c ≠ 0` is conserved and properly
  covariant (`existsUnique_eq_fromF1F2_add_smul_aFour`) but not covariant under the full
  stabilizer. Parity is what excludes it; the exclusion is not an artefact of the basis.

-/

public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Tensors

variable {V : Type} [AddCommGroup V] [Module ℝ V]

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

namespace Hadronic

open Kinematics

variable {g : Bilin V} {K : DisKinematics V} {W : Bilin V}

/-- Assumptions on the hadronic tensor of a spin-zero target probed by a parity-conserving
current: `W` is invariant under every `g`-isometry fixing `p` and `q`, reflections included, and
is conserved in both slots. Unlike `Assumptions`, symmetry of `W` is not assumed; it follows
(`SpinZeroAssumptions.isSymm`). -/
structure SpinZeroAssumptions (g : Bilin V) (K : DisKinematics V) (W : Bilin V) : Prop where
  /-- Invariance under every `g`-isometry fixing `p` and `q`. -/
  covariant : IsLorentzCovariant g K W
  /-- Current conservation in the first tensor slot. -/
  conserved_left : ∀ v : V, W K.q v = 0
  /-- Current conservation in the second tensor slot. -/
  conserved_right : ∀ v : V, W v K.q = 0

/-- A tensor satisfying `Assumptions` satisfies `SpinZeroAssumptions`. -/
lemma Assumptions.spinZeroAssumptions (hW : Assumptions g K W) : SpinZeroAssumptions g K W :=
  ⟨hW.covariant, hW.conserved_left, hW.conserved_right⟩

namespace SpinZeroAssumptions

/-- **The hadronic tensor of a spin-zero target is symmetric.** If every vector splits into
components along `p_T`, `q` and a spectator, and no non-zero spectator is null, then a conserved
tensor covariant under every `g`-isometry fixing `p` and `q` is symmetric: its antisymmetric part
is parity-odd, and parity removes it. -/
theorem isSymm (hW : SpinZeroAssumptions g K W) (hSymm : g.IsSymm)
    (hS : g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q)
    (hnull : g.IsAnisotropicOrthogonalCompl (pTransverse g K) K.q) : W.IsSymm := by
  have h := (parityOddAssumptions_sub_flip hW.covariant.isProperLorentzCovariant
    hW.conserved_left hW.conserved_right).eq_zero_of_isLorentzCovariant hSymm hS hnull
    (hW.covariant.sub hW.covariant.flip)
  refine ⟨fun v w => ?_⟩
  have hvw := LinearMap.congr_fun₂ h v w
  simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, LinearMap.zero_apply,
    sub_eq_zero] at hvw
  exact hvw

/-- Under the hypotheses of `SpinZeroAssumptions.isSymm`, the hadronic tensor of a spin-zero
target satisfies `Assumptions`. -/
theorem assumptions (hW : SpinZeroAssumptions g K W) (hSymm : g.IsSymm)
    (hS : g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q)
    (hnull : g.IsAnisotropicOrthogonalCompl (pTransverse g K) K.q) : Assumptions g K W :=
  ⟨hW.covariant, hW.conserved_left, hW.conserved_right, hW.isSymm hSymm hS hnull⟩

end SpinZeroAssumptions

/-- **Symmetry is not an extra assumption.** If every vector splits into components along `p_T`,
`q` and a spectator, and no non-zero spectator is null, then `Assumptions` is equivalent to its
weakening `SpinZeroAssumptions` without the symmetry field. -/
theorem spinZeroAssumptions_iff_assumptions (hSymm : g.IsSymm)
    (hS : g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q)
    (hnull : g.IsAnisotropicOrthogonalCompl (pTransverse g K) K.q) :
    SpinZeroAssumptions g K W ↔ Assumptions g K W :=
  ⟨fun hW => hW.assumptions hSymm hS hnull, Assumptions.spinZeroAssumptions⟩

namespace SpinZeroAssumptions

/-- **Two structure functions.** Under `SpectatorAssumptions` and with `Q² ≠ 0`, the hadronic
tensor of a spin-zero target has an `F₁`/`F₂` decomposition in the transverse basis. Symmetry of
`W` is not assumed. -/
theorem exists_isF1F2Decomposition (hW : SpinZeroAssumptions g K W) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hS : SpectatorAssumptions g K) :
    ∃ F1 F2 : ℝ, IsF1F2Decomposition g K W F1 F2 :=
  Hadronic.exists_isF1F2Decomposition g K W hSymm hQ2 hS
    (hW.assumptions hSymm hS.toIsSpanningWithOrthogonalCompl hS.isAnisotropicOrthogonalCompl)

/-- **Two structure functions and no more.** Under `SpectatorAssumptions`, with `Q² ≠ 0`, a
non-zero transverse hadron momentum `p_T` and a non-zero spectator direction `e`, the hadronic
tensor of a spin-zero target has a unique pair of coefficients `(F₁, F₂)` in the transverse
basis. -/
theorem existsUnique_isF1F2Decomposition (hW : SpinZeroAssumptions g K W) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hS : SpectatorAssumptions g K) (hT : pTransverse g K ≠ 0) {e : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    ∃! F : ℝ × ℝ, IsF1F2Decomposition g K W F.1 F.2 := by
  obtain ⟨F1, F2, hF⟩ := hW.exists_isF1F2Decomposition hSymm hQ2 hS
  -- A null `p_T` would be a non-zero spectator, which `SpectatorAssumptions` excludes.
  have hTT : g (pTransverse g K) (pTransverse g K) ≠ 0 := fun hTT =>
    (hS.definite _ hTT (by rw [hSymm.eq, pTransverse_orthogonal_q g K hQ2]) hT).ne hTT
  have hLI := (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT heq heT
    (hS.definite e heT heq he).ne).linearIndependent
  refine ⟨(F1, F2), hF, fun F hF' => ?_⟩
  obtain ⟨h1, h2⟩ := decomposition_unique g K W _ _ _ _ hF' hF hLI
  exact Prod.ext h1 h2

end SpinZeroAssumptions

/-- **The pseudotensor coefficient of a spin-zero target vanishes.** Let `A` be a non-zero
parity-odd structure, the role of `ε^{μναβ} p_α q_β`. If every vector splits into components along
`p_T`, `q` and a spectator, no non-zero spectator is null, and `Q² ≠ 0`, then the tensor
`fromF1F2 g K F₁ F₂ + c • A` of `Tensors.Decomposition` is covariant under every `g`-isometry
fixing `p` and `q` exactly when `c = 0`. -/
theorem isLorentzCovariant_fromF1F2_add_smul_iff {A : Bilin V} (hSymm : g.IsSymm)
    (hS : g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q)
    (hnull : g.IsAnisotropicOrthogonalCompl (pTransverse g K) K.q) (hQ2 : g K.q K.q ≠ 0)
    (hA : ParityOddAssumptions g K A) (hA0 : A ≠ 0) (F1 F2 c : ℝ) :
    IsLorentzCovariant g K (fromF1F2 g K F1 F2 + c • A) ↔ c = 0 := by
  refine ⟨fun hcov => ?_, ?_⟩
  · have hW : SpinZeroAssumptions g K (fromF1F2 g K F1 F2 + c • A) :=
      ⟨hcov, fromF1F2_add_smul_conserved_left hQ2 hA.conserved_left F1 F2 c,
        fromF1F2_add_smul_conserved_right hSymm hQ2 hA.conserved_right F1 F2 c⟩
    have hsymm := hW.isSymm hSymm hS hnull
    -- The antisymmetric part of the tensor is `c • A`, and it vanishes.
    have h := inv_two_smul_fromF1F2_add_smul_sub_flip (K := K) hSymm hA.isAlt F1 F2 c
    have hsub : fromF1F2 g K F1 F2 + c • A - (fromF1F2 g K F1 F2 + c • A).flip = 0 :=
      LinearMap.ext₂ fun v w => by
        simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, LinearMap.zero_apply,
          sub_eq_zero]
        exact hsymm.eq v w
    rw [hsub, smul_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hA0
  · rintro rfl
    rw [zero_smul, add_zero]
    exact fromF1F2_isLorentzCovariant g K F1 F2

/-!
## Witnesses

On the three-dimensional witness kinematics `kWit` of `Tensors.Basic`, `SpectatorAssumptions`
holds (`spectatorAssumptions_kWit`), `p_T = (1, 0, 0)` and `(0, 0, 1)` is a spectator, so every
spin-zero tensor there has a unique `F₁`/`F₂` decomposition. On the Minkowski witness kinematics
`kFour` of `Tensors.ParityOdd`, the pseudotensor `aFour = ε(·, ·, p, q)` is a non-zero
parity-odd structure: adding it to the transverse pair keeps conservation and proper covariance
but breaks covariance under the full stabilizer.
-/

namespace Witness

open Kinematics.Witness (gWit gWit_isSymm gFour gFour_isSymm)

/-- On the three-dimensional witness kinematics, every spin-zero hadronic tensor has a unique
`F₁`/`F₂` decomposition. -/
theorem existsUnique_isF1F2Decomposition_kWit {W : Bilin (ℝ × ℝ × ℝ)}
    (hW : SpinZeroAssumptions gWit kWit W) :
    ∃! F : ℝ × ℝ, IsF1F2Decomposition gWit kWit W F.1 F.2 :=
  hW.existsUnique_isF1F2Decomposition (e := ((0, 0, 1) : ℝ × ℝ × ℝ)) gWit_isSymm (by norm_num)
    spectatorAssumptions_kWit (by simp) (by simp) (by simp) (by simp)

/-- **Parity is what excludes the pseudotensor.** On Minkowski space `ℝ⁴` at the witness
kinematics, `fromF1F2 gFour kFour F₁ F₂ + c • aFour` is covariant under the full stabilizer only
for `c = 0`, although it is conserved and properly covariant for every `c`
(`exists_eq_fromF1F2_add_smul_iff`). -/
theorem isLorentzCovariant_fromF1F2_add_smul_aFour_iff (F1 F2 c : ℝ) :
    IsLorentzCovariant gFour kFour (fromF1F2 gFour kFour F1 F2 + c • aFour) ↔ c = 0 :=
  isLorentzCovariant_fromF1F2_add_smul_iff gFour_isSymm
    spectatorPlaneFour.isSpanningWithOrthogonalCompl isAnisotropicOrthogonalCompl_kFour (by simp)
    parityOddAssumptions_aFour aFour_ne_zero F1 F2 c

end Witness

end Hadronic

end Tensors
end DIS
end Scattering
end QFT
end EpsilonEridani

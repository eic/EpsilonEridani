/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness

/-!
# A witness transition for the elastic form factor

On the `+--` form `Kinematics.Witness.gWit` on `ℝ × ℝ × ℝ`, the transition from
`p = (3, 0, 0)` at rest to `p' = (5, 4, 0)` is between momenta of equal mass squared `9`, with
spacelike momentum transfer `q = (2, 4, 0)`, `t = -12`, and the single spectator direction
`spectatorWit = (0, 0, 1)`. This file checks that the hypotheses of the pointwise theorem of
`EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Basic` hold there, so a covariant and conserved
matrix element is a unique multiple of `p + p'` (`FormFactor.Witness.existsUnique_eq_smul_pWit`),
and that neither hypothesis is idle: the difference structure `p' - p` is covariant but not
conserved (`FormFactor.Witness.isLorentzCovariant_pWitPrime_sub_pWit`,
`FormFactor.Witness.gWit_pWitPrime_sub_pWit_self_eq_neg_twelve`), and the spectator direction is
conserved but not covariant (`FormFactor.Witness.not_isLorentzCovariant_spectatorWit`).
-/

public section

namespace EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gWit gWit_apply gWit_isSymm)

/-- The incoming momentum of the witness transition, at rest with mass `3`. -/
def pWit : ℝ × ℝ × ℝ := (3, 0, 0)

/-- The outgoing momentum of the witness transition, on the same mass shell. -/
def pWitPrime : ℝ × ℝ × ℝ := (5, 4, 0)

/-- The spectator direction of the witness transition, `g`-orthogonal to both momenta. -/
def spectatorWit : ℝ × ℝ × ℝ := (0, 0, 1)

/-- The components of the incoming witness momentum. -/
@[simp] theorem pWit_def : pWit = ((3, 0, 0) : ℝ × ℝ × ℝ) := (rfl)

/-- The components of the outgoing witness momentum. -/
@[simp] theorem pWitPrime_def : pWitPrime = ((5, 4, 0) : ℝ × ℝ × ℝ) := (rfl)

/-- The components of the witness spectator direction. -/
@[simp] theorem spectatorWit_def : spectatorWit = ((0, 0, 1) : ℝ × ℝ × ℝ) := (rfl)

/-- The incoming witness momentum has mass squared `9`. -/
theorem gWit_pWit_self_eq_nine : gWit pWit pWit = 9 := by
  norm_num

/-- The outgoing witness momentum has mass squared `9`. -/
theorem gWit_pWitPrime_self_eq_nine : gWit pWitPrime pWitPrime = 9 := by
  norm_num

/-- The witness momentum transfer is spacelike, `t = -12`. In particular the difference
structure `p' - p` is not conserved: conservation, not covariance, is what removes it. -/
theorem gWit_pWitPrime_sub_pWit_self_eq_neg_twelve :
    gWit (pWitPrime - pWit) (pWitPrime - pWit) = -12 := by
  norm_num

/-- The sum of the witness momenta is non-zero. -/
theorem pWit_add_pWitPrime_ne_zero : pWit + pWitPrime ≠ 0 := by
  norm_num [Prod.ext_iff]

/-- The witness momenta and their spectators span the space: their Gram determinant is
`9 · 9 - 15 · 15 = -144 ≠ 0`. -/
theorem isSpanningWithOrthogonalCompl_pWit : gWit.IsSpanningWithOrthogonalCompl pWit pWitPrime :=
  gWit.isSpanningWithOrthogonalCompl_of_pairGramDet_ne_zero (by
    norm_num [LinearMap.BilinForm.pairGramDet_def])

/-- No non-zero spectator of the witness transition is null: the spectators are the multiples of
`(0, 0, 1)`. -/
theorem isAnisotropicOrthogonalCompl_pWit : gWit.IsAnisotropicOrthogonalCompl pWit pWitPrime := by
  refine ⟨fun u hup hup' hu => ?_⟩
  obtain ⟨u₀, u₁, u₂⟩ := u
  simp only [gWit_apply, pWit_def, pWitPrime_def] at hup hup' ⊢
  have h₀ : u₀ = 0 := by linarith
  have h₁ : u₁ = 0 := by subst h₀; linarith
  subst h₀ h₁
  have h₂ : u₂ ≠ 0 := fun h => hu (by simp [h])
  simpa using h₂

/-- **One elastic form factor at the witness transition.** A covariant and conserved matrix
element at the witness transition is a unique multiple of `pWit + pWitPrime`. -/
theorem existsUnique_eq_smul_pWit {J : ℝ × ℝ × ℝ}
    (hJ : IsLorentzCovariant gWit pWit pWitPrime J) (hcons : gWit (pWitPrime - pWit) J = 0) :
    ∃! A : ℝ, J = A • (pWit + pWitPrime) :=
  hJ.existsUnique_eq_smul gWit_isSymm isSpanningWithOrthogonalCompl_pWit
    isAnisotropicOrthogonalCompl_pWit
    (gWit_pWit_self_eq_nine.trans gWit_pWitPrime_self_eq_nine.symm)
    (by rw [gWit_pWitPrime_sub_pWit_self_eq_neg_twelve]; norm_num) pWit_add_pWitPrime_ne_zero hcons

/-- The difference structure is covariant at the witness transition. -/
theorem isLorentzCovariant_pWitPrime_sub_pWit :
    IsLorentzCovariant gWit pWit pWitPrime (pWitPrime - pWit) := by
  simpa only [one_smul] using isLorentzCovariant_smul_sub gWit pWit pWitPrime 1

/-- The spectator direction is conserved at the witness transition. -/
theorem gWit_pWitPrime_sub_pWit_spectatorWit_eq_zero :
    gWit (pWitPrime - pWit) spectatorWit = 0 := by
  norm_num

/-- The spectator direction is not covariant at the witness transition: covariance, not
conservation, is what removes it. -/
theorem not_isLorentzCovariant_spectatorWit :
    ¬ IsLorentzCovariant gWit pWit pWitPrime spectatorWit := by
  intro h
  have hv := (isLorentzCovariant_iff gWit pWit pWitPrime spectatorWit).mp h
  have := gWit.apply_eq_zero_of_forall_isPairStabilizer two_ne_zero gWit_isSymm hv
    (u := spectatorWit) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

end EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Witness

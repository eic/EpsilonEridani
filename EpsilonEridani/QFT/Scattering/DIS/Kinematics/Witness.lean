/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck, witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Bounds
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Concrete Minkowski forms for witnesses

`Kinematics.Witness.gWit` is the `+--` Minkowski form on `ℝ × ℝ × ℝ`, one time and two space
directions, and `Kinematics.Witness.gFour` is the `+---` Minkowski form on `ℝ⁴`, one time and
three space directions, both in the `Kinematics` sign convention. They are the concrete forms
on which the DIS tensor, polarized-kinematics and jet-frame witnesses are evaluated.
`Kinematics.Witness.lightConeBasisFour` is the light-cone basis of `gFour` along the third axis,
with `v⁺ = v⁰ + v³` and `v⁻ = (v⁰ - v³) / 2`; `gFour` is negative semidefinite on its transverse
vectors, which are those with `v⁰ = v³ = 0`.

`Kinematics.Witness.eventFour` is a deep-inelastic event on `gFour`: a target of mass `4` at rest
and a massless lepton scattered backwards, with `Q² = 16`, `p·q = 12` and `x = 2/3`
(`Q2_eventFour`, `M2_eventFour`, `xBj_eventFour`). It satisfies the bounds of
`DisKinematics.BasicAssumptions` (`basicAssumptions_eventFour`) and both lepton momenta are null
(`gFour_k_k_eventFour`, `gFour_kPrime_kPrime_eventFour`).
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

namespace Witness

/-- The `+--` Minkowski form on `ℝ × ℝ × ℝ`, one time and two space directions:
`g v w = v₀w₀ - v₁w₁ - v₂w₂`, in the `Kinematics` sign convention. Two space directions are the
fewest that leave, besides the direction of a momentum transfer, a further spatial direction;
`Tensors.Hadronic.Witness` uses it as a spectator direction. -/
noncomputable def gWit : Bilin (ℝ × ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun v w => v.1 * w.1 - v.2.1 * w.2.1 - v.2.2 * w.2.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp] lemma gWit_apply (v w : ℝ × ℝ × ℝ) :
    gWit v w = v.1 * w.1 - v.2.1 * w.2.1 - v.2.2 * w.2.2 := (rfl)

/-- `gWit` is symmetric, as a metric must be. -/
lemma gWit_isSymm : gWit.IsSymm := by
  refine { eq := ?_ }
  intro v w
  simp only [gWit_apply]
  ring

/-- The `+---` Minkowski form on `ℝ⁴`: `g v w = v₀w₀ - v₁w₁ - v₂w₂ - v₃w₃`, in the `Kinematics`
sign convention. It is the four-dimensional counterpart of `gWit`, the form on which the
parity-odd and polarized-kinematics witnesses are evaluated. -/
def gFour : Bilin (Fin 4 → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal ![1, -1, -1, -1])

@[simp] lemma gFour_apply (v w : Fin 4 → ℝ) :
    gFour v w = v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3 := by
  simp only [gFour, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
    neg_mul, mul_neg]
  ring

/-- `gFour` is symmetric, as a metric must be. -/
lemma gFour_isSymm : gFour.IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isSymm_diagonal _)

/-- The light-cone basis of `gFour` along the third axis, `n₊ = (1/2, 0, 0, 1/2)` and
`n₋ = (1, 0, 0, -1)`, in which `v⁺ = v⁰ + v³` (`plus_lightConeBasisFour`) and
`v⁻ = (v⁰ - v³) / 2` (`minus_lightConeBasisFour`). -/
noncomputable def lightConeBasisFour : LinearMap.BilinForm.LightConeBasis gFour where
  nPlus := ![1 / 2, 0, 0, 1 / 2]
  nMinus := ![1, 0, 0, -1]
  nPlus_nPlus_eq_zero := by simp
  nMinus_nMinus_eq_zero := by simp
  nPlus_nMinus_eq_one := by norm_num
  nMinus_nPlus_eq_one := by norm_num

/-- The plus component in `lightConeBasisFour` is `v⁺ = v⁰ + v³`. -/
@[simp]
lemma plus_lightConeBasisFour (v : Fin 4 → ℝ) : lightConeBasisFour.plus v = v 0 + v 3 := by
  simp [LinearMap.BilinForm.LightConeBasis.plus_apply, lightConeBasisFour]

/-- The minus component in `lightConeBasisFour` is `v⁻ = (v⁰ - v³) / 2`. -/
@[simp]
lemma minus_lightConeBasisFour (v : Fin 4 → ℝ) :
    lightConeBasisFour.minus v = (v 0 - v 3) / 2 := by
  simp [LinearMap.BilinForm.LightConeBasis.minus_apply, lightConeBasisFour]
  ring

/-- The transverse vectors of `lightConeBasisFour` are those with `v⁰ = v³ = 0`. -/
lemma mem_transverse_lightConeBasisFour_iff {v : Fin 4 → ℝ} :
    v ∈ lightConeBasisFour.transverse ↔ v 0 = 0 ∧ v 3 = 0 := by
  rw [LinearMap.BilinForm.LightConeBasis.mem_transverse_iff, plus_lightConeBasisFour,
    minus_lightConeBasisFour]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h0, h3⟩
    rw [h0, h3]
    norm_num

/-- `gFour` is negative semidefinite on the transverse vectors of `lightConeBasisFour`,
`v · v = -(v¹)² - (v²)²`. -/
lemma gFour_self_nonpos_of_mem_transverse_lightConeBasisFour {v : Fin 4 → ℝ}
    (hv : v ∈ lightConeBasisFour.transverse) : gFour v v ≤ 0 := by
  obtain ⟨h0, h3⟩ := mem_transverse_lightConeBasisFour_iff.mp hv
  rw [gFour_apply, h0, h3]
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

/-- A deep-inelastic event on `gFour`: a target of mass `4` at rest, `p = (4, 0, 0, 0)`, and a
massless lepton `k = (4, 0, 0, 4)` scattered backwards into `k' = (1, 0, 0, -1)`, so that
`q = (3, 0, 0, 5)`, `Q² = 16`, `p·q = 12` and `x = 2/3`. -/
def eventFour : DisKinematics (Fin 4 → ℝ) where
  p := ![4, 0, 0, 0]
  pPrime := 0
  k := ![4, 0, 0, 4]
  kPrime := ![1, 0, 0, -1]
  q := ![3, 0, 0, 5]
  hq := by ext i; fin_cases i <;> norm_num

@[simp] lemma eventFour_p : eventFour.p = ![4, 0, 0, 0] := (rfl)
@[simp] lemma eventFour_pPrime : eventFour.pPrime = 0 := (rfl)
@[simp] lemma eventFour_k : eventFour.k = ![4, 0, 0, 4] := (rfl)
@[simp] lemma eventFour_kPrime : eventFour.kPrime = ![1, 0, 0, -1] := (rfl)
@[simp] lemma eventFour_q : eventFour.q = ![3, 0, 0, 5] := (rfl)

/-- The incoming lepton of `eventFour` is massless. -/
lemma gFour_k_k_eventFour : gFour eventFour.k eventFour.k = 0 := by norm_num

/-- The outgoing lepton of `eventFour` is massless. -/
lemma gFour_kPrime_kPrime_eventFour : gFour eventFour.kPrime eventFour.kPrime = 0 := by norm_num

/-- The target of `eventFour` has mass squared `M² = 16`. -/
@[simp] lemma M2_eventFour : eventFour.M2 gFour = 16 := by
  norm_num [DisKinematics.M2_def]

/-- The probe of `eventFour` has virtuality `Q² = 16`. -/
@[simp] lemma Q2_eventFour : eventFour.Q2 gFour = 16 := by
  norm_num [DisKinematics.Q2_def]

/-- The Bjorken variable of `eventFour` is `x = 2/3`. -/
@[simp] lemma xBj_eventFour : eventFour.xBj gFour = 2 / 3 := by
  norm_num [DisKinematics.xBj_def]

/-- `eventFour` satisfies the bounds of `DisKinematics.BasicAssumptions`:
`0 < Q² = 16 ≤ 2 p·q = 24` and `p·q = 12 ≤ p·k = 16`. -/
lemma basicAssumptions_eventFour : eventFour.BasicAssumptions gFour where
  q2_pos := by norm_num
  q2_le_two_p_dot_q := by norm_num
  p_dot_q_le_p_dot_k := by norm_num

end Witness

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani

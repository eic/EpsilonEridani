/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.AxialCharges
public import EpsilonEridani.QFT.Scattering.DIS.Inference.Identifiability
public import TauCeti.Analysis.Fredholm.Criteria
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The inverse problem for the axial charges

At leading twist the first moments of `g₁` of the proton and of the neutron are linear in the
three axial charges `(a₀, a₃, a₈)` of a nucleon:

```text
Γ₁ᵖ = (1/9) a₀ + (1/12) a₃ + (1/36) a₈,      Γ₁ⁿ = (1/9) a₀ − (1/12) a₃ + (1/36) a₈,
```

the neutron moment being the proton's with the charges replaced by their isospin conjugates
(`HelicityCharges.partonFirstMomentG1_eq_axialCharges`,
`HelicityCharges.partonFirstMomentG1_isospinConj`). Reading the charges off the two moments is
therefore a linear inverse problem with the `2 × 3` matrix `axialChargeMomentMatrix`. This module
solves it exactly: the map is onto, its kernel is the line through `(a₀, a₃, a₈) = (1, 0, −4)`,
and the two moments determine `a₃` and the combination `4 a₀ + a₈` and nothing else. Separating
`a₀` from `a₈`, which is the question of the quark spin content `ΔΣ = a₀`, needs a third,
independent input; the octet charge `a₈` (in practice from semileptonic hyperon decays, entering
as data) is one, and the isovector charge `a₃` (from neutron β decay) is not.

Charge triples are vectors in `Fin 3 → ℝ`, with components `0, 1, 2` the charges `a₀, a₃, a₈` in
that order (`HelicityCharges.axialChargeVector`), and moment pairs are vectors in `Fin 2 → ℝ`,
with components `0, 1` the proton and the neutron.

## Main statements

* `axialChargeMomentMap_axialChargeVector`: the map with matrix `axialChargeMomentMatrix` sends the
  axial charges of `a` to the parton-model first moments of `a` and of its isospin conjugate.
* `ker_axialChargeMomentMap`: its kernel is `ℝ ∙ (1, 0, −4)`, the line through
  `axialChargeKernelVector`; `finrank_ker_axialChargeMomentMap` and
  `index_axialChargeMomentMap` record that the kernel is one-dimensional and that, as a Fredholm
  operator (`isFredholm_axialChargeMomentMap`), the map has index `1`.
* `blindSubspace_axialChargeMomentExperiment`: the same statement in the vocabulary of
  `EpsilonEridani.QFT.Scattering.DIS.Inference.Identifiability`, for the two-measurement
  experiment on charge space.
* `ker_axialChargeMomentMap_inf_ker_eq_bot_iff`: a further linear measurement `φ` of the charges
  resolves the ambiguity exactly when `φ (1, 0, −4) ≠ 0`; the octet charge does
  (`ker_axialChargeMomentMap_inf_ker_proj_two_eq_bot`) and the isovector charge does not
  (`ker_axialChargeMomentMap_inf_ker_proj_one_ne_bot`).
* `HelicityCharges.axialChargeVector_sub_mem_ker_axialChargeMomentMap_iff`: two charge records
  have the same proton and neutron moments at `Q²` exactly when the difference of their charges
  lies in the kernel;
  `HelicityCharges.partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff` restates
  this as sharing `a₃` and `4 a₀ + a₈` there;
  `HelicityCharges.forall_partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff`
  describes the records with the same moments as `a` at every scale as the shifts
  `ofAxialCharges (a₀ + t) a₃ (a₈ − 4 t)` for `t : ℝ → ℝ`;
  `HelicityCharges.exists_ne_forall_partonFirstMomentG1_eq` exhibits, for every record, a different
  one with the same moments at every scale, and
  `HelicityCharges.axialChargeVector_eq_of_partonFirstMomentG1_eq_of_a8_eq` (at one scale) and
  `HelicityCharges.eq_of_forall_partonFirstMomentG1_eq_of_a8_eq` (at every scale) show that adding
  the octet charge restores uniqueness.
* `a3_eq_and_four_mul_a0_add_a8_eq_of_firstMomentG1`: the same identifiability statement for
  measured moments carrying a common nonzero radiative-correction factor `1 + Δ`.

## References

* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1, §7.
* S. D. Bass, *The spin structure of the proton*, Rev. Mod. Phys. **77** (2005) 1257,
  arXiv:hep-ph/0411005.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Polarized

open Module Inference.Identifiability

/-! ### The charge-to-moment map -/

/-- The `2 × 3` matrix of the leading-twist first moments of `g₁` in the axial charges: row `0` is
the proton, `Γ₁ᵖ = (1/9) a₀ + (1/12) a₃ + (1/36) a₈`, and row `1` the neutron, with the sign of
the isovector charge `a₃` reversed. Columns are `a₀, a₃, a₈` in that order. -/
def axialChargeMomentMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1 / 9, 1 / 12, 1 / 36; 1 / 9, -(1 / 12), 1 / 36]

/-- The entries of the charge-to-moment matrix. -/
theorem axialChargeMomentMatrix_def :
    axialChargeMomentMatrix = !![1 / 9, 1 / 12, 1 / 36; 1 / 9, -(1 / 12), 1 / 36] :=
  (rfl)

/-- The leading-twist map from the axial charges `(a₀, a₃, a₈)` to the proton and neutron first
moments of `g₁`, the continuous linear map with matrix `axialChargeMomentMatrix`. -/
def axialChargeMomentMap : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin axialChargeMomentMatrix)

/-- The charge-to-moment map is multiplication by `axialChargeMomentMatrix`. -/
theorem axialChargeMomentMap_apply (c : Fin 3 → ℝ) :
    axialChargeMomentMap c = axialChargeMomentMatrix.mulVec c :=
  (rfl)

/-- The proton component of the charge-to-moment map. -/
@[simp]
theorem axialChargeMomentMap_apply_zero (c : Fin 3 → ℝ) :
    axialChargeMomentMap c 0 = (1 / 9) * c 0 + (1 / 12) * c 1 + (1 / 36) * c 2 := by
  simp [axialChargeMomentMap_apply, axialChargeMomentMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The neutron component of the charge-to-moment map. -/
@[simp]
theorem axialChargeMomentMap_apply_one (c : Fin 3 → ℝ) :
    axialChargeMomentMap c 1 = (1 / 9) * c 0 - (1 / 12) * c 1 + (1 / 36) * c 2 := by
  simp [axialChargeMomentMap_apply, axialChargeMomentMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The axial charges `(a₀, a₃, a₈)` of a charge record at the scale `Q²`, as a vector. -/
def HelicityCharges.axialChargeVector (a : HelicityCharges) (Q2 : ℝ) : Fin 3 → ℝ :=
  ![a.a0 Q2, a.a3 Q2, a.a8 Q2]

@[simp]
theorem HelicityCharges.axialChargeVector_zero (a : HelicityCharges) (Q2 : ℝ) :
    a.axialChargeVector Q2 0 = a.a0 Q2 := (rfl)

@[simp]
theorem HelicityCharges.axialChargeVector_one (a : HelicityCharges) (Q2 : ℝ) :
    a.axialChargeVector Q2 1 = a.a3 Q2 := (rfl)

@[simp]
theorem HelicityCharges.axialChargeVector_two (a : HelicityCharges) (Q2 : ℝ) :
    a.axialChargeVector Q2 2 = a.a8 Q2 := (rfl)

/-- **The moments are linear in the charges with matrix `axialChargeMomentMatrix`.** The map sends
the axial charges of `a` at `Q²` to the parton-model first moments of `a` and of its isospin
conjugate, the proton and neutron values under isospin symmetry. -/
theorem axialChargeMomentMap_axialChargeVector (a : HelicityCharges) (Q2 : ℝ) :
    axialChargeMomentMap (a.axialChargeVector Q2)
      = ![a.partonFirstMomentG1 Q2, a.isospinConj.partonFirstMomentG1 Q2] := by
  ext i
  fin_cases i
  · simp [HelicityCharges.partonFirstMomentG1_eq_axialCharges]
    ring
  · simp [HelicityCharges.partonFirstMomentG1_isospinConj]
    ring

/-! ### The kernel -/

/-- The kernel direction `(a₀, a₃, a₈) = (1, 0, −4)` of the charge-to-moment map: the singlet
charge raised by `1` and the octet charge lowered by `4`. -/
def axialChargeKernelVector : Fin 3 → ℝ :=
  ![1, 0, -4]

/-- The components of the kernel direction. -/
theorem axialChargeKernelVector_def : axialChargeKernelVector = ![1, 0, -4] :=
  (rfl)

/-- The singlet component of the kernel direction. -/
@[simp]
theorem axialChargeKernelVector_zero : axialChargeKernelVector 0 = 1 := (rfl)

/-- The isovector component of the kernel direction. -/
@[simp]
theorem axialChargeKernelVector_one : axialChargeKernelVector 1 = 0 := (rfl)

/-- The octet component of the kernel direction. -/
@[simp]
theorem axialChargeKernelVector_two : axialChargeKernelVector 2 = -4 := (rfl)

/-- The kernel direction is a nonzero vector. -/
theorem axialChargeKernelVector_ne_zero : axialChargeKernelVector ≠ 0 := fun h => by
  simpa using congrFun h 0

/-- The kernel direction is invisible to both first moments. -/
@[simp]
theorem axialChargeMomentMap_axialChargeKernelVector :
    axialChargeMomentMap axialChargeKernelVector = 0 := by
  ext i
  fin_cases i <;> norm_num

/-- A charge triple is invisible to both first moments exactly when its isovector component
vanishes and its octet component is `−4` times its singlet component. -/
theorem mem_ker_axialChargeMomentMap_iff (c : Fin 3 → ℝ) :
    c ∈ axialChargeMomentMap.ker ↔ c 1 = 0 ∧ c 2 = -4 * c 0 := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff, Fin.forall_fin_two,
    axialChargeMomentMap_apply_zero, axialChargeMomentMap_apply_one, Pi.zero_apply]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- **The kernel of the charge-to-moment map is the line through `axialChargeKernelVector`**,
`(1, 0, −4)`: shifting the singlet charge by `t` and the octet charge by `−4t` changes neither
first moment, and these are the only invisible changes. -/
theorem ker_axialChargeMomentMap : axialChargeMomentMap.ker = ℝ ∙ axialChargeKernelVector := by
  ext c
  rw [mem_ker_axialChargeMomentMap_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨c 0, ?_⟩
    ext i
    fin_cases i <;> simp [h1, h2, mul_comm]
  · rintro ⟨t, rfl⟩
    simp [mul_comm]

/-- The kernel of the charge-to-moment map is one-dimensional. -/
theorem finrank_ker_axialChargeMomentMap : finrank ℝ axialChargeMomentMap.ker = 1 := by
  rw [ker_axialChargeMomentMap, finrank_span_singleton axialChargeKernelVector_ne_zero]

/-- The charge-to-moment map is onto: every pair of proton and neutron first moments is the
leading-twist value of some charges. -/
theorem axialChargeMomentMap_surjective : Function.Surjective axialChargeMomentMap := by
  intro m
  refine ⟨![(9 / 2) * (m 0 + m 1), 6 * (m 0 - m 1), 0], ?_⟩
  ext i
  fin_cases i <;> simp <;> ring

/-- The charge-to-moment map is a Fredholm operator. -/
theorem isFredholm_axialChargeMomentMap : axialChargeMomentMap.IsFredholm :=
  ContinuousLinearMap.IsFredholm.of_surjective axialChargeMomentMap_surjective

/-- **The charge-to-moment map has index `1`**: a one-dimensional kernel and no cokernel. Two
moments leave exactly one direction of the three charges undetermined. -/
theorem index_axialChargeMomentMap : axialChargeMomentMap.index = 1 := by
  rw [ContinuousLinearMap.index_of_surjective _ axialChargeMomentMap_surjective,
    finrank_ker_axialChargeMomentMap, Nat.cast_one]

/-- The two first-moment measurements of the charges, as an `Experiment` on charge space: the
proton moment and the neutron moment. -/
def axialChargeMomentExperiment : Experiment (Fin 3 → ℝ) 2 :=
  fun i => (ContinuousLinearMap.proj i).comp axialChargeMomentMap

/-- The `i`-th first-moment measurement is the `i`-th component of the charge-to-moment map. -/
@[simp]
theorem axialChargeMomentExperiment_apply (i : Fin 2) (c : Fin 3 → ℝ) :
    axialChargeMomentExperiment i c = axialChargeMomentMap c i := by
  simp [axialChargeMomentExperiment]

/-- The predictions of the two first-moment measurements are the charge-to-moment map. -/
theorem predictLin_axialChargeMomentExperiment :
    predictLin axialChargeMomentExperiment =
      (axialChargeMomentMap : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
  LinearMap.ext fun c => funext fun i => by simp

/-- **The blind subspace of the proton and neutron first moments** in charge space is the line
through `axialChargeKernelVector`, `(a₀, a₃, a₈) = (1, 0, −4)`. -/
theorem blindSubspace_axialChargeMomentExperiment :
    blindSubspace axialChargeMomentExperiment = ℝ ∙ axialChargeKernelVector := by
  rw [blindSubspace, predictLin_axialChargeMomentExperiment, ← ker_axialChargeMomentMap]

/-! ### Resolving the ambiguity with a third input -/

/-- **Which third measurement resolves the charges.** A further linear measurement `φ` of the
charges, together with the two first moments, determines the charges exactly when it does not
vanish on the kernel direction `axialChargeKernelVector`, `(1, 0, −4)`. -/
theorem ker_axialChargeMomentMap_inf_ker_eq_bot_iff (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    axialChargeMomentMap.ker ⊓ LinearMap.ker φ = ⊥ ↔ φ axialChargeKernelVector ≠ 0 := by
  rw [ker_axialChargeMomentMap, ← disjoint_iff, disjoint_comm,
    Submodule.disjoint_span_singleton' axialChargeKernelVector_ne_zero, LinearMap.mem_ker]

/-- The octet charge `a₈` resolves the ambiguity: the two first moments and `a₈` determine all
three charges. -/
theorem ker_axialChargeMomentMap_inf_ker_proj_two_eq_bot :
    axialChargeMomentMap.ker ⊓ LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = ⊥ := by
  rw [ker_axialChargeMomentMap_inf_ker_eq_bot_iff]
  norm_num

/-- The isovector charge `a₃` does not resolve the ambiguity: it is already fixed by the two
first moments. -/
theorem ker_axialChargeMomentMap_inf_ker_proj_one_ne_bot :
    axialChargeMomentMap.ker ⊓ LinearMap.ker (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ≠ ⊥ := by
  rw [Ne, ker_axialChargeMomentMap_inf_ker_eq_bot_iff]
  simp

/-! ### Charge records with the same moments -/

namespace HelicityCharges

/-- **The moment ambiguity of charge records is the kernel.** The difference of the axial charges
of `a` and `b` at `Q²` lies in the kernel of the charge-to-moment map exactly when the two records
have the same parton-model first moments, and the same for their isospin conjugates, there. -/
theorem axialChargeVector_sub_mem_ker_axialChargeMomentMap_iff (a b : HelicityCharges)
    (Q2 : ℝ) :
    a.axialChargeVector Q2 - b.axialChargeVector Q2 ∈ axialChargeMomentMap.ker ↔
      a.partonFirstMomentG1 Q2 = b.partonFirstMomentG1 Q2 ∧
        a.isospinConj.partonFirstMomentG1 Q2 = b.isospinConj.partonFirstMomentG1 Q2 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero,
    axialChargeMomentMap_axialChargeVector, axialChargeMomentMap_axialChargeVector]
  simp [Matrix.vecCons_inj]

/-- **What the proton and neutron moments determine.** Two charge records have the same
parton-model first moments, and the same for their isospin conjugates, at `Q²` exactly when they
have the same isovector charge `a₃` and the same singlet-octet combination `4 a₀ + a₈` there. -/
theorem partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff (a b : HelicityCharges)
    (Q2 : ℝ) :
    a.partonFirstMomentG1 Q2 = b.partonFirstMomentG1 Q2 ∧
        a.isospinConj.partonFirstMomentG1 Q2 = b.isospinConj.partonFirstMomentG1 Q2 ↔
      a.a3 Q2 = b.a3 Q2 ∧ 4 * a.a0 Q2 + a.a8 Q2 = 4 * b.a0 Q2 + b.a8 Q2 := by
  rw [← axialChargeVector_sub_mem_ker_axialChargeMomentMap_iff, mem_ker_axialChargeMomentMap_iff]
  simp only [Pi.sub_apply, axialChargeVector_zero, axialChargeVector_one, axialChargeVector_two]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- **The records with the same moments at every scale.** A charge record `b` has the same proton
and neutron parton-model first moments as `a` at every scale exactly when it is `a` shifted along
the kernel direction at each scale: its singlet charge raised by some `t(Q²)`, its octet charge
lowered by `4 t(Q²)` and its isovector charge unchanged. -/
theorem forall_partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff
    (a b : HelicityCharges) :
    (∀ Q2, a.partonFirstMomentG1 Q2 = b.partonFirstMomentG1 Q2 ∧
        a.isospinConj.partonFirstMomentG1 Q2 = b.isospinConj.partonFirstMomentG1 Q2) ↔
      ∃ t : ℝ → ℝ, b = ofAxialCharges (a.a0 + t) a.a3 (a.a8 - 4 * t) := by
  simp only [partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff]
  constructor
  · intro h
    refine ⟨b.a0 - a.a0, ext_a0_a3_a8 _ _ ?_ ?_ ?_⟩
    · rw [a0_ofAxialCharges, add_sub_cancel]
    · rw [a3_ofAxialCharges]
      exact funext fun Q2 => (h Q2).1.symm
    · rw [a8_ofAxialCharges]
      funext Q2
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply]
      linarith [(h Q2).2]
  · rintro ⟨t, rfl⟩ Q2
    simp only [a0_ofAxialCharges, a3_ofAxialCharges, a8_ofAxialCharges, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Pi.ofNat_apply, true_and]
    ring

/-- **The moments do not determine the charges.** Every charge record has a different one, its
singlet charge raised by `1` and its octet charge lowered by `4`, with the same proton and neutron
parton-model first moments at every scale. -/
theorem exists_ne_forall_partonFirstMomentG1_eq (a : HelicityCharges) :
    ∃ b : HelicityCharges, b ≠ a ∧ ∀ Q2, a.partonFirstMomentG1 Q2 = b.partonFirstMomentG1 Q2 ∧
      a.isospinConj.partonFirstMomentG1 Q2 = b.isospinConj.partonFirstMomentG1 Q2 := by
  refine ⟨ofAxialCharges (a.a0 + 1) a.a3 (a.a8 - 4 * 1), fun h => ?_,
    (forall_partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff a _).2 ⟨1, rfl⟩⟩
  have h0 := congrFun (congrArg HelicityCharges.a0 h) 0
  rw [a0_ofAxialCharges, Pi.add_apply, Pi.one_apply] at h0
  linarith

/-- **The octet charge fixes the charges at one scale.** Two charge records with the same proton
and neutron parton-model first moments at `Q²` and the same octet charge `a₈` there have the same
axial charges at `Q²`. -/
theorem axialChargeVector_eq_of_partonFirstMomentG1_eq_of_a8_eq {a b : HelicityCharges} {Q2 : ℝ}
    (h : a.partonFirstMomentG1 Q2 = b.partonFirstMomentG1 Q2 ∧
      a.isospinConj.partonFirstMomentG1 Q2 = b.isospinConj.partonFirstMomentG1 Q2)
    (h8 : a.a8 Q2 = b.a8 Q2) : a.axialChargeVector Q2 = b.axialChargeVector Q2 := by
  rw [← sub_eq_zero, ← Submodule.mem_bot ℝ, ← ker_axialChargeMomentMap_inf_ker_proj_two_eq_bot]
  exact ⟨(axialChargeVector_sub_mem_ker_axialChargeMomentMap_iff a b Q2).2 h, by simp [h8]⟩

/-- **The octet charge restores uniqueness.** Two charge records with the same proton and neutron
parton-model first moments at every scale and the same octet charge `a₈` are equal. -/
theorem eq_of_forall_partonFirstMomentG1_eq_of_a8_eq {a b : HelicityCharges}
    (h : ∀ Q2, a.partonFirstMomentG1 Q2 = b.partonFirstMomentG1 Q2 ∧
      a.isospinConj.partonFirstMomentG1 Q2 = b.isospinConj.partonFirstMomentG1 Q2)
    (h8 : a.a8 = b.a8) : a = b := by
  have hv Q2 := axialChargeVector_eq_of_partonFirstMomentG1_eq_of_a8_eq (h Q2) (congrFun h8 Q2)
  refine ext_a0_a3_a8 _ _ (funext fun Q2 => ?_) (funext fun Q2 => ?_) h8
  · simpa using congrFun (hv Q2) 0
  · simpa using congrFun (hv Q2) 1

end HelicityCharges

open HelicityCharges

/-- **Identifiability from measured moments.** If the measured proton and neutron first moments at
`Q²` are both the leading-twist values of the charges `a`, and also of the charges `b`, with a
common nonzero correction factor `1 + Δ(Q²)`, then `a` and `b` share the isovector charge `a₃` and
the combination `4 a₀ + a₈` at `Q²`. -/
theorem a3_eq_and_four_mul_a0_add_a8_eq_of_firstMomentG1 {Gp Gn : StructureFunctions}
    {a b : HelicityCharges} {correction : ℝ → ℝ} {Q2 : ℝ}
    (hpa : firstMomentG1 Gp Q2 = a.partonFirstMomentG1 Q2 * (1 + correction Q2))
    (hna : firstMomentG1 Gn Q2 = a.isospinConj.partonFirstMomentG1 Q2 * (1 + correction Q2))
    (hpb : firstMomentG1 Gp Q2 = b.partonFirstMomentG1 Q2 * (1 + correction Q2))
    (hnb : firstMomentG1 Gn Q2 = b.isospinConj.partonFirstMomentG1 Q2 * (1 + correction Q2))
    (hc : 1 + correction Q2 ≠ 0) :
    a.a3 Q2 = b.a3 Q2 ∧ 4 * a.a0 Q2 + a.a8 Q2 = 4 * b.a0 Q2 + b.a8 Q2 :=
  (partonFirstMomentG1_eq_and_partonFirstMomentG1_isospinConj_eq_iff a b Q2).1
    ⟨mul_right_cancel₀ hc (hpa.symm.trans hpb), mul_right_cancel₀ hc (hna.symm.trans hnb)⟩

end Polarized
end DIS
end Scattering
end QFT
end EpsilonEridani

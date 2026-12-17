/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Positivity

/-!
# Extracting structure functions from the hadronic tensor

For a parity-even spin-zero target such as a charged pion or kaon, two diagonal measurements
suffice to reconstruct the hadronic tensor. A spacelike spectator `e` measures transverse
absorption, and the projection `p_T` of the target momentum orthogonal to the momentum
transfer measures longitudinal absorption. Neither vector needs to be normalised.

* `projectF1`, `projectF2` and `projectFL` are linear in the tensor. The second projection
  returns the physical `F₂`, so its coefficient in the tensor is `F₂ / (p·q)`.
* `Assumptions.isF1F2Decomposition_iff` characterises the two coefficients using any
  nonzero spectator. It uses the transverse decomposition of `Tensors.Basic`.
* `IsF1F2Decomposition.projectFL_eq_FLExact` identifies the longitudinal measurement
  with the exact combination of the two structure functions at the target mass `M`.
* `IsF1F2Decomposition.nonneg_on_polarizations_iff` relates positivity on the physical
  polarisation subspace to the two absorption bounds via `Inclusive.Positivity`.

All statements apply to any target with the same tensor assumptions. For the structure
function conventions see the Particle Data Group review *Structure Functions*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

open Kinematics (Bilin DisKinematics)
open Longitudinal (FLExact structureF2)
open LinearMap (applyₗ)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Transverse absorption along a spectator `e`, divided by its squared spatial length. -/
def projectF1 (g : Bilin V) (e : V) : Bilin V →ₗ[ℝ] ℝ :=
  (-g e e)⁻¹ • (applyₗ e ∘ₗ applyₗ e)

lemma projectF1_apply (g : Bilin V) (e : V) (W : Bilin V) :
    projectF1 g e W = W e e / (-g e e) := by
  simp [projectF1, div_eq_inv_mul]

/-- Physical `F₂` extracted from the longitudinal and transverse absorptions.
The factor `p·q` undoes the normalisation of the rank-one term in the tensor. -/
def projectF2 (g : Bilin V) (K : DisKinematics V) (e : V) : Bilin V →ₗ[ℝ] ℝ :=
  let t := pTransverse g K
  (g K.p K.q / g t t) • ((g t t)⁻¹ • (applyₗ t ∘ₗ applyₗ t) + projectF1 g e)

lemma projectF2_apply (g : Bilin V) (K : DisKinematics V) (e : V) (W : Bilin V) :
    projectF2 g K e W = g K.p K.q / g (pTransverse g K) (pTransverse g K) *
      (W (pTransverse g K) (pTransverse g K) / g (pTransverse g K) (pTransverse g K) +
        projectF1 g e W) := by
  simp [projectF2, div_eq_inv_mul, mul_add]

/-- Longitudinal absorption along `p_T`, in the structure function normalisation `2 x σ_L`. -/
def projectFL (g : Bilin V) (K : DisKinematics V) : Bilin V →ₗ[ℝ] ℝ :=
  let t := pTransverse g K
  (2 * K.xBj g / g t t) • (applyₗ t ∘ₗ applyₗ t)

lemma projectFL_apply (g : Bilin V) (K : DisKinematics V) (W : Bilin V) :
    projectFL g K W = 2 * K.xBj g / g (pTransverse g K) (pTransverse g K) *
      W (pTransverse g K) (pTransverse g K) := by
  simp [projectFL]

variable {g W : Bilin V} {K : DisKinematics V} {e : V} {F1 F2c M : ℝ}

/-- Every non-null spectator gives the same transverse structure function. -/
lemma IsF1F2Decomposition.projectF1_eq (hW : IsF1F2Decomposition g K W F1 F2c)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e ≠ 0) :
    projectF1 g e W = F1 := by
  rw [projectF1_apply, apply_self_of_isF1F2Decomposition_of_spectator g K hW hqe hTe,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hee)]

/-- The second projection recovers `(p·q) F2c`, independently of the spectator. -/
lemma IsF1F2Decomposition.projectF2_eq (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e ≠ 0) :
    projectF2 g K e W = structureF2 g K F2c := by
  rw [projectF2_apply, hW.projectF1_eq hqe hTe hee,
    apply_pTransverse_self g K W hSymm hqq F1 F2c hW]
  simp only [mul_div_cancel_left₀ _ hTT, sub_add_cancel, structureF2]
  field_simp

/-- A parity-even conserved covariant tensor has exactly the coefficients measured by the
two projections. In particular the second coefficient is `F₂ / (p·q)`. -/
theorem Assumptions.isF1F2Decomposition_iff (hA : Assumptions g K W)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    IsF1F2Decomposition g K W F1 F2c ↔
      projectF1 g e W = F1 ∧ projectF2 g K e W / g K.p K.q = F2c := by
  have hee := (hS.definite e hTe hqe he).ne
  have recover : ∀ {a b}, IsF1F2Decomposition g K W a b →
      projectF1 g e W = a ∧ projectF2 g K e W / g K.p K.q = b := by
    intro a b h
    refine ⟨h.projectF1_eq hqe hTe hee, ?_⟩
    rw [h.projectF2_eq hSymm hqq hTT hqe hTe hee, structureF2, mul_div_cancel_left₀ _ hpq]
  refine ⟨recover, fun ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_isF1F2Decomposition g K W hSymm hqq hS hA
  rw [← h₁, ← h₂, (recover hab).1, (recover hab).2]
  exact hab

/-- At mass `M`, the longitudinal projection measures
`(1 + 4 M² x² / Q²) F₂ - 2 x F₁`, including the full target-mass term. -/
theorem IsF1F2Decomposition.projectFL_eq_FLExact (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)
    (hM : g K.p K.p = M ^ 2) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    projectFL g K W = FLExact M (K.xBj g) (K.Q2 g) F1 (structureF2 g K F2c) := by
  rw [projectFL_apply, div_mul_eq_mul_div,
    Longitudinal.two_xBj_mul_apply_pTransverse g K W hSymm hqq hpq hM F1 F2c hW,
    mul_div_cancel_left₀ _ hTT]

/-- Nonnegative absorption along a spacelike spectator gives nonnegative `F₁`. -/
theorem projectF1_nonneg (hee : g e e ≤ 0) (hpos : 0 ≤ W e e) :
    0 ≤ projectF1 g e W := by
  rw [projectF1_apply]
  exact div_nonneg hpos (neg_nonneg.mpr hee)

/-- Nonnegative absorption along the timelike longitudinal direction gives nonnegative
`F_L` at nonnegative Bjorken `x`. -/
theorem projectFL_nonneg (hx : 0 ≤ K.xBj g) (hTT : 0 ≤ g (pTransverse g K) (pTransverse g K))
    (hpos : 0 ≤ W (pTransverse g K) (pTransverse g K)) : 0 ≤ projectFL g K W := by
  rw [projectFL_apply]
  exact mul_nonneg (div_nonneg (by positivity) hTT) hpos

/-- For a decomposed tensor at physical kinematics, the two absorption bounds are also
sufficient for positivity on the whole polarisation subspace orthogonal to `q`. This needs
only a negative semidefinite spectator subspace with one spacelike direction. -/
theorem IsF1F2Decomposition.nonneg_on_polarizations_iff
    (hW : IsF1F2Decomposition g K W F1 F2c) (hSymm : g.IsSymm)
    (hQ2 : 0 < K.Q2 g) (hx : 0 < K.xBj g) (hM : g K.p K.p = M ^ 2)
    (hspec : ∀ u, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e < 0) :
    (∀ v, g K.q v = 0 → 0 ≤ W v v) ↔
      0 ≤ projectF1 g e W ∧ 0 ≤ projectFL g K W := by
  have hpq := K.pq_ne_zero_of_xBj_ne_zero g hx.ne'
  have hqq := (q_sq_ne_zero_iff g K).mpr hQ2.ne'
  have hTT := pTransverse_self_pos g K hSymm hQ2 hpq (hM ▸ sq_nonneg M)
  constructor
  · intro h
    have hqT := (hSymm.eq _ _).trans (pTransverse_orthogonal_q g K hqq)
    exact ⟨projectF1_nonneg hee.le (h e hqe), projectFL_nonneg hx.le hTT.le (h _ hqT)⟩
  · rintro ⟨h₁, hL⟩ v _
    rw [hW.projectFL_eq_FLExact hSymm hqq hpq hM hTT.ne'] at hL
    rw [hW.projectF1_eq hqe hTe hee.ne] at h₁
    apply (Inclusive.forall_apply_self_nonneg_iff_exists_isHelicityMatrixOf g K hSymm
      hQ2 hx hM hspec hqe hTe hee hW).mpr _ v
    rw [Inclusive.exists_isHelicityMatrixOf_iff hx, abs_zero, mul_zero]
    exact ⟨by positivity, hL⟩

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

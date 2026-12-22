/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Decomposition

/-!
# Extracting structure functions from the hadronic tensor

For a parity-even spin-zero target such as a charged pion or kaon, two diagonal measurements
suffice to reconstruct the hadronic tensor. A spacelike spectator `e` measures transverse
absorption, and the projection `p_T` of the target momentum orthogonal to the momentum
transfer measures longitudinal absorption. Neither vector needs to be normalised.
With a parity-odd term, the two diagonal measurements still recover the even coefficients.
The mixed component on an orthogonal spectator pair measures the third structure function
through `projectedF3`. These three projections reconstruct a conserved, properly covariant
tensor in the dimensionless normalisation of `fromF1F2F3`.

* `projectedF1`, `projectedF2` and `projectedFL` are linear in the tensor. Multiplying
  `projectedF2Coeff` by `p·q` gives the physical `F₂`, so for `p·q ≠ 0` the coefficient
  in the tensor is `F₂ / (p·q)`.
* `Assumptions.isF1F2Decomposition_iff` characterises the two coefficients using any
  nonzero spectator, even when `p·q = 0`. It uses the transverse decomposition of `Tensors.Basic`.
* `IsF1F2Decomposition.projectedFL_eq_FLExact` identifies the longitudinal measurement
  with the exact combination of the two structure functions at the target mass `M`.
* For a tensor satisfying `Assumptions`, `Assumptions.isF1F2Decomposition_projected` gives its
  decomposition with the measured coefficients, and `Assumptions.projectedFL_eq_FLExact` writes
  the longitudinal measurement in terms of the other two. For a covariant tensor,
  `IsLorentzCovariant.projectedF1_eq_of_spectator` and
  `IsLorentzCovariant.projectedF2_eq_of_spectator` show that the measurements do not depend on
  the admissible spectator.
* `IsF1F2Decomposition.forall_apply_self_nonneg_iff_projectedF1_nonneg_and_projectedFL_nonneg`
  characterises positivity of the tensor by the signs of the two measured absorptions.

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

/-- Physical `F₂` extracted from the longitudinal and transverse absorptions.
The factor `p·q` undoes the normalisation of the rank-one term in the tensor. -/
def projectedF2 (g : Bilin V) (K : DisKinematics V) (e : V) : Bilin V →ₗ[ℝ] ℝ :=
  g K.p K.q • projectedF2Coeff g K e

@[simp] lemma projectedF2_apply (g : Bilin V) (K : DisKinematics V) (e : V) (W : Bilin V) :
    projectedF2 g K e W = g K.p K.q * projectedF2Coeff g K e W := by
  simp only [projectedF2, LinearMap.smul_apply, smul_eq_mul]

/-- Longitudinal absorption along `p_T`, in the structure function normalisation `2 x σ_L`. -/
def projectedFL (g : Bilin V) (K : DisKinematics V) : Bilin V →ₗ[ℝ] ℝ :=
  let t := pTransverse g K
  (2 * K.xBj g / g t t) • (applyₗ t ∘ₗ applyₗ t)

@[simp] lemma projectedFL_apply (g : Bilin V) (K : DisKinematics V) (W : Bilin V) :
    projectedFL g K W = 2 * K.xBj g / g (pTransverse g K) (pTransverse g K) *
      W (pTransverse g K) (pTransverse g K) := by
  simp [projectedFL]

variable {g W : Bilin V} {K : DisKinematics V} {e : V} {F1 F2c M : ℝ}

/-- Every non-null spectator gives the same transverse structure function. -/
lemma IsF1F2Decomposition.projectedF1_eq (hW : IsF1F2Decomposition g K W F1 F2c)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e ≠ 0) :
    projectedF1 g e W = F1 := by
  rw [projectedF1_apply, apply_self_of_isF1F2Decomposition_of_spectator g K hW hqe hTe,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hee)]

/-- The longitudinal measurement and `F₁` recover the rank-one coefficient even when
`p·q = 0`. -/
lemma IsF1F2Decomposition.projectedF2Coeff_eq (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e ≠ 0) :
    projectedF2Coeff g K e W = F2c := by
  rw [projectedF2Coeff_apply, hW.projectedF1_eq hqe hTe hee,
    apply_pTransverse_self g K W hSymm hqq F1 F2c hW]
  field_simp
  ring

/-- The second projection recovers `(p·q) F2c`, independently of the spectator. -/
lemma IsF1F2Decomposition.projectedF2_eq (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e ≠ 0) :
    projectedF2 g K e W = structureF2 g K F2c := by
  rw [projectedF2_apply, hW.projectedF2Coeff_eq hSymm hqq hTT hqe hTe hee, structureF2]

/-- A parity-even conserved covariant tensor has exactly the coefficients measured by the
two projections, without any nonvanishing hypothesis on `p·q`. -/
theorem Assumptions.isF1F2Decomposition_iff (hA : Assumptions g K W)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    IsF1F2Decomposition g K W F1 F2c ↔
      projectedF1 g e W = F1 ∧ projectedF2Coeff g K e W = F2c := by
  have hee := (hS.definite e hTe hqe he).ne
  have recover : ∀ {a b}, IsF1F2Decomposition g K W a b →
      projectedF1 g e W = a ∧ projectedF2Coeff g K e W = b := by
    intro a b h
    exact ⟨h.projectedF1_eq hqe hTe hee, h.projectedF2Coeff_eq hSymm hqq hTT hqe hTe hee⟩
  refine ⟨recover, fun ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_isF1F2Decomposition g K W hSymm hqq hS hA
  rw [← h₁, ← h₂, (recover hab).1, (recover hab).2]
  exact hab

/-- At mass `M`, the longitudinal projection measures
`(1 + 4 M² x² / Q²) F₂ - 2 x F₁`, including the full target-mass term. -/
theorem IsF1F2Decomposition.projectedFL_eq_FLExact (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)
    (hM : g K.p K.p = M ^ 2) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    projectedFL g K W = FLExact M (K.xBj g) (K.Q2 g) F1 (structureF2 g K F2c) := by
  rw [projectedFL_apply]
  field_simp
  linear_combination Longitudinal.two_xBj_mul_apply_pTransverse g K W hSymm hqq hpq hM F1 F2c hW

/-- A parity-even conserved covariant tensor decomposes with the coefficients measured along
any admissible spectator `e`: `projectedF1 g e W` and `projectedF2Coeff g K e W`. When `p_T` is
null it vanishes, since it is then a spectator, and the rank-one coefficient is arbitrary. -/
theorem Assumptions.isF1F2Decomposition_projected (hA : Assumptions g K W)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    IsF1F2Decomposition g K W (projectedF1 g e W) (projectedF2Coeff g K e W) := by
  by_cases hTT : g (pTransverse g K) (pTransverse g K) = 0
  · have hT0 : pTransverse g K = 0 := by
      by_contra hT0
      exact (hS.definite _ hTT (by rw [hSymm.eq, pTransverse_orthogonal_q g K hqq]) hT0).ne hTT
    obtain ⟨F1, F2c, hD⟩ := exists_isF1F2Decomposition g K W hSymm hqq hS hA
    intro v u
    rw [hD v u, hD.projectedF1_eq hqe hTe (hS.definite e hTe hqe he).ne, hT0]
    simp
  · exact (hA.isF1F2Decomposition_iff hSymm hqq hTT hS hqe hTe he).2 ⟨rfl, rfl⟩

/-- For a covariant tensor, any two admissible spectators `e`, `e'` measure the same transverse
structure function. -/
theorem IsLorentzCovariant.projectedF1_eq_of_spectator (hW : IsLorentzCovariant g K W)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) {e' : V} (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0)
    (he' : e' ≠ 0) :
    projectedF1 g e' W = projectedF1 g e W := by
  have h := hW.apply_self_mul_eq_of_spectator hS hqe hTe he hqe' hTe'
  have hee := (hS.definite e hTe hqe he).ne
  have he'e' := (hS.definite e' hTe' hqe' he').ne
  rw [projectedF1_apply, projectedF1_apply]
  field_simp
  linear_combination -h

/-- For a covariant tensor, any two admissible spectators `e`, `e'` measure the same `F₂`: the
spectator enters `projectedF2Coeff` only through the transverse measurement. -/
theorem IsLorentzCovariant.projectedF2_eq_of_spectator (hW : IsLorentzCovariant g K W)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) {e' : V} (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0)
    (he' : e' ≠ 0) :
    projectedF2 g K e' W = projectedF2 g K e W := by
  rw [projectedF2_apply, projectedF2_apply, projectedF2Coeff_apply, projectedF2Coeff_apply,
    hW.projectedF1_eq_of_spectator hS hqe hTe he hqe' hTe' he']

/-- For a parity-even conserved covariant tensor at target mass `M`, the longitudinal
measurement is `(1 + 4 M² x² / Q²) F₂ - 2 x F₁` of the transverse and `F₂` measurements along
any admissible spectator `e`. -/
theorem Assumptions.projectedFL_eq_FLExact (hA : Assumptions g K W)
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)
    (hM : g K.p K.p = M ^ 2) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) :
    projectedFL g K W =
      FLExact M (K.xBj g) (K.Q2 g) (projectedF1 g e W) (projectedF2 g K e W) := by
  have hD := hA.isF1F2Decomposition_projected hSymm hqq hS hqe hTe he
  rw [hD.projectedFL_eq_FLExact hSymm hqq hpq hM hTT,
    hD.projectedF2_eq hSymm hqq hTT hqe hTe (hS.definite e hTe hqe he).ne]

/-- If `g e e ≤ 0` and `W e e ≥ 0`, the transverse projection along `e` is nonnegative.
See `IsF1F2Decomposition.projectedF1_eq` for its identification with `F₁`. -/
theorem projectedF1_nonneg (hee : g e e ≤ 0) (hpos : 0 ≤ W e e) :
    0 ≤ projectedF1 g e W := by
  rw [projectedF1_apply]
  exact div_nonneg hpos (neg_nonneg.mpr hee)

/-- At nonnegative Bjorken `x`, if `g p_T p_T ≥ 0` and `W p_T p_T ≥ 0`, the longitudinal
projection is nonnegative. See `IsF1F2Decomposition.projectedFL_eq_FLExact` for its
identification with the target-mass-exact `F_L`. -/
theorem projectedFL_nonneg (hx : 0 ≤ K.xBj g) (hTT : 0 ≤ g (pTransverse g K) (pTransverse g K))
    (hpos : 0 ≤ W (pTransverse g K) (pTransverse g K)) : 0 ≤ projectedFL g K W := by
  rw [projectedFL_apply]
  exact mul_nonneg (div_nonneg (by positivity) hTT) hpos

namespace IsF1F2Decomposition

/-- At positive Bjorken `x` with timelike `p_T`, positivity of the tensor is equivalent
to nonnegative transverse and longitudinal absorption. Both probes lie in the physical
polarisation subspace orthogonal to `q`. -/
theorem forall_apply_self_nonneg_iff_projectedF1_nonneg_and_projectedFL_nonneg
    (hW : IsF1F2Decomposition g K W F1 F2c)
    (hSymm : g.IsSymm) (hx : 0 < K.xBj g)
    (hTT : 0 < g (pTransverse g K) (pTransverse g K))
    (hspec : ∀ u : V, g K.q u = 0 → g (pTransverse g K) u = 0 → g u u ≤ 0)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (hee : g e e < 0) :
    (∀ v, 0 ≤ W v v) ↔ 0 ≤ projectedF1 g e W ∧ 0 ≤ projectedFL g K W := by
  rw [hW.projectedF1_eq hqe hTe hee.ne, projectedFL_apply,
    mul_nonneg_iff_of_pos_left (div_pos (mul_pos zero_lt_two hx) hTT)]
  exact hW.forall_apply_self_nonneg_iff_F1_nonneg_and_apply_pTransverse_nonneg
    hSymm (K.q_sq_ne_zero_of_xBj_ne_zero g hx.ne') hTT.ne' hspec hqe hTe hee

end IsF1F2Decomposition

/-! ## Projections for the three-coefficient tensor -/

/-- Dimensionless `F₃` from the mixed spectator component. The factor `p·q` converts
the coefficient of the chosen parity-odd structure `A` into the dimensionless function.
For the physical cross-section convention, `A` is half the standard volume form contraction. -/
def projectedF3 (g : Bilin V) (K : DisKinematics V) (A : Bilin V) (e e' : V) :
    Bilin V →ₗ[ℝ] ℝ :=
  (g K.p K.q / A e e') • (applyₗ e' ∘ₗ applyₗ e)

@[simp] lemma projectedF3_apply (g : Bilin V) (K : DisKinematics V) (A : Bilin V)
    (e e' : V) (W : Bilin V) :
    projectedF3 g K A e e' W = g K.p K.q * (W e e' / A e e') := by
  simp [projectedF3, div_eq_mul_inv]
  ring

variable {A : Bilin V} {e' : V} {F2 F3 : ℝ}

/-- A diagonal spectator measurement recovers `F₁` even in the presence of the alternating
term, whose self-pairing vanishes. -/
lemma projectedF1_fromF1F2F3 (hA : A.IsAlt)
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (hee : g e e ≠ 0) :
    projectedF1 g e (fromF1F2F3 g K A F1 F2 F3) = F1 := by
  rw [fromF1F2F3_def, projectedF1_apply,
    fromF1F2_add_smul_apply_self_of_spectator hA heq heT]
  field_simp

/-- The two diagonal measurements recover dimensionless `F₂`, with the alternating term
absent from both projections. -/
lemma projectedF2_fromF1F2F3 (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hpq : g K.p K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hA : A.IsAlt) (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0)
    (hee : g e e ≠ 0) :
    projectedF2 g K e (fromF1F2F3 g K A F1 F2 F3) = F2 := by
  rw [projectedF2_apply, projectedF2Coeff_apply,
    projectedF1_fromF1F2F3 hA heq heT hee, fromF1F2F3_def,
    fromF1F2_add_smul_apply_pTransverse hSymm hQ2 hA]
  field_simp
  ring

/-- The mixed spectator measurement recovers dimensionless `F₃`. Orthogonality eliminates
both even terms, while the chosen odd structure must have a nonzero component. -/
lemma projectedF3_fromF1F2F3 (hpq : g K.p K.q ≠ 0)
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (hee' : g e e' = 0)
    (hA : A e e' ≠ 0) :
    projectedF3 g K A e e' (fromF1F2F3 g K A F1 F2 F3) = F3 := by
  rw [projectedF3_apply, fromF1F2F3_def,
    fromF1F2_add_smul_apply_of_spectator A heq heT hee']
  field_simp

/-- Longitudinal absorption of the full three-coefficient tensor is the target-mass-exact
`F_L`. The alternating term makes no contribution on the longitudinal direction. -/
theorem projectedFL_fromF1F2F3 (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hpq : g K.p K.q ≠ 0) (hM : g K.p K.p = M ^ 2)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : A.IsAlt) :
    projectedFL g K (fromF1F2F3 g K A F1 F2 F3) =
      FLExact M (K.xBj g) (K.Q2 g) F1 F2 := by
  have hOdd : projectedFL g K A = 0 := by
    rw [projectedFL_apply, hA.self_eq_zero, mul_zero]
  simp only [fromF1F2F3_def, map_add, map_smul, hOdd, smul_zero, add_zero]
  rw [(fromF1F2_isDecomposition g K F1 _).projectedFL_eq_FLExact hSymm hQ2 hpq hM hTT]
  congr 1
  rw [structureF2]
  field_simp [hpq]

/-- The dimensionless structure functions of a conserved, properly covariant tensor are
obtained by the two diagonal projections and the mixed spectator projection. -/
theorem IsProperLorentzCovariant.eq_fromF1F2F3_projected (hcov : IsProperLorentzCovariant g K W)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)
    (hP : SpectatorPlane g K) (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : ParityOddAssumptions g K A)
    (hA0 : A ≠ 0) (hleft : ∀ v : V, W K.q v = 0) (hright : ∀ v : V, W v K.q = 0) :
    W = fromF1F2F3 g K A (projectedF1 g hP.e₁ W) (projectedF2 g K hP.e₁ W)
      (projectedF3 g K A hP.e₁ hP.e₂ W) := by
  rw [fromF1F2F3_def, projectedF2_apply, projectedF3_apply,
    mul_div_cancel_left₀ _ hpq, mul_div_cancel_left₀ _ hpq]
  exact hcov.eq_fromF1F2_add_div_smul hSymm hQ2 hP hsign hTT hA hA0 hleft hright

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

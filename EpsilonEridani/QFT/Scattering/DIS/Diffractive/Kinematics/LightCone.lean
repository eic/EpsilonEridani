/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Basic
/-!

# The light-cone momentum fraction lost by the target

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')`, light-cone components are taken with
respect to a light-cone basis `(n₊, n₋)` of an abstract bilinear form `g`. The target loses the
light-cone fraction `ξ = Δ⁺/P⁺` of its plus momentum (`xiLC`), where `Δ = P - P'` (`deltaLost`).
This is the argument of the boundaries `tMin` and `tMinElastic` in `t`, and is distinct from the
invariant fraction `Invariants.xi = Δ·q / P·q`.

The plus momenta split as `p_X⁺ = q⁺ + Δ⁺` (`plus_pX_eq_plus_q_add_plus_deltaLost`) and
`P⁺ = P'⁺ + Δ⁺` (`plus_p_eq_plus_pPrime_add_plus_deltaLost`).
This file relates `ξ` to the plus momenta, `1 - ξ = P'⁺/P⁺` (`one_sub_xiLC`,
`plus_pPrime_eq`), with the converse `xiLC_eq_iff`, and characterises `ξ ≠ 1` as `P'⁺ ≠ 0`
(`plus_pPrime_ne_zero_iff`). It bounds `ξ < 1` for positive plus momenta (`xiLC_lt_one`) and
`0 ≤ ξ` when the target does not gain plus momentum, `P'⁺ ≤ P⁺` with `0 < P⁺` (`xiLC_nonneg`).
It also defines the transverse momentum transfer relative to the target direction,
`Δ_T - ξ P_T` (`deltaLostRelativeTransverse`), the light-cone-basis construction
`LightConeBasis.relativeTransverse` at `Δ = P - P'` and `P`
(`deltaLostRelativeTransverse_def`), the light-cone-basis analogue of
`Lorentz.Vector.relativeTransverse`: it is `Δ_T` for a
target with no transverse momentum
(`deltaLostRelativeTransverse_eq_transverseProj_of_transverseProj_eq_zero`), and its
square is that of `Δ - ξ P` (`apply_deltaLostRelativeTransverse_self_eq_apply_sub_smul_self`).

For a longitudinal photon with `q⁺ ≤ 0 ≤ q⁻`, the diffractive system's plus momentum satisfies
`p_X⁺ (q⁻)² ≤ (Δ·q) max(q⁻, P⁻)` when `P'⁻ ≥ 0` and `t ≤ M_X²`
(`plus_pX_mul_sq_minus_q_le`). This bounds the gap in terms of the invariant fraction.

-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive
namespace Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open LinearMap.BilinForm (LightConeBasis)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

/-- The light-cone fraction `ξ = Δ⁺/P⁺` of its plus momentum lost by the target, with
`Δ = P - P'` (`deltaLost`) and plus components taken in the light-cone basis `L`. It is the
argument of the boundaries `tMin` and `tMinElastic`, and differs from the invariant fraction
`xi g K = Δ·q / P·q`. -/
def xiLC (L : LightConeBasis g) (K : DisKinematics V) : ℝ :=
  L.plus (deltaLost K) / L.plus K.p

/-- Defining expression for `xiLC`. -/
theorem xiLC_def (L : LightConeBasis g) (K : DisKinematics V) :
    xiLC L K = L.plus (deltaLost K) / L.plus K.p := (rfl)

/-- The plus momentum of the diffractive system splits as that of the photon and that lost by the
target, `p_X⁺ = q⁺ + Δ⁺`. -/
theorem plus_pX_eq_plus_q_add_plus_deltaLost (L : LightConeBasis g) (K : DisKinematics V) :
    L.plus (pX K) = L.plus K.q + L.plus (deltaLost K) := by
  rw [pX_def, map_add]

/-- The plus momentum of the target splits as that retained by the target-side system and that
lost, `P⁺ = P'⁺ + Δ⁺`. -/
theorem plus_p_eq_plus_pPrime_add_plus_deltaLost (L : LightConeBasis g) (K : DisKinematics V) :
    L.plus K.p = L.plus K.pPrime + L.plus (deltaLost K) := by
  rw [deltaLost_def, map_sub]
  ring

/-- In a light-cone basis in which the photon has no transverse momentum and has
`q⁺ ≤ 0 ≤ q⁻`, the plus momentum of the diffractive system satisfies
`p_X⁺ (q⁻)² ≤ (Δ·q) max(q⁻, P⁻)`. Here the target-side system has nonnegative minus momentum
and `t ≤ M_X²`, as in the physical region. The maximum retains the finite-energy correction
even when the incoming target's minus momentum exceeds that of the photon. -/
theorem plus_pX_mul_sq_minus_q_le (hg : g.IsSymm) (L : LightConeBasis g) (K : DisKinematics V)
    (hqT : L.transverseProj K.q = 0) (hqp : L.plus K.q ≤ 0) (hqm : 0 ≤ L.minus K.q)
    (hYm : 0 ≤ L.minus K.pPrime) (ht : tMom g K ≤ MX2 g K) :
    L.plus (pX K) * L.minus K.q ^ 2 ≤ g (deltaLost K) K.q * max (L.minus K.q) (L.minus K.p) := by
  have hD := two_mul_apply_deltaLost_q_eq_Q2_add_MX2_sub_tMom g hg K
  rw [DisKinematics.Q2, L.bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero
    hg.isRefl hqT] at hD
  have hA : 0 ≤ -(L.plus K.q * L.minus K.q) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hqp hqm)
  have hDA : 0 ≤ g (deltaLost K) K.q + L.plus K.q * L.minus K.q := by linarith
  have hΔm : L.minus (deltaLost K) ≤ L.minus K.p := by
    rw [deltaLost_def, map_sub]
    linarith
  have hprod := L.bilinForm_eq_plus_mul_minus_add hg.isRefl (deltaLost K) K.q
  rw [hqT, map_zero, add_zero] at hprod
  -- The left side is a weighted sum of q⁻ and Δ⁻, with weights summing to Δ·q.
  calc
    L.plus (pX K) * L.minus K.q ^ 2 =
        (g (deltaLost K) K.q + L.plus K.q * L.minus K.q) * L.minus K.q -
          L.plus K.q * L.minus K.q * L.minus (deltaLost K) := by
      rw [plus_pX_eq_plus_q_add_plus_deltaLost, hprod]
      ring
    _ ≤ (g (deltaLost K) K.q + L.plus K.q * L.minus K.q) *
          max (L.minus K.q) (L.minus K.p) +
          -(L.plus K.q * L.minus K.q) * max (L.minus K.q) (L.minus K.p) := by
      rw [sub_eq_add_neg, ← neg_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hDA)
        (mul_le_mul_of_nonneg_left (hΔm.trans (le_max_right _ _)) hA)
    _ = _ := by ring

/-- The plus momentum retained by the target-side system is the fraction `1 - ξ` of the
target's: `1 - ξ = P'⁺/P⁺`. -/
theorem one_sub_xiLC (L : LightConeBasis g) (K : DisKinematics V) (hp : L.plus K.p ≠ 0) :
    1 - xiLC L K = L.plus K.pPrime / L.plus K.p := by
  rw [xiLC_def, deltaLost_def, map_sub]
  field_simp
  ring

/-- The plus momentum of the target-side system in terms of the fraction lost,
`P'⁺ = (1 - ξ) P⁺`. -/
theorem plus_pPrime_eq (L : LightConeBasis g) (K : DisKinematics V) (hp : L.plus K.p ≠ 0) :
    L.plus K.pPrime = (1 - xiLC L K) * L.plus K.p := by
  rw [one_sub_xiLC L K hp, div_mul_cancel₀ _ hp]

/-- The target loses the light-cone fraction `ξ` exactly when the target-side system retains
the complementary plus momentum `P'⁺ = (1 - ξ) P⁺`. This is the introduction form for `xiLC`:
it concludes `xiLC L K = ξ` from kinematics with prescribed `P'⁺`. -/
theorem xiLC_eq_iff (L : LightConeBasis g) (K : DisKinematics V) (hp : L.plus K.p ≠ 0)
    {ξ : ℝ} : xiLC L K = ξ ↔ L.plus K.pPrime = (1 - ξ) * L.plus K.p := by
  constructor
  · intro hξ
    rw [plus_pPrime_eq L K hp, hξ]
  · intro h
    have h' : 1 - xiLC L K = 1 - ξ := by
      rw [one_sub_xiLC L K hp, h, mul_div_cancel_right₀ _ hp]
    linarith

/-- The target-side system has non-vanishing plus momentum exactly when the target does not lose
all of its plus momentum, `ξ ≠ 1`. -/
theorem plus_pPrime_ne_zero_iff (L : LightConeBasis g) (K : DisKinematics V)
    (hp : L.plus K.p ≠ 0) : L.plus K.pPrime ≠ 0 ↔ xiLC L K ≠ 1 := by
  rw [plus_pPrime_eq L K hp, mul_ne_zero_iff, sub_ne_zero, ne_comm, and_iff_left hp]

/-- With positive plus momenta, the light-cone fraction lost by the target is below one. -/
theorem xiLC_lt_one (L : LightConeBasis g) (K : DisKinematics V) (hp : 0 < L.plus K.p)
    (hp' : 0 < L.plus K.pPrime) : xiLC L K < 1 := by
  have h := one_sub_xiLC L K hp.ne'
  have : 0 < L.plus K.pPrime / L.plus K.p := div_pos hp' hp
  linarith

/-- When the target does not gain plus momentum, `P'⁺ ≤ P⁺` with `0 < P⁺`, the light-cone
fraction it loses is non-negative. -/
theorem xiLC_nonneg (L : LightConeBasis g) (K : DisKinematics V) (hp : 0 < L.plus K.p)
    (hp' : L.plus K.pPrime ≤ L.plus K.p) : 0 ≤ xiLC L K := by
  have h := one_sub_xiLC L K hp.ne'
  have : L.plus K.pPrime / L.plus K.p ≤ 1 := (div_le_one hp).mpr hp'
  linarith

/-- The transverse momentum transfer relative to the target direction, `Δ_T - ξ P_T`, where
`Δ_T` and `P_T` are the transverse parts of `Δ = P - P'` (`deltaLost`) and of `P` and
`ξ = Δ⁺/P⁺` (`xiLC`): the light-cone-basis construction `LightConeBasis.relativeTransverse`
at `Δ` and `P`, the light-cone-basis analogue of `Lorentz.Vector.relativeTransverse`. It is the
transverse part of `Δ - ξ P`
(`LightConeBasis.relativeTransverse_eq_transverseProj_sub_smul`), the component of the momentum
transfer not carried along the target's plus direction. -/
def deltaLostRelativeTransverse (L : LightConeBasis g) (K : DisKinematics V) : V :=
  L.relativeTransverse (deltaLost K) K.p

/-- Defining restatement: the relative transverse momentum transfer is
`LightConeBasis.relativeTransverse` at `Δ = P - P'` and `P`, so the general
`relativeTransverse` lemmas apply to it by rewriting. -/
theorem deltaLostRelativeTransverse_def (L : LightConeBasis g) (K : DisKinematics V) :
    deltaLostRelativeTransverse L K = L.relativeTransverse (deltaLost K) K.p :=
  (rfl)

/-- The relative transverse momentum transfer in terms of transverse parts, `Δ_T - ξ P_T`. -/
theorem deltaLostRelativeTransverse_eq_transverseProj_sub_smul_transverseProj
    (L : LightConeBasis g) (K : DisKinematics V) :
    deltaLostRelativeTransverse L K =
      L.transverseProj (deltaLost K) - xiLC L K • L.transverseProj K.p := by
  rw [deltaLostRelativeTransverse_def, L.relativeTransverse_def, xiLC_def]

/-- For a target with no transverse momentum, `P_T = 0`, the relative transverse momentum
transfer is the transverse momentum transfer `Δ_T`. -/
theorem deltaLostRelativeTransverse_eq_transverseProj_of_transverseProj_eq_zero
    (L : LightConeBasis g) (K : DisKinematics V) (h : L.transverseProj K.p = 0) :
    deltaLostRelativeTransverse L K = L.transverseProj (deltaLost K) := by
  rw [deltaLostRelativeTransverse_def,
    L.relativeTransverse_eq_transverseProj_of_transverseProj_eq_zero _ h]

/-- The square of the relative transverse momentum transfer is the square of `Δ - ξ P`, for a
reflexive form and non-vanishing plus momentum `P⁺`: at `ξ = Δ⁺/P⁺` the vector `Δ - ξ P` has no
plus component, so its square is that of its transverse part `Δ_T - ξ P_T`. This turns the
basis-free relation `tMom_eq_tMin_add` into its light-cone form. -/
theorem apply_deltaLostRelativeTransverse_self_eq_apply_sub_smul_self (hg : g.IsRefl)
    (L : LightConeBasis g) (K : DisKinematics V) (hp : L.plus K.p ≠ 0) :
    g (deltaLostRelativeTransverse L K) (deltaLostRelativeTransverse L K) =
      g (deltaLost K - xiLC L K • K.p) (deltaLost K - xiLC L K • K.p) := by
  rw [deltaLostRelativeTransverse_def, xiLC_def]
  exact L.bilinForm_relativeTransverse_self_eq_bilinForm_sub_smul_self hg (deltaLost K) K.p hp

/-- The relative transverse momentum transfer has no plus component. -/
@[simp]
theorem plus_deltaLostRelativeTransverse_eq_zero (L : LightConeBasis g) (K : DisKinematics V) :
    L.plus (deltaLostRelativeTransverse L K) = 0 := by
  rw [deltaLostRelativeTransverse_def, L.plus_relativeTransverse_eq_zero]

/-- The relative transverse momentum transfer has no minus component. -/
@[simp]
theorem minus_deltaLostRelativeTransverse_eq_zero (L : LightConeBasis g) (K : DisKinematics V) :
    L.minus (deltaLostRelativeTransverse L K) = 0 := by
  rw [deltaLostRelativeTransverse_def, L.minus_relativeTransverse_eq_zero]

/-- The relative transverse momentum transfer is a transverse vector. -/
theorem deltaLostRelativeTransverse_mem_transverse (L : LightConeBasis g) (K : DisKinematics V) :
    deltaLostRelativeTransverse L K ∈ L.transverse := by
  simp

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani

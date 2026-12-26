/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# Pairings with an isotropic vector

For a symmetric form `g` with `g p p ≠ 0` that is negative semidefinite on `p^⊥`, the pairing
`c = g q ℓ` of an isotropic vector `ℓ` with `q` is bounded in terms of `u = g p ℓ` by
`(c - g p q * u / g p p)² ≤ ((g p q)² / g p p - g q q) * (u² / g p p)`.
For a nondegenerate real form in finite dimension at least three with `g p p > 0`, this describes
the exact range of `c` at fixed `u`, including when the projection of `q` onto `p^⊥` vanishes.

The scalar inequality gives a basis-independent test for whether an isotropic vector realizes
both prescribed pairings.

## References

* `TauCeti.LinearAlgebra.BilinearForm.HodgeIndex`, specifically
  `LinearMap.BilinForm.apply_sq_le_of_apply_eq_zero` and
  `LinearMap.BilinForm.apply_eq_zero_of_apply_self_eq_zero`.
* `TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank` supplies the common
  orthogonal direction before imposing strict negativity.
-/

public section

namespace EpsilonEridani.IsotropicPairings

open LinearMap

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] (g : LinearMap.BilinForm K V) {p q : V}

/-- For a symmetric form negative semidefinite on the orthogonal complement of a vector
`p` with `g p p ≠ 0`, the squared pairing of the projections of `q` and `ℓ` is bounded
by the product of their projected squares. -/
theorem sub_apply_mul_div_sq_le (hg : g.IsSymm) (hp : g p p ≠ 0)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {ℓ : V} :
    (g q ℓ - g p q * g p ℓ / g p p) ^ 2 ≤
      ((g p q) ^ 2 / g p p - g q q) * (g p ℓ ^ 2 / g p p - g ℓ ℓ) := by
  have h := g.apply_sq_le_of_apply_eq_zero hg hneg
    (g.apply_orthogonalProjectionCompl_eq_zero hp q)
    (g.apply_orthogonalProjectionCompl_eq_zero hp ℓ)
  calc
    _ ≤ (g q q - g p q * g p q / g p p) * (g ℓ ℓ - g p ℓ * g p ℓ / g p p) := by
      simpa only [g.orthogonalProjectionCompl_pairing, hg.eq q p, hg.eq ℓ p] using h
    _ = _ := by ring

/-- In dimension greater than two, a symmetric nondegenerate form negative semidefinite on
`p^⊥`, with `g p p ≠ 0`, has a negative direction orthogonal to both `p` and `q`. -/
theorem exists_orthogonal_to_pair_apply_self_neg_of_two_lt_finrank
    (hg : g.IsSymm) (hnd : g.Nondegenerate) (hdim : 2 < Module.finrank K V)
    (hp : g p p ≠ 0) (hneg : ∀ v, g v p = 0 → g v v ≤ 0) :
    ∃ w, g p w = 0 ∧ g q w = 0 ∧ g w w < 0 := by
  obtain ⟨w, hw, hwzero⟩ :=
    TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank ![g p, g q]
      (by simpa using hdim)
  have hpw : g p w = 0 := by simpa using hwzero 0
  have hqw : g q w = 0 := by simpa using hwzero 1
  have hwp := (hg.eq _ _).trans hpw
  refine ⟨w, hpw, hqw, lt_of_le_of_ne (hneg _ hwp) ?_⟩
  intro hzero
  exact hw (hnd.1 _ (g.apply_eq_zero_of_apply_self_eq_zero hg hp hneg hwp hzero))

end OrderedField

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V) {p q : V}

/-- The projected coefficient realizes the prescribed pairing and fits within the square bound.
When `D = 0`, the bound forces `d = 0`, so the coefficient still realizes the pairing. -/
private theorem projected_coefficient_of_sq_le {d D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hbound : d ^ 2 ≤ D * b) : d / D * D = d ∧ d ^ 2 / D ≤ b := by
  refine ⟨div_mul_cancel_of_imp ?_, div_le_of_le_mul₀ hD hb (hbound.trans_eq (mul_comm _ _))⟩
  intro hzero
  exact (sq_nonpos_iff d).mp (by simpa only [hzero, zero_mul] using hbound)

/-- Given a negative direction `w` orthogonal to both `p` and `q`, the squared pairing
bound suffices for an isotropic vector with pairings `g p ℓ = u` and `g q ℓ = c` for a
symmetric form with `g p p > 0`. -/
theorem exists_isotropic_of_sq_le (hg : g.IsSymm) (hp : 0 < g p p)
    {w : V} (hpw : g p w = 0) (hqw : g q w = 0) (hww : g w w < 0) {u c : ℝ}
    (h : (c - g p q * u / g p p) ^ 2 ≤ ((g p q) ^ 2 / g p p - g q q) * (u ^ 2 / g p p)) :
    ∃ ℓ, g ℓ ℓ = 0 ∧ g p ℓ = u ∧ g q ℓ = c := by
  let D := (g p q) ^ 2 / g p p - g q q
  let d := c - g p q * u / g p p
  have hbound : d ^ 2 ≤ D * (u ^ 2 / g p p) := h
  by_cases! hD : D < 0
  · have hu : u = 0 := by
      by_contra hu
      exact (not_lt_of_ge ((sq_nonneg d).trans hbound))
        (mul_neg_of_neg_of_pos hD (div_pos (sq_pos_of_ne_zero hu) hp))
    have hc : c = 0 := by simpa [d, hu, sq_nonpos_iff] using hbound
    exact ⟨0, by simp [hu, hc]⟩
  -- Write `ℓ = (u / g p p) • p + (-(d / D)) • z + scale • w`.
  -- The first coefficient fixes `g p ℓ = u`, and the second supplies the residual `d` in `g q ℓ`.
  -- Take `scale` to be the square root of the remaining square divided by `-g w w`.
  let z := g.orthogonalProjectionCompl p q
  have hz : g z p = 0 := g.apply_orthogonalProjectionCompl_eq_zero hp.ne' q
  have hzz : g z z = -D := by
    rw [g.orthogonalProjectionCompl_pairing, hg.eq q p]
    ring
  have hwp := (hg.eq _ _).trans hpw
  obtain ⟨hcancel, hprojected_sq⟩ := projected_coefficient_of_sq_le hD (by positivity) hbound
  have hcomponent_sq : (-(d / D)) ^ 2 * -D = -(d ^ 2 / D) := by
    calc
      _ = -((d / D) * (d / D * D)) := by ring
      _ = _ := by rw [hcancel]; ring
  have hroom : 0 ≤ u ^ 2 / g p p - d ^ 2 / D := sub_nonneg.mpr hprojected_sq
  let scale := √((u ^ 2 / g p p - d ^ 2 / D) / (-g w w))
  have hscale : scale ^ 2 * (-g w w) = u ^ 2 / g p p - d ^ 2 / D :=
    (eq_div_iff (neg_pos.mpr hww).ne').1
      (Real.sq_sqrt (div_nonneg hroom (neg_pos.mpr hww).le))
  have hzp : g p z = 0 := (hg.eq _ _).trans hz
  have hzw : g z w = 0 := by
    dsimp only [z]
    rw [g.orthogonalProjectionCompl_apply]
    simp [hpw, hqw]
  have hqz : g q z = -D := by
    dsimp only [z]
    rw [g.orthogonalProjectionCompl_apply, map_sub, map_smul, smul_eq_mul, hg.eq q p]
    ring
  refine ⟨(u / g p p) • p + (-(d / D)) • z + scale • w, ?_, ?_, ?_⟩
  · simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
      hzp, hz, hpw, hwp, hzw, hg.eq w z, hzz, mul_zero, add_zero, zero_add]
    linear_combination (norm := (field_simp [hp.ne']; ring)) -hscale + hcomponent_sq
  · simp [map_add, map_smul, hzp, hpw, div_mul_cancel₀ _ hp.ne']
  · simp only [map_add, map_smul, smul_eq_mul, hqz, hqw, mul_zero, add_zero, hg.eq q p]
    rw [neg_mul_neg, hcancel]
    dsimp only [d]
    ring

/-- Let `g` be symmetric and nondegenerate in finite dimension at least three, with `g p p > 0`
and `g` negative semidefinite on `p^⊥`. An isotropic vector with pairings `g p ℓ = u`
and `g q ℓ = c` exists exactly when the squared projected pairing is at most the product of
the squared projected lengths. -/
theorem exists_isotropic_with_pairings_iff (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : 2 < Module.finrank ℝ V) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {u c : ℝ} :
    (∃ ℓ, g ℓ ℓ = 0 ∧ g p ℓ = u ∧ g q ℓ = c) ↔
      (c - g p q * u / g p p) ^ 2 ≤ ((g p q) ^ 2 / g p p - g q q) * (u ^ 2 / g p p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, rfl, rfl⟩
    simpa only [hℓ, sub_zero] using sub_apply_mul_div_sq_le g (q := q) (ℓ := ℓ) hg hp.ne' hneg
  · intro h
    obtain ⟨w, hpw, hqw, hww⟩ :=
      exists_orthogonal_to_pair_apply_self_neg_of_two_lt_finrank g (q := q) hg hnd hdim hp.ne' hneg
    exact exists_isotropic_of_sq_le g hg hp hpw hqw hww h

end EpsilonEridani.IsotropicPairings

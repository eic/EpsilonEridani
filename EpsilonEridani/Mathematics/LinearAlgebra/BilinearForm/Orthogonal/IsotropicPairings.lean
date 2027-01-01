/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.FieldTheory.IsRealClosed.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.HodgeIndexExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
import Mathlib.Algebra.Order.Field.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Pairings with an isotropic vector

For a symmetric form `g` with `g p p ≠ 0` that is negative semidefinite on `p^⊥`, the pairing
`c = g q ℓ` of an isotropic vector `ℓ` with `q` is bounded in terms of `u = g p ℓ` by
`(c - g p q * u / g p p)² ≤ ((g p q)² / g p p - g q q) * (u² / g p p)`.
For a symmetric form over a real closed field with image of rank at least three, `g p p > 0`,
and negative semidefiniteness on `p^⊥`, this inequality is necessary and sufficient for an
isotropic vector to realize both prescribed pairings. It also covers a vanishing projection of
`q` onto `p^⊥`.

## References

* `LinearMap.BilinForm.sub_apply_mul_div_sq_le` supplies the forward bound.
* `LinearMap.BilinForm.orthogonalProjectionCompl_pairing` computes the square of the projection of
  `q` onto `p^⊥`.
* `LinearMap.BilinForm.exists_orthogonal_to_pair_apply_self_neg_of_two_lt_rank` supplies the
  common negative direction.
-/

public section

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [AddCommGroup V] [Module K V] (g : LinearMap.BilinForm K V) {p q : V}

/-- Given a negative direction `w` orthogonal to both `p` and `q`, the squared pairing
bound suffices for an isotropic vector with pairings `g p ℓ = u` and `g q ℓ = c` for a
symmetric form with `g p p > 0`. -/
theorem exists_isotropic_with_pairings_of_sq_le (hg : g.IsSymm) (hp : 0 < g p p)
    {w : V} (hpw : g p w = 0) (hqw : g q w = 0) (hww : g w w < 0) {u c : K}
    (h : (c - g p q * u / g p p) ^ 2 ≤ ((g p q) ^ 2 / g p p - g q q) * (u ^ 2 / g p p)) :
    ∃ ℓ, g ℓ ℓ = 0 ∧ g p ℓ = u ∧ g q ℓ = c := by
  let D := (g p q) ^ 2 / g p p - g q q
  let d := c - g p q * u / g p p
  have hbound : d ^ 2 ≤ D * (u ^ 2 / g p p) := h
  -- Write `ℓ = (u / g p p) • p + (-(d / D)) • z + scale • w`.
  -- The first coefficient fixes `g p ℓ = u`, and the second supplies the residual `d` in `g q ℓ`.
  -- Take `scale` to be the square root of the remaining square divided by `-g w w`.
  let z := g.orthogonalProjectionCompl p q
  have hz : g z p = 0 := g.apply_orthogonalProjectionCompl_eq_zero hp.ne' q
  have hzz : g z z = -D := by
    rw [g.orthogonalProjectionCompl_pairing, hg.eq q p]
    ring
  have hwp := (hg.eq _ _).trans hpw
  have hcancel : d / D * D = d := by
    refine div_mul_cancel_of_imp fun hzero => (sq_nonpos_iff d).mp ?_
    simpa only [hzero, zero_mul] using hbound
  have hprojected_sq : d ^ 2 / D ≤ u ^ 2 / g p p := by
    rcases le_or_gt 0 D with hD | hD
    · exact div_le_of_le_mul₀ hD (by positivity) (hbound.trans_eq (mul_comm _ _))
    · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hD.le).trans (by positivity)
  have hcomponent_sq : (-(d / D)) ^ 2 * -D = -(d ^ 2 / D) := by
    calc
      _ = -((d / D) * (d / D * D)) := by ring
      _ = _ := by rw [hcancel]; ring
  have hroom : 0 ≤ u ^ 2 / g p p - d ^ 2 / D := sub_nonneg.mpr hprojected_sq
  obtain ⟨scale, hscale_sq⟩ := IsRealClosed.exists_eq_pow_of_nonneg
    (div_nonneg_of_nonpos (neg_nonpos.mpr hroom) hww.le) (n := 2) (by decide)
  have hscale : g (scale • w) (scale • w) = -(u ^ 2 / g p p - d ^ 2 / D) := by
    rw [BilinForm.smul_left, BilinForm.smul_right, ← mul_assoc, ← pow_two, ← hscale_sq,
      div_mul_cancel₀ _ hww.ne]
  have hzp : g p z = 0 := (hg.eq _ _).trans hz
  have hzw : g z w = 0 :=
    (hg.eq _ _).trans ((g.map_orthogonalProjectionCompl_of_map_eq_zero hwp q).trans
      ((hg.eq _ _).trans hqw))
  have hqz : g q z = -D :=
    (hg.eq _ _).trans ((g.map_orthogonalProjectionCompl_of_map_eq_zero hz q).symm.trans hzz)
  refine ⟨(u / g p p) • p + (-(d / D)) • z + scale • w, ?_, ?_, ?_⟩
  · rw [hg.apply_add_self, hg.apply_add_self, hscale]
    simp only [BilinForm.add_left _ _ (scale • w), BilinForm.smul_left,
      BilinForm.smul_right, hpw, hzw, hzp, hzz, mul_zero, add_zero]
    simp only [← mul_assoc, ← pow_two, hcomponent_sq]
    field_simp [hp.ne']
    ring
  · simp [map_add, map_smul, hzp, hpw, div_mul_cancel₀ _ hp.ne']
  · simp only [map_add, map_smul, smul_eq_mul, hqz, hqw, mul_zero, add_zero, hg.eq q p]
    rw [neg_mul_neg, hcancel]
    dsimp only [d]
    ring

/-- Let `g` be symmetric with image of rank at least three and `g p p > 0`
and `g` negative semidefinite on `p^⊥`. An isotropic vector with pairings `g p ℓ = u`
and `g q ℓ = c` exists exactly when the squared projected pairing is at most the product of
the squared projected lengths. -/
theorem exists_isotropic_with_pairings_iff (hg : g.IsSymm)
    (hrank : 2 < Module.rank K (LinearMap.range g)) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {u c : K} :
    (∃ ℓ, g ℓ ℓ = 0 ∧ g p ℓ = u ∧ g q ℓ = c) ↔
      (c - g p q * u / g p p) ^ 2 ≤ ((g p q) ^ 2 / g p p - g q q) * (u ^ 2 / g p p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, rfl, rfl⟩
    simpa only [hℓ, sub_zero] using sub_apply_mul_div_sq_le g (q := q) (ℓ := ℓ) hg hp.ne' hneg
  · intro h
    obtain ⟨w, hpw, hqw, hww⟩ :=
      exists_orthogonal_to_pair_apply_self_neg_of_two_lt_rank g (q := q) hg hrank hp.ne' hneg
    exact exists_isotropic_with_pairings_of_sq_le g hg hp hpw hqw hww h

end LinearMap.BilinForm

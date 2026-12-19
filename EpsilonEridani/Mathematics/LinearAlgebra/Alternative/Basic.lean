/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Theorems of the alternative with a constrained direction

Gordan's theorem says that for finitely many linear functionals `g j` on a vector space over a
linearly ordered field, either some vector `v` makes every `g j v` strictly positive, or the
`g j` satisfy a linear relation `∑ j, x j • g j = 0` with nonnegative coefficients not all zero,
and not both. This file proves the versions in which `v` is constrained:

* to a polyhedral cone `{v | ∀ i, 0 ≤ h i v}` cut out by finitely many functionals `h i`. The
  obstruction is then a relation `∑ j, x j • g j + ∑ i, z i • h i = 0` with `x, z ≥ 0` and
  `x ≠ 0`; this is Motzkin's transposition theorem for homogeneous systems.
* to a subspace `S`. The obstruction is a nonzero nonnegative combination `∑ j, x j • g j` that
  vanishes on `S`.

With `g j` the gradients of the functions that vanish at a point, a direction `v` with every
`g j v > 0` is a direction in which all of them can be moved off zero at once, and the subspace
`S` (or the cone) is the set of directions allowed at a point of the boundary of the domain. The
obstruction is then a system of Lagrange-type equations with nonnegative multipliers, the form
in which the Landau equations for a pinch of an integration contour arise.

No finiteness of the dimension of the ambient space is assumed, since only the finitely many
values `g j v` and `h i v` enter. The results are derived from Tucker's theorem
`TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos`; TauCeti also has the
unconstrained alternative with a functional in place of `v`, `TauCeti.exists_forall_dual_pos_iff`.

## Main results

* `EpsilonEridani.exists_forall_apply_nonneg_and_forall_apply_pos_iff`: the alternative for a
  direction in a polyhedral cone.
* `EpsilonEridani.exists_mem_forall_apply_pos_iff`: the alternative for a direction in a
  subspace.
* `EpsilonEridani.exists_mem_forall_inner_pos_iff`, `EpsilonEridani.exists_forall_inner_pos_iff`:
  the same in a real inner-product space, with `g j · v` the inner product, the obstruction
  being a nonzero nonnegative combination of the `g j` orthogonal to `S`, respectively equal to
  zero (Gordan's theorem).

## References

* P. Gordan, *Ueber die Auflösung linearer Gleichungen mit reellen Coefficienten*, Math. Ann. 6
  (1873) 23.
* T. S. Motzkin, *Beiträge zur Theorie der linearen Ungleichungen*, dissertation, Basel (1936).
* A. W. Tucker, *Dual systems of homogeneous linear relations*, in *Linear Inequalities and
  Related Systems*, Annals of Mathematics Studies 38 (1956).
-/

public section

namespace EpsilonEridani

open Module

variable {ι κ K W : Type*} [Fintype ι] [Fintype κ] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup W] [Module K W]

/-- **Motzkin's transposition theorem**, the theorem of alternatives for a direction in a
polyhedral cone. For finitely many linear functionals `g j` and `h i`, some vector `v` lies in the
cone `{v | ∀ i, 0 ≤ h i v}` and makes every `g j v` strictly positive exactly when every relation
`∑ j, x j • g j + ∑ i, z i • h i = 0` with nonnegative coefficients has `x = 0`. -/
theorem exists_forall_apply_nonneg_and_forall_apply_pos_iff (g : ι → Dual K W)
    (h : κ → Dual K W) :
    (∃ v : W, (∀ i, 0 ≤ h i v) ∧ ∀ j, 0 < g j v) ↔
      ∀ x : ι → K, ∀ z : κ → K, 0 ≤ x → 0 ≤ z → ∑ j, x j • g j + ∑ i, z i • h i = 0 →
        x = 0 := by
  classical
  constructor
  · rintro ⟨v, hh, hg⟩ x z hx hz hsum
    -- Evaluated at `v`, the relation is a vanishing sum of nonnegative terms.
    have hv := LinearMap.congr_fun hsum v
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.zero_apply] at hv
    have hxg : ∀ j ∈ Finset.univ, 0 ≤ x j * g j v := fun j _ => mul_nonneg (hx j) (hg j).le
    have hzh : ∀ i ∈ Finset.univ, 0 ≤ z i * h i v := fun i _ => mul_nonneg (hz i) (hh i)
    have hx0 := ((add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hxg)
      (Finset.sum_nonneg hzh)).1 hv).1
    funext j
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hxg).1 hx0 j
      (Finset.mem_univ j))).resolve_right (hg j).ne'
  · intro H
    -- Work in the range `R` of the evaluation map `v ↦ (g j v, h i v)`, which is
    -- finite-dimensional, and apply Tucker's theorem to the coordinate functionals on `R`.
    let Φ : W →ₗ[K] (ι ⊕ κ → K) := LinearMap.pi (Sum.elim g h)
    let R := LinearMap.range Φ
    let a : ι ⊕ κ → Dual K R := fun k => (LinearMap.proj k).comp R.subtype
    obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
      TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K) a
    -- The relation among the `a k`, evaluated at the image of each `v`, is a relation among the
    -- `g j` and `h i`, so its `g`-part is zero.
    have hrel : ∑ j, x (.inl j) • g j + ∑ i, x (.inr i) • h i = 0 := by
      ext v
      simpa [a, Φ, Fintype.sum_sum_type] using
        LinearMap.congr_fun hsum ⟨Φ v, LinearMap.mem_range_self Φ v⟩
    have hx0 := H (fun j => x (.inl j)) (fun i => x (.inr i)) (fun j => hx _) (fun i => hx _) hrel
    -- The functional `y` on `Dual K R` is evaluation at a point of `R`, the image of some `v`.
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 ((evalEquiv K R).symm y).property
    have hyv : ∀ k, y (a k) = Sum.elim g h k v := fun k => by
      rw [← apply_evalEquiv_symm_apply]
      simp only [a, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply, ← hv, Φ,
        LinearMap.pi_apply]
    refine ⟨v, fun i => ?_, fun j => ?_⟩
    · simpa only [hyv, Sum.elim_inr] using hy (.inr i)
    · simpa only [hyv, Sum.elim_inl, congrFun hx0 j, Pi.zero_apply, zero_add] using hpos (.inl j)

/-- The theorem of alternatives for a direction in a subspace. For finitely many linear
functionals `g j`, some vector `v ∈ S` makes every `g j v` strictly positive exactly when no
nonnegative combination `∑ j, x j • g j` with `x ≠ 0` vanishes on `S`. -/
theorem exists_mem_forall_apply_pos_iff (g : ι → Dual K W) (S : Submodule K W) :
    (∃ v ∈ S, ∀ j, 0 < g j v) ↔
      ∀ x : ι → K, 0 ≤ x → (∀ v ∈ S, (∑ j, x j • g j) v = 0) → x = 0 := by
  have H := exists_forall_apply_nonneg_and_forall_apply_pos_iff (fun j => (g j).domRestrict S)
    (isEmptyElim : Empty → Dual K S)
  simp only [IsEmpty.forall_iff, true_and, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Subtype.exists, LinearMap.domRestrict_apply, exists_prop] at H
  rw [H]
  refine forall_congr' fun x => ?_
  have hrel : (∑ j, x j • (g j).domRestrict S = 0) ↔ ∀ v ∈ S, (∑ j, x j • g j) v = 0 := by
    simp only [LinearMap.ext_iff, Subtype.forall, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply]
  rw [← hrel]
  -- The coefficients `z` of the empty family of cone constraints play no role.
  exact ⟨fun h' hx hS => h' 0 hx le_rfl hS, fun h' _ hx _ hS => h' hx hS⟩

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped InnerProductSpace

/-- The theorem of alternatives for a direction in a subspace of a real inner-product space. For
finitely many vectors `g j`, some `v ∈ S` has every `⟪g j, v⟫` strictly positive exactly when no
nonnegative combination `∑ j, x j • g j` with `x ≠ 0` is orthogonal to `S`. -/
theorem exists_mem_forall_inner_pos_iff (g : ι → E) (S : Submodule ℝ E) :
    (∃ v ∈ S, ∀ j, 0 < ⟪g j, v⟫_ℝ) ↔ ∀ x : ι → ℝ, 0 ≤ x → ∑ j, x j • g j ∈ Sᗮ → x = 0 := by
  have hsum : ∀ (x : ι → ℝ) (v : E), (∑ j, x j • innerₛₗ ℝ (g j)) v = ⟪∑ j, x j • g j, v⟫_ℝ :=
    fun x v => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply,
        innerₛₗ_apply_apply, smul_eq_mul, sum_inner, real_inner_smul_left]
  simpa only [innerₛₗ_apply_apply, hsum, ← Submodule.mem_orthogonal'] using
    exists_mem_forall_apply_pos_iff (fun j => innerₛₗ ℝ (g j)) S

/-- **Gordan's theorem** in a real inner-product space. For finitely many vectors `g j`, some `v`
has every `⟪g j, v⟫` strictly positive exactly when every relation `∑ j, x j • g j = 0` with
nonnegative coefficients has `x = 0`. -/
theorem exists_forall_inner_pos_iff (g : ι → E) :
    (∃ v, ∀ j, 0 < ⟪g j, v⟫_ℝ) ↔ ∀ x : ι → ℝ, 0 ≤ x → ∑ j, x j • g j = 0 → x = 0 := by
  simpa only [Submodule.mem_top, true_and, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] using exists_mem_forall_inner_pos_iff g ⊤

end InnerProductSpace

end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.CondNegDef
public import TauCeti.LinearAlgebra.Matrix.OfReal
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Conditionally negative definite functions with a finite limit at infinity

For an even real function `ψ` on an unbounded seminormed additive commutative group with finite
limit `C` at infinity, conditional negative definiteness is equivalent to positive definiteness
of `C - ψ`. This strengthens positivity on zero-sum coefficients to positivity on arbitrary
coefficients by adding an oppositely weighted, distant translate of the original family of points.
The mixed terms tend to zero in the quadratic form for `C - ψ`.
-/

public section

open Filter Bornology TauCeti
open scoped Topology

namespace EpsilonEridani

universe u

variable {E : Type u} [SeminormedAddCommGroup E] [NeBot (cobounded E)]

/-- An even conditionally negative definite function with a finite limit at infinity is the
difference of that limit and a positive definite function, and conversely. -/
theorem isCondNegDef_iff_isPositiveDefiniteSub_const_sub {ψ : E → ℝ} {C : ℝ}
    (heven : Function.Even ψ) (hlim : Tendsto ψ (cobounded E) (𝓝 C)) :
    IsCondNegDef ψ ↔ IsPositiveDefiniteSub (fun x => ((C - ψ x : ℝ) : ℂ)) := by
  let K : E → E → ℝ := fun x y => C - ψ (x - y)
  have hK : IsPositiveDefiniteSub (fun x => ((C - ψ x : ℝ) : ℂ)) ↔ Matrix.PosSemidef K := by
    rw [isPositiveDefiniteSub_iff_posSemidef]
    constructor
    · intro h
      have heq : Matrix.map (fun a b : E => ((C - ψ (a - b) : ℝ) : ℂ)) Complex.re = K := by
        ext x y
        exact Complex.ofReal_re _
      exact heq ▸ h.map_re
    · intro h
      have heq : Matrix.map K Complex.ofReal = fun a b => ((C - ψ (a - b) : ℝ) : ℂ) := by
        ext x y
        rfl
      exact heq ▸ h.map_ofReal
  rw [hK, posSemidef_iff_finite_sum.{0, u, 0}]
  have hzero {ι : Type} [Fintype ι] (x : ι → E) (c : ι → ℝ) (hc : ∑ i, c i = 0) :
      ∑ i, ∑ j, c i * K (x i) (x j) * c j = -(∑ i, ∑ j, c i * c j * ψ (x i - x j)) := by
    simp only [K, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hconst : ∑ i, ∑ j, c i * C * c j = 0 := by
      simp only [← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]
    rw [hconst, zero_sub]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro hn
    refine ⟨fun x y => ?_, fun {ι} _ x c => ?_⟩
    · simp only [star_trivial, K]
      rw [← neg_sub x y, heven]
    -- Apply the zero-sum inequality to the original points and their translate, with
    -- opposite weights on the latter. The two diagonal blocks are independent of the shift.
    let d : ι ⊕ ι → ℝ := Sum.elim c (-c)
    let p (z : E) : ι ⊕ ι → E := Sum.elim x (fun i => x i + z)
    have hd : ∑ a, d a = 0 := by simp [d, Fintype.sum_sum_type]
    have hnonneg (z : E) : 0 ≤ ∑ a, ∑ b, d a * K (p z a) (p z b) * d b := by
      rw [hzero (p z) d hd]
      exact neg_nonneg.mpr (hn.sum_nonpos d (p z) hd)
    have hshift (a b : ι) : Tendsto (fun z => K (x a) (x b + z)) (cobounded E) (𝓝 0) := by
      simpa [K, sub_add_eq_sub_sub] using
        ((tendsto_const_nhds (x := C)).sub (hlim.comp (tendsto_const_sub_cobounded (x a - x b))))
    have hshift' (a b : ι) : Tendsto (fun z => K (x a + z) (x b)) (cobounded E) (𝓝 0) := by
      simpa [K, add_sub_right_comm] using
        ((tendsto_const_nhds (x := C)).sub (hlim.comp (tendsto_const_add_cobounded (x a - x b))))
    -- The limit has two copies of the original kernel and zero mixed blocks.
    let L : ι ⊕ ι → ι ⊕ ι → ℝ :=
      fun a b => match a, b with
        | .inl i, .inl j => K (x i) (x j)
        | .inr i, .inr j => K (x i) (x j)
        | _, _ => 0
    have hblock (a b : ι ⊕ ι) :
        Tendsto (fun z => K (p z a) (p z b)) (cobounded E) (𝓝 (L a b)) := by
      cases a with
      | inl i =>
        cases b with
        | inl j => exact tendsto_const_nhds
        | inr j => exact hshift i j
      | inr i =>
        cases b with
        | inl j => exact hshift' i j
        | inr j => simp [p, L, K]
    have hlim' := tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ =>
        ((hblock a b).const_mul (d a)).mul_const (d b)
    have h := ge_of_tendsto hlim' (Eventually.of_forall hnonneg)
    simp [Fintype.sum_sum_type, L, d] at h
    simp only [star_trivial]
    linarith
  · rintro ⟨_, hp⟩
    rw [isCondNegDef_iff_forall_sum_nonpos]
    intro n c x hc
    have h := hp x c
    simp only [star_trivial, hzero x c hc] at h
    exact neg_nonneg.mp h

end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.ParametricForm
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Stationary
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.WeightedCycles

/-!
# First-type Landau equivalence

On a connected graph, the loop matrix is invertible at weights where the first Symanzik
polynomial evaluates to a nonzero value, so conserved external momenta have a unique routing
with vanishing weighted cycle sums. For a separating polar form,
`existsUnique_mem_momentumRoutings_and_forall_lineDeriv_along_loopRouting_eq_zero` in
`MomentumRouting.Stationary` characterizes this routing by critical-point uniqueness.
At this routing, completing
the square identifies the parameter equations with the mass-shell equations of the momentum form.
For nonnegative first-type edge weights, this gives a unique physical momentum-form solution
whenever the parametric equations hold.

For the Landau equations in both forms, see R. J. Eden, P. V. Landshoff, D. I. Olive and
J. C. Polkinghorne, *The Analytic S-Matrix*, Cambridge University Press (1966), §2.2.
-/

public section

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {T : Set β} {o : G.Orientation}
  [Fintype L] [AddCommGroup M] [Module ℝ M]

variable {Q : QuadraticForm ℝ M} {m : β → ℝ} {a : L → V(G)} {p : L → M} {x : β → ℝ}

variable [Fintype E(G)] [DecidableEq V(G)]

private theorem weighted_eval_pderiv_eq_of_weighted_sum_eq_zero (hG : G.Connected)
    (hT : G.IsSpanningForest T) {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0)
    (hs : ∑ e : E(G), x e * ((-Q) (q e) + m e ^ 2) = 0) (e : E(G)) :
    x e * eval x (pderiv e.val (symanzikF G (-Q) a p m)) =
      -eval x (symanzikU ℝ G) * (x e * (Q (q e) - m e ^ 2)) := by
  obtain ⟨_, hFd⟩ :=
    eval_symanzikF_and_eval_pderiv_eq_of_sum_smul_eq_zero hG hT hq (-Q) m x hcycle
  rw [hFd e, hs, mul_zero, zero_add, neg_apply]
  ring

private theorem isParametricLandauSolution_of_mul_sub_sq_eq_zero (hG : G.Connected)
    (hT : G.IsSpanningForest T) {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0)
    (hne : (x ∘ (Subtype.val : E(G) → β)) ≠ 0)
    (hd : ∀ e : E(G), x e * (Q (q e) - m e ^ 2) = 0) :
    IsParametricLandauSolution Q m a p x := by
  have hs : (∑ e : E(G), x e * ((-Q) (q e) + m e ^ 2)) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    calc
      x e * ((-Q) (q e) + m e ^ 2) = -(x e * (Q (q e) - m e ^ 2)) := by
        simp only [neg_apply]
        ring
      _ = 0 := by rw [hd e, neg_zero]
  exact ⟨inferInstance, hne, fun e => by
    rw [weighted_eval_pderiv_eq_of_weighted_sum_eq_zero hG hT hq hcycle hs e, hd, mul_zero]⟩

private theorem isParametricLandauSolution_iff_ne_zero_and_forall_mul_sub_sq_eq_zero
    (hG : G.Connected) (hT : G.IsSpanningForest T) (hU : eval x (symanzikU ℝ G) ≠ 0)
    {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    IsParametricLandauSolution Q m a p x ↔
      (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧
        ∀ e : E(G), x e * (Q (q e) - m e ^ 2) = 0 := by
  refine ⟨fun h => ⟨h.ne_zero, fun e => ?_⟩, fun ⟨hne, hd⟩ =>
    isParametricLandauSolution_of_mul_sub_sq_eq_zero hG hT hq hcycle hne hd⟩
  have hval := (eval_symanzikF_and_eval_pderiv_eq_of_sum_smul_eq_zero hG hT hq
    (-Q) m x hcycle).1
  have hs : (∑ e : E(G), x e * ((-Q) (q e) + m e ^ 2)) = 0 :=
    (mul_eq_zero_iff_left hU).mp (hval.symm.trans h.eval_symanzikF_eq_zero)
  have he := h.mul_eval_pderiv_eq_zero e
  rw [weighted_eval_pderiv_eq_of_weighted_sum_eq_zero hG hT hq hcycle hs e] at he
  exact (mul_eq_zero_iff_left (neg_ne_zero.mpr hU)).mp he

/-- On a connected graph with `U ≠ 0`, the parametric equations are equivalent to the
momentum equations at a supplied routing with vanishing weighted fundamental-cycle sums. -/
theorem isParametricLandauSolution_iff_isLandauSolution (hG : G.Connected)
    (hT : G.IsSpanningForest T) (hU : eval x (symanzikU ℝ G) ≠ 0)
    {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    IsParametricLandauSolution Q m a p x ↔
      IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  rw [isParametricLandauSolution_iff_ne_zero_and_forall_mul_sub_sq_eq_zero
      hG hT hU hq hcycle,
    isLandauSolution_iff_fundamentalCycleMatrix hT]
  simp only [Function.comp_apply, hq, hcycle,
    true_and, implies_true, and_true]

/-- A momentum-form Landau solution on a connected graph gives a parametric Landau
solution at the same weights. -/
theorem IsLandauSolution.isParametricLandauSolution {q : E(G) → M}
    (h : IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q)
    (hG : G.Connected) :
    IsParametricLandauSolution Q m a p x := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  exact isParametricLandauSolution_of_mul_sub_sq_eq_zero hG hT h.mem_momentumRoutings
    (h.sum_smul_fundamentalCycleMatrix_eq_zero hT) h.ne_zero h.mul_sub_sq_eq_zero

/-- **First-type Landau equivalence.** On a connected graph with conserved external momenta, a
parameter vector with `U ≠ 0` solves the parametric equations if and only if it extends to a
unique momentum-form solution with the same multipliers. This includes boundary points of the
nonnegative simplex with `U ≠ 0`. -/
theorem isParametricLandauSolution_iff_existsUnique_isLandauSolution (o : G.Orientation)
    (hG : G.Connected) (hp : ∑ l, p l = 0) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x ↔
      ∃! q, IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hconserved : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty :=
      (nonempty_momentumRoutings_iff_of_connected hG).mpr hp
    obtain ⟨q, ⟨hq, hc⟩, huniq⟩ :=
      existsUnique_mem_momentumRoutings_and_forall_sum_smul_eq_zero hT hconserved hU.isUnit
    have hsol := (isParametricLandauSolution_iff_isLandauSolution hG hT hU hq hc).mp h
    refine ⟨q, hsol, fun r hr => ?_⟩
    exact huniq r ⟨hr.mem_momentumRoutings, hr.sum_smul_fundamentalCycleMatrix_eq_zero hT⟩
  · rintro ⟨q, hq, _⟩
    exact hq.isParametricLandauSolution hG

/-- On a connected graph with conserved external momenta and nonnegative first-type edge
weights, the parametric equations hold exactly when there is a unique physical momentum-form
solution with the same weights. -/
theorem isParametricLandauSolution_iff_existsUnique_isPhysicalLandauSolution
    (o : G.Orientation) (hG : G.Connected) (hp : ∑ l, p l = 0)
    {m y : E(G) → ℝ} (hy : 0 ≤ y)
    (hU : eval (Function.extend Subtype.val y 0) (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q (Function.extend Subtype.val m 0) a p
        (Function.extend Subtype.val y 0) ↔
      ∃! q, IsPhysicalLandauSolution o Q m a p y q := by
  have hrestrict (w : E(G) → ℝ) :
      Function.extend Subtype.val w 0 ∘ (Subtype.val : E(G) → β) = w :=
    funext fun e => Subtype.val_injective.extend_apply w 0 e
  have hequiv := isParametricLandauSolution_iff_existsUnique_isLandauSolution
    (Q := Q) (m := Function.extend Subtype.val m 0) (a := a) o hG hp hU
  rw [hrestrict m, hrestrict y] at hequiv
  rw [hequiv]
  have hphysical (q : E(G) → M) :
      IsLandauSolution o Q m a p y q ↔ IsPhysicalLandauSolution o Q m a p y q :=
    ⟨fun h => ⟨h, hy⟩, fun h => h.toIsLandauSolution⟩
  simp only [hphysical]

end EpsilonEridani.QFT.PerturbationTheory.Infrared

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.Uniqueness
public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.ParametricForm
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Stationary
import Mathlib.Tactic.LinearCombination

/-!
# First-type Landau equivalence

On a connected graph, the loop matrix is invertible at weights where the first Symanzik
polynomial evaluates to a nonzero value, so conserved external momenta have a unique routing
with vanishing weighted cycle sums. For a nondegenerate momentum square, this is the unique
critical routing of the weighted quadratic in the loop momenta. At this routing, completing
the square identifies the parameter equations with the mass-shell equations of the momentum form.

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

private theorem isParametricLandauSolution_iff_onShell (hG : G.Connected)
    (hT : G.IsSpanningForest T) (hU : eval x (symanzikU ℝ G) ≠ 0)
    {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    IsParametricLandauSolution Q m a p x ↔
      (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧
        ∀ e : E(G), x e * (Q (q e) - m e ^ 2) = 0 := by
  classical
  let s := ∑ e : E(G), x e * ((-Q) (q e) + m e ^ 2)
  let U := symanzikU ℝ G
  obtain ⟨hval, hFd⟩ :=
    eval_symanzikF_and_eval_pderiv_eq_of_sum_smul_eq_zero hG hT hq (-Q) m x hcycle
  change eval x (symanzikF G (-Q) a p m) = eval x U * s at hval
  have hderiv (hs : s = 0) (e : E(G)) :
      eval x (pderiv e.val (symanzikF G (-Q) a p m)) = eval x U * (m e ^ 2 - Q (q e)) := by
    have he := hFd e
    change _ = eval x (pderiv e.val U) * s + eval x U * ((-Q) (q e) + m e ^ 2) at he
    rw [he, hs, mul_zero, zero_add, neg_apply, add_comm, ← sub_eq_add_neg]
  have hPu : eval x U ≠ 0 := hU
  rw [isParametricLandauSolution_def]
  constructor
  · rintro ⟨_, hne, hz, hd⟩
    have hs : s = 0 := (mul_eq_zero.mp (hval.symm.trans hz)).resolve_left hPu
    refine ⟨hne, fun e => ?_⟩
    have he := hd e
    rw [hderiv hs] at he
    have hz : eval x U * (x e * (Q (q e) - m e ^ 2)) = 0 := by
      linear_combination -he
    exact (mul_eq_zero.mp hz).resolve_left hPu
  · rintro ⟨hne, hd⟩
    have hs : s = 0 := by
      dsimp only [s]
      refine sum_eq_zero fun e _ => ?_
      calc
        x e * ((-Q) (q e) + m e ^ 2) = -(x e * (Q (q e) - m e ^ 2)) := by
          simp only [neg_apply]
          ring
        _ = 0 := by simp [hd e]
    refine ⟨inferInstance, hne, by rw [hval, hs, mul_zero], fun e => ?_⟩
    rw [hderiv hs]
    linear_combination -(eval x U) * hd e

/-- On a connected graph with `U ≠ 0`, the parametric equations are equivalent to the
momentum equations at a supplied routing with vanishing weighted fundamental-cycle sums. -/
theorem isParametricLandauSolution_iff_isLandauSolution (hG : G.Connected)
    (hT : G.IsSpanningForest T) (hU : eval x (symanzikU ℝ G) ≠ 0)
    {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    IsParametricLandauSolution Q m a p x ↔
      IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  rw [isParametricLandauSolution_iff_onShell hG hT hU hq hcycle,
    isLandauSolution_iff_fundamentalCycleMatrix hT]
  simp only [Function.comp_apply, hq, hcycle,
    true_and, implies_true, and_true]

/-- At weights with `U ≠ 0`, a momentum-form Landau solution on a connected graph
gives a parametric Landau solution at the same weights. -/
theorem IsLandauSolution.isParametricLandauSolution {q : E(G) → M}
    (h : IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q)
    (hG : G.Connected) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  exact (isParametricLandauSolution_iff_isLandauSolution hG hT hU h.mem_momentumRoutings
    ((isLandauSolution_iff_fundamentalCycleMatrix hT).mp h).2.2.2).mpr h

/-- **First-type Landau equivalence.** On a connected graph with conserved external momenta, a
parameter vector with `U ≠ 0` solves the parametric equations if and only if it extends to a
unique momentum-form solution with the same multipliers. This includes boundary points of the
nonnegative simplex with `U ≠ 0`. For a quadratic form with separating polar form, the routing
is the unique critical point described by
`existsUnique_mem_momentumRoutings_and_lineDeriv_loop_eq_zero`. -/
theorem isParametricLandauSolution_iff_existsUnique_isLandauSolution (hG : G.Connected)
    (hp : ∑ l, p l = 0) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x ↔
      ∃! q, IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hconserved : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty :=
      (nonempty_momentumRoutings_iff_of_connected hG).mpr hp
    obtain ⟨q, ⟨hq, hc⟩, _⟩ :=
      existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero hT hconserved hU.isUnit
    have hsol := (isParametricLandauSolution_iff_isLandauSolution hG hT hU hq hc).mp h
    exact ⟨q, hsol, fun r hr => hr.eq_of_eval_symanzikU_ne_zero hsol hU⟩
  · rintro ⟨q, hq, _⟩
    exact hq.isParametricLandauSolution hG hU

/-- Rescaling first-type Landau weights by a common nonzero factor preserves the unique
momentum-form routing. -/
theorem IsLandauSolution.smul_iff_eq_of_eval_symanzikU_ne_zero {q r : E(G) → M}
    (h : IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q)
    (hU : eval x (symanzikU ℝ G) ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    IsLandauSolution o Q (m ∘ Subtype.val) a p ((t • x) ∘ Subtype.val) r ↔ r = q := by
  have hscaled : IsLandauSolution o Q (m ∘ Subtype.val) a p ((t • x) ∘ Subtype.val) q :=
    h.smul ht
  exact ⟨fun hr => hr.eq_of_eval_symanzikU_ne_zero hscaled
    ((eval_symanzikU_smul_ne_zero_iff ht).mpr hU), fun hr => hr.symm ▸ hscaled⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.ParametricForm
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Stationary
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.WeightedCycles

/-!
# First-type Landau equivalence

On a connected graph, the loop matrix is invertible at weights where the first Symanzik
polynomial evaluates to a nonzero value, so conserved external momenta have a unique routing
with vanishing weighted cycle sums. For a separating polar form,
`existsUnique_mem_momentumRoutings_and_lineDeriv_loopRouting_eq_zero` in
`MomentumRouting.Stationary` characterizes this routing by critical-point uniqueness.
At this routing, completing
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
  obtain ⟨hq, hne, hd, hc⟩ := (isLandauSolution_iff_fundamentalCycleMatrix hT).mp h
  exact isParametricLandauSolution_of_mul_sub_sq_eq_zero hG hT hq hc hne hd

/-- **First-type Landau equivalence.** On a connected graph with conserved external momenta, a
parameter vector with `U ≠ 0` solves the parametric equations if and only if it extends to a
unique momentum-form solution with the same multipliers. This includes boundary points of the
nonnegative simplex with `U ≠ 0`. -/
theorem isParametricLandauSolution_iff_existsUnique_isLandauSolution (hG : G.Connected)
    (hp : ∑ l, p l = 0) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x ↔
      ∃! q, IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hconserved : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty :=
      (nonempty_momentumRoutings_iff_of_connected hG).mpr hp
    obtain ⟨q, ⟨hq, hc⟩, huniq⟩ :=
      existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero hT hconserved hU.isUnit
    have hsol := (isParametricLandauSolution_iff_isLandauSolution hG hT hU hq hc).mp h
    refine ⟨q, hsol, fun r hr => ?_⟩
    obtain ⟨hr, _, _, hrc⟩ := (isLandauSolution_iff_fundamentalCycleMatrix hT).mp hr
    exact huniq r ⟨hr, hrc⟩
  · rintro ⟨q, hq, _⟩
    exact hq.isParametricLandauSolution hG

/-- A nonnegative first-type momentum-form solution on a connected graph has a unique positive
rescaling on the edge simplex. Normalizing the edge weights and extending them by zero preserves
the first-type condition and the parametric equations, and the same routing solves the
momentum equations at the normalized weights. -/
theorem IsLandauSolution.existsUnique_simplex_rescaling {q : E(G) → M}
    (h : IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q)
    (hG : G.Connected) (hU : eval x (symanzikU ℝ G) ≠ 0)
    (hnonneg : ∀ e : E(G), 0 ≤ x e) :
    ∃! y : E(G) → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • (x ∘ Subtype.val)) ∧ y ∈ TauCeti.simplex E(G) ∧
      eval (Function.extend Subtype.val y 0) (symanzikU ℝ G) ≠ 0 ∧
      IsLandauSolution o Q (m ∘ Subtype.val) a p y q ∧
      IsParametricLandauSolution Q m a p (Function.extend Subtype.val y 0) := by
  classical
  have hpos : 0 < ∑ e : E(G), x e := by
    have hex : ∃ e : E(G), x e ≠ 0 := by
      by_contra! hzero
      exact h.ne_zero (funext hzero)
    obtain ⟨e, he⟩ := hex
    exact sum_pos' (fun i _ => hnonneg i) ⟨e, mem_univ _, (hnonneg e).lt_of_ne he.symm⟩
  let t := (∑ e : E(G), x e)⁻¹
  have ht : 0 < t := inv_pos.mpr hpos
  let y := t • (x ∘ (Subtype.val : E(G) → β))
  have hy : y ∈ TauCeti.simplex E(G) := by
    have hnorm : TauCeti.normalizeWeights (x ∘ (Subtype.val : E(G) → β)) = y := by
      funext e
      simp only [TauCeti.normalizeWeights_apply, y, t, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, div_eq_mul_inv, mul_comm]
    exact hnorm ▸ TauCeti.normalizeWeights_mem_simplex hnonneg hpos.ne'
  have hroute : IsLandauSolution o Q (m ∘ Subtype.val) a p y q := h.smul ht.ne'
  have hrestrict : Function.extend Subtype.val y 0 ∘ (Subtype.val : E(G) → β) = y :=
    funext fun e => Subtype.val_injective.extend_apply y 0 e
  have hext : (E(G) : Set β).EqOn (Function.extend Subtype.val y 0) (t • x) := by
    intro e he
    exact congrFun hrestrict (⟨e, he⟩ : E(G))
  have hroute' : IsLandauSolution o Q (m ∘ Subtype.val) a p
      (Function.extend Subtype.val y 0 ∘ Subtype.val) q := hrestrict.symm ▸ hroute
  refine ⟨y, ⟨⟨t, ht, rfl⟩, hy, ?_, hroute, hroute'.isParametricLandauSolution hG⟩, ?_⟩
  · rw [eval_symanzikU_congr hext]
    exact (eval_symanzikU_smul_eq_zero_iff ht.ne').not.mpr hU
  · rintro z ⟨⟨u, _, rfl⟩, hz, _, _, _⟩
    have hsum := (TauCeti.mem_simplex_iff.mp hz).2
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← mul_sum] at hsum
    have hu : u = t := by
      dsimp only [t]
      rw [← one_div]
      exact (eq_div_iff hpos.ne').mpr hsum
    exact congrArg (· • (x ∘ Subtype.val)) hu

end EpsilonEridani.QFT.PerturbationTheory.Infrared

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.WeightedCycles
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Stationary momentum routings

For a quadratic form with separating polar form, the weighted fundamental-cycle equations
express stationarity in the loop momenta. Invertibility of the loop matrix gives uniqueness
of this stationary routing.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

section LineDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Module 𝕜 M] {x : β → 𝕜}

variable {Q : QuadraticForm 𝕜 M}

/-- The first variation of the weighted momentum quadratic in a fundamental-cycle direction
pairs the weighted cycle sum with the variation via the polar form. -/
theorem hasLineDerivAt_weightedMomentumQuadratic (hT : G.IsSpanningForest T)
    (q : E(G) → M) (i : (E(G) \ T : Set β)) (v : M) :
    HasLineDerivAt 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e))
      (Q.polarBilin (∑ e, (fundamentalCycleMatrix o hT i e * x e : 𝕜) • q e) v) q
      (fun e => fundamentalCycleMatrix o hT i e • v) := by
  have hquad : (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) =
      (QuadraticMap.pi fun e : E(G) => x e • Q) := by
    funext k
    simp only [QuadraticMap.pi_apply, smul_apply, smul_eq_mul]
  have hpolar : QuadraticMap.polar (QuadraticMap.pi fun e : E(G) => x e • Q) q
        (fun e => fundamentalCycleMatrix o hT i e • v) =
        Q.polarBilin (∑ e, (fundamentalCycleMatrix o hT i e * x e : 𝕜) • q e) v := by
    rw [QuadraticMap.Ring.polar_pi]
    simp only [FunLike.coe_smul, QuadraticMap.polar_smul]
    simp only [← QuadraticMap.polarBilin_apply_apply,
      ← Int.cast_smul_eq_zsmul 𝕜, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    exact sum_congr rfl fun e _ => by ring
  rw [hquad, ← hpolar]
  exact QuadraticMap.hasLineDerivAt _ _ _

/-- For a nondegenerate momentum square, the weighted cycle equations are equivalent to
stationarity of the weighted momentum quadratic under every independent loop variation. -/
theorem forall_lineDeriv_loop_eq_zero_iff_sum_smul_eq_zero (hT : G.IsSpanningForest T)
    (hQ : Q.polarBilin.SeparatingLeft) (q : E(G) → M) :
    (∀ i : (E(G) \ T : Set β), ∀ v : M,
      lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
        (fun e => fundamentalCycleMatrix o hT i e • v) = 0) ↔
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : 𝕜) • q e = 0 := by
  simp only [(hasLineDerivAt_weightedMomentumQuadratic hT q _ _).lineDeriv]
  exact ⟨fun h i => hQ _ (h i), fun h i v => by rw [h i, map_zero, LinearMap.zero_apply]⟩

variable [Fintype L] {a : L → V(G)} {p : L → M}

/-- For a nondegenerate momentum square and weights where the first Symanzik polynomial
evaluates to a nonzero value, there is a unique routing at which
the weighted momentum quadratic has zero derivative in every loop momentum, provided the
external momenta admit a routing, equivalently they sum to zero in each connected component. -/
theorem existsUnique_mem_momentumRoutings_and_lineDeriv_loop_eq_zero (hT : G.IsSpanningForest T)
    (hQ : Q.polarBilin.SeparatingLeft)
    (hp : (momentumRoutings 𝕜 o a p : Set (E(G) → M)).Nonempty)
    (hU : eval x (symanzikU 𝕜 G) ≠ 0) :
    ∃! q : E(G) → M, q ∈ momentumRoutings 𝕜 o a p ∧
      ∀ i : (E(G) \ T : Set β), ∀ v : M,
        lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
          (fun e => fundamentalCycleMatrix o hT i e • v) = 0 := by
  simpa only [forall_lineDeriv_loop_eq_zero_iff_sum_smul_eq_zero hT hQ] using
    (existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero (o := o) hT hp hU.isUnit)

end LineDeriv

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

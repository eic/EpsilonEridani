/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.WeightedCycles
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.LineDeriv.QuadraticMapExtensions

/-!
# Stationary momentum routings

For a quadratic form with separating polar form, the weighted fundamental-cycle equations
express stationarity in the loop momenta. Invertibility of the loop matrix gives uniqueness
of this stationary routing.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

section LineDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Module 𝕜 M] {x : β → 𝕜}

variable {Q : QuadraticForm 𝕜 M}

variable [DecidableEq V(G)]

/-- For a nondegenerate momentum square, the weighted cycle equations are equivalent to
stationarity of the weighted momentum quadratic under every independent loop variation. -/
theorem forall_lineDeriv_fundamentalCycleMatrix_smul_eq_zero_iff
    (hT : G.IsSpanningForest T) (hQ : Q.polarBilin.SeparatingLeft) (y : E(G) → 𝕜) (q : E(G) → M) :
    (∀ i : (E(G) \ T : Set β), ∀ v : M,
      lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), y e * Q (k e)) q
        (fun e => fundamentalCycleMatrix o hT i e • v) = 0) ↔
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * y e : 𝕜) • q e = 0 := by
  simp only [← Int.cast_smul_eq_zsmul 𝕜,
    (hasLineDerivAt_sum_mul_smul y (fun e => (fundamentalCycleMatrix o hT _ e : 𝕜)) q _).lineDeriv]
  exact ⟨fun h i => hQ _ (h i), fun h i v => by rw [h i, map_zero, LinearMap.zero_apply]⟩

variable [Fintype L] {a : L → V(G)} {p : L → M}

/-- For a nondegenerate momentum square and weights where the first Symanzik polynomial
evaluates to a nonzero value, there is a unique routing at which
the weighted momentum quadratic has zero derivative in every loop momentum, provided the
external momenta admit a routing, equivalently they sum to zero in each connected component. -/
theorem existsUnique_mem_momentumRoutings_and_lineDeriv_fundamentalCycleMatrix_smul_eq_zero
    (hT : G.IsSpanningForest T) (hQ : Q.polarBilin.SeparatingLeft)
    (hp : (momentumRoutings 𝕜 o a p : Set (E(G) → M)).Nonempty)
    (hU : eval x (symanzikU 𝕜 G) ≠ 0) :
    ∃! q : E(G) → M, q ∈ momentumRoutings 𝕜 o a p ∧
      ∀ i : (E(G) \ T : Set β), ∀ v : M,
        lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
          (fun e => fundamentalCycleMatrix o hT i e • v) = 0 := by
  refine (existsUnique_congr fun q => and_congr_right fun _ => ?_).mpr
    (existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero (o := o) hT hp hU.isUnit)
  exact forall_lineDeriv_fundamentalCycleMatrix_smul_eq_zero_iff hT hQ (x ∘ Subtype.val) q

end LineDeriv

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.WeightedCycles
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Stationary momentum routings

For a quadratic map with separating polar form, the weighted fundamental-cycle equations
express stationarity in the loop momenta. Invertibility of the loop matrix gives uniqueness
of this stationary routing.
The derivative formula uses Mathlib's `QuadraticMap.hasLineDerivAt` and
`QuadraticMap.Ring.polar_pi` for the quadratic form on the routing space.
-/

public section

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

section LineDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Module 𝕜 M] {x : β → 𝕜}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {Q : QuadraticMap 𝕜 M P}

variable [DecidableEq V(G)] [Fintype (E(G) \ T : Set β)]

/-- In a loop-routing direction, the derivative pairs each weighted fundamental-cycle sum
with the corresponding loop variation. -/
theorem lineDeriv_along_loopRouting (hT : G.IsSpanningForest T) (y : E(G) → 𝕜)
    (q : E(G) → M) (δ : (E(G) \ T : Set β) → M) :
    lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), y e • Q (k e)) q
        (loopRouting 𝕜 M o hT δ) =
      ∑ i, Q.polarBilin (∑ e, (fundamentalCycleMatrix o hT i e * y e : 𝕜) • q e) (δ i) := by
  have hquad : (fun k : E(G) → M => ∑ e, y e • Q (k e)) =
      (QuadraticMap.pi fun e : E(G) => y e • Q) := by
    funext k
    simp only [QuadraticMap.pi_apply, smul_apply]
  rw [hquad, (QuadraticMap.hasLineDerivAt _ _ _).lineDeriv, QuadraticMap.Ring.polar_pi]
  simp only [FunLike.coe_smul, QuadraticMap.polar_smul, ← QuadraticMap.polarBilin_apply_apply]
  simpa only [loopRouting_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
    using ((fundamentalCycleMatrix o hT).map (Int.castRingHom 𝕜)).sum_smul_bilin_sum_smul
      Q.polarBilin y q δ

/-- Vanishing weighted cycle sums force stationarity in every loop-routing direction. -/
theorem lineDeriv_along_loopRouting_eq_zero_of_sum_smul_eq_zero (hT : G.IsSpanningForest T)
    {y : E(G) → 𝕜} {q : E(G) → M}
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * y e : 𝕜) • q e = 0)
    (δ : (E(G) \ T : Set β) → M) :
    lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), y e • Q (k e)) q
      (loopRouting 𝕜 M o hT δ) = 0 := by
  simp only [lineDeriv_along_loopRouting hT, hcycle, map_zero, LinearMap.zero_apply, sum_const_zero]

/-- For a separating polar form, stationarity in every loop-routing direction is equivalent
to vanishing weighted fundamental-cycle sums. -/
theorem forall_lineDeriv_along_loopRouting_eq_zero_iff
    (hT : G.IsSpanningForest T) (hQ : Q.polarBilin.SeparatingLeft) (y : E(G) → 𝕜) (q : E(G) → M) :
    (∀ δ, lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), y e • Q (k e)) q
        (loopRouting 𝕜 M o hT δ) = 0) ↔
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * y e : 𝕜) • q e = 0 := by
  classical
  refine ⟨fun h i => hQ _ fun v => ?_,
    lineDeriv_along_loopRouting_eq_zero_of_sum_smul_eq_zero hT⟩
  simpa only [lineDeriv_along_loopRouting hT, Pi.single_apply, apply_ite, map_zero,
    sum_ite_eq', mem_univ, ite_true] using h (Pi.single i v)

variable [Fintype L] {a : L → V(G)} {p : L → M}

/-- For a quadratic map with separating polar form and weights where the first Symanzik polynomial
evaluates to a nonzero value, there is a unique routing at which
the weighted momentum quadratic has zero derivative in every loop momentum, provided the
external momenta admit a routing, equivalently they sum to zero in each connected component. -/
theorem existsUnique_mem_momentumRoutings_and_forall_lineDeriv_along_loopRouting_eq_zero
    (hT : G.IsSpanningForest T) (hQ : Q.polarBilin.SeparatingLeft)
    (hp : (momentumRoutings 𝕜 o a p : Set (E(G) → M)).Nonempty)
    (hU : eval x (symanzikU 𝕜 G) ≠ 0) :
    ∃! q : E(G) → M, q ∈ momentumRoutings 𝕜 o a p ∧
      ∀ δ, lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e • Q (k e)) q
          (loopRouting 𝕜 M o hT δ) = 0 := by
  refine (existsUnique_congr fun q => and_congr_right fun _ => ?_).mpr
    (existsUnique_mem_momentumRoutings_and_forall_sum_smul_eq_zero (o := o) hT hp hU.isUnit)
  exact forall_lineDeriv_along_loopRouting_eq_zero_iff hT hQ (x ∘ Subtype.val) q

end LineDeriv

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

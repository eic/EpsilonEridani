/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Stationary

/-!
# Stationarity of momentum-form Landau solutions

The weighted cycle equations imply stationarity of the momentum quadratic under every
loop-momentum variation, including for degenerate quadratic forms.
-/

public section

open Finset Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {T : Set β} {o : G.Orientation}
  [Fintype L] [Fintype E(G)] [DecidableEq V(G)] [Fintype (E(G) \ T : Set β)]
  [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {a : L → V(G)} {p : L → M}

/-- The weighted momentum quadratic has zero line derivative in every loop-routing
direction at a momentum-form Landau solution. -/
theorem IsLandauSolution.lineDeriv_loopRouting_eq_zero {q : E(G) → M}
    {y n : E(G) → ℝ} (h : IsLandauSolution o Q n a p y q)
    (hT : G.IsSpanningForest T) (δ : (E(G) \ T : Set β) → M) :
    lineDeriv ℝ (fun k : E(G) → M => ∑ e : E(G), y e * Q (k e)) q
      (loopRouting ℝ M o hT δ) = 0 :=
  lineDeriv_loopRouting_eq_zero_of_sum_smul_eq_zero hT
    ((isLandauSolution_iff_fundamentalCycleMatrix hT).mp h).2.2.2 δ

end EpsilonEridani.QFT.PerturbationTheory.Infrared

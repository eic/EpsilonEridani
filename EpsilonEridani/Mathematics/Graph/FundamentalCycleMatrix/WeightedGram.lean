/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix.Basic
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.WeightedGram

/-!
# Weighted Gram matrices of fundamental cycles

Positive edge weights give a positive definite Gram matrix because the fundamental cycles
of a spanning forest are linearly independent.
-/

public section

open Graph

namespace EpsilonEridani

variable {α β : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}

/-- At positive edge weights, the loop matrix of the fundamental cycles of a spanning forest is
positive definite. -/
theorem posDef_weightedGram_fundamentalCycleMatrix (o : G.Orientation)
    (hT : G.IsSpanningForest T) {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    ((fundamentalCycleMatrix o hT).weightedGram x).PosDef :=
  (fundamentalCycleMatrix o hT).posDef_weightedGram
    (linearIndependent_row_map_fundamentalCycleMatrix o hT) hx

end EpsilonEridani

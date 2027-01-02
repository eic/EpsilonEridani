/-
Copyright (c) 2027 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Sets of real numbers that are intervals near a point

A set of real numbers is an interval near `τ` if its intersection with a ball around `τ` is
order-connected. Intervals and neighbourhoods of `τ` have this property.
-/

public section

namespace EpsilonEridani

open Set

/-- An interval, stated as an order-connected set, is an interval near every point. -/
theorem _root_.Set.OrdConnected.exists_ordConnected_inter_ball {T : Set ℝ}
    (hT : T.OrdConnected) (τ : ℝ) :
    ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected :=
  ⟨1, one_pos, hT.inter (Real.ball_eq_Ioo τ 1 ▸ ordConnected_Ioo)⟩

/-- A neighbourhood of `τ` is an interval near `τ`: it contains a ball around `τ`. -/
theorem exists_ordConnected_inter_ball_of_mem_nhds {T : Set ℝ} {τ : ℝ} (hT : T ∈ nhds τ) :
    ∃ δ > 0, (T ∩ Metric.ball τ δ).OrdConnected :=
  (Metric.mem_nhds_iff.1 hT).imp fun δ => And.imp_right fun h => by
    rw [inter_eq_right.2 h, Real.ball_eq_Ioo]; exact ordConnected_Ioo

end EpsilonEridani

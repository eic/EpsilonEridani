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

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {T : Set β} {o : G.Orientation}
  [Fintype L] [Fintype E(G)] [DecidableEq V(G)] [Fintype (E(G) \ T : Set β)]
  [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {a : L → V(G)} {p : L → M}

/-- The weighted momentum quadratic has zero line derivative in every loop-routing
direction at a momentum-form Landau solution. -/
theorem IsLandauSolution.lineDeriv_along_loopRouting_eq_zero {q : E(G) → M}
    {y n : E(G) → ℝ} (h : IsLandauSolution o Q n a p y q)
    (hT : G.IsSpanningForest T) (δ : (E(G) \ T : Set β) → M) :
    lineDeriv ℝ (fun k : E(G) → M => ∑ e : E(G), y e • Q (k e)) q
      (loopRouting ℝ M o hT δ) = 0 :=
  lineDeriv_along_loopRouting_eq_zero_of_sum_smul_eq_zero hT
    (h.sum_smul_fundamentalCycleMatrix_eq_zero hT) δ

/-- Where the first Symanzik polynomial is nonzero and the polar form separates points,
the routing of a Landau solution is stationary and is unique among routings that conserve
momentum at each vertex for the same orientation, external-leg attachments and external momenta. -/
theorem IsLandauSolution.mem_momentumRoutings_and_forall_lineDeriv_eq_zero_iff
    {x : β → ℝ} {m : E(G) → ℝ} {q r : E(G) → M}
    (h : IsLandauSolution o Q m a p (x ∘ Subtype.val) q)
    (hT : G.IsSpanningForest T) (hQ : Q.polarBilin.SeparatingLeft)
    (hU : eval x (symanzikU ℝ G) ≠ 0) :
    (r ∈ momentumRoutings ℝ o a p ∧
      ∀ δ, lineDeriv ℝ (fun k : E(G) → M => ∑ e : E(G), x e • Q (k e)) r
        (loopRouting ℝ M o hT δ) = 0) ↔ r = q := by
  have huniq := existsUnique_mem_momentumRoutings_and_forall_lineDeriv_along_loopRouting_eq_zero
    hT hQ
    ⟨q, h.mem_momentumRoutings⟩ hU
  constructor
  · intro hr
    exact huniq.unique hr ⟨h.mem_momentumRoutings, h.lineDeriv_along_loopRouting_eq_zero hT⟩
  · rintro rfl
    exact ⟨h.mem_momentumRoutings, h.lineDeriv_along_loopRouting_eq_zero hT⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared

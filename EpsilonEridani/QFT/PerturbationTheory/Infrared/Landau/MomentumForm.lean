/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import EpsilonEridani.Mathematics.Analysis.Convex.StdSimplex.ProbabilitySimplexExtensions

/-!
# The Landau equations of a Feynman graph in momentum form

The momentum-space integrand of a Feynman graph has the denominators `q e ^ 2 - m e ^ 2`, one for
each internal line `e`, where `q` is a momentum routing. The Landau equations ask for multipliers
`x e`, not all zero, such that

* `x e * (q e ^ 2 - m e ^ 2) = 0` for every line `e`, and
* `∑ e, c e • x e • q e = 0` for every cycle `c` of the graph.

For a nondegenerate square they state that the gradients of the vanishing denominators with respect
to the loop momenta are linearly dependent, with coefficients `x e`. A solution is *physical* if all
multipliers are nonnegative. The lines with vanishing multiplier may be off shell, and contracting
them gives the *reduced graph* of the solution.

The momenta lie in a real vector space `M`, and `Q` is the quadratic form that gives the square of a
momentum. In the application `M` is Minkowski space. No sign condition on `Q` is needed here.

## Main definitions

* `IsLandauSolution`: the Landau equations in momentum form.
* `IsPhysicalLandauSolution`: solutions with nonnegative multipliers.
* `contractedLines`: the lines with vanishing multiplier.

## Main results

* `isLandauSolution_iff_fundamentalCycleMatrix`: the loop equations need only be checked on the
  fundamental cycles of a spanning forest.
* `IsPhysicalLandauSolution.smul`: physical solutions are stable under positive rescaling of the
  multipliers.
* `IsPhysicalLandauSolution.existsUnique_simplex_rescaling`: a unique positive rescaling places
  the multipliers of a physical solution on the edge simplex.
* `isLandauSolution_reverseOn_iff`: reversing the orientation of a line negates its momentum.

## References

* L. D. Landau, *On analytic properties of vertex parts in quantum field theory*, Nucl. Phys. 13
  (1959) 181.
* R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
  Cambridge University Press (1966), §2.2.
-/

public section

open Finset Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β}

/-- The lines of a graph whose Landau multiplier vanishes. Contracting them gives the reduced graph
`G.contract (contractedLines x)` of a solution with multipliers `x`. -/
def contractedLines (x : E(G) → ℝ) : Set β :=
  Subtype.val '' {e | x e = 0}

/-- An edge label is a contracted line when it is a line of the graph with vanishing multiplier. -/
theorem mem_contractedLines_iff {x : E(G) → ℝ} {e : β} :
    e ∈ contractedLines x ↔ ∃ h : e ∈ E(G), x ⟨e, h⟩ = 0 := by
  simp [contractedLines]

@[simp]
theorem coe_mem_contractedLines {x : E(G) → ℝ} {e : E(G)} :
    e.val ∈ contractedLines x ↔ x e = 0 := by
  simp [mem_contractedLines_iff]

/-- The contracted lines are lines of the graph. -/
theorem contractedLines_subset (x : E(G) → ℝ) : contractedLines x ⊆ E(G) :=
  fun _ he => (mem_contractedLines_iff.mp he).1

/-- The contracted lines are a given set of lines exactly when the multipliers vanish on precisely
that set. -/
theorem contractedLines_eq_iff {x : E(G) → ℝ} {S : Set β} (hS : S ⊆ E(G)) :
    contractedLines x = S ↔ ∀ e : E(G), x e = 0 ↔ e.val ∈ S := by
  refine ⟨fun h e => by rw [← h, coe_mem_contractedLines], fun h => ?_⟩
  ext e
  rw [mem_contractedLines_iff]
  exact ⟨fun ⟨he, hx⟩ => (h ⟨e, he⟩).mp hx, fun he => ⟨hS he, (h ⟨e, hS he⟩).mpr he⟩⟩

/-- Rescaling the multipliers by a common nonzero factor does not change the reduced graph. -/
@[simp]
theorem contractedLines_smul {t : ℝ} (ht : t ≠ 0) (x : E(G) → ℝ) :
    contractedLines (t • x) = contractedLines x :=
  (contractedLines_eq_iff (contractedLines_subset x)).mpr fun e => by simp [ht]

/-- Some line survives in the reduced graph exactly when the multipliers are not all zero. -/
theorem contractedLines_ssubset_iff {x : E(G) → ℝ} : contractedLines x ⊂ E(G) ↔ x ≠ 0 := by
  rw [Set.ssubset_iff_subset_ne, and_iff_right (contractedLines_subset x), Ne,
    contractedLines_eq_iff subset_rfl]
  simp [funext_iff]

variable [Fintype E(G)] [DecidableEq V(G)] [AddCommGroup M] [Module ℝ M]
  [Fintype L]

/-- **The Landau equations in momentum form.** The momenta `q` of the internal lines conserve
momentum with the external momenta `p` attached at the vertices `a`, and the multipliers `x`, not
all zero, vanish on every line that is off its mass shell and satisfy the loop equation
`∑ e, c e • x e • q e = 0` for every cycle `c`. -/
structure IsLandauSolution (o : G.Orientation) (Q : QuadraticForm ℝ M) (m : E(G) → ℝ)
    (a : L → V(G)) (p : L → M) (x : E(G) → ℝ) (q : E(G) → M) : Prop where
  /-- The line momenta conserve momentum at every vertex. -/
  mem_momentumRoutings : q ∈ momentumRoutings ℝ o a p
  /-- The multipliers are not all zero. -/
  ne_zero : x ≠ 0
  /-- The multiplier of an off-shell line vanishes. -/
  mul_sub_sq_eq_zero (e : E(G)) : x e * (Q (q e) - m e ^ 2) = 0
  /-- The multiplier-weighted momenta sum to zero around every cycle. -/
  sum_smul_eq_zero (c : E(G) → ℝ) (hc : c ∈ cycleSpace ℝ o) : ∑ e, c e • x e • q e = 0

/-- A solution of the Landau equations is physical when all its multipliers are nonnegative. -/
structure IsPhysicalLandauSolution (o : G.Orientation) (Q : QuadraticForm ℝ M) (m : E(G) → ℝ)
    (a : L → V(G)) (p : L → M) (x : E(G) → ℝ) (q : E(G) → M) : Prop
    extends IsLandauSolution o Q m a p x q where
  /-- The multipliers are nonnegative. -/
  nonneg : 0 ≤ x

variable {o : G.Orientation} {Q : QuadraticForm ℝ M} {m : E(G) → ℝ} {a : L → V(G)} {p : L → M}
  {x : E(G) → ℝ} {q : E(G) → M}

/-- **The Landau equations with one loop equation for each independent loop.** The loop equations
hold for every cycle as soon as they hold for the fundamental cycles of a spanning forest. -/
theorem isLandauSolution_iff_fundamentalCycleMatrix {T : Set β} (hT : G.IsSpanningForest T) :
    IsLandauSolution o Q m a p x q ↔ q ∈ momentumRoutings ℝ o a p ∧ x ≠ 0 ∧
      (∀ e, x e * (Q (q e) - m e ^ 2) = 0) ∧
        ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0 := by
  simp only [← smul_smul, Int.cast_smul_eq_zsmul]
  rw [← forall_mem_cycleSpace_sum_smul_eq_zero_iff o hT ℝ fun e => x e • q e]
  exact ⟨fun ⟨hr, hne, hon, hloop⟩ => ⟨hr, hne, hon, hloop⟩,
    fun ⟨hr, hne, hon, hloop⟩ => ⟨hr, hne, hon, hloop⟩⟩

/-- Every line that survives in the reduced graph is on its mass shell. -/
theorem IsLandauSolution.apply_eq_sq (h : IsLandauSolution o Q m a p x q) {e : E(G)}
    (he : x e ≠ 0) : Q (q e) = m e ^ 2 :=
  sub_eq_zero.mp ((mul_eq_zero.mp (h.mul_sub_sq_eq_zero e)).resolve_left he)

/-- The multipliers of a solution can be rescaled by a common nonzero factor. -/
theorem IsLandauSolution.smul (h : IsLandauSolution o Q m a p x q) {t : ℝ} (ht : t ≠ 0) :
    IsLandauSolution o Q m a p (t • x) q where
  mem_momentumRoutings := h.mem_momentumRoutings
  ne_zero := smul_ne_zero ht h.ne_zero
  mul_sub_sq_eq_zero e := by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, h.mul_sub_sq_eq_zero, mul_zero]
  sum_smul_eq_zero c hc := by
    simp only [Pi.smul_apply, smul_assoc, smul_comm _ t, ← smul_sum, h.sum_smul_eq_zero c hc,
      smul_zero]

/-- The multipliers of a physical solution can be rescaled by a common positive factor. -/
theorem IsPhysicalLandauSolution.smul (h : IsPhysicalLandauSolution o Q m a p x q) {t : ℝ}
    (ht : 0 < t) : IsPhysicalLandauSolution o Q m a p (t • x) q where
  toIsLandauSolution := h.toIsLandauSolution.smul ht.ne'
  nonneg := smul_nonneg ht.le h.nonneg

/-- The multipliers of a physical Landau solution have a unique positive rescaling on the edge
simplex, and the same routing solves the physical Landau equations at those weights. -/
theorem IsPhysicalLandauSolution.existsUnique_simplex_rescaling
    (h : IsPhysicalLandauSolution o Q m a p x q) :
    ∃! y : E(G) → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • x) ∧ y ∈ TauCeti.simplex E(G) ∧
      IsPhysicalLandauSolution o Q m a p y q := by
  obtain ⟨hpos, hsimplex⟩ := sum_pos_and_smul_mem_simplex_iff h.nonneg h.toIsLandauSolution.ne_zero
  let t := (∑ e, x e)⁻¹
  have ht : 0 < t := inv_pos.mpr hpos
  refine ⟨t • x, ⟨⟨t, ht, rfl⟩, (hsimplex t).mpr rfl, h.smul ht⟩, ?_⟩
  rintro y ⟨⟨s, _, rfl⟩, hy, _⟩
  rw [(hsimplex s).mp hy]

/-- Reversing the orientation of the lines selected by `r` corresponds to negating their momenta.
The multipliers do not change. -/
theorem isLandauSolution_reverseOn_iff (r : E(G) → Prop) [DecidablePred r] :
    IsLandauSolution (o.reverseOn r) Q m a p x q ↔
      IsLandauSolution o Q m a p x (TauCeti.piSignChange ℝ r q) := by
  have hQ (e : E(G)) : Q (TauCeti.piSignChange ℝ r q e) = Q (q e) := by
    by_cases h : r e <;> simp [h]
  have hsum (c : E(G) → ℝ) : ∑ e, TauCeti.piSignChange ℝ r c e • x e • q e =
      ∑ e, c e • x e • TauCeti.piSignChange ℝ r q e :=
    sum_congr rfl fun e _ => by by_cases h : r e <;> simp [h]
  have hloop : (∀ c ∈ cycleSpace ℝ (o.reverseOn r), ∑ e, c e • x e • q e = 0) ↔
      ∀ c ∈ cycleSpace ℝ o, ∑ e, c e • x e • TauCeti.piSignChange ℝ r q e = 0 := by
    simp only [cycleSpace_reverseOn, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hsum]
  constructor
  · rintro ⟨hr, hne, hon, hl⟩
    exact ⟨(mem_momentumRoutings_reverseOn_iff r).mp hr, hne, by simpa only [hQ] using hon,
      hloop.mp hl⟩
  · rintro ⟨hr, hne, hon, hl⟩
    exact ⟨(mem_momentumRoutings_reverseOn_iff r).mpr hr, hne, by simpa only [hQ] using hon,
      hloop.mpr hl⟩

/-- Reversing the orientation of the lines selected by `r` corresponds to negating their momenta,
also for physical solutions. -/
theorem isPhysicalLandauSolution_reverseOn_iff (r : E(G) → Prop) [DecidablePred r] :
    IsPhysicalLandauSolution (o.reverseOn r) Q m a p x q ↔
      IsPhysicalLandauSolution o Q m a p x (TauCeti.piSignChange ℝ r q) :=
  ⟨fun h => ⟨(isLandauSolution_reverseOn_iff r).mp h.toIsLandauSolution, h.nonneg⟩,
    fun h => ⟨(isLandauSolution_reverseOn_iff r).mpr h.toIsLandauSolution, h.nonneg⟩⟩

/-- The multiplier of a line that survives in the reduced graph of a physical solution is
positive. -/
theorem IsPhysicalLandauSolution.pos (h : IsPhysicalLandauSolution o Q m a p x q) {e : E(G)}
    (he : e.val ∉ contractedLines x) : 0 < x e :=
  (h.nonneg e).lt_of_ne' fun h0 => he (coe_mem_contractedLines.mpr h0)

end EpsilonEridani.QFT.PerturbationTheory.Infrared

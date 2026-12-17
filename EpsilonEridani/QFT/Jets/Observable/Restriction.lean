/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Observable.Basic
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# Restricting an observable to the particles selected by a predicate

Hemisphere observables, and more generally observables measured in a region of phase space, are
observables `O` evaluated on the submultiset `s.filter P` of the particles of a final state `s`
that satisfy a predicate `P`. This file says when such a restriction is again safe.

Infrared safety survives every restriction (`IsInfraredSafe.comp_filter`): an added soft momentum
is either selected, and then the infrared safety of `O` applies to it, or dropped, and then the
restricted state does not change.

Collinear safety needs the selection to be made safely, in the sense that `P` is closed under
positive rescaling (`IsPosScaleClosed P`: `P p → P (c • p)` for `c > 0`), as is the sign condition
of a linear functional (`isPosScaleClosed_apply_neg`, `isPosScaleClosed_apply_nonneg`). Then the
two fragments `z • p` and `(1 - z) • p` of a collinear splitting with `0 < z < 1` are selected
exactly when `p` is, and the restricted state is itself split collinearly
(`IsCollinearSafe.comp_filter`). The endpoint fractions `z = 0` and `z = 1` produce a zero
momentum, which `P` may select even when it drops `p`. Collinear safety of `O` already ignores an
added zero momentum on a nonempty final state, so when `P 0` holds that case needs only
`O {0} = O 0`, which every infrared safe observable with values in a T1 space satisfies, so an
infrared and collinear safe observable with values in a T1 space restricts to a safe one
(`IsIRCSafe.comp_filter`).

The closure condition cannot be dropped. For the total momentum of the selected particles it is
exactly the condition for collinear safety (`isCollinearSafe_multisetSum_filter_iff`): if some `p`
is selected and some positive multiple of it is not, splitting `p` collinearly changes the selected
momentum. And restricting does not rescue an observable that is unsafe to begin with: the number
of selected particles is collinear safe only when `P` selects nothing, and infrared safe exactly
when `P` selects no momentum near zero (`isCollinearSafe_particleMultiplicity_comp_filter_iff` and
`isInfraredSafe_particleMultiplicity_comp_filter_iff`, in
`EpsilonEridani.QFT.Jets.Observable.Counterexamples`). So the same selection makes the selected
energy safe and the selected multiplicity unsafe.

## References

* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.
* M. Dasgupta and G. P. Salam, *Event shapes in e⁺e⁻ annihilation and deep inelastic
  scattering*, J. Phys. G **30** (2004) R143, §4; arXiv:hep-ph/0312283.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Filter Topology

variable {V X : Type*}

/-! ### Infrared safety -/

section Infrared

variable [Zero V] [TopologicalSpace V] [TopologicalSpace X]

/-- The restriction of an infrared safe observable to the particles selected by any predicate is
infrared safe: an added soft momentum is either selected or dropped. -/
theorem IsInfraredSafe.comp_filter {O : Multiset V → X} (hO : IsInfraredSafe O) (P : V → Prop)
    [DecidablePred P] : IsInfraredSafe fun s => O (s.filter P) := by
  refine isInfraredSafe_def.2 fun s => ?_
  have h : (fun p => O ((p ::ₘ s).filter P)) =
      fun p => if P p then O (p ::ₘ s.filter P) else O (s.filter P) := by
    ext p
    split_ifs with hp
    · rw [Multiset.filter_cons_of_pos _ hp]
    · rw [Multiset.filter_cons_of_neg _ hp]
  rw [h]
  exact (isInfraredSafe_def.1 hO _).if' tendsto_const_nhds

end Infrared

/-! ### Collinear safety -/

section Collinear

variable [AddCommGroup V] [Module ℝ V]

/-- A predicate on momenta is *closed under positive rescaling* if it selects every positive
multiple `c • p` of a momentum `p` it selects. Selecting particles by such a predicate keeps or
drops both fragments of a collinear splitting with `0 < z < 1` together with the split momentum. -/
def IsPosScaleClosed (P : V → Prop) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ p, P p → P (c • p)

theorem isPosScaleClosed_def {P : V → Prop} :
    IsPosScaleClosed P ↔ ∀ c : ℝ, 0 < c → ∀ p, P p → P (c • p) :=
  Iff.rfl

theorem IsPosScaleClosed.smul {P : V → Prop} (hP : IsPosScaleClosed P) {c : ℝ} (hc : 0 < c)
    {p : V} (hp : P p) : P (c • p) :=
  hP c hc p hp

/-- A positive multiple of a momentum is selected by a predicate closed under positive rescaling
exactly when the momentum is. -/
theorem IsPosScaleClosed.smul_iff {P : V → Prop} (hP : IsPosScaleClosed P) {c : ℝ} (hc : 0 < c)
    {p : V} : P (c • p) ↔ P p :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hP.smul (inv_pos.2 hc) h,
    hP.smul hc⟩

/-- The momenta on which a linear functional is negative are closed under positive rescaling. -/
theorem isPosScaleClosed_apply_neg (f : V →ₗ[ℝ] ℝ) : IsPosScaleClosed fun p => f p < 0 :=
  isPosScaleClosed_def.2 fun c hc p hp => by simpa using mul_neg_of_pos_of_neg hc hp

/-- The momenta on which a linear functional is nonnegative are closed under positive
rescaling. -/
theorem isPosScaleClosed_apply_nonneg (f : V →ₗ[ℝ] ℝ) : IsPosScaleClosed fun p => 0 ≤ f p :=
  isPosScaleClosed_def.2 fun c hc p hp => by simpa using mul_nonneg hc.le hp

/-- A predicate closed under positive rescaling that selects some momentum `p` selects momenta
arbitrarily close to zero: it selects the multiples `t • p` with `t > 0`, which tend to zero. -/
theorem IsPosScaleClosed.frequently_nhds_zero [TopologicalSpace V] [ContinuousSMul ℝ V]
    {P : V → Prop} (hP : IsPosScaleClosed P) {p : V} (hp : P p) : ∃ᶠ q in 𝓝 (0 : V), P q := by
  have hsoft : Tendsto (fun t : ℝ => t • p) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).smul_const p
  exact hsoft.frequently
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => hP.smul ht hp).frequently

/-- The restriction of a collinear safe observable to the particles selected by a predicate closed
under positive rescaling is collinear safe, provided the observable takes the same value on the
final state `{0}` as on the empty one whenever the predicate selects the zero momentum. -/
theorem IsCollinearSafe.comp_filter {O : Multiset V → X} (hO : IsCollinearSafe O)
    {P : V → Prop} [DecidablePred P] (hO0 : P 0 → O {0} = O 0)
    (hP : IsPosScaleClosed P) : IsCollinearSafe fun s => O (s.filter P) := by
  -- The endpoint `z = 0` adds a zero momentum, which `P` may or may not select. On a nonempty
  -- selected state collinear safety already ignores it; on the empty one `hO0` does.
  have hzero : ∀ s p, O ((0 ::ₘ p ::ₘ s).filter P) = O ((p ::ₘ s).filter P) := fun s p => by
    by_cases h0 : P 0
    · rw [Multiset.filter_cons_of_pos _ h0]
      rcases eq_or_ne ((p ::ₘ s).filter P) 0 with ht | ht
      · rw [ht, Multiset.cons_zero, hO0 h0]
      · exact hO.apply_zero_cons ht
    · rw [Multiset.filter_cons_of_neg _ h0]
  refine isCollinearSafe_def.2 fun s p z ⟨hz0, hz1⟩ => ?_
  rcases hz0.eq_or_lt with rfl | hz0
  · simpa using hzero s p
  rcases hz1.eq_or_lt with rfl | hz1
  · simpa [Multiset.cons_swap p 0] using hzero s p
  have h1 : 0 < 1 - z := sub_pos.2 hz1
  by_cases hp : P p
  · simp only [Multiset.filter_cons_of_pos _ ((hP.smul_iff hz0).2 hp),
      Multiset.filter_cons_of_pos _ ((hP.smul_iff h1).2 hp), Multiset.filter_cons_of_pos _ hp]
    exact isCollinearSafe_def.1 hO _ p z ⟨hz0.le, hz1.le⟩
  · simp only [Multiset.filter_cons_of_neg _ (mt (hP.smul_iff hz0).1 hp),
      Multiset.filter_cons_of_neg _ (mt (hP.smul_iff h1).1 hp), Multiset.filter_cons_of_neg _ hp]

/-- The total momentum of the particles of `a • p ::ₘ t` selected by `P`. -/
private theorem sum_filter_smul_cons (P : V → Prop) [DecidablePred P] (a : ℝ) (p : V)
    (t : Multiset V) :
    ((a • p ::ₘ t).filter P).sum = (if P (a • p) then a else 0) • p + (t.filter P).sum := by
  split_ifs with ha
  · rw [Multiset.filter_cons_of_pos _ ha, Multiset.sum_cons]
  · rw [Multiset.filter_cons_of_neg _ ha, zero_smul, zero_add]

/-- If the total momentum of the particles selected by `P` is collinear safe, then for
`0 < z < 1` the predicate selects `z • p` exactly when it selects the nonzero momentum `p`. -/
theorem IsCollinearSafe.filter_smul_iff_of_multisetSum {P : V → Prop} [DecidablePred P]
    (h : IsCollinearSafe fun s : Multiset V => (s.filter P).sum) {p : V} (hp : p ≠ 0) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) : P (z • p) ↔ P p := by
  -- Splitting `p` on its own: the selected multiples of `p` on the two sides agree.
  have e := isCollinearSafe_def.1 h 0 p z ⟨hz0.le, hz1.le⟩
  have e1 := sum_filter_smul_cons P 1 p 0
  rw [one_smul] at e1
  rw [sum_filter_smul_cons, sum_filter_smul_cons, e1] at e
  simp only [Multiset.filter_zero, Multiset.sum_zero, add_zero, ← add_smul] at e
  have hcoef := smul_left_injective ℝ hp e
  -- The fragment `(1 - z) • p` contributes a coefficient in `[0, 1 - z]`, so `[0, 1)`.
  have hb : 0 ≤ (if P ((1 - z) • p) then 1 - z else 0) ∧
      (if P ((1 - z) • p) then 1 - z else 0) < 1 := by
    split_ifs <;> constructor <;> linarith
  constructor
  · -- If `z • p` is selected the left side is at least `z > 0`, so `p` is selected.
    intro h1
    by_contra h3
    simp only [h1, h3, ↓reduceIte] at hcoef
    linarith [hb.1]
  · -- If `p` is selected the right side is `1`, which the second fragment alone cannot reach.
    intro h3
    by_contra h1
    simp only [h1, h3, ↓reduceIte] at hcoef
    linarith [hb.2]

/-- **Restriction to a safely selected subset.** The total momentum of the particles selected by a
predicate `P` is collinear safe exactly when `P` is closed under positive rescaling. -/
theorem isCollinearSafe_multisetSum_filter_iff {P : V → Prop} [DecidablePred P] :
    IsCollinearSafe (fun s : Multiset V => (s.filter P).sum) ↔ IsPosScaleClosed P := by
  refine ⟨fun h => ?_, fun hP => isCollinearSafe_multisetSum.comp_filter (fun _ => by simp) hP⟩
  refine isPosScaleClosed_def.2 fun c hc p hp => ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using hp
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · exact (h.filter_smul_iff_of_multisetSum hp0 hc hc1).2 hp
  · simpa using hp
  · have := h.filter_smul_iff_of_multisetSum (smul_ne_zero hc.ne' hp0) (inv_pos.2 hc)
      (inv_lt_one_of_one_lt₀ hc1)
    rw [inv_smul_smul₀ hc.ne'] at this
    exact this.1 hp

end Collinear

/-! ### Infrared and collinear safety -/

section IRC

variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [TopologicalSpace X] [T1Space X]

/-- The restriction of an infrared and collinear safe observable with values in a T1 space to the
particles selected by a predicate closed under positive rescaling is infrared and collinear
safe. -/
theorem IsIRCSafe.comp_filter {O : Multiset V → X} (hO : IsIRCSafe O) {P : V → Prop}
    [DecidablePred P] (hP : IsPosScaleClosed P) :
    IsIRCSafe fun s => O (s.filter P) :=
  ⟨hO.collinear.comp_filter (fun _ => hO.infrared.apply_zero_cons 0) hP, hO.infrared.comp_filter P⟩

end IRC

end EpsilonEridani.QFT.Jets

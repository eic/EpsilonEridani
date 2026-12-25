/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Observable.Basic

/-!
# Observables summed over pairs of particles

Several event shapes are sums over the ordered pairs of particles of a final state,
`O s = ∑_{a ∈ s} ∑_{b ∈ s} w a b`, diagonal pairs included: the numerator of the `C` parameter,
`∑ |a| |b| sin² θ_ab`, and the square `(∑ |a|)² = ∑ |a| |b|` of a scalar momentum sum are of this
form. This file gives the conditions on the pair function `w` under which such a sum is safe.

* Collinear safety follows when `w` is positively homogeneous of degree one in each argument
  separately: the two fragments `z • p`, `(1 - z) • p` of a split momentum then contribute, paired
  with any other particle and with each other, exactly what `p` does.
* Infrared safety follows when `w a b` tends to `0` as either argument, or both together, tends
  to `0`: adding a momentum `p` adds the terms `w p p`, `w p b` and `w b p`.

The single sums `∑_{a ∈ s} f a` that such observables are normalised by, such as the scalar
momentum sum `∑ |a|`, are pullbacks of the total momentum `Multiset.sum` along `f`
(`IsCollinearSafe.comp_multisetMap_of_smul`, `IsInfraredSafe.comp_multisetMap`).

## Main statements

* `multisetSum_map_multisetSum_map_eq_zero_iff_of_nonneg`: a pair sum of nonnegative weights
  vanishes exactly when every weight does.
* `isCollinearSafe_multisetSum_map_multisetSum_map`: a pair sum of a function positively
  homogeneous of degree one in each argument is collinear safe.
* `isInfraredSafe_multisetSum_map_multisetSum_map`: a pair sum of a function vanishing in the
  limit where either argument goes soft is infrared safe.

## References

* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §3.3.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Jets

open Filter Topology

variable {V X : Type*}

/-- A sum over the ordered pairs of particles of a final state vanishes when every weight
`w a b` with `a, b ∈ s` does. -/
theorem multisetSum_map_multisetSum_map_eq_zero [AddCommMonoid X] {w : V → V → X}
    {s : Multiset V} (h : ∀ a ∈ s, ∀ b ∈ s, w a b = 0) :
    (s.map fun a => (s.map (w a)).sum).sum = 0 :=
  Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun a ha =>
    Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun b hb => h a ha b hb))

/-- A sum over the ordered pairs of particles of a final state of nonnegative weights vanishes
exactly when every weight `w a b` with `a, b ∈ s` does. -/
theorem multisetSum_map_multisetSum_map_eq_zero_iff_of_nonneg [AddCommMonoid X] [PartialOrder X]
    [IsOrderedAddMonoid X] {w : V → V → X} {s : Multiset V}
    (hw : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ w a b) :
    (s.map fun a => (s.map (w a)).sum).sum = 0 ↔ ∀ a ∈ s, ∀ b ∈ s, w a b = 0 := by
  refine ⟨fun h a ha b hb => ?_, multisetSum_map_multisetSum_map_eq_zero⟩
  have hrow := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
    (Multiset.forall_mem_map_iff.2 fun c hc => Multiset.sum_nonneg
      (Multiset.forall_mem_map_iff.2 fun d hd => hw c hc d hd)) h _ (Multiset.mem_map_of_mem _ ha)
  exact Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
    (Multiset.forall_mem_map_iff.2 fun d hd => hw a ha d hd) hrow _ (Multiset.mem_map_of_mem _ hb)

/-- A sum `∑_{a ∈ s} ∑_{b ∈ s} w a b` over the ordered pairs of particles of a final state is
collinear safe when `w` is positively homogeneous of degree one in each argument,
`w (c • a) b = c • w a b` and `w a (c • b) = c • w a b` for `0 ≤ c`. -/
theorem isCollinearSafe_multisetSum_map_multisetSum_map [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X] {w : V → V → X}
    (hl : ∀ c : ℝ, 0 ≤ c → ∀ a b, w (c • a) b = c • w a b)
    (hr : ∀ c : ℝ, 0 ≤ c → ∀ a b, w a (c • b) = c • w a b) :
    IsCollinearSafe fun s : Multiset V => (s.map fun a => (s.map (w a)).sum).sum := by
  rw [isCollinearSafe_def]
  intro s p z hz
  -- Each inner sum, and then the outer sum, is a sum of a positively homogeneous function.
  have key (f : V → X) (hf : ∀ c : ℝ, 0 ≤ c → ∀ a, f (c • a) = c • f a) :
      ((z • p ::ₘ (1 - z) • p ::ₘ s).map f).sum = ((p ::ₘ s).map f).sum :=
    isCollinearSafe_def.1 (isCollinearSafe_multisetSum.comp_multisetMap_of_smul hf) s p z hz
  rw [Multiset.map_congr rfl fun a _ => key (w a) fun c hc b => hr c hc a b]
  refine key _ fun c hc a => ?_
  simp only [hl c hc a, Multiset.smul_sum, Multiset.map_map, Function.comp_def]

/-- A sum `∑_{a ∈ s} ∑_{b ∈ s} w a b` over the ordered pairs of particles of a final state is
infrared safe when `w p p`, `w p b` and `w a p` tend to `0` as `p` tends to `0`, for every fixed
`a` and `b`. -/
theorem isInfraredSafe_multisetSum_map_multisetSum_map [Zero V] [TopologicalSpace V]
    [AddCommMonoid X] [TopologicalSpace X] [ContinuousAdd X] {w : V → V → X}
    (hdiag : Tendsto (fun p => w p p) (𝓝 0) (𝓝 0))
    (hl : ∀ b, Tendsto (fun p => w p b) (𝓝 0) (𝓝 0))
    (hr : ∀ a, Tendsto (fun p => w a p) (𝓝 0) (𝓝 0)) :
    IsInfraredSafe fun s : Multiset V => (s.map fun a => (s.map (w a)).sum).sum := by
  rw [isInfraredSafe_def]
  intro s
  -- Adding `p` adds the terms `w p p`, `w p b` and `w a p` for `a`, `b` in `s`.
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_map_add]
  have h₁ := tendsto_multiset_sum s fun b _ => hl b
  have h₂ := tendsto_multiset_sum s fun a _ => hr a
  simpa using (hdiag.add h₁).add (h₂.add_const (s.map fun a => (s.map (w a)).sum).sum)

end Jets
end QFT
end EpsilonEridani

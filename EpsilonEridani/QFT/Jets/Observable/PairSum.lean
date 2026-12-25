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
momentum sum `∑ |a|`, are covered by the same two arguments with one argument fewer.

## Main statements

* `isCollinearSafe_multisetSum_map_of_smul`, `isInfraredSafe_multisetSum_map_of_tendsto`: a sum
  over the particles of a positively homogeneous function is collinear safe, and of a function
  vanishing in the soft limit is infrared safe.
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

/-- A sum `∑_{a ∈ s} f a` over the particles of a final state is collinear safe when `f` is
positively homogeneous of degree one, `f (c • a) = c • f a` for `0 ≤ c`: the two fragments of a
split momentum contribute exactly what it does. Unlike `isCollinearSafe_multisetSum_map`, `f` need
not be additive. -/
theorem isCollinearSafe_multisetSum_map_of_smul [AddCommGroup V] [Module ℝ V] [AddCommMonoid X]
    [Module ℝ X] {f : V → X} (hf : ∀ c : ℝ, 0 ≤ c → ∀ a, f (c • a) = c • f a) :
    IsCollinearSafe fun s : Multiset V => (s.map f).sum := by
  rw [isCollinearSafe_def]
  intro s p z hz
  simp only [Multiset.map_cons, Multiset.sum_cons, hf z hz.1, hf (1 - z) (sub_nonneg.2 hz.2),
    ← add_assoc, smul_add_one_sub_smul]

/-- A sum `∑_{a ∈ s} f a` over the particles of a final state is infrared safe when `f p` tends to
`0` as `p` tends to `0`. Unlike `isInfraredSafe_multisetSum_map`, `f` need not be additive. -/
theorem isInfraredSafe_multisetSum_map_of_tendsto [Zero V] [TopologicalSpace V] [AddCommMonoid X]
    [TopologicalSpace X] [ContinuousAdd X] {f : V → X} (hf : Tendsto f (𝓝 0) (𝓝 0)) :
    IsInfraredSafe fun s : Multiset V => (s.map f).sum := by
  rw [isInfraredSafe_def]
  intro s
  simp only [Multiset.map_cons, Multiset.sum_cons]
  simpa using hf.add_const (s.map f).sum

/-- A sum `∑_{a ∈ s} ∑_{b ∈ s} w a b` over the ordered pairs of particles of a final state is
collinear safe when `w` is positively homogeneous of degree one in each argument,
`w (c • a) b = c • w a b` and `w a (c • b) = c • w a b` for `0 ≤ c`. -/
theorem isCollinearSafe_multisetSum_map_multisetSum_map [AddCommGroup V] [Module ℝ V]
    [AddCommMonoid X] [Module ℝ X] {w : V → V → X}
    (hl : ∀ c : ℝ, 0 ≤ c → ∀ a b, w (c • a) b = c • w a b)
    (hr : ∀ c : ℝ, 0 ≤ c → ∀ a b, w a (c • b) = c • w a b) :
    IsCollinearSafe fun s : Multiset V => (s.map fun a => (s.map (w a)).sum).sum := by
  rw [isCollinearSafe_def]
  intro s p z hz
  -- Each inner sum, and then the outer sum, is a sum of a positively homogeneous function.
  have key (f : V → X) (hf : ∀ c : ℝ, 0 ≤ c → ∀ a, f (c • a) = c • f a) :=
    isCollinearSafe_def.1 (isCollinearSafe_multisetSum_map_of_smul hf) s p z hz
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

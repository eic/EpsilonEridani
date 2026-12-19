/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Lattice.Continuation.SlitDomain

/-!
# No uniform stability of the continuation from Euclidean data

For `d ≥ 1`, two functions holomorphic on the slit domain that agree at the continuation of every
nonzero Euclidean separation agree everywhere on it (`eqOn_slitDomain_of_eq_continuation`), so
Euclidean data determine the continuation. This file proves that they do not determine it *stably*,
uniformly up to the boundary: any estimate of the continued function at a point `z` in terms of its
size on Euclidean data bounded away from the origin (for instance on any compact subset of the
Euclidean section inside the domain) degrades without bound as `z` approaches the frontier of the
domain, in particular as it approaches a null separation.

The estimates considered are of Hölder type. Data on a set `K` of Euclidean separations *control
the continuation at `z` with constant `C` and exponent `α`*, `HasStabilityEstimate K z C α`, if
every function `f` holomorphic on `slitDomain d` with `‖f‖ ≤ 1` there satisfies

  `‖f z‖ ≤ C ε^α`  whenever  `‖f (continuation x)‖ ≤ ε` for all `x ∈ K`.

The a priori bound `‖f‖ ≤ 1` on the whole domain is the normalisation under which such estimates
are posed (John). The test functions are `f_s(z) = exp(-s √(-z·z))`, `s ≥ 0`, built from the
invariant length `invariantLength z = √(-z·z)`. They are bounded by one on the slit domain, equal
`e^{-s ‖x‖}` at the continuation of a Euclidean separation `x`, and have modulus
`e^{-s Re √(-z·z)}` at `z`. On separations of length at least `r` the data are at most `e^{-s r}`,
so an estimate with exponent `α` bounds the value at `z` by `C e^{-s α r}`. The value at `z` decays
only like `e^{-s Re √(-z·z)}`, more slowly than that when `Re √(-z·z) < α r`, so no constant
serves as `s` grows; and `Re √(-z·z)` tends to `0` as `z` approaches the frontier of the slit
domain.

## Main results

* `HasStabilityEstimate.exp_mul_le`: **a lower bound on the constant.** If data on separations of
  length at least `r` control the continuation at `z` with constant `C` and exponent `α`, then
  `e^{s (α r - Re √(-z·z))} ≤ C` for every `s ≥ 0`.
* `HasStabilityEstimate.mul_le_re_invariantLength`: hence the exponent is bounded by
  `α r ≤ Re √(-z·z)`. At a real Minkowski separation `v` this reads `α r ≤ √(-v·v)`
  (`HasStabilityEstimate.mul_le_sqrt_neg_minkowskiProduct_self`), where `√(-v·v)` is the proper
  length of `v` if `v` is spacelike and `0` otherwise: the admissible exponent is at most the proper
  length of `v` over the shortest sampled Euclidean separation, tends to `0` at the light cone, and
  `α r ≤ 0` at a timelike `v`.
* `eventually_not_hasStabilityEstimate_of_mem_frontier`: **no uniform stability.** For data on
  separations of length at least `r`, a fixed exponent `α` with `α r > 0`, and any constant, the
  estimate fails at every point of the slit domain close enough to a given frontier point, in
  particular close enough to a light-like separation
  (`eventually_not_hasStabilityEstimate_of_lightLike`).
* `hasStabilityEstimate_continuation`: the estimate is not vacuous: at the continuation of a
  sampled separation it holds with `C = 1` and `α = 1`.

That, for `d ≥ 1`, some estimate with a positive exponent does hold at each interior point when
`K` contains a nonempty open subset of the Euclidean section (so that Euclidean data on `K`
determine the continuation), by a two-constants argument, is not proved here; the content of this
file is the negative statement.

## References

* F. John, *Continuous dependence on data for solutions of partial differential equations with
  a prescribed bound*, Comm. Pure Appl. Math. 13 (1960) 551.
* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer 1996.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Lattice
namespace Continuation

open Complex Filter Lorentz Lorentz.Vector Set Topology

variable {d : ℕ}

/-- Euclidean data on a set `K` of separations *control the continuation at `z` with constant `C`
and exponent `α`*: every function `f` holomorphic on the slit domain and bounded by one there is
bounded by `C ε^α` at `z` as soon as it is bounded by `ε > 0` at the continuation of every
separation in `K`. This is a Hölder-type stability estimate for the continuation; it is meant for
`z` in the slit domain and `K` away from the origin, the only points at which a function
holomorphic on the slit domain is constrained. -/
def HasStabilityEstimate (K : Set (EuclideanSeparation d)) (z : ComplexSeparation d) (C α : ℝ) :
    Prop :=
  ∀ f : ComplexSeparation d → ℂ, AnalyticOnNhd ℂ f (slitDomain d) →
    (∀ w ∈ slitDomain d, ‖f w‖ ≤ 1) → ∀ ε : ℝ, 0 < ε →
      (∀ x ∈ K, ‖f (continuation x)‖ ≤ ε) → ‖f z‖ ≤ C * ε ^ α

variable {K K' : Set (EuclideanSeparation d)} {z : ComplexSeparation d} {C C' α r : ℝ}

/-- A stability estimate unfolded. -/
theorem hasStabilityEstimate_iff : HasStabilityEstimate K z C α ↔
    ∀ f : ComplexSeparation d → ℂ, AnalyticOnNhd ℂ f (slitDomain d) →
      (∀ w ∈ slitDomain d, ‖f w‖ ≤ 1) → ∀ ε : ℝ, 0 < ε →
        (∀ x ∈ K, ‖f (continuation x)‖ ≤ ε) → ‖f z‖ ≤ C * ε ^ α :=
  Iff.rfl

/-- At the continuation of a sampled separation, the data control the continuation with constant
`1` and exponent `1`: the value there is one of the data. -/
theorem hasStabilityEstimate_continuation {x : EuclideanSeparation d} (hx : x ∈ K) :
    HasStabilityEstimate K (continuation x) 1 1 := fun _ _ _ ε _ hK => by
  simpa using hK x hx

/-- A stability estimate persists when more data are sampled and the constant is enlarged. -/
theorem HasStabilityEstimate.mono (h : HasStabilityEstimate K z C α) (hK : K ⊆ K')
    (hC : C ≤ C') : HasStabilityEstimate K' z C' α := fun f hf hf₁ ε hε hfK =>
  (h f hf hf₁ ε hε fun x hx => hfK x (hK hx)).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hε.le α))

/-- The test function `exp(-s √(-z·z))` is holomorphic on the slit domain. -/
private theorem analyticOnNhd_exp_neg_mul_invariantLength (s : ℝ) :
    AnalyticOnNhd ℂ (fun z : ComplexSeparation d => exp (-(s * invariantLength z)))
      (slitDomain d) := fun w hw =>
  (analyticAt_const.mul (analyticOnNhd_invariantLength w hw)).neg.cexp'

/-- The test function `exp(-s √(-z·z))` has modulus `e^{-s Re √(-z·z)}`. -/
private theorem norm_exp_neg_mul_invariantLength (s : ℝ) (z : ComplexSeparation d) :
    ‖exp (-(s * invariantLength z))‖ = Real.exp (-(s * (invariantLength z).re)) := by
  simp [Complex.norm_exp]

/-- **No uniform stability: a lower bound on the constant.** If Euclidean data on separations of
length at least `r` control the continuation at `z` with constant `C` and exponent `α`, then
`e^{s (α r - Re √(-z·z))} ≤ C` for every `s ≥ 0`. In particular `1 ≤ C`, and for `α r` above
`Re √(-z·z)` no constant serves. -/
theorem HasStabilityEstimate.exp_mul_le (h : HasStabilityEstimate K z C α)
    (hK : ∀ x ∈ K, r ≤ ‖x‖) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (s * (α * r - (invariantLength z).re)) ≤ C := by
  have hf₁ : ∀ w ∈ slitDomain d, ‖exp (-(s * invariantLength w))‖ ≤ 1 := fun w _ => by
    rw [norm_exp_neg_mul_invariantLength, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hs (re_invariantLength_nonneg w)
  have hdata : ∀ x ∈ K, ‖exp (-(s * invariantLength (continuation x)))‖ ≤ Real.exp (-(s * r)) :=
    fun x hx => by
      rw [norm_exp_neg_mul_invariantLength, invariantLength_continuation, ofReal_re,
        Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hK x hx) hs
  have hz := h _ (analyticOnNhd_exp_neg_mul_invariantLength s) hf₁ _ (Real.exp_pos _) hdata
  rw [norm_exp_neg_mul_invariantLength, ← Real.exp_mul] at hz
  -- The test function `exp(-s √(-z·z))` is bounded by `e^{-s r}` on the data, so
  -- `e^{s (α r - σ)} e^{-s r α} = e^{-s σ} ≤ C e^{-s r α}`, with `σ = Re √(-z·z)`.
  have hsplit : Real.exp (s * (α * r - (invariantLength z).re)) * Real.exp (-(s * r) * α) =
      Real.exp (-(s * (invariantLength z).re)) := by
    rw [← Real.exp_add]
    ring_nf
  exact le_of_mul_le_mul_right (hsplit.trans_le hz) (Real.exp_pos _)

/-- **The admissible exponent is bounded by the invariant length.** If Euclidean data on
separations of length at least `r` control the continuation at `z` with exponent `α`, then
`α r ≤ Re √(-z·z)`. -/
theorem HasStabilityEstimate.mul_le_re_invariantLength (h : HasStabilityEstimate K z C α)
    (hK : ∀ x ∈ K, r ≤ ‖x‖) : α * r ≤ (invariantLength z).re := by
  by_contra! hlt
  have hδ : 0 < α * r - (invariantLength z).re := sub_pos.2 hlt
  have hC := h.exp_mul_le hK (s := (|C| + 1) / (α * r - (invariantLength z).re))
    (div_nonneg (by positivity) hδ.le)
  rw [div_mul_cancel₀ _ hδ.ne'] at hC
  linarith [Real.add_one_le_exp (|C| + 1), le_abs_self C]

/-- **The admissible exponent at a Minkowski separation.** If Euclidean data on separations of
length at least `r` control the continuation at a real Minkowski separation `v` with exponent
`α`, then `α r ≤ √(-v·v)`. Here `√(-v·v)` is the proper length of `v` if `v` is spacelike, which
tends to `0` at the light cone, and `0` otherwise. -/
theorem HasStabilityEstimate.mul_le_sqrt_neg_minkowskiProduct_self {v : Vector d}
    (h : HasStabilityEstimate K (ofMinkowski v) C α) (hK : ∀ x ∈ K, r ≤ ‖x‖) :
    α * r ≤ √(-⟪v, v⟫ₘ) :=
  re_invariantLength_ofMinkowski v ▸ h.mul_le_re_invariantLength hK

/-- **No uniform stability near the boundary.** Fix Euclidean data on separations of length at
least `r`, an exponent `α` with `α r > 0` (for instance `r > 0` and `α > 0`) and a constant `C`.
Then at every point close enough to a
frontier point of the slit domain the data do not control the continuation with constant `C` and
exponent `α`. -/
theorem eventually_not_hasStabilityEstimate_of_mem_frontier {z₀ : ComplexSeparation d}
    (hz₀ : z₀ ∈ frontier (slitDomain d)) (hK : ∀ x ∈ K, r ≤ ‖x‖) (hαr : 0 < α * r) (C : ℝ) :
    ∀ᶠ z in 𝓝 z₀, ¬HasStabilityEstimate K z C α := by
  filter_upwards [(tendsto_re_invariantLength_of_mem_frontier hz₀).eventually
    (Iio_mem_nhds hαr)] with z hz h
  exact (h.mul_le_re_invariantLength hK).not_gt hz

/-- **No uniform stability near a null separation.** Fix Euclidean data on separations of length
at least `r`, an exponent `α` with `α r > 0` and a constant `C`. Then at every point close
enough to a light-like separation the data do not control the continuation with constant `C` and
exponent `α`. -/
theorem eventually_not_hasStabilityEstimate_of_lightLike {v : Vector d}
    (hv : causalCharacter v = .lightLike) (hK : ∀ x ∈ K, r ≤ ‖x‖) (hαr : 0 < α * r) (C : ℝ) :
    ∀ᶠ z in 𝓝 (ofMinkowski v), ¬HasStabilityEstimate K z C α :=
  eventually_not_hasStabilityEstimate_of_mem_frontier
    (ofMinkowski_mem_frontier_slitDomain_iff.2 (by simp [hv])) hK hαr C

end Continuation
end Lattice
end QFT
end EpsilonEridani

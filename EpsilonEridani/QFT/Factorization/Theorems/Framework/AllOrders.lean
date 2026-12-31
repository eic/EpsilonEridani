/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.PowerSuppressed

/-!
# Agreement to all perturbative orders up to power corrections

A factorisation theorem compares two series in the renormalised coupling, the perturbative
observable and its factorised expression, order by order and at fixed kinematics, for a large hard
scale. `ApproximatesToAllOrders s F G Λ p` states that the coefficients `F n a Q` and `G n a Q` of
the two series differ, for each order `n` and each kinematic point `a` in `s`, by a remainder
suppressed by the power `p` of the hadronic scale `Λ` over the hard scale `Q`. The kinematic point
is a momentum fraction for one collinear direction and a pair of momentum fractions for two, so the
factorisation statements `FactorizesToAllOrders` and `DoubleFactorizesToAllOrders` are both
instances. The facts that do not involve the factorised expression are proved here.

## Main definitions

* `ApproximatesToAllOrders s F G Λ p`: agreement of `F` and `G` at each order and each point of
  `s`, up to a remainder suppressed by the power `p`.

## Main results

* `ApproximatesToAllOrders.mono_power`, `approximatesToAllOrders_scale_iff`: the statement weakens
  as the power decreases, and does not depend on the choice of the positive hadronic scale.
* `ApproximatesToAllOrders.of_eq`, `ApproximatesToAllOrders.symm`, `ApproximatesToAllOrders.trans`,
  `ApproximatesToAllOrders.congr`, `ApproximatesToAllOrders.congr'`: exact agreement, symmetry,
  composition of two approximations, and replacement of either series by one with the same values on
  `s`, for all `Q` or for all large `Q`.
* `ApproximatesToAllOrders.mono_set`: restriction to fewer kinematic points.
* `ApproximatesToAllOrders.add`, `ApproximatesToAllOrders.smul`, `ApproximatesToAllOrders.neg`,
  `ApproximatesToAllOrders.sub`: closure under the linear operations.
* `ApproximatesToAllOrders.tendsto_sub_zero`: for a positive hadronic scale and power, the
  difference of the two coefficients tends to zero as the hard scale grows.
* `ApproximatesToAllOrders.isBigO_one`: under the same conditions, a coefficient of the first series
  is bounded for large hard scales if that of the second is.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
-/

public section

noncomputable section

open Asymptotics Filter Topology

namespace EpsilonEridani.QFT.Factorization

variable {α E : Type*} [SeminormedAddCommGroup E]

/-- The series `F` and `G` in the renormalised coupling, with coefficients depending on a kinematic
point `a` and the hard scale `Q`, agree at each order and each point of `s` up to a remainder
suppressed at the hadronic scale `Λ` with power `p`. The bound is pointwise in the order and the
kinematic point. -/
def ApproximatesToAllOrders (s : Set α) (F G : ℕ → α → ℝ → E) (Λ p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ a ∈ s, PowerSuppressed (fun Q => F n a Q - G n a Q) Λ p

variable {s : Set α} {F F' G G' H : ℕ → α → ℝ → E} {Λ Λ' p q : ℝ}

/-- Characterisation by the power-suppressed difference at each order and each point of `s`. -/
theorem approximatesToAllOrders_iff :
    ApproximatesToAllOrders s F G Λ p ↔
      ∀ n : ℕ, ∀ a ∈ s, PowerSuppressed (fun Q => F n a Q - G n a Q) Λ p :=
  Iff.rfl

/-- For a positive hadronic scale, the statement does not depend on its value. -/
theorem approximatesToAllOrders_scale_iff (hΛ : 0 < Λ) (hΛ' : 0 < Λ') :
    ApproximatesToAllOrders s F G Λ p ↔ ApproximatesToAllOrders s F G Λ' p := by
  simp only [approximatesToAllOrders_iff, powerSuppressed_scale_iff hΛ hΛ']

namespace ApproximatesToAllOrders

/-- Exact agreement on `s` implies agreement with any remainder power. -/
theorem of_eq (h : ∀ n : ℕ, ∀ a ∈ s, ∀ Q, F n a Q = G n a Q) :
    ApproximatesToAllOrders s F G Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [h n a ha, sub_self, Pi.zero_def] using
    (powerSuppressed_zero (E := E) (Λ := Λ) (p := p))

/-- Either series can be replaced by one with the same values on `s`. -/
theorem congr (h : ApproximatesToAllOrders s F G Λ p)
    (hF : ∀ n : ℕ, ∀ a ∈ s, ∀ Q, F' n a Q = F n a Q)
    (hG : ∀ n : ℕ, ∀ a ∈ s, ∀ Q, G' n a Q = G n a Q) :
    ApproximatesToAllOrders s F' G' Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [hF n a ha, hG n a ha] using approximatesToAllOrders_iff.mp h n a ha

/-- Either series can be replaced by one with the same values on `s` for all large `Q`. -/
theorem congr' (h : ApproximatesToAllOrders s F G Λ p)
    (hF : ∀ n : ℕ, ∀ a ∈ s, F' n a =ᶠ[atTop] F n a)
    (hG : ∀ n : ℕ, ∀ a ∈ s, G' n a =ᶠ[atTop] G n a) : ApproximatesToAllOrders s F' G' Λ p :=
  approximatesToAllOrders_iff.mpr fun n a ha =>
    (approximatesToAllOrders_iff.mp h n a ha).of_isBigO ((hF n a ha).sub (hG n a ha)).isBigO

/-- For a positive hadronic scale, agreement at a given accuracy implies agreement at every lower
power. -/
theorem mono_power (h : ApproximatesToAllOrders s F G Λ p) (hΛ : 0 < Λ) (hq : q ≤ p) :
    ApproximatesToAllOrders s F G Λ q :=
  approximatesToAllOrders_iff.mpr fun n a ha =>
    (approximatesToAllOrders_iff.mp h n a ha).mono_power hΛ hq

/-- Agreement on `s` implies agreement on every subset. -/
theorem mono_set {t : Set α} (h : ApproximatesToAllOrders s F G Λ p) (hts : t ⊆ s) :
    ApproximatesToAllOrders t F G Λ p :=
  approximatesToAllOrders_iff.mpr fun n a ha => approximatesToAllOrders_iff.mp h n a (hts ha)

/-- The statement is symmetric in the two series. -/
@[symm]
theorem symm (h : ApproximatesToAllOrders s F G Λ p) : ApproximatesToAllOrders s G F Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [neg_sub] using (approximatesToAllOrders_iff.mp h n a ha).fun_neg

/-- **Composition.** Remainder estimates of the same power can be combined. -/
theorem trans (hFG : ApproximatesToAllOrders s F G Λ p)
    (hGH : ApproximatesToAllOrders s G H Λ p) : ApproximatesToAllOrders s F H Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [sub_add_sub_cancel] using
    (approximatesToAllOrders_iff.mp hFG n a ha).fun_add
      (approximatesToAllOrders_iff.mp hGH n a ha)

/-- Approximations can be added. -/
theorem add (h : ApproximatesToAllOrders s F G Λ p) (h' : ApproximatesToAllOrders s F' G' Λ p) :
    ApproximatesToAllOrders s (F + F') (G + G') Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [Pi.add_apply, add_sub_add_comm] using
    (approximatesToAllOrders_iff.mp h n a ha).fun_add (approximatesToAllOrders_iff.mp h' n a ha)

/-- Approximations can be negated. -/
theorem neg (h : ApproximatesToAllOrders s F G Λ p) :
    ApproximatesToAllOrders s (-F) (-G) Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using
    (approximatesToAllOrders_iff.mp h n a ha).fun_neg

/-- Approximations can be subtracted. -/
theorem sub (h : ApproximatesToAllOrders s F G Λ p) (h' : ApproximatesToAllOrders s F' G' Λ p) :
    ApproximatesToAllOrders s (F - F') (G - G') Λ p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Approximations can be multiplied by a constant. -/
theorem smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (h : ApproximatesToAllOrders s F G Λ p) (c : 𝕜) :
    ApproximatesToAllOrders s (c • F) (c • G) Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n a ha => ?_
  simpa only [Pi.smul_apply, smul_sub] using
    (approximatesToAllOrders_iff.mp h n a ha).fun_const_smul c

/-- At positive hadronic scale and remainder power, the difference of the two coefficients at every
fixed order and point of `s` tends to zero as the hard scale grows. -/
theorem tendsto_sub_zero (h : ApproximatesToAllOrders s F G Λ p) (hΛ : 0 < Λ) (hp : 0 < p) (n : ℕ)
    {a : α} (ha : a ∈ s) : Tendsto (fun Q => F n a Q - G n a Q) atTop (𝓝 0) :=
  (approximatesToAllOrders_iff.mp h n a ha).tendsto_zero hΛ hp

/-- At positive hadronic scale and remainder power, if the coefficient of the second series at a
fixed order and point of `s` is bounded for large hard scales, then so is that of the first. -/
theorem isBigO_one (h : ApproximatesToAllOrders s F G Λ p) (hΛ : 0 < Λ) (hp : 0 < p) (n : ℕ)
    {a : α} (ha : a ∈ s) (hG : G n a =O[atTop] fun _ => (1 : ℝ)) :
    F n a =O[atTop] fun _ => (1 : ℝ) := by
  simpa using ((h.tendsto_sub_zero hΛ hp n ha).isBigO_one ℝ).add hG

end ApproximatesToAllOrders

end EpsilonEridani.QFT.Factorization

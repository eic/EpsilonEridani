/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.AllOrders
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Agreement to all orders, uniformly in a family of targets

`ApproximatesToAllOrders` compares two series in the renormalised coupling for one target. When the
target is a parton inside a hadron, or a nucleon inside a nucleus, the observable is an integral
over a family of targets with different scales, and the comparison passes through the integral only
if its constants are uniform in the family. `ApproximatesUniformly` states this uniformity, and
`ApproximatesUniformly.integral` is the passage through the integral. Neither refers to the form
of the factorised expression, so they apply to every kind of factorisation formula.

## Main definitions

* `ApproximatesUniformly s F G μ w p`: for each member `a` of a family of targets, the series `F a`
  and `G a` agree at each order and each point of `s`, up to a remainder suppressed by the power `p`
  of `μ a / Q`, where the constants are the same for every target up to the weight `w a`.

## Main results

* `ApproximatesUniformly.integral`: **the integral over targets.** If the weight has logarithmic
  moments of order `p` in the target scale, and both series are integrable over the targets for all
  large `Q`, then the integrated series agree up to a remainder of the same power.
* `ApproximatesUniformly.approximatesToAllOrders`: each member of the family agrees to all orders,
  at its own scale.
* `ApproximatesUniformly.comp`, `ApproximatesUniformly.mono_weight`,
  `ApproximatesUniformly.mono_set`: reindexing of the family, change of the weight and restriction
  to fewer kinematic points.
* `ApproximatesUniformly.of_eq`, `ApproximatesUniformly.congr`, `ApproximatesUniformly.symm`,
  `ApproximatesUniformly.trans`, `ApproximatesUniformly.add`, `ApproximatesUniformly.neg`,
  `ApproximatesUniformly.sub`, `ApproximatesUniformly.smul`: the rules of `ApproximatesToAllOrders`.

## Implementation notes

There is no monotonicity in the power `p`. The scales `μ a` need not be bounded, and where
`μ a > Q` a lower power of `μ a / Q` is the smaller one.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace EpsilonEridani.QFT.Factorization

variable {κ κ' α E : Type*}

section Group

variable [SeminormedAddCommGroup E]

/-- Two families of series `F a` and `G a` in the renormalised coupling, indexed by a target
`a : κ`, *agree uniformly* on `s`: at each order `n` and each kinematic point `x` in `s`, the
difference of the coefficients is bounded by
`c (μ a / Q) ^ p (1 + |log (Q / μ a)|) ^ m * w a` for `Q ≥ Q₀`, with `c`, `Q₀` and `m` the same for
all targets. Here `μ a` is the scale of the target and `w a` its weight. -/
def ApproximatesUniformly (s : Set α) (F G : κ → ℕ → α → ℝ → E) (μ w : κ → ℝ) (p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ s, ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ∀ a,
    ‖F a n x Q - G a n x Q‖ ≤ c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a

variable {s : Set α} {F F' G G' H : κ → ℕ → α → ℝ → E} {μ w : κ → ℝ} {p : ℝ}

/-- Defining property of `ApproximatesUniformly`. -/
theorem approximatesUniformly_iff :
    ApproximatesUniformly s F G μ w p ↔
      ∀ n : ℕ, ∀ x ∈ s, ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ∀ a,
        ‖F a n x Q - G a n x Q‖ ≤
          c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a :=
  Iff.rfl

namespace ApproximatesUniformly

/-- Families that agree exactly on `s` agree uniformly, for every scale, weight and power. -/
theorem of_eq (h : ∀ a n, ∀ x ∈ s, ∀ Q, F a n x Q = G a n x Q) :
    ApproximatesUniformly s F G μ w p :=
  approximatesUniformly_iff.mpr fun n x hx => ⟨0, 0, 0, fun Q _ a => by simp [h a n x hx Q]⟩

/-- Either family can be replaced by one with the same values on `s`. -/
theorem congr (h : ApproximatesUniformly s F G μ w p)
    (hF : ∀ a n, ∀ x ∈ s, ∀ Q, F' a n x Q = F a n x Q)
    (hG : ∀ a n, ∀ x ∈ s, ∀ Q, G' a n x Q = G a n x Q) :
    ApproximatesUniformly s F' G' μ w p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  simpa only [hF _ n x hx, hG _ n x hx] using approximatesUniformly_iff.mp h n x hx

/-- Each member of a uniformly agreeing family agrees to all orders, at its own scale. -/
theorem approximatesToAllOrders (h : ApproximatesUniformly s F G μ w p) (a : κ) :
    ApproximatesToAllOrders s (F a) (G a) (μ a) p := by
  refine approximatesToAllOrders_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := approximatesUniformly_iff.mp h n x hx
  exact powerSuppressed_def.mpr ⟨c * w a, Q₀, m, fun Q hQ => (hb Q hQ a).trans_eq (by ring)⟩

/-- A family of targets can be reindexed. -/
theorem comp (h : ApproximatesUniformly s F G μ w p) (e : κ' → κ) :
    ApproximatesUniformly s (fun a => F (e a)) (fun a => G (e a)) (μ ∘ e) (w ∘ e) p :=
  approximatesUniformly_iff.mpr fun n x hx =>
    let ⟨c, Q₀, m, hb⟩ := approximatesUniformly_iff.mp h n x hx
    ⟨c, Q₀, m, fun Q hQ a => hb Q hQ (e a)⟩

/-- Uniform agreement on `s` implies uniform agreement on every subset. -/
theorem mono_set {t : Set α} (h : ApproximatesUniformly s F G μ w p) (hts : t ⊆ s) :
    ApproximatesUniformly t F G μ w p :=
  approximatesUniformly_iff.mpr fun n x hx => approximatesUniformly_iff.mp h n x (hts hx)

/-- For nonnegative target scales, the weight can be replaced by a larger one, up to a constant. -/
theorem mono_weight (h : ApproximatesUniformly s F G μ w p) (hμ : ∀ a, 0 ≤ μ a) {w' : κ → ℝ}
    {K : ℝ} (hw : ∀ a, |w a| ≤ K * w' a) : ApproximatesUniformly s F G μ w' p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := approximatesUniformly_iff.mp h n x hx
  refine ⟨|c| * K, max Q₀ 1, m, fun Q hQ a => (hb Q (le_of_max_le_left hQ) a).trans ?_⟩
  have hQ0 : 0 < Q := one_pos.trans_le (le_of_max_le_right hQ)
  calc c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a
      = c * w a * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) := by ring
    _ ≤ |c| * (K * w' a) * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) := by
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
          (rpow_mul_one_add_abs_log_pow_nonneg (hμ a) hQ0 m)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw a) (abs_nonneg c)
    _ = |c| * K * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w' a := by ring

/-- Uniform agreement is symmetric in the two families. -/
@[symm]
theorem symm (h : ApproximatesUniformly s F G μ w p) : ApproximatesUniformly s G F μ w p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  simpa only [norm_sub_rev] using approximatesUniformly_iff.mp h n x hx

/-- Uniform approximations with the same scales and weight can be added. -/
theorem add (h : ApproximatesUniformly s F G μ w p) (h' : ApproximatesUniformly s F' G' μ w p) :
    ApproximatesUniformly s (F + F') (G + G') μ w p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := approximatesUniformly_iff.mp h n x hx
  obtain ⟨c', Q₁, m', hb'⟩ := approximatesUniformly_iff.mp h' n x hx
  refine ⟨c + c', max Q₀ Q₁, max m m', fun Q hQ a => ?_⟩
  have h₁ := le_mul_one_add_abs_log_pow_of_le (norm_nonneg _)
    ((hb Q (le_of_max_le_left hQ) a).trans_eq (mul_right_comm _ _ _)) (le_max_left m m')
  have h₂ := le_mul_one_add_abs_log_pow_of_le (norm_nonneg _)
    ((hb' Q (le_of_max_le_right hQ) a).trans_eq (mul_right_comm _ _ _)) (le_max_right m m')
  simp only [Pi.add_apply, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

/-- Uniform approximations can be negated. -/
theorem neg (h : ApproximatesUniformly s F G μ w p) :
    ApproximatesUniformly s (-F) (-G) μ w p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using approximatesUniformly_iff.mp h n x hx

/-- Uniform approximations with the same scales and weight can be subtracted. -/
theorem sub (h : ApproximatesUniformly s F G μ w p) (h' : ApproximatesUniformly s F' G' μ w p) :
    ApproximatesUniformly s (F - F') (G - G') μ w p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- **Composition.** Uniform approximations with the same scales and weight can be combined. -/
theorem trans (hFG : ApproximatesUniformly s F G μ w p) (hGH : ApproximatesUniformly s G H μ w p) :
    ApproximatesUniformly s F H μ w p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  simpa only [Pi.add_apply, add_sub_add_comm, sub_add_sub_cancel] using
    approximatesUniformly_iff.mp (hFG.add hGH) n x hx

/-- Uniform approximations can be multiplied by a constant. -/
theorem smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (h : ApproximatesUniformly s F G μ w p) (r : 𝕜) :
    ApproximatesUniformly s (r • F) (r • G) μ w p := by
  refine approximatesUniformly_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := approximatesUniformly_iff.mp h n x hx
  refine ⟨‖r‖ * c, Q₀, m, fun Q hQ a => ?_⟩
  simp only [Pi.smul_apply, ← smul_sub]
  exact ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb Q hQ a) (norm_nonneg r))).trans_eq
    (by ring)

end ApproximatesUniformly

end Group

/-- **Agreement of integrals over targets.** Let the families `F a` and `G a` agree uniformly on
`s`, with nonnegative scales `μ a`. If the moments
`∫ (μ a / Λ) ^ p (1 + |log (μ a / Λ)|) ^ m w a dν(a)` of the weight converge, and `F a n x Q` and
`G a n x Q` are integrable over the targets for all large `Q`, then the integrated series agree to
all orders on `s`, with a remainder suppressed by the same power of `Λ / Q`. -/
theorem ApproximatesUniformly.integral [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace κ] {ν : Measure κ} {s : Set α} {F G : κ → ℕ → α → ℝ → E} {μ w : κ → ℝ}
    {p Λ : ℝ} (h : ApproximatesUniformly s F G μ w p) (hμ : ∀ a, 0 ≤ μ a) (hΛ : 0 < Λ)
    (hmom : ∀ m : ℕ, Integrable
      (fun a => (μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m * w a) ν)
    (hF : ∀ n, ∀ x ∈ s, ∀ᶠ Q in atTop, Integrable (fun a => F a n x Q) ν)
    (hG : ∀ n, ∀ x ∈ s, ∀ᶠ Q in atTop, Integrable (fun a => G a n x Q) ν) :
    ApproximatesToAllOrders s (fun n x Q => ∫ a, F a n x Q ∂ν) (fun n x Q => ∫ a, G a n x Q ∂ν)
      Λ p := by
  refine approximatesToAllOrders_iff.mpr fun n x hx => ?_
  obtain ⟨c, Q₀, m, hb⟩ := approximatesUniformly_iff.mp h n x hx
  set M : κ → ℝ := fun a => (μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m
  refine (powerSuppressed_rpow_mul_one_add_abs_log_pow hΛ.le p m).of_isBigO
    (Asymptotics.IsBigO.of_bound (|c| * ∫ a, |M a * w a| ∂ν) ?_)
  filter_upwards [hF n x hx, hG n x hx, eventually_ge_atTop Q₀, eventually_gt_atTop 0]
    with Q hFQ hGQ hQ hQ0
  set g : ℝ := (Λ / Q) ^ p * (1 + |Real.log (Q / Λ)|) ^ m
  have hg : 0 ≤ g := rpow_mul_one_add_abs_log_pow_nonneg hΛ.le hQ0 m
  rw [← integral_sub hFQ hGQ, Real.norm_of_nonneg hg, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hmom m).abs.const_mul _) (.of_forall fun a => ?_)
  have hMa : 0 ≤ M a := mul_nonneg (Real.rpow_nonneg (div_nonneg (hμ a) hΛ.le) p) (by positivity)
  calc ‖F a n x Q - G a n x Q‖
      ≤ |c * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) * w a| :=
        (hb Q hQ a).trans ((le_abs_self _).trans_eq (by rw [mul_assoc c]))
    _ = |c| * ((μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m) * |w a| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (rpow_mul_one_add_abs_log_pow_nonneg (hμ a) hQ0 m)]
    _ ≤ |c| * (g * M a) * |w a| := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_mul_one_add_abs_log_pow_le_mul (hμ a) hΛ hQ0 p m) (abs_nonneg c)) (abs_nonneg _)
    _ = |c| * g * |M a * w a| := by
        rw [abs_mul, abs_of_nonneg hMa]
        ring

end EpsilonEridani.QFT.Factorization

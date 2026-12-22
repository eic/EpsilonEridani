/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic

/-!
# Remainders suppressed by a power of a hadronic scale over the hard scale

A factorisation theorem equates an observable at a large momentum scale `Q` with a convolution
of a coefficient function and a parton density, up to a remainder that is suppressed by a power
`p` of `Λ / Q`, where `Λ` is a hadronic scale. At a fixed order of perturbation theory that
remainder is not in general bounded by a pure power: the region analysis bounds it by
`(Λ / Q) ^ p` times a power of `log (Q / Λ)` that grows with the order. This module introduces
the predicate `PowerSuppressed R Λ p` that carries this logarithm, and the facts that make it
usable: its equivalence with a Landau bound, its behaviour under a change of the power and of
the scale, closure under the linear operations and finite sums, and the example showing that it
is strictly weaker than a pure power bound at the nominal exponent.

## Main definitions

* `PowerSuppressed R Λ p`: there are a constant `c`, a threshold `Q₀` and a natural number `m`
  with `‖R Q‖ ≤ c (Λ / Q) ^ p (1 + |log (Q / Λ)|) ^ m` for all `Q ≥ Q₀`. The remainder `R` takes
  values in any normed group, so that amplitudes with complex values are covered.

## Main results

* `powerSuppressed_iff_isBigO`: for `0 < Λ`, `PowerSuppressed R Λ p` holds if and only if
  `R = O((Λ / Q) ^ p log (Q / Λ) ^ m)` as `Q → ∞` for some `m : ℕ`.
* `powerSuppressed_of_isBigO_rpow`: for `0 ≤ Λ`, a pure power bound `R = O((Λ / Q) ^ p)` is a
  power-suppressed remainder.
* `powerSuppressed_rpow_mul_one_add_abs_log_pow`: for `0 ≤ Λ`, the gauge
  `(Λ / Q) ^ p (1 + |log (Q / Λ)|) ^ m` of the definition is power-suppressed.
* `PowerSuppressed.isLittleO_rpow`: for `0 < Λ`, a power-suppressed remainder is `o((Λ / Q) ^ q)`
  for every real exponent `q < p`, so the logarithm costs less than any positive power.
* `PowerSuppressed.tendsto_zero`: for `0 < Λ` and `0 < p`, a power-suppressed remainder tends
  to zero as `Q → ∞`.
* `PowerSuppressed.mono_power`: for `0 < Λ`, the predicate weakens as the power decreases.
* `powerSuppressed_scale_iff`: the predicate does not depend on the choice of the positive
  hadronic scale.
* `PowerSuppressed.add`, `PowerSuppressed.neg`, `PowerSuppressed.sub`,
  `PowerSuppressed.const_smul`, `PowerSuppressed.sum`, `PowerSuppressed.of_isBigO`: closure
  under sums, negation, differences, constant multiples, finite sums and domination. The five
  algebraic closure lemmas also have `fun_` forms for the pointwise expression,
  `PowerSuppressed.fun_add`, `PowerSuppressed.fun_neg`, `PowerSuppressed.fun_sub`,
  `PowerSuppressed.fun_const_smul` and `PowerSuppressed.fun_sum`, the last for
  `fun Q => ∑ i ∈ s, R i Q`.
* `powerSuppressed_rpow_mul_log_pow` and `not_isBigO_rpow_mul_log_pow_rpow`: for `m ≠ 0`,
  `(Λ / Q) ^ p log (Q / Λ) ^ m` is power-suppressed with power `p` but is not `O((Λ / Q) ^ p)`,
  so a pure power bound at the exponent `p` does not follow from `PowerSuppressed R Λ p`.

## Implementation notes

The power `p` is real, the power `m` of the logarithm is part of the existential and is not
recorded, and the bound is required only above a threshold, so the predicate is about the limit
`Q → ∞` alone. The small-parameter form of the same bound, with `λ = Λ / Q → 0⁺` and a natural
power of `λ` and of `|log λ|` both fixed, is `EpsilonEridani.ApproximatesToOrderLog`.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 5
  and 8.
-/

public section

noncomputable section

open Filter Topology Asymptotics Real

namespace EpsilonEridani
namespace QFT
namespace Factorization

variable {E : Type*}

/-- A remainder `R` of a function of the hard scale `Q` is *suppressed by the power `p` of the
hadronic scale `Λ`* if `‖R Q‖ ≤ c (Λ / Q) ^ p (1 + |log (Q / Λ)|) ^ m` for all `Q` above a
threshold, with some constant `c` and some natural power `m` of the logarithm. -/
def PowerSuppressed [Norm E] (R : ℝ → E) (Λ p : ℝ) : Prop :=
  ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ‖R Q‖ ≤ c * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m

section Norm

variable [Norm E] {R : ℝ → E} {Λ Λ' p q : ℝ}

/-- Defining property of `PowerSuppressed`. -/
theorem powerSuppressed_def :
    PowerSuppressed R Λ p ↔
      ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ‖R Q‖ ≤ c * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m :=
  Iff.rfl

/-- The gauge `(Λ / Q) ^ p (1 + |log (Q / Λ)|) ^ m` of `PowerSuppressed` is nonnegative for
`0 ≤ Λ` and `0 < Q`. -/
private theorem rpow_mul_one_add_abs_log_pow_nonneg (hΛ : 0 ≤ Λ) {Q : ℝ} (hQ : 0 < Q) (m : ℕ) :
    0 ≤ (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m :=
  mul_nonneg (rpow_nonneg (div_nonneg hΛ hQ.le) p) (pow_nonneg (by positivity) m)

/-- `PowerSuppressed` as a Landau bound with the gauge `(Λ / Q) ^ p (1 + |log (Q / Λ)|) ^ m`. -/
private theorem powerSuppressed_iff_isBigO_one_add_abs_log (hΛ : 0 ≤ Λ) :
    PowerSuppressed R Λ p ↔
      ∃ m : ℕ, R =O[atTop] fun Q => (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m := by
  constructor
  · rintro ⟨c, Q₀, m, h⟩
    refine ⟨m, IsBigO.of_bound c ?_⟩
    filter_upwards [eventually_ge_atTop Q₀, eventually_gt_atTop 0] with Q hQ hQ0
    rw [Real.norm_of_nonneg (rpow_mul_one_add_abs_log_pow_nonneg hΛ hQ0 m), ← mul_assoc]
    exact h Q hQ
  · rintro ⟨m, h⟩
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 (hc.and (eventually_gt_atTop 0))
    refine ⟨c, Q₀, m, fun Q hQ => ?_⟩
    obtain ⟨hRQ, hQ0⟩ := hQ₀ Q hQ
    rwa [Real.norm_of_nonneg (rpow_mul_one_add_abs_log_pow_nonneg hΛ hQ0 m), ← mul_assoc]
      at hRQ

/-- **The Landau form.** For `0 < Λ`, a remainder is suppressed by the power `p` of `Λ / Q` if
and only if it is `O((Λ / Q) ^ p log (Q / Λ) ^ m)` as `Q → ∞` for some natural number `m`. -/
theorem powerSuppressed_iff_isBigO (hΛ : 0 < Λ) :
    PowerSuppressed R Λ p ↔ ∃ m : ℕ, R =O[atTop] fun Q => (Λ / Q) ^ p * log (Q / Λ) ^ m := by
  rw [powerSuppressed_iff_isBigO_one_add_abs_log hΛ.le]
  have hlog := tendsto_log_div_const_atTop hΛ.ne'
  -- `1 + |log (Q / Λ)| ~ log (Q / Λ)`, since `log (Q / Λ)` is eventually nonnegative and diverges
  have hequiv : (fun Q => 1 + |log (Q / Λ)|) ~[atTop] fun Q => log (Q / Λ) :=
    (IsEquivalent.refl.congr_left ((hlog.eventually_ge_atTop 0).mono fun Q hQ =>
      (abs_of_nonneg hQ).symm)).const_add_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp hlog)
  exact exists_congr fun m => ⟨fun h => h.trans ((isBigO_refl _ _).mul (hequiv.isBigO.pow m)),
    fun h => h.trans ((isBigO_refl _ _).mul (hequiv.isBigO_symm.pow m))⟩

/-- **Domination.** A remainder that is `O` of a power-suppressed one is power-suppressed with
the same scale and power. -/
theorem PowerSuppressed.of_isBigO {F : Type*} [SeminormedAddGroup F] {S : ℝ → F}
    (hS : PowerSuppressed S Λ p) (hRS : R =O[atTop] S) : PowerSuppressed R Λ p := by
  obtain ⟨c, Q₀, m, h⟩ := hS
  obtain ⟨C, hC, hCRS⟩ := isBigO_iff'.1 hRS
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.1 hCRS
  refine ⟨C * c, max Q₀ Q₁, m, fun Q hQ => ?_⟩
  calc ‖R Q‖ ≤ C * ‖S Q‖ := hQ₁ Q (le_of_max_le_right hQ)
    _ ≤ C * (c * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m) :=
      mul_le_mul_of_nonneg_left (h Q (le_of_max_le_left hQ)) hC.le
    _ = C * c * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m := by ring

/-- For `0 ≤ Λ`, a pure power bound `R = O((Λ / Q) ^ p)` makes `R` suppressed by the power `p`. -/
theorem powerSuppressed_of_isBigO_rpow (hΛ : 0 ≤ Λ) (h : R =O[atTop] fun Q => (Λ / Q) ^ p) :
    PowerSuppressed R Λ p :=
  (powerSuppressed_iff_isBigO_one_add_abs_log hΛ).2 ⟨0, by simpa only [pow_zero, mul_one]⟩

/-- For `0 ≤ Λ`, the gauge `(Λ / Q) ^ p (1 + |log (Q / Λ)|) ^ m` of the definition is itself
suppressed by the power `p`. -/
theorem powerSuppressed_rpow_mul_one_add_abs_log_pow (hΛ : 0 ≤ Λ) (p : ℝ) (m : ℕ) :
    PowerSuppressed (fun Q => (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ m) Λ p :=
  (powerSuppressed_iff_isBigO_one_add_abs_log hΛ).2 ⟨m, isBigO_refl _ _⟩

/-- **Monotonicity in the power.** For `0 < Λ`, a remainder suppressed by the power `p` is
suppressed by every lower power `q ≤ p`. -/
theorem PowerSuppressed.mono_power (h : PowerSuppressed R Λ p) (hΛ : 0 < Λ) (hqp : q ≤ p) :
    PowerSuppressed R Λ q := by
  obtain ⟨m, hm⟩ := (powerSuppressed_iff_isBigO hΛ).1 h
  refine (powerSuppressed_iff_isBigO hΛ).2 ⟨m, hm.trans ((IsBigO.of_bound' ?_).mul
    (isBigO_refl _ _))⟩
  filter_upwards [eventually_ge_atTop Λ] with Q hQ
  have hQ0 : 0 < Q := hΛ.trans_le hQ
  have hx : 0 < Λ / Q := div_pos hΛ hQ0
  rw [Real.norm_of_nonneg (rpow_nonneg hx.le p),
    Real.norm_of_nonneg (rpow_nonneg hx.le q)]
  exact rpow_le_rpow_of_exponent_ge hx ((div_le_one hQ0).2 hQ) hqp

/-- **Independence of the scale.** For `0 < Λ` and `0 < Λ'`, a remainder is suppressed by the
power `p` of `Λ / Q` if and only if it is suppressed by the power `p` of `Λ' / Q`: changing the
hadronic scale multiplies `(Λ / Q) ^ p` by the constant `(Λ / Λ') ^ p` and shifts
`log (Q / Λ)` by the constant `log (Λ' / Λ)`. -/
theorem powerSuppressed_scale_iff (hΛ : 0 < Λ) (hΛ' : 0 < Λ') :
    PowerSuppressed R Λ p ↔ PowerSuppressed R Λ' p := by
  suffices key : ∀ {a b : ℝ}, 0 < a → 0 < b → PowerSuppressed R a p → PowerSuppressed R b p from
    ⟨key hΛ hΛ', key hΛ' hΛ⟩
  intro a b ha hb h
  obtain ⟨m, hm⟩ := (powerSuppressed_iff_isBigO ha).1 h
  -- `(a / Q) ^ p = (a / b) ^ p * (b / Q) ^ p`
  have hpow : (fun Q => (a / Q) ^ p) =O[atTop] fun Q => (b / Q) ^ p := by
    refine ((isBigO_refl _ _).const_mul_left ((a / b) ^ p)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    rw [← mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le hQ.le), div_mul_div_cancel₀ hb.ne']
  -- `log (Q / a) = log (Q / b) + log (b / a)`, which is `~ log (Q / b)` as `log (Q / b) → ∞`
  have hlog : (fun Q => log (Q / a)) ~[atTop] fun Q => log (Q / b) := by
    refine (IsEquivalent.refl.add_const_of_norm_tendsto_atTop (c := log (b / a))
      (tendsto_norm_atTop_atTop.comp (tendsto_log_div_const_atTop hb.ne'))).congr_left ?_
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    rw [← log_mul (div_pos hQ hb).ne' (div_pos hb ha).ne', div_mul_div_cancel₀ hb.ne']
  exact (powerSuppressed_iff_isBigO hb).2 ⟨m, hm.trans (hpow.mul (hlog.isBigO.pow m))⟩

/-- The gauge comparison behind `PowerSuppressed.isLittleO_rpow`: for `0 < Λ` and `0 < Q`,
`(Λ / Q) ^ p (Q / Λ) ^ (p - q) = (Λ / Q) ^ q`. -/
private theorem div_rpow_mul_div_rpow_sub (hΛ : 0 < Λ) {Q : ℝ} (hQ : 0 < Q) :
    (Λ / Q) ^ p * (Q / Λ) ^ (p - q) = (Λ / Q) ^ q := by
  have hx : 0 < Λ / Q := div_pos hΛ hQ
  rw [← inv_div Λ Q, inv_rpow hx.le, rpow_sub hx]
  field_simp

/-- **A little-o bound at every lower power.** For `0 < Λ`, a remainder suppressed by the power
`p` is `o((Λ / Q) ^ q)` as `Q → ∞` for every real `q < p`: the logarithm costs less than any
positive power of `Λ / Q`. -/
theorem PowerSuppressed.isLittleO_rpow (h : PowerSuppressed R Λ p) (hΛ : 0 < Λ) (hqp : q < p) :
    R =o[atTop] fun Q => (Λ / Q) ^ q := by
  obtain ⟨m, hm⟩ := (powerSuppressed_iff_isBigO hΛ).1 h
  have hlog : (fun Q => log (Q / Λ) ^ m) =o[atTop] fun Q => (Q / Λ) ^ (p - q) := by
    simpa only [Function.comp_def, id_eq, rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (m : ℝ) (sub_pos.2 hqp)).comp_tendsto
        (tendsto_id.atTop_div_const hΛ)
  refine hm.trans_isLittleO (((isBigO_refl (fun Q => (Λ / Q) ^ p) atTop).mul_isLittleO
    hlog).congr' EventuallyEq.rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with Q hQ using div_rpow_mul_div_rpow_sub hΛ hQ

end Norm

section Group

variable [SeminormedAddGroup E] {R S : ℝ → E} {Λ p : ℝ}

/-- The zero remainder is suppressed by every power. -/
@[simp]
theorem powerSuppressed_zero : PowerSuppressed (0 : ℝ → E) Λ p :=
  ⟨0, 0, 0, fun Q _ => by simp⟩

/-- **Closure under negation.** The negative of a power-suppressed remainder is suppressed by
the same power of the same scale. -/
@[to_fun]
theorem PowerSuppressed.neg (h : PowerSuppressed R Λ p) : PowerSuppressed (-R) Λ p := by
  obtain ⟨c, Q₀, m, h⟩ := h
  exact ⟨c, Q₀, m, fun Q hQ => by simpa only [Pi.neg_apply, norm_neg] using h Q hQ⟩

/-- A remainder is power-suppressed if and only if its negative is. -/
@[simp]
theorem powerSuppressed_fun_neg_iff : PowerSuppressed (fun Q => -R Q) Λ p ↔ PowerSuppressed R Λ p :=
  ⟨fun h => by simpa only [neg_neg] using h.fun_neg, PowerSuppressed.fun_neg⟩

/-- A bound `r ≤ a (1 + |log (Q / Λ)|) ^ k` with `0 ≤ r` persists when the power `k` of the
logarithm is raised. -/
private theorem le_mul_one_add_abs_log_pow_of_le {r a Q : ℝ} {k k' : ℕ} (hr : 0 ≤ r)
    (h : r ≤ a * (1 + |log (Q / Λ)|) ^ k) (hk : k ≤ k') :
    r ≤ a * (1 + |log (Q / Λ)|) ^ k' := by
  have hL : 1 ≤ 1 + |log (Q / Λ)| := le_add_of_nonneg_right (abs_nonneg _)
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (hr.trans h) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) ha)

/-- **Closure under sums.** The sum of two remainders suppressed by the same power of the same
scale is suppressed by that power. -/
@[to_fun]
theorem PowerSuppressed.add (hR : PowerSuppressed R Λ p) (hS : PowerSuppressed S Λ p) :
    PowerSuppressed (R + S) Λ p := by
  obtain ⟨c, Q₀, m, hR⟩ := hR
  obtain ⟨d, Q₁, n, hS⟩ := hS
  refine ⟨c + d, max Q₀ Q₁, max m n, fun Q hQ => ?_⟩
  calc ‖(R + S) Q‖ ≤ ‖R Q‖ + ‖S Q‖ := norm_add_le _ _
    _ ≤ c * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ max m n +
        d * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ max m n :=
      add_le_add
        (le_mul_one_add_abs_log_pow_of_le (norm_nonneg _) (hR Q (le_of_max_le_left hQ))
          (le_max_left m n))
        (le_mul_one_add_abs_log_pow_of_le (norm_nonneg _) (hS Q (le_of_max_le_right hQ))
          (le_max_right m n))
    _ = (c + d) * (Λ / Q) ^ p * (1 + |log (Q / Λ)|) ^ max m n := by ring

/-- **Closure under differences.** The difference of two remainders suppressed by the same
power of the same scale is suppressed by that power. -/
@[to_fun]
theorem PowerSuppressed.sub (hR : PowerSuppressed R Λ p) (hS : PowerSuppressed S Λ p) :
    PowerSuppressed (R - S) Λ p :=
  sub_eq_add_neg R S ▸ hR.add hS.neg

/-- **Closure under scalar multiples.** A constant multiple of a power-suppressed remainder is
suppressed by the same power of the same scale. -/
@[to_fun]
theorem PowerSuppressed.const_smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (h : PowerSuppressed R Λ p) (c : 𝕜) : PowerSuppressed (c • R) Λ p :=
  h.of_isBigO <| IsBigO.of_bound ‖c‖ <| Eventually.of_forall fun Q => by
    rw [Pi.smul_apply]
    exact norm_smul_le c (R Q)

/-- **Vanishing in the limit.** For `0 < Λ`, a remainder suppressed by a positive power of
`Λ / Q` tends to zero as `Q → ∞`. -/
theorem PowerSuppressed.tendsto_zero (h : PowerSuppressed R Λ p) (hΛ : 0 < Λ) (hp : 0 < p) :
    Tendsto R atTop (𝓝 0) := by
  have h₀ := h.isLittleO_rpow hΛ hp
  simp only [rpow_zero] at h₀
  exact isLittleO_one_iff ℝ |>.1 h₀

end Group

section CommGroup

variable [SeminormedAddCommGroup E] {R : ℝ → E} {Λ p : ℝ}

/-- **Closure under finite sums.** A finite sum of remainders, each suppressed by the same
power of the same scale, is suppressed by that power. -/
@[to_fun]
theorem PowerSuppressed.sum {ι : Type*} {s : Finset ι} {R : ι → ℝ → E}
    (h : ∀ i ∈ s, PowerSuppressed (R i) Λ p) : PowerSuppressed (∑ i ∈ s, R i) Λ p :=
  Finset.sum_induction R (PowerSuppressed · Λ p) (fun _ _ hR hS => hR.add hS)
    powerSuppressed_zero h

end CommGroup

/-! ### A logarithm is not a pure power -/

section Example

variable {Λ : ℝ}

/-- `(Λ / Q) ^ p log (Q / Λ) ^ m` is suppressed by the power `p` of `Λ / Q`. -/
theorem powerSuppressed_rpow_mul_log_pow (hΛ : 0 < Λ) (p : ℝ) (m : ℕ) :
    PowerSuppressed (fun Q => (Λ / Q) ^ p * log (Q / Λ) ^ m) Λ p :=
  (powerSuppressed_iff_isBigO hΛ).2 ⟨m, isBigO_refl _ _⟩

/-- **A pure power bound at the nominal exponent does not follow.** For `0 < Λ` and `m ≠ 0`,
`(Λ / Q) ^ p log (Q / Λ) ^ m` is not `O((Λ / Q) ^ p)` as `Q → ∞`, although it is suppressed by
the power `p` (`powerSuppressed_rpow_mul_log_pow`). -/
theorem not_isBigO_rpow_mul_log_pow_rpow (hΛ : 0 < Λ) (p : ℝ) {m : ℕ} (hm : m ≠ 0) :
    ¬ (fun Q => (Λ / Q) ^ p * log (Q / Λ) ^ m) =O[atTop] fun Q => (Λ / Q) ^ p := by
  intro h
  have hx : ∀ᶠ Q in atTop, (Λ / Q) ^ p ≠ 0 :=
    (eventually_gt_atTop 0).mono fun Q hQ => (rpow_pos_of_pos (div_pos hΛ hQ) p).ne'
  -- cancelling `(Λ / Q) ^ p` would make the divergent `log (Q / Λ) ^ m` bounded
  have hL : (fun Q => log (Q / Λ) ^ m) =O[atTop] fun _ => (1 : ℝ) :=
    ((isBigO_mul_iff_isBigO_div hx).1 h).congr' EventuallyEq.rfl (hx.mono fun _ => div_self)
  exact not_isBoundedUnder_of_tendsto_atTop (tendsto_norm_atTop_atTop.comp <|
    (tendsto_pow_atTop hm).comp (tendsto_log_div_const_atTop hΛ.ne')) ((isBigO_one_iff ℝ).1 hL)

end Example

end Factorization
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# A minimum principle for families of differential inequalities

A family `u i`, `i : ι`, of real functions on an interval is coupled through differential
inequalities: at each time, the derivative of `u i` is bounded below in terms of `u i` itself and of
a lower bound common to the whole family. If the family is non-negative at the left endpoint, it
stays non-negative.

The coupling allowed is that of a linear system `u i' = -c * u i + ∑ j, A i j * u j` with
non-negative coefficients `A i j` whose row sums are bounded by `k`, or of its analogue with an
integral in place of the sum. The index type is arbitrary, so the infimum over the family need not
be attained and the usual argument at a first zero is not available; a uniform lower bound on the
family replaces it. Applied to the difference of two solutions of a non-linear system, this is the
comparison principle for quasimonotone systems, see Walter, *Differential and Integral
Inequalities*, Springer 1970.

## Main results

- `nonneg_of_forall_neg_mul_le_deriv_add_mul`: the minimum principle.
-/

public section

open Set

namespace EpsilonEridani

/-- **Minimum principle for a family of differential inequalities.** Let `u i` be a family of
functions on `[a, b]` that is uniformly bounded below and non-negative at `a`. Suppose that whenever
the whole family is at least `-m` at an interior time `t`, for some `m ≥ 0`, each member satisfies
`u i' + c * u i ≥ -(k * m)` there. Then the family is non-negative on `[a, b]`. -/
theorem nonneg_of_forall_neg_mul_le_deriv_add_mul {ι : Type*} {u u' : ι → ℝ → ℝ} {a b c k C : ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Icc a b))
    (hu' : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (u i) (u' i t) t)
    (hC : ∀ i, ∀ t ∈ Icc a b, -C ≤ u i t)
    (h : ∀ t ∈ Ioo a b, ∀ m, 0 ≤ m → (∀ j, -m ≤ u j t) → ∀ i, -(k * m) ≤ u' i t + c * u i t)
    (h₀ : ∀ i, 0 ≤ u i a) (i : ι) {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ u i t := by
  -- A lower bound `-A exp (l (t - a))` improves to half of itself once the rate `l` is large
  -- enough. Iterating this from the given lower bound gives the claim.
  set l : ℝ := |c| + 2 * |k| with hl
  have hl₀ : 0 ≤ l := by positivity
  have key (n : ℕ) : ∀ i, ∀ t ∈ Icc a b,
      -(|C| * (1 / 2) ^ n * Real.exp (l * (t - a))) ≤ u i t := by
    induction n with
    | zero =>
      intro i t ht
      have h₁ : 1 ≤ Real.exp (l * (t - a)) :=
        Real.one_le_exp (mul_nonneg hl₀ (sub_nonneg.2 ht.1))
      nlinarith [hC i t ht, le_abs_self C, abs_nonneg C]
    | succ n ih =>
      intro i t ht
      set A : ℝ := |C| * (1 / 2) ^ n with hA
      have hA₀ : 0 ≤ A := by positivity
      have hexp (s : ℝ) : HasDerivAt (fun s ↦ A / 2 * Real.exp (l * (s - a)))
          (A / 2 * (Real.exp (l * (s - a)) * l)) s := by
        simpa using ((((hasDerivAt_id s).sub_const a).const_mul l).exp).const_mul (A / 2)
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hv := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (q := fun _ ↦ c) ht.1
        (((hu i).mono hsub).add (HasDerivAt.continuousOn fun s _ ↦ hexp s)) continuousOn_const
        intervalIntegrable_const
        (fun s hs ↦ (hu' i s (Ioo_subset_Ioo_right ht.2 hs)).add (hexp s)) fun s hs ↦ by
          have hs' : s ∈ Ioo a b := Ioo_subset_Ioo_right ht.2 hs
          have h₁ := h s hs' (A * Real.exp (l * (s - a))) (by positivity)
            (fun j ↦ ih j s (Ioo_subset_Icc_self hs')) i
          have h₂ : 0 ≤ A * Real.exp (l * (s - a)) * (l + c - 2 * k) :=
            mul_nonneg (by positivity) (by linarith [neg_abs_le c, le_abs_self k])
          simp only [Pi.add_apply]
          nlinarith
      have hv₀ := (mul_nonneg (add_nonneg (h₀ i) (by positivity : 0 ≤ A / 2 *
        Real.exp (l * (a - a)))) (Real.exp_nonneg _)).trans hv
      rw [pow_succ, ← mul_assoc, ← hA]
      simp only [Pi.add_apply] at hv₀
      linarith
  have hlim : Filter.Tendsto (fun n : ℕ ↦ -(|C| * (1 / 2) ^ n * Real.exp (l * (t - a))))
      Filter.atTop (nhds 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul |C|).mul_const (Real.exp (l * (t - a)))).neg
  exact le_of_tendsto' hlim fun n ↦ key n i t ht

end EpsilonEridani

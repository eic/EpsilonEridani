/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Asymptotics.ApproximatesToOrder.Basic
public import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# One-sided polynomial expansions

Finite coefficient vectors specify truncations of the power series in Tau Ceti's
`TauCeti.Analysis.Asymptotics.TruncatedPowerSeries` framework.
-/

public section

open scoped Asymptotics Topology
open Filter

namespace EpsilonEridani

/-- Evaluate a polynomial specified by its coefficients through degree `k`. -/
noncomputable def evalTruncatedPolynomial {k : ℕ} (a : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  (PowerSeries.trunc (k + 1)
    (PowerSeries.mk fun j ↦ if hj : j < k + 1 then a ⟨j, hj⟩ else 0)).eval x

/-- The truncated evaluation is the finite sum of its retained powers. -/
theorem evalTruncatedPolynomial_apply {k : ℕ} (a : Fin (k + 1) → ℝ) (x : ℝ) :
    evalTruncatedPolynomial a x = ∑ j : Fin (k + 1), a j * x ^ (j : ℕ) := by
  let b (j : ℕ) := if hj : j < k + 1 then a ⟨j, hj⟩ else 0
  rw [evalTruncatedPolynomial, PowerSeries.eval_trunc]
  simp only [PowerSeries.coeff_mk]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ b j * x ^ j)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [b, dite_eq_left j.isLt]

/-- Taking the retained coefficients of a series recovers its truncation. -/
theorem evalTruncatedPolynomial_coeff {k : ℕ} (P : PowerSeries ℝ) (x : ℝ) :
    evalTruncatedPolynomial (fun j : Fin (k + 1) ↦ PowerSeries.coeff j P) x =
      (PowerSeries.trunc (k + 1) P).eval x := by
  unfold evalTruncatedPolynomial
  congr 1
  apply PowerSeries.trunc_eq_trunc_iff.mpr
  intro j hj
  simp only [PowerSeries.coeff_mk, dite_eq_left hj]

/-- Through degree `k`, the specified polynomial approximates the function with error
`O(x^(k+1))` as `x` tends to zero from above. -/
def IsOneSidedPolynomialExpansion {k : ℕ} (f : ℝ → ℝ) (a : Fin (k + 1) → ℝ) : Prop :=
  ApproximatesToOrder f (evalTruncatedPolynomial a) (k + 1)

/-- The specified expansion is equivalent to its one-sided remainder estimate. -/
theorem isOneSidedPolynomialExpansion_iff {k : ℕ} (f : ℝ → ℝ) (a : Fin (k + 1) → ℝ) :
    IsOneSidedPolynomialExpansion f a ↔
      (fun x ↦ f x - evalTruncatedPolynomial a x) =O[𝓝[Set.Ioi 0] (0 : ℝ)]
        (fun x ↦ x ^ (k + 1)) :=
  approximatesToOrder_def

/-- Boundedness follows from Tau Ceti's `PowerSeries.isBigO_one_of_isBigO_sub_eval_trunc`. -/
theorem IsOneSidedPolynomialExpansion.isBigO_one {k : ℕ} {f : ℝ → ℝ}
    {a : Fin (k + 1) → ℝ} (h : IsOneSidedPolynomialExpansion f a) :
    f =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  PowerSeries.isBigO_one_of_isBigO_sub_eval_trunc (w := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds) ((isOneSidedPolynomialExpansion_iff ..).mp h)

/-- A function has an expansion if some finite coefficient vector gives the specified bound. -/
def HasOneSidedPolynomialExpansion (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ a : Fin (k + 1) → ℝ, IsOneSidedPolynomialExpansion f a

namespace HasOneSidedPolynomialExpansion

variable {f g : ℝ → ℝ} {k : ℕ}

private theorem iff_exists_series :
    HasOneSidedPolynomialExpansion f k ↔ ∃ P : PowerSeries ℝ,
      (fun x ↦ f x - (PowerSeries.trunc (k + 1) P).eval x)
        =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun x ↦ x ^ (k + 1)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (isOneSidedPolynomialExpansion_iff ..).mp ha⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun j ↦ PowerSeries.coeff j P, (isOneSidedPolynomialExpansion_iff ..).mpr ?_⟩
    simpa only [evalTruncatedPolynomial_coeff] using hP

/-- A constant has an exact expansion at every order. -/
theorem const (r : ℝ) : HasOneSidedPolynomialExpansion (fun _ ↦ r) k := by
  refine iff_exists_series.mpr ⟨PowerSeries.C r, ?_⟩
  have he (x : ℝ) : (PowerSeries.trunc (k + 1) (PowerSeries.C r)).eval x = r := by
    rw [PowerSeries.trunc_C, Polynomial.eval_C]
  simpa only [he, sub_self] using
    (Asymptotics.isBigO_zero (E' := ℝ) (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[Set.Ioi 0] 0))

/-- Zero has an exact expansion at every order. -/
theorem zero : HasOneSidedPolynomialExpansion (fun _ ↦ 0) k := const 0

/-- A sum of two functions with expansions through a common order has such an expansion. -/
theorem add (hf : HasOneSidedPolynomialExpansion f k) (hg : HasOneSidedPolynomialExpansion g k) :
    HasOneSidedPolynomialExpansion (fun x ↦ f x + g x) k := by
  obtain ⟨P, hP⟩ := iff_exists_series.mp hf
  obtain ⟨Q, hQ⟩ := iff_exists_series.mp hg
  exact iff_exists_series.mpr ⟨P + Q,
    PowerSeries.isBigO_add_sub_eval_trunc_add (w := id) hP hQ⟩

/-- Multiplication by a real constant preserves the order of the expansion. -/
theorem const_mul (hf : HasOneSidedPolynomialExpansion f k) (r : ℝ) :
    HasOneSidedPolynomialExpansion (fun x ↦ r * f x) k := by
  obtain ⟨P, hP⟩ := iff_exists_series.mp hf
  obtain ⟨Q, hQ⟩ := iff_exists_series.mp (const (k := k) r)
  exact iff_exists_series.mpr ⟨Q * P, PowerSeries.isBigO_mul_sub_eval_trunc_mul (w := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds) hQ hP⟩

/-- Finite sums preserve expansions through a common order. -/
theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, HasOneSidedPolynomialExpansion (F i) k) :
    HasOneSidedPolynomialExpansion (fun x ↦ ∑ i ∈ s, F i x) k := by
  classical
  have hP (i : ι) : ∃ P : PowerSeries ℝ, i ∈ s →
      (fun x ↦ F i x - (PowerSeries.trunc (k + 1) P).eval x)
        =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun x ↦ x ^ (k + 1)) := by
    by_cases hi : i ∈ s
    · obtain ⟨P, hPi⟩ := iff_exists_series.mp (h i hi)
      exact ⟨P, fun _ ↦ hPi⟩
    · exact ⟨0, fun hs ↦ (hi hs).elim⟩
  choose P hP using hP
  exact iff_exists_series.mpr ⟨∑ i ∈ s, P i,
    PowerSeries.isBigO_sum_sub_eval_trunc_sum (w := id) s hP⟩

end HasOneSidedPolynomialExpansion

end EpsilonEridani

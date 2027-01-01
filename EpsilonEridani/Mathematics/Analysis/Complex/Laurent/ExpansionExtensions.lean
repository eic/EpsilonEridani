/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Complex.Laurent.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.ZPowExtensions
import EpsilonEridani.Mathematics.Analysis.Meromorphic.OrderExtensions
import EpsilonEridani.Mathematics.Topology.Algebra.Module.LocalFactorizationExtensions
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Meromorphy at the centre of a punctured disc from the Laurent coefficients

Tau Ceti shows, for a meromorphic complex-valued function and all sufficiently small `ρ`, that the
order at `a` is at least `k` exactly when the circle Laurent coefficients of degree less than `k`
vanish (`MeromorphicAt.eventually_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero`). For a
function holomorphic on the punctured disc of radius `r` this file states the criterion on every
circle of radius `0 < ρ < r`, for values in a complex Banach space, and with meromorphy as a part of
the conclusion instead of a hypothesis.

## Main statement

* `DifferentiableOn.meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero`: a
  function holomorphic on a punctured disc, with values in a complex Banach space, is meromorphic at
  the centre, of order at least `k`, if and only if its circle Laurent coefficients of degree less
  than `k` vanish on one circle in the punctured disc.

## References

* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.3.
-/

public section

open EpsilonEridani Metric Set TauCeti Topology
open scoped ENNReal

/-- **Meromorphy and order from the Laurent coefficients.** Let `f` be holomorphic on the punctured
disc of radius `r` about `a`, with values in a complex Banach space, and let `0 < ρ < r`. Then `f`
is meromorphic at `a` of order at least `k` if and only if its circle Laurent coefficients of degree
less than `k` on the circle of radius `ρ` about `a` vanish.

This is a version of Tau Ceti's
`MeromorphicAt.eventually_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero`, which assumes that
`f` is meromorphic and complex-valued, and holds for all sufficiently small `ρ`. For `k = 0` it is
Tau Ceti's criterion for a removable singularity,
`TauCeti.HasLaurentSeriesOnAnnulus.exists_analyticAt_eventuallyEq_iff`. -/
theorem DifferentiableOn.meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {a : ℂ}
    {r : ℝ≥0∞} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f (eball a r \ {a})) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (k : ℤ) :
    MeromorphicAt f a ∧ (k : WithTop ℤ) ≤ meromorphicOrderAt f a ↔
      ∀ n < k, circleLaurentCoeff f a ρ n = 0 := by
  -- Both sides say that `(z - a) ^ (-k) • f z` extends analytically across `a`: its coefficient of
  -- degree `n` is that of `f` of degree `n + k`, so this is Tau Ceti's criterion for a removable
  -- singularity.
  have hg : DifferentiableOn ℂ (fun z ↦ (z - a) ^ (-k) • f z) (eball a r \ closedBall a 0) := by
    rw [closedBall_zero]
    exact hf.sub_zpow_smul (.inl fun ha ↦ ha.2 rfl)
  have hext := (hg.hasLaurentSeriesOnAnnulus le_rfl hρ hρr).exists_analyticAt_eventuallyEq_iff
  simp only [circleLaurentCoeff_sub_zpow_smul_apply] at hext
  simp only [meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt,
    eventuallyEq_sub_zpow_smul_iff, hext]
  refine ⟨fun h n hn ↦ ?_, fun h j ↦ h _ (by omega)⟩
  -- The criterion runs over the negative degrees `-(j + 1)`, `j : ℕ`, of the shifted function. The
  -- degree `n < k` of `f` is the degree `n - k` of the shifted function, so `j = k - n - 1`.
  have hindex : -(((k - n - 1).toNat : ℤ) + 1) - -k = n := by omega
  simpa only [hindex] using h (k - n - 1).toNat

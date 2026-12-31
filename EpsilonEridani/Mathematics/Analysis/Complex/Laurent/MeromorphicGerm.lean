/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.MeromorphicGerm
import EpsilonEridani.Mathematics.Analysis.Meromorphic.OrderExtensions
import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.ZPowExtensions
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Laurent coefficients on every circle in a punctured disc of holomorphy

Tau Ceti identifies the coefficients of the formal Laurent expansion of a meromorphic germ at `a`
with the circle integrals `TauCeti.circleLaurentCoeff f a ρ n` for all sufficiently small `ρ`, with
a bound on `ρ` that depends on the representative `f`. When `f` is holomorphic on a punctured disc
of radius `r`, every `ρ` with `0 < ρ < r` will do. A single circle then serves a whole family of
functions that are holomorphic on a common punctured disc, and the coefficients can be compared
between members of the family.

Tau Ceti also shows, for a meromorphic complex-valued function and all sufficiently small `ρ`, that
the order is at least `k` exactly when the coefficients of degree less than `k` vanish
(`MeromorphicAt.eventually_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero`). For a function
holomorphic on the punctured disc of radius `r` this file states the criterion on every circle of
radius `0 < ρ < r`, for values in a complex Banach space, and with meromorphy as a part of the
conclusion instead of a hypothesis.

## Main statements

* `EpsilonEridani.coeff_laurentSeries_eq_circleLaurentCoeff`: the Laurent coefficients of
  a germ are the circle Laurent coefficients of a representative, on every circle of radius
  `0 < ρ < r`, if the representative is holomorphic on the punctured disc of radius `r`.
* `DifferentiableOn.meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero`: a
  function holomorphic on a punctured disc, with values in a complex Banach space, is meromorphic at
  the centre, of order at least `k`, if and only if its circle Laurent coefficients of degree less
  than `k` vanish on one such circle.

## References

* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.3.
-/

public section

open Filter Metric Set TauCeti Topology
open TauCeti.meromorphicGerms (laurentSeries eventually_coeff_laurentSeries_eq_circleLaurentCoeff)
open scoped ENNReal

variable {a : ℂ} {r : ℝ≥0∞} {ρ : ℝ}

namespace EpsilonEridani

/-- **Laurent coefficients on a circle of any admissible radius.** If a representative `f` of the
germ `φ` is holomorphic on the punctured disc of radius `r` about `a`, then the coefficients of the
Laurent expansion of `φ` are the circle Laurent coefficients of `f` on the circle of any radius
`0 < ρ < r`. -/
theorem coeff_laurentSeries_eq_circleLaurentCoeff {φ : meromorphicGerms ℂ a} {f : ℂ → ℂ}
    (hφ : (φ : Germ (𝓝[≠] a) ℂ) = f) (hf : DifferentiableOn ℂ f (eball a r \ {a}))
    (hρ : 0 < ρ) (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    (laurentSeries a φ).coeff n = circleLaurentCoeff f a ρ n := by
  obtain ⟨σ, hσ, hσρ⟩ := ((eventually_coeff_laurentSeries_eq_circleLaurentCoeff hφ).and
    (Ioo_mem_nhdsGT hρ)).exists
  rw [hσ n]
  have hopen : IsOpen (eball a r \ closedBall a 0) := isOpen_eball.sdiff isClosed_closedBall
  rw [← closedBall_zero] at hf
  exact circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable le_rfl hσρ.1 hρ
    ((ENNReal.ofReal_le_ofReal hσρ.2.le).trans_lt hρr) hρr countable_empty hf.continuousOn
    (fun z hz ↦ hf.differentiableAt (hopen.mem_nhds hz.1)) n

end EpsilonEridani

open EpsilonEridani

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
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (eball a r \ {a})) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (k : ℤ) :
    MeromorphicAt f a ∧ (k : WithTop ℤ) ≤ meromorphicOrderAt f a ↔
      ∀ n < k, circleLaurentCoeff f a ρ n = 0 := by
  -- Both sides say that `(z - a) ^ (-k) • f z` extends analytically across `a`: its coefficient of
  -- degree `n` is that of `f` of degree `n + k`, so this is Tau Ceti's criterion for a removable
  -- singularity.
  have hg : DifferentiableOn ℂ (fun z ↦ (z - a) ^ (-k) • f z) (eball a r \ closedBall a 0) := by
    rw [closedBall_zero]
    exact hf.sub_zpow_smul (fun ha ↦ ha.2 rfl) _
  have hext := (hg.hasLaurentSeriesOnAnnulus le_rfl hρ hρr).exists_analyticAt_eventuallyEq_iff
  simp only [circleLaurentCoeff_sub_zpow_smul_apply] at hext
  have hiff (g : ℂ → E) : f =ᶠ[𝓝[≠] a] (fun z ↦ (z - a) ^ k • g z) ↔
      (fun z ↦ (z - a) ^ (-k) • f z) =ᶠ[𝓝[≠] a] g := by
    refine eventually_congr (eventually_mem_nhdsWithin.mono fun z (hz : z ≠ a) ↦ ?_)
    simp only [zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero k (sub_ne_zero.2 hz))]
  simp only [meromorphicAt_and_le_meromorphicOrderAt_iff_exists_analyticAt, hiff, hext]
  refine ⟨fun h n hn ↦ ?_, fun h j ↦ h _ (by omega)⟩
  -- The criterion runs over the negative degrees `-(j + 1)`, `j : ℕ`, of the shifted function. The
  -- degree `n < k` of `f` is the degree `n - k` of the shifted function, so `j = k - n - 1`.
  have hindex : -(((k - n - 1).toNat : ℤ) + 1) - -k = n := by omega
  simpa only [hindex] using h (k - n - 1).toNat

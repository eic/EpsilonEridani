/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.MeromorphicGerm
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Laurent coefficients on every circle in a punctured disc of holomorphy

Tau Ceti identifies the coefficients of the formal Laurent expansion of a meromorphic germ at `a`
with the circle integrals `TauCeti.circleLaurentCoeff f a ρ n` for all sufficiently small `ρ`, with
a bound on `ρ` that depends on the representative `f`. When `f` is holomorphic on a punctured disc
of radius `r`, every `ρ < r` will do. A single circle then serves a whole family of functions that
are holomorphic on a common punctured disc, and the coefficients can be compared between members of
the family.

## Main statements

* `TauCeti.meromorphicGerms.coeff_laurentSeries_eq_circleLaurentCoeff`: the Laurent coefficients of
  a germ are the circle Laurent coefficients of a representative, on every circle in a punctured
  disc on which the representative is holomorphic.
* `TauCeti.meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero`: a function
  holomorphic on a punctured disc is meromorphic at the centre, of order at least `k`, if and only
  if its circle Laurent coefficients of degree less than `k` vanish.

## References

* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.3.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace TauCeti

variable {a : ℂ} {f : ℂ → ℂ} {r : ℝ≥0∞} {ρ : ℝ}

/-- **Laurent coefficients on a circle of any admissible radius.** If a representative `f` of the
germ `φ` is holomorphic on the punctured disc of radius `r` about `a`, then the coefficients of the
Laurent expansion of `φ` are the circle Laurent coefficients of `f` on the circle of any radius
`0 < ρ < r`. -/
theorem meromorphicGerms.coeff_laurentSeries_eq_circleLaurentCoeff {φ : meromorphicGerms ℂ a}
    (hφ : (φ : Germ (𝓝[≠] a) ℂ) = f) (hf : DifferentiableOn ℂ f (eball a r \ {a})) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (n : ℤ) :
    (laurentSeries a φ).coeff n = circleLaurentCoeff f a ρ n := by
  obtain ⟨σ, hσ, hσρ⟩ := ((eventually_coeff_laurentSeries_eq_circleLaurentCoeff hφ).and
    (Ioo_mem_nhdsGT hρ)).exists
  rw [hσ n]
  have hopen : IsOpen (eball a r \ closedBall a 0) := isOpen_eball.sdiff isClosed_closedBall
  rw [← closedBall_zero] at hf
  exact circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable le_rfl hσρ.1 hρ
    ((ENNReal.ofReal_le_ofReal hσρ.2.le).trans_lt hρr) hρr countable_empty hf.continuousOn
    (fun z hz ↦ hf.differentiableAt (hopen.mem_nhds hz.1)) n

/-- **Meromorphy and order from the Laurent coefficients.** A function holomorphic on a punctured
disc about `a` is meromorphic at `a` with order at least `k` if and only if its circle Laurent
coefficients of degree less than `k` vanish. -/
theorem meromorphicAt_and_le_meromorphicOrderAt_iff_circleLaurentCoeff_eq_zero
    (hf : DifferentiableOn ℂ f (eball a r \ {a})) (hρ : 0 < ρ)
    (hρr : ENNReal.ofReal ρ < r) (k : ℤ) :
    MeromorphicAt f a ∧ (k : WithTop ℤ) ≤ meromorphicOrderAt f a ↔
      ∀ n < k, circleLaurentCoeff f a ρ n = 0 := by
  refine ⟨fun ⟨hm, hk⟩ n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [← meromorphicGerms.coeff_laurentSeries_eq_circleLaurentCoeff
      (meromorphicGerms.coe_mk f hm) hf hρ hρr]
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [meromorphicGerms.orderTop_laurentSeries, meromorphicGerms.order_mk]
    exact (WithTop.coe_lt_coe.2 hn).trans_le hk
  · -- `(z - a) ^ (-k) * f z` has no Laurent coefficient of negative degree, so it extends
    -- analytically across `a`.
    have hg : DifferentiableOn ℂ (fun z ↦ (z - a) ^ (-k) • f z) (eball a r \ closedBall a 0) := by
      rw [closedBall_zero]
      have hsub : DifferentiableOn ℂ (fun z ↦ z - a) (eball a r \ {a}) := by fun_prop
      exact (hsub.zpow (Or.inl fun z hz ↦ sub_ne_zero.2 hz.2)).smul hf
    obtain ⟨g, hgan, hfg⟩ := (hg.hasLaurentSeriesOnAnnulus le_rfl hρ hρr
      ).exists_analyticAt_eventuallyEq_iff.2 fun j ↦ by
        rw [circleLaurentCoeff_sub_zpow_smul_apply]
        exact h _ (by omega)
    have hfeq : f =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ k • g z := by
      filter_upwards [hfg, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
      rw [← hz, smul_smul, ← zpow_add₀ (sub_ne_zero.2 hza), add_neg_cancel, zpow_zero, one_smul]
    have hpow : MeromorphicAt (fun z : ℂ ↦ (z - a) ^ k) a := by fun_prop
    refine ⟨(hpow.smul hgan.meromorphicAt).congr hfeq.symm, ?_⟩
    rw [meromorphicOrderAt_congr hfeq, fun_meromorphicOrderAt_smul hpow hgan.meromorphicAt,
      fun_meromorphicOrderAt_zpow_id_sub_const]
    exact le_add_of_nonneg_right hgan.meromorphicOrderAt_nonneg

end TauCeti

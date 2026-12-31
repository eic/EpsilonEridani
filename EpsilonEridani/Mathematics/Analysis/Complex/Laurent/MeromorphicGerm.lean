/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.MeromorphicGerm

/-!
# Laurent coefficients on every circle in a punctured disc of holomorphy

Tau Ceti identifies the coefficients of the formal Laurent expansion of a meromorphic germ at `a`
with the circle integrals `TauCeti.circleLaurentCoeff f a ρ n` for all sufficiently small `ρ`, with
a bound on `ρ` that depends on the representative `f`. When `f` is holomorphic on a punctured disc
of radius `r`, every `ρ` with `0 < ρ < r` will do. A single circle then serves a whole family of
functions that are holomorphic on a common punctured disc, and the coefficients can be compared
between members of the family.

## Main statement

* `EpsilonEridani.coeff_laurentSeries_eq_circleLaurentCoeff`: the Laurent coefficients of
  a germ are the circle Laurent coefficients of a representative, on every circle of radius
  `0 < ρ < r`, if the representative is holomorphic on the punctured disc of radius `r`.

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

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import EpsilonEridani.Mathematics.HopfAlgebra.RotaBaxter

/-!
# The pole part of a Laurent series

The *pole part* of a formal Laurent series `x = ∑ₙ xₙ Xⁿ` keeps the terms of strictly negative
degree, `polePart R x = ∑_{n < 0} xₙ Xⁿ`; it is `HahnSeries.truncLT 0` as an `R`-linear map. Read
with `X` the dimensional regulator, it is the subtraction of minimal subtraction: it removes the
poles of a regularised Feynman integral and keeps nothing of its finite part.

The pole part is an idempotent linear map whose kernel is the image of the power series and whose
range is the set of series with no term of non-negative degree. Both are closed under
multiplication, so the pole part is a Rota–Baxter operator of weight `-1`
(`EpsilonEridani.IsRotaBaxter`), with `polePart R 1 = 0`. These are the hypotheses on the
subtraction operator in the algebraic Birkhoff decomposition of a character of a connected graded
Hopf algebra with values in Laurent series.

## Main definitions

* `LaurentSeries.polePart R`: the pole part of a Laurent series over `R`.

## Main statements

* `LaurentSeries.coeff_polePart`: the coefficients of the pole part.
* `LaurentSeries.isIdempotentElem_polePart`: the pole part is a projection.
* `LaurentSeries.polePart_eq_zero_iff`: a Laurent series has no pole part if and only if it is a
  power series.
* `LaurentSeries.mem_range_id_sub_polePart_iff`: the range of `id - polePart R` is the set of power
  series.
* `LaurentSeries.mem_range_polePart_iff`: the range of the pole part is the set of Laurent series
  with no term of non-negative degree.
* `LaurentSeries.polePart_one`: the pole part of `1` is `0`.
* `LaurentSeries.isRotaBaxter_polePart`: the pole part is a Rota–Baxter operator of weight `-1`.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem I", *Commun. Math. Phys.* **210** (2000) 249, §4. Minimal subtraction as the projection
  onto the pole part.
* K. Ebrahimi-Fard, L. Guo and D. Kreimer, "Spitzer's identity and the algebraic Birkhoff
  decomposition in pQFT", *J. Phys. A* **37** (2004) 11037. The pole part as a Rota–Baxter
  operator of weight `-1`.
-/

public section

open scoped PowerSeries
open HahnSeries LinearMap EpsilonEridani

namespace LaurentSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The pole part of a Laurent series: the sum of its terms of strictly negative degree. -/
def polePart : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  HahnSeries.truncLTLinearMap R 0

variable {R}

@[simp]
theorem coeff_polePart (x : R⸨X⸩) (n : ℤ) :
    (polePart R x).coeff n = if n < 0 then x.coeff n else 0 := by
  rw [polePart, coe_truncLTLinearMap, HahnSeries.coeff_truncLT]

theorem coeff_polePart_of_neg (x : R⸨X⸩) {n : ℤ} (hn : n < 0) :
    (polePart R x).coeff n = x.coeff n := by
  simp [hn]

theorem coeff_polePart_of_nonneg (x : R⸨X⸩) {n : ℤ} (hn : 0 ≤ n) :
    (polePart R x).coeff n = 0 := by
  simp [hn.not_gt]

/-- The pole part is a projection. -/
theorem isIdempotentElem_polePart : IsIdempotentElem (polePart R) := by
  ext x n
  by_cases hn : n < 0 <;> simp [hn]

@[simp]
theorem polePart_polePart (x : R⸨X⸩) : polePart R (polePart R x) = polePart R x :=
  congr($(isIdempotentElem_polePart (R := R)) x)

/-- A power series has no pole part. -/
@[simp]
theorem polePart_coe (F : R⟦X⟧) : polePart R (F : R⸨X⸩) = 0 := by
  ext n
  by_cases hn : n < 0 <;> simp [PowerSeries.coeff_coe, hn]

@[simp]
theorem polePart_one : polePart R (1 : R⸨X⸩) = 0 := by
  simpa using polePart_coe (1 : R⟦X⟧)

/-- A Laurent series has no pole part if and only if it is a power series. -/
theorem polePart_eq_zero_iff {x : R⸨X⸩} : polePart R x = 0 ↔ ∃ F : R⟦X⟧, (F : R⸨X⸩) = x := by
  refine ⟨fun h => ⟨PowerSeries.mk fun n => x.coeff n, ?_⟩, fun ⟨F, hF⟩ => hF ▸ polePart_coe F⟩
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · simpa [PowerSeries.coeff_coe, hn] using (congrArg (HahnSeries.coeff · n) h).symm
  · lift n to ℕ using hn
    simp

/-- A Laurent series is its own pole part if and only if it has no term of non-negative degree. -/
theorem polePart_eq_self_iff {x : R⸨X⸩} : polePart R x = x ↔ ∀ n, 0 ≤ n → x.coeff n = 0 := by
  refine ⟨fun h n hn => ?_, fun h => ?_⟩
  · rw [← h, coeff_polePart_of_nonneg x hn]
  · ext n
    rcases lt_or_ge n 0 with hn | hn
    · exact coeff_polePart_of_neg x hn
    · rw [coeff_polePart_of_nonneg x hn, h n hn]

/-- The range of the pole part is the set of Laurent series with no term of non-negative degree. -/
theorem mem_range_polePart_iff {x : R⸨X⸩} :
    x ∈ range (polePart R) ↔ ∀ n, 0 ≤ n → x.coeff n = 0 := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff isIdempotentElem_polePart, polePart_eq_self_iff]

/-- A product of two Laurent series with no term of non-negative degree has none either. -/
theorem mul_mem_range_polePart {x y : R⸨X⸩} (hx : x ∈ range (polePart R))
    (hy : y ∈ range (polePart R)) : x * y ∈ range (polePart R) := by
  rw [mem_range_polePart_iff] at hx hy ⊢
  intro n hn
  by_contra hxy
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (support_mul_subset (x := x) (y := y) hxy)
  have ha' : a < 0 := lt_of_not_ge fun h => ha (hx a h)
  have hb' : b < 0 := lt_of_not_ge fun h => hb (hy b h)
  omega

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- The range of the complement `id - polePart R` of the pole part is the set of power series. -/
theorem mem_range_id_sub_polePart_iff {x : R⸨X⸩} :
    x ∈ range (LinearMap.id - polePart R) ↔ ∃ F : R⟦X⟧, (F : R⸨X⸩) = x := by
  rw [← LinearMap.IsIdempotentElem.ker_eq_range isIdempotentElem_polePart, mem_ker,
    polePart_eq_zero_iff]

/-- The pole part of Laurent series is a Rota–Baxter operator of weight `-1`: an idempotent linear
map whose range, the series with no term of non-negative degree, and whose kernel, the power
series, are both closed under multiplication. -/
theorem isRotaBaxter_polePart : IsRotaBaxter (-1 : R) (polePart R) := by
  refine (isRotaBaxter_neg_one_iff_of_isIdempotentElem isIdempotentElem_polePart).mpr
    ⟨fun _ hx _ hy => mul_mem_range_polePart hx hy, fun _ hx _ hy => ?_⟩
  obtain ⟨F, rfl⟩ := polePart_eq_zero_iff.mp (mem_ker.mp hx)
  obtain ⟨G, rfl⟩ := polePart_eq_zero_iff.mp (mem_ker.mp hy)
  exact mem_ker.mpr (polePart_eq_zero_iff.mpr ⟨F * G, PowerSeries.coe_mul F G⟩)

end Ring

end LaurentSeries

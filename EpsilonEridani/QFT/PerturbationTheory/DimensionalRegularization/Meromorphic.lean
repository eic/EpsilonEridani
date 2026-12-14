/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Meromorphic.LaurentSeries
public import EpsilonEridani.Mathematics.Analysis.Meromorphic.SimplePole
public import EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The Laurent record of a function meromorphic in the regulator

A dimensionally regularised quantity is a function `f` of the regulator `ε`, with
`d = regularizedDimension ε = 4 - ε`, meromorphic at `ε = 0`. When its order there is at least
`-1`, that is, when it has at most a simple pole, its Laurent expansion
`f(ε) = c₋₁ / ε + c₀ + O(ε)` is exactly what a `LaurentExpansionAtZero` records. This file
constructs that record and proves that it is faithful to `f`.

`LaurentExpansionAtZero.ofMeromorphicAt f hf` has as pole coefficient the real part of the
coefficient `c₋₁` of `ε⁻¹` in the Laurent expansion `TauCeti.meromorphicGerms.laurentSeries` of
the germ of `f`, as finite part the coefficient `c₀` of `ε⁰`, and as remainder the function
`f(ε) - c₋₁ / ε - c₀`. The two coefficients depend only on the germ of `f` at `0`; the remainder
is the choice of a representative. The pole coefficient of the record is real, so the record
determines `f` only when `c₋₁` is real, as it is for the integrals of real Euclidean kinematics.

The renormalisation literature writes the dimension as `d = 4 - 2 eps`, so `ε = 2 eps`, and a
function `F` of `eps` is the function `ε ↦ F (ε / 2)` of the regulator of the record. Its pole
coefficient is twice the coefficient of `eps⁻¹` in the expansion of `F`, and its finite part is
the constant coefficient of that expansion.

## Main statements

* `LaurentExpansionAtZero.ofMeromorphicAt`: the record of a function meromorphic at `ε = 0`.
* `LaurentExpansionAtZero.eval_ofMeromorphicAt`: for a real coefficient of `ε⁻¹`, the record
  evaluates to `f`.
* `LaurentExpansionAtZero.isBigO_regularPart_ofMeromorphicAt`: for a pole of order at most one,
  the remainder is `O(ε)` as `ε → 0`; in particular it tends to `0`
  (`LaurentExpansionAtZero.tendsto_regularPart_ofMeromorphicAt`).
* `LaurentExpansionAtZero.isRegular_ofMeromorphicAt_iff`: the record is regular exactly when `f`
  has no pole.
* `LaurentExpansionAtZero.poleCoeff_ofMeromorphicAt_comp_half` and
  `LaurentExpansionAtZero.finitePart_ofMeromorphicAt_comp_half`: the coefficients of the record
  of a function of `eps = ε / 2`.

## References

* G. 't Hooft and M. Veltman, *Regularization and renormalization of gauge fields*,
  Nucl. Phys. B **44** (1972) 189.
* J. C. Collins, *Renormalization*, Cambridge University Press, 1984, Chapter 4.
-/

public section

noncomputable section

open Filter Topology Asymptotics
open TauCeti
open TauCeti.meromorphicGerms (laurentSeries coeff_laurentSeries_mk_neg_one
  coeff_laurentSeries_mk_zero)

namespace EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization

namespace LaurentExpansionAtZero

variable {f : ℂ → ℂ} {hf : MeromorphicAt f 0}

/-- The **Laurent record** of a function `f` of the regulator `ε`, meromorphic at `ε = 0`. Its pole
coefficient is the real part of the coefficient `c₋₁` of `ε⁻¹` in the Laurent expansion of `f` at
`0`, its finite part is the constant coefficient `c₀`, and its remainder is
`ε ↦ f(ε) - c₋₁ / ε - c₀`. It represents `f` when `f` has at most a simple pole at `0` and `c₋₁`
is real. -/
def ofMeromorphicAt (f : ℂ → ℂ) (hf : MeromorphicAt f 0) : LaurentExpansionAtZero where
  poleCoeff := ((laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1)).re
  finitePart := (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff 0
  regularPart ε :=
    f ε - (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1) / ε -
      (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff 0

/-- The pole coefficient of the record is the real part of the coefficient of `ε⁻¹`. -/
@[simp]
theorem poleCoeff_ofMeromorphicAt :
    (ofMeromorphicAt f hf).poleCoeff =
      ((laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1)).re :=
  (rfl)

/-- The finite part of the record is the constant Laurent coefficient. -/
@[simp]
theorem finitePart_ofMeromorphicAt :
    (ofMeromorphicAt f hf).finitePart = (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff 0 :=
  (rfl)

/-- The remainder of the record is `f(ε) - c₋₁ / ε - c₀`. -/
@[simp]
theorem regularPart_ofMeromorphicAt (ε : ℝ) :
    (ofMeromorphicAt f hf).regularPart ε = f ε -
      (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1) / ε -
        (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff 0 :=
  (rfl)

/-- The record of `f` with its pole coefficient read as a complex number: for a real coefficient of
`ε⁻¹`, it is that coefficient. -/
theorem ofReal_poleCoeff_ofMeromorphicAt
    (hreal : ((laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1)).im = 0) :
    ((ofMeromorphicAt f hf).poleCoeff : ℂ) =
      (laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1) :=
  Complex.ext (by simp) (by simp [hreal])

/-- **The record evaluates to the function.** If the coefficient of `ε⁻¹` in the Laurent
expansion of `f` is real, then the record of `f` evaluates to `f` at every real `ε`. -/
theorem eval_ofMeromorphicAt
    (hreal : ((laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1)).im = 0) (ε : ℝ) :
    (ofMeromorphicAt f hf).eval ε = f ε := by
  rw [eval, Complex.ofReal_div, ofReal_poleCoeff_ofMeromorphicAt hreal, finitePart_ofMeromorphicAt,
    regularPart_ofMeromorphicAt]
  ring

/-- The real regulator approaches `0` in the complex plane through nonzero values. -/
private theorem tendsto_ofReal_nhdsNE_zero :
    Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hε => Complex.ofReal_ne_zero.2 hε⟩

/-- **The remainder is of order `ε`.** If `f` has at most a simple pole at `0`, the remainder of
its record is `O(ε)` as `ε → 0`. -/
theorem isBigO_regularPart_ofMeromorphicAt (hord : -1 ≤ meromorphicOrderAt f 0) :
    (ofMeromorphicAt f hf).regularPart =O[𝓝[≠] 0] fun ε : ℝ => ε := by
  obtain ⟨g, hg, hfg⟩ := hf.neg_one_le_meromorphicOrderAt_iff.1 hord
  -- Near `0` the remainder is `dslope g 0 ε - dslope g 0 0`, the increment of an analytic
  -- function.
  have hrem : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      dslope g 0 w - dslope g 0 0 = f w - g 0 / w - deriv g 0 := by
    filter_upwards [hfg, self_mem_nhdsWithin] with w hw (hne : w ≠ 0)
    rw [hw, dslope_of_ne _ hne, dslope_same, slope_def_field]
    simp only [sub_zero, smul_eq_mul]
    field_simp
  have hinc : (fun ε : ℝ => dslope g 0 ε - dslope g 0 0) =O[𝓝 0] fun ε : ℝ => (ε : ℂ) := by
    have h := ((hg.dslope 0).differentiableAt.isBigO_sub).comp_tendsto
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero)
    simpa [Function.comp_def] using h
  have hreal : (fun ε : ℝ => (ε : ℂ)) =O[𝓝 0] fun ε : ℝ => ε :=
    isBigO_of_le _ fun ε => by simp
  refine ((hinc.trans hreal).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [tendsto_ofReal_nhdsNE_zero.eventually hrem] with ε hε
  rw [hε, regularPart_ofMeromorphicAt, coeff_laurentSeries_mk_neg_one hf hg hfg,
    coeff_laurentSeries_mk_zero hf hg hfg]

/-- **The remainder vanishes at `ε = 0`.** If `f` has at most a simple pole at `0`, the remainder
of its record tends to `0` as `ε → 0`. -/
theorem tendsto_regularPart_ofMeromorphicAt (hord : -1 ≤ meromorphicOrderAt f 0) :
    Tendsto (ofMeromorphicAt f hf).regularPart (𝓝[≠] 0) (𝓝 0) :=
  (isBigO_regularPart_ofMeromorphicAt hord).trans_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- **Regularity of the record is the absence of a pole.** If `f` has at most a simple pole at `0`
and the coefficient of `ε⁻¹` is real, the record of `f` is regular exactly when `f` has
nonnegative order at `0`. -/
theorem isRegular_ofMeromorphicAt_iff (hord : -1 ≤ meromorphicOrderAt f 0)
    (hreal : ((laurentSeries 0 (meromorphicGerms.mk f hf)).coeff (-1)).im = 0) :
    (ofMeromorphicAt f hf).IsRegular ↔ 0 ≤ meromorphicOrderAt f 0 := by
  set L := laurentSeries 0 (meromorphicGerms.mk f hf)
  have horder : L.orderTop = meromorphicOrderAt f 0 := by
    rw [TauCeti.meromorphicGerms.orderTop_laurentSeries, TauCeti.meromorphicGerms.order_mk]
  have hre : (ofMeromorphicAt f hf).IsRegular ↔ L.coeff (-1) = 0 := by
    rw [IsRegular, ← Complex.ofReal_eq_zero, ofReal_poleCoeff_ofMeromorphicAt hreal]
  rw [hre, ← horder]
  rw [← horder] at hord
  constructor
  · intro h
    by_contra hneg
    -- An order in `[-1, 0)` is `-1`, whose coefficient is the leading one and so nonzero.
    have heq : L.orderTop = ((-1 : ℤ) : WithTop ℤ) := by
      cases hL : L.orderTop with
      | top => simp [hL] at hneg
      | coe n =>
        rw [hL, ← (by norm_cast : ((-1 : ℤ) : WithTop ℤ) = -1)] at hord
        rw [hL] at hneg
        norm_cast at hord hneg ⊢
        omega
    exact HahnSeries.coeff_orderTop_ne heq h
  · intro h
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (by exact_mod_cast (by norm_num : (-1 : ℤ) < 0)) h)

/-! ### The regulator of the renormalisation literature -/

variable {F : ℂ → ℂ}

/-- A presentation `F(w) = w⁻¹ g(w)` near `0` gives the presentation
`F(w / 2) = w⁻¹ (2 g(w / 2))`. -/
private theorem eventually_comp_half_eq {g : ℂ → ℂ}
    (hFg : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w = (w - 0)⁻¹ • g w) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), F (w / 2) = (w - 0)⁻¹ • (2 * g (w / 2)) := by
  have ht : Tendsto (fun w : ℂ => w / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.div_const 2).tendsto' 0 0 (zero_div 2)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hw => div_ne_zero hw two_ne_zero⟩
  filter_upwards [ht.eventually hFg] with w hw
  rw [hw, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, inv_div]
  ring

/-- **Pole coefficient in the regulator `eps = ε / 2`.** If `F` has at most a simple pole at
`eps = 0`, the pole coefficient of the record of `ε ↦ F (ε / 2)` is twice the real part of the
coefficient of `eps⁻¹` in the Laurent expansion of `F`. -/
theorem poleCoeff_ofMeromorphicAt_comp_half (hF : MeromorphicAt F 0)
    (hord : -1 ≤ meromorphicOrderAt F 0) (h : MeromorphicAt (fun ε => F (ε / 2)) 0) :
    (ofMeromorphicAt (fun ε => F (ε / 2)) h).poleCoeff =
      2 * ((laurentSeries 0 (meromorphicGerms.mk F hF)).coeff (-1)).re := by
  obtain ⟨g, hg, hFg⟩ := hF.neg_one_le_meromorphicOrderAt_iff.1 hord
  have hg2 : AnalyticAt ℂ (fun w => 2 * g (w / 2)) 0 :=
    analyticAt_const.mul (hg.comp_of_eq (by fun_prop) (zero_div (2 : ℂ)))
  rw [poleCoeff_ofMeromorphicAt,
    coeff_laurentSeries_mk_neg_one h hg2 (eventually_comp_half_eq hFg),
    coeff_laurentSeries_mk_neg_one hF hg hFg, zero_div]
  simp

/-- **Finite part in the regulator `eps = ε / 2`.** If `F` has at most a simple pole at `eps = 0`,
the finite part of the record of `ε ↦ F (ε / 2)` is the constant coefficient of the Laurent
expansion of `F`. -/
theorem finitePart_ofMeromorphicAt_comp_half (hF : MeromorphicAt F 0)
    (hord : -1 ≤ meromorphicOrderAt F 0) (h : MeromorphicAt (fun ε => F (ε / 2)) 0) :
    (ofMeromorphicAt (fun ε => F (ε / 2)) h).finitePart =
      (laurentSeries 0 (meromorphicGerms.mk F hF)).coeff 0 := by
  obtain ⟨g, hg, hFg⟩ := hF.neg_one_le_meromorphicOrderAt_iff.1 hord
  have hg2 : AnalyticAt ℂ (fun w => 2 * g (w / 2)) 0 :=
    analyticAt_const.mul (hg.comp_of_eq (by fun_prop) (zero_div (2 : ℂ)))
  have hd : HasDerivAt (fun w => 2 * g (w / 2)) (deriv g 0) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
    exact ((hg.differentiableAt.hasDerivAt.comp_of_eq 0 h1 (zero_div (2 : ℂ)).symm).const_mul
      2).congr_deriv (by ring)
  rw [finitePart_ofMeromorphicAt,
    coeff_laurentSeries_mk_zero h hg2 (eventually_comp_half_eq hFg),
    coeff_laurentSeries_mk_zero hF hg hFg, hd.deriv]

end LaurentExpansionAtZero

end EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Constructions.OrthantSlice
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.LIntegral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Feynman parameters

Feynman parameters write a product of inverse powers as an integral of one inverse power:

`∏ i, D i ^ (-ν i) = Γ(∑ ν) / ∏ i, Γ(ν i) * ∫ x, ∏ i, x i ^ (ν i - 1) * (∑ i, x i * D i) ^ (-∑ ν)`.

The parameters `x` are usually taken in the standard simplex. By the Cheng–Wu theorem they may range
over the slice `∑ i ∈ S, x i = 1` of the positive orthant for any nonempty set `S` of parameters.
The integral over the slice is against `orthantSliceMeasure S`.

The formula comes from integrating an exponential along the rays of the orthant, where it gives a
Gamma integral. This step, `lintegral_orthant_mul_exp_neg`, is stated for a general homogeneous
weight and exponent, so that it also applies to the parametric representation of a Feynman integral.

## Main results

* `lintegral_orthant_mul_exp_neg`: radial integration of `w * exp (-D)` for homogeneous `w`, `D`.
* `prod_ofReal_rpow_neg_eq_lintegral` and `prod_rpow_neg_eq_integral`: Feynman's formula, in `ℝ≥0∞`
  and in `ℝ`.
* `rpow_neg_mul_rpow_neg_eq_integral`: the case of two denominators as an integral over `[0, 1]`.

## References

* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2-3.
* H. Cheng and T. T. Wu, *Expanding Protons: Scattering at High Energies*, MIT Press (1987),
  appendix on Feynman parameters.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EpsilonEridani

variable {ι : Type*} [Fintype ι] {S : Finset ι}

/-- **Radial integration of an exponential.** Let `w` be homogeneous of degree `s - n` on the
positive orthant in `n` coordinates, with `0 < s`, and let `D` be homogeneous of degree one. The
integral of `w * exp (-D)` over the orthant is `Γ(s)` times the integral of `w * D ^ (-s)` over the
slice `∑ i ∈ S, x i = 1`, for every nonempty `S`. Where `D ≤ 0`, the power `D ^ (-s)` is `∞`. -/
theorem lintegral_orthant_mul_exp_neg (hS : S.Nonempty) {s : ℝ} (hs : 0 < s)
    {w : (ι → ℝ) → ℝ≥0∞} {D : (ι → ℝ) → ℝ} (hw : Measurable w) (hD : Measurable D)
    (hwhom : ∀ t : ℝ, 0 < t → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      ENNReal.ofReal (t ^ Fintype.card ι) * w (t • x) = ENNReal.ofReal (t ^ s) * w x)
    (hDhom : ∀ t : ℝ, 0 < t → ∀ x : ι → ℝ, (∀ i, 0 < x i) → D (t • x) = t * D x) :
    ∫⁻ x in univ.pi fun _ => Ioi 0, w x * ENNReal.ofReal (Real.exp (-D x)) =
      ENNReal.ofReal (Real.Gamma s) *
        ∫⁻ x, w x * ENNReal.ofReal (D x) ^ (-s) ∂orthantSliceMeasure S := by
  rw [lintegral_orthant_eq_lintegral_orthantSliceMeasure hS (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae ((ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => ?_)
  have hn : Fintype.card ι ≠ 0 := (Fintype.card_pos_iff.mpr ⟨hS.choose⟩).ne'
  have hray (t : ℝ) (ht : 0 < t) : ENNReal.ofReal (t ^ (Fintype.card ι - 1)) * w (t • x) =
      ENNReal.ofReal (t ^ (s - 1)) * w x := by
    have h := hwhom t ht x hx.1
    have hts : t ^ s = t ^ (s - 1) * t := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    rw [← pow_sub_one_mul hn t, hts,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      mul_right_comm, mul_right_comm _ (ENNReal.ofReal t)] at h
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp h
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
        (w (t • x) * ENNReal.ofReal (Real.exp (-D (t • x))))
      = ∫⁻ t in Ioi (0 : ℝ), w x *
          ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(D x * t))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [← mul_assoc, hray t ht, hDhom t ht x hx.1, ENNReal.ofReal_mul (by positivity),
          mul_comm t, mul_comm _ (w x), mul_assoc]
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_rpow_mul_exp_neg_mul_Ioi hs,
          mul_left_comm]

/-- On the positive orthant in `n` coordinates, the product of the powers `x i ^ (ν i - 1)` is
homogeneous of degree `∑ i, ν i - n`. -/
theorem ofReal_pow_card_mul_prod_rpow_sub_one {t : ℝ} (ht : 0 < t) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (ν : ι → ℝ) :
    ENNReal.ofReal (t ^ Fintype.card ι) * ∏ i, ENNReal.ofReal ((t • x) i ^ (ν i - 1)) =
      ENNReal.ofReal (t ^ ∑ i, ν i) * ∏ i, ENNReal.ofReal (x i ^ (ν i - 1)) := by
  have hpow : t ^ Fintype.card ι * ∏ i, (t * x i) ^ (ν i - 1) =
      t ^ (∑ i, ν i) * ∏ i, x i ^ (ν i - 1) := by
    simp only [Real.mul_rpow ht.le (hx _).le, Finset.prod_mul_distrib]
    rw [← mul_assoc, ← Real.rpow_sum_of_pos ht, ← Real.rpow_natCast, ← Real.rpow_add ht]
    simp [Finset.sum_sub_distrib]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (mul_pos ht (hx i)).le _,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (hx i).le _,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hpow]

/-- **Feynman's formula in `ℝ≥0∞`.** The parameters `x` range over the slice `∑ i ∈ S, x i = 1` of
the positive orthant, for an arbitrary nonempty set `S` of them. The identity holds for all real
`D`: a factor with `D i ≤ 0` is infinite, and then both sides are. -/
theorem prod_ofReal_rpow_neg_eq_lintegral (hS : S.Nonempty) {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    (D : ι → ℝ) :
    ∏ i, ENNReal.ofReal (D i) ^ (-ν i) =
      ENNReal.ofReal (Real.Gamma (∑ i, ν i)) / (∏ i, ENNReal.ofReal (Real.Gamma (ν i))) *
        ∫⁻ x, (∏ i, ENNReal.ofReal (x i ^ (ν i - 1))) *
          ENNReal.ofReal (∑ i, x i * D i) ^ (-∑ i, ν i) ∂orthantSliceMeasure S := by
  have hν' : 0 < ∑ i, ν i := Finset.sum_pos (fun i _ => hν i) (hS.mono S.subset_univ)
  have hΓ : ∏ i, ENNReal.ofReal (Real.Gamma (ν i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos (hν i))).ne'
  have hprod : ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ),
      (∏ i, ENNReal.ofReal (x i ^ (ν i - 1))) * ENNReal.ofReal (Real.exp (-∑ i, x i * D i)) =
        (∏ i, ENNReal.ofReal (Real.Gamma (ν i))) * ∏ i, ENNReal.ofReal (D i) ^ (-ν i) := by
    rw [← Finset.prod_mul_distrib, volume_pi, Measure.restrict_pi_pi]
    simp only [← lintegral_rpow_mul_exp_neg_mul_Ioi (hν _)]
    rw [← TauCeti.lintegral_fintype_prod_eq_prod _ (fun i => by fun_prop),
      ← Measure.restrict_pi_pi]
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun x hx => ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm (x i), ENNReal.ofReal_mul (Real.rpow_nonneg (hx i (Set.mem_univ i)).le _)]
  rw [← ENNReal.mul_div_right_comm]
  refine (ENNReal.eq_div_iff hΓ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)).mpr ?_
  rw [← hprod]
  exact lintegral_orthant_mul_exp_neg hS hν' (by fun_prop) (by fun_prop)
    (fun t ht x hx => ofReal_pow_card_mul_prod_rpow_sub_one ht hx ν)
    fun t _ x _ => by simp [Finset.mul_sum, mul_assoc]

/-- **Feynman's formula.** A product of inverse powers of positive numbers `D i` is the integral of
one inverse power of their combination `∑ i, x i * D i`. The parameters `x` range over the slice
`∑ i ∈ S, x i = 1` of the positive orthant, for an arbitrary nonempty set `S` of them. -/
theorem prod_rpow_neg_eq_integral (hS : S.Nonempty) {ν D : ι → ℝ} (hν : ∀ i, 0 < ν i)
    (hD : ∀ i, 0 < D i) :
    ∏ i, D i ^ (-ν i) = Real.Gamma (∑ i, ν i) / (∏ i, Real.Gamma (ν i)) *
      ∫ x, (∏ i, x i ^ (ν i - 1)) * (∑ i, x i * D i) ^ (-∑ i, ν i) ∂orthantSliceMeasure S := by
  have hsum (x : ι → ℝ) (hx : ∀ i, 0 < x i) : 0 < ∑ i, x i * D i :=
    Finset.sum_pos (fun i _ => mul_pos (hx i) (hD i)) (hS.mono S.subset_univ)
  have hprod (x : ι → ℝ) (hx : ∀ i, 0 < x i) : 0 ≤ ∏ i, x i ^ (ν i - 1) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i).le _
  have h := congrArg ENNReal.toReal (prod_ofReal_rpow_neg_eq_lintegral hS hν D)
  have hΓ (r : ℝ) (hr : 0 < r) : (ENNReal.ofReal (Real.Gamma r)).toReal = Real.Gamma r :=
    ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos hr).le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_prod, ← ENNReal.toReal_rpow,
    hΓ _ (hν _), hΓ _ (Finset.sum_pos (fun i _ => hν i) (hS.mono S.subset_univ)),
    ENNReal.toReal_ofReal (hD _).le] at h
  rw [h, integral_eq_lintegral_of_nonneg_ae
    ((ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => mul_nonneg (hprod x hx.1)
      (Real.rpow_nonneg (hsum x hx.1).le _)) (by fun_prop)]
  refine congrArg _ (congrArg _
    (lintegral_congr_ae ((ae_orthantSliceMeasure_pos_and_sum_eq_one hS).mono fun x hx => ?_)))
  dsimp only
  rw [ENNReal.ofReal_mul (hprod x hx.1), ENNReal.ofReal_rpow_of_pos (hsum x hx.1),
    ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (hx.1 i).le _]

/-- **Feynman's formula for two denominators**, with one parameter in the unit interval. For
`A = B = 1` the integral is Euler's beta integral. -/
theorem rpow_neg_mul_rpow_neg_eq_integral {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A)
    (hB : 0 < B) :
    A ^ (-a) * B ^ (-b) = Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) *
      ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) *
        (x * A + (1 - x) * B) ^ (-(a + b)) := by
  have h := prod_rpow_neg_eq_integral (ν := ![a, b]) (D := ![A, B]) Finset.univ_nonempty
    (by simp [Fin.forall_fin_two, ha, hb]) (by simp [Fin.forall_fin_two, hA, hB])
  rw [orthantSliceMeasure_univ_fin_two, integral_map (by fun_prop)
    (Measurable.aestronglyMeasurable (by fun_prop))] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

end EpsilonEridani

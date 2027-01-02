/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Constructions.Pi
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.LIntegral
import EpsilonEridani.Mathematics.MeasureTheory.MeasurableSpace.Pi.SplitAtExtensions
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Lebesgue measure on the slices of the positive orthant

Let `S` be a nonempty finite set of coordinates of `ι → ℝ`. Every point of the open positive orthant
is `t • x` for exactly one `t > 0` and one point `x` of the slice `∑ i ∈ S, x i = 1` of the orthant.
This file defines the measure on the slice for which Lebesgue measure on the orthant is the product
of this measure and `t ^ (n - 1) dt`, where `n` is the number of coordinates. For the set of all
coordinates the slice is the relative interior of the standard simplex. For a smaller set it is
unbounded.

The definition follows that of the surface measure `MeasureTheory.Measure.toSphere` on the unit
sphere: the measure of a part of the slice is `n` times the volume of the cone over it with apex
`0`. No coordinate is singled out in it. In the coordinates other than a fixed `i ∈ S`, the slice
measure is Lebesgue measure (`orthantSliceMeasure_eq_map`).

The slices carry the parameters that combine the denominators of a Feynman integral. The integrand
is then homogeneous of degree `-n`, and its integral is the same over all slices. This freedom to
choose the slice is the Cheng–Wu theorem.

## Main definitions

* `orthantSliceMeasure S`: the measure on the slice `∑ i ∈ S, x i = 1` of the positive orthant.

## Main results

* `orthantSliceMeasure_eq_map`: the slice measure is Lebesgue measure in all coordinates but one.
* `lintegral_orthant_eq_lintegral_orthantSliceMeasure`: the radial decomposition of an integral over
  the positive orthant.
* `lintegral_orthant_mul_exp_neg`: radial integration of `w * exp (-D)` for homogeneous `w` and `D`,
  which gives a Gamma function.
* `lintegral_orthantSliceMeasure_eq_of_homogeneous`: the Cheng–Wu theorem.

## References

* H. Cheng and T. T. Wu, *Expanding Protons: Scattering at High Energies*, MIT Press (1987),
  appendix on Feynman parameters.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EpsilonEridani

variable {ι : Type*} [Fintype ι] {S : Finset ι}

/-- The measure on the slice `∑ i ∈ S, x i = 1` of the open positive orthant of `ι → ℝ`, as a
measure on `ι → ℝ`. The measure of a part of the slice is the number of coordinates times the
Lebesgue measure of the cone over it with apex `0`. The definition is meant for nonempty `S`. -/
noncomputable def orthantSliceMeasure (S : Finset ι) : Measure (ι → ℝ) :=
  (Fintype.card ι : ℝ≥0∞) •
    (volume.restrict {x : ι → ℝ | (∀ i, 0 < x i) ∧ ∑ i ∈ S, x i < 1}).map
      fun x => (∑ i ∈ S, x i)⁻¹ • x

theorem orthantSliceMeasure_def (S : Finset ι) :
    orthantSliceMeasure S = (Fintype.card ι : ℝ≥0∞) •
      (volume.restrict {x : ι → ℝ | (∀ i, 0 < x i) ∧ ∑ i ∈ S, x i < 1}).map
        fun x => (∑ i ∈ S, x i)⁻¹ • x :=
  (rfl)

instance : SFinite (orthantSliceMeasure S) := by
  rw [orthantSliceMeasure_def]
  infer_instance

/-- The slice measure on the standard simplex is finite. -/
instance : IsFiniteMeasure (orthantSliceMeasure (Finset.univ : Finset ι)) := by
  have hsub : {x : ι → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} ⊆ Icc 0 1 := fun x hx =>
    ⟨fun i => (hx.1 i).le, fun i =>
      (Finset.single_le_sum (fun j _ => (hx.1 j).le) (Finset.mem_univ i)).trans hx.2.le⟩
  have : IsFiniteMeasure (volume.restrict {x : ι → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset hsub isCompact_Icc.measure_ne_top)
  rw [orthantSliceMeasure_def]
  exact Measure.smul_finite _ (ENNReal.natCast_ne_top _)

omit [Fintype ι] in
private theorem measurableSet_orthant_sum_lt_one [Countable ι] (S : Finset ι) :
    MeasurableSet {x : ι → ℝ | (∀ i, 0 < x i) ∧ ∑ i ∈ S, x i < 1} := by
  measurability

/-- Almost every point for the slice measure lies in the slice. -/
theorem ae_orthantSliceMeasure_pos_and_sum_eq_one (hS : S.Nonempty) :
    ∀ᵐ x ∂orthantSliceMeasure S, (∀ i, 0 < x i) ∧ ∑ i ∈ S, x i = 1 := by
  rw [orthantSliceMeasure_def]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (by fun_prop) (by measurability)]
  refine (ae_restrict_mem (measurableSet_orthant_sum_lt_one S)).mono fun x hx => ?_
  have hpos : 0 < ∑ i ∈ S, x i := Finset.sum_pos (fun i _ => hx.1 i) hS
  refine ⟨fun i => mul_pos (inv_pos.mpr hpos) (hx.1 i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hpos.ne'

section Coordinates

variable [DecidableEq ι]

/-- The point of the ray through a point of the slice that has coordinate sum `t`. -/
private theorem piSplitAt_symm_smul (S : Finset ι) (i : ι) (t : ℝ) (y : {j // j ≠ i} → ℝ) :
    (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm (t - ∑ j with j.val ∈ S, (t • y) j, t • y) =
      t • (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm (1 - ∑ j with j.val ∈ S, y j, y) := by
  ext j
  by_cases hj : j = i <;> simp [hj, mul_sub, Finset.mul_sum]

/-- Let `x` be the point with coordinates `y` and `i`-th coordinate `1` minus the sum of the `y j`
over `S`. Then `t • x` is in the positive orthant if and only if `t` and `y` are positive and that
sum is less than `1`. -/
private theorem smul_piSplitAt_symm_pos_iff (S : Finset ι) (i : ι) (t : ℝ)
    (y : {j // j ≠ i} → ℝ) :
    (∀ k, 0 < (t • (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm
      (1 - ∑ j with j.val ∈ S, y j, y)) k) ↔
      0 < t ∧ (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ S, y j < 1 := by
  rw [← piSplitAt_symm_smul,
    MeasurableEquiv.forall_piSplitAt_symm_apply (P := fun _ s => 0 < s)]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hσ : 0 ≤ t * ∑ j with j.val ∈ S, y j :=
      Finset.mul_sum _ _ t ▸ Finset.sum_nonneg fun j _ => (h₂ j).le
    have ht : 0 < t := by linarith
    exact ⟨ht, fun j => pos_of_mul_pos_right (h₂ j) ht.le, by nlinarith⟩
  · rintro ⟨ht, hy, hσ⟩
    exact ⟨by nlinarith, fun j => mul_pos ht (hy j)⟩

/-- A function on the positive orthant, extended by zero, in the coordinates of
`piSplitAt_symm_smul`. -/
private theorem indicator_orthant_piSplitAt_symm (S : Finset ι) (i : ι) (f : (ι → ℝ) → ℝ≥0∞)
    (t : ℝ) (y : {j // j ≠ i} → ℝ) :
    (univ.pi fun _ => Ioi 0).indicator f ((MeasurableEquiv.piSplitAt i fun _ => ℝ).symm
      (t - ∑ j with j.val ∈ S, (t • y) j, t • y)) =
      (Ioi (0 : ℝ)).indicator (fun t =>
        {y : {j // j ≠ i} → ℝ | (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ S, y j < 1}.indicator
          (fun y => f (t • (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm
            (1 - ∑ j with j.val ∈ S, y j, y))) y) t := by
  classical
  simp only [piSplitAt_symm_smul, indicator_apply, Set.mem_univ_pi, mem_Ioi,
    smul_piSplitAt_symm_pos_iff, Set.mem_ofPred_eq, ite_and]

/-- The radial decomposition of the positive orthant in the coordinates `y` of the slice other than
the `i`-th one. -/
private theorem lintegral_orthant_eq_lintegral_piSplitAt (S : Finset ι) (i : ι)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in univ.pi fun _ => Ioi 0, f x =
      ∫⁻ y in {y : {j // j ≠ i} → ℝ | (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ S, y j < 1},
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
          f (t • (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm
            (1 - ∑ j with j.val ∈ S, y j, y)) := by
  let κ := {j // j ≠ i}
  let φ : ℝ × (κ → ℝ) → ι → ℝ := (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm
  let σ (y : κ → ℝ) : ℝ := ∑ j with j.val ∈ S, y j
  let D : Set (κ → ℝ) := {y | (∀ j, 0 < y j) ∧ σ y < 1}
  have hφ : MeasurePreserving φ (volume.prod volume) volume :=
    (TauCeti.measurePreserving_piSplitAt (fun _ : ι => volume) i).symm
  have hφm : Measurable φ := hφ.measurable
  have hσm : Measurable σ := by fun_prop
  have hD : MeasurableSet D := by measurability
  have hO : MeasurableSet (univ.pi fun _ : ι => Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  let g : (ι → ℝ) → ℝ≥0∞ := (univ.pi fun _ => Ioi 0).indicator f
  have hg : Measurable g := hf.indicator hO
  have hcard : Module.finrank ℝ (κ → ℝ) = Fintype.card ι - 1 := by
    simp [κ, Fintype.card_subtype_compl]
  have hval (t : ℝ) (y : κ → ℝ) : g (φ (t - σ (t • y), t • y)) =
      (Ioi (0 : ℝ)).indicator (fun t => D.indicator (fun y => f (t • φ (1 - σ y, y))) y) t :=
    indicator_orthant_piSplitAt_symm S i f t y
  calc ∫⁻ x in univ.pi fun _ => Ioi 0, f x = ∫⁻ x, g x := (lintegral_indicator hO f).symm
    _ = ∫⁻ p, g (φ p) ∂(volume.prod volume) := (hφ.lintegral_comp hg).symm
    _ = ∫⁻ y, ∫⁻ s, g (φ (s, y)) := lintegral_prod_symm _ (hg.comp hφm).aemeasurable
    _ = ∫⁻ y, ∫⁻ t, g (φ (t - σ y, y)) :=
      lintegral_congr fun y => (lintegral_sub_right_eq_self (fun s => g (φ (s, y))) (σ y)).symm
    _ = ∫⁻ t, ∫⁻ y, g (φ (t - σ y, y)) := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ t, (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
          ∫⁻ y in D, f (t • φ (1 - σ y, y))) t := by
      refine lintegral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun t ht => ?_)
      have h := Measure.lintegral_comp_smul volume (fun y => g (φ (t - σ y, y))) ht
      simp only [hval, hcard] at h
      by_cases ht' : t ∈ Ioi (0 : ℝ)
      · have ht₀ : 0 < t := ht'
        simp only [indicator_of_mem ht', lintegral_indicator hD] at h ⊢
        rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
          mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      · simp only [indicator_of_notMem ht', lintegral_zero] at h ⊢
        exact (mul_eq_zero.mp h.symm).resolve_left
          (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ht)))).ne'
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in D, ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
          f (t • φ (1 - σ y, y)) := by
      rw [lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun t => (lintegral_const_mul _ (by fun_prop)).symm
    _ = _ := lintegral_lintegral_swap (by fun_prop)

/-- **The slice measure in coordinates.** For `i ∈ S`, the slice measure is Lebesgue measure in the
coordinates other than the `i`-th one, which is `1` minus the sum of the other coordinates
in `S`. -/
theorem orthantSliceMeasure_eq_map {i : ι} (hi : i ∈ S) :
    orthantSliceMeasure S =
      (volume.restrict {y : {j // j ≠ i} → ℝ | (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ S, y j < 1}).map
        fun y => (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm
          (1 - ∑ j with j.val ∈ S, y j, y) := by
  have hD := measurableSet_orthant_sum_lt_one S
  have : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [orthantSliceMeasure_def, lintegral_smul_measure, lintegral_map hf (by fun_prop),
    lintegral_map hf (by fun_prop)]
  let C : Set (ι → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i ∈ S, x i < 1}
  let ψ (y : {j // j ≠ i} → ℝ) : ι → ℝ :=
    (MeasurableEquiv.piSplitAt i fun _ => ℝ).symm (1 - ∑ j with j.val ∈ S, y j, y)
  have hψ : Measurable ψ := by fun_prop
  have hF : Measurable fun x : ι → ℝ => f ((∑ i ∈ S, x i)⁻¹ • x) := hf.comp (by fun_prop)
  have hsub : C ∩ univ.pi (fun _ => Ioi 0) = C := inter_eq_left.mpr fun x hx j _ => hx.1 j
  -- on the ray through a point of the slice, the integrand is constant up to the slice
  have hinner (y : {j // j ≠ i} → ℝ) (hy : (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ S, y j < 1) :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
        C.indicator (fun x => f ((∑ i ∈ S, x i)⁻¹ • x)) (t • ψ y) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * f (ψ y) := by
    have hsum : ∑ j ∈ S, ψ y j = 1 := by
      rw [MeasurableEquiv.sum_piSplitAt_symm_apply hi, sub_add_cancel]
    have hpos : ∀ j, 0 < ψ y j := MeasurableEquiv.forall_piSplitAt_symm_apply
      (P := fun _ s => 0 < s) |>.mpr ⟨sub_pos.mpr hy.2, hy.1⟩
    have hsum' (t : ℝ) : ∑ j ∈ S, (t • ψ y) j = t := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
    have hcone : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (Fintype.card ι - 1)) =
        (Fintype.card ι : ℝ≥0∞)⁻¹ := by
      rw [TauCeti.lintegral_ofReal_pow_Ioo _ zero_le_one, ← Nat.cast_add_one,
        Nat.sub_add_cancel Fintype.card_pos, one_pow, one_div,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
    rw [← hcone, ← lintegral_mul_const _ (by fun_prop),
      ← Iio_inter_Ioi, ← setLIntegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hmem : t • ψ y ∈ C ↔ t ∈ Iio (1 : ℝ) := by
      simp only [C, Set.mem_ofPred_eq, hsum', mem_Iio, and_iff_right_iff_imp]
      exact fun _ j => mul_pos ht (hpos j)
    by_cases h1 : t ∈ Iio (1 : ℝ)
    · simp only [indicator_of_mem h1, indicator_of_mem (hmem.mpr h1), hsum',
        inv_smul_smul₀ ht.ne']
    · simp only [indicator_of_notMem h1, indicator_of_notMem (hmem.not.mpr h1), mul_zero]
  calc (Fintype.card ι : ℝ≥0∞) • ∫⁻ x in C, f ((∑ i ∈ S, x i)⁻¹ • x)
      = (Fintype.card ι : ℝ≥0∞) * ∫⁻ x in univ.pi fun _ => Ioi 0,
          C.indicator (fun x => f ((∑ i ∈ S, x i)⁻¹ • x)) x := by
        rw [setLIntegral_indicator hD, hsub, smul_eq_mul]
    _ = (Fintype.card ι : ℝ≥0∞) * ∫⁻ y in {y : {j // j ≠ i} → ℝ |
          (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ S, y j < 1}, (Fintype.card ι : ℝ≥0∞)⁻¹ * f (ψ y) := by
        rw [lintegral_orthant_eq_lintegral_piSplitAt S i (hF.indicator hD)]
        exact congrArg _ (setLIntegral_congr_fun (by measurability) hinner)
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop : Measurable fun y => f (ψ y)), ← mul_assoc,
          ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

end Coordinates

/-- **Radial decomposition of the positive orthant.** An integral over the positive orthant is the
integral over the slice `∑ i ∈ S, x i = 1` of the integrals along the rays `t • x`, with Jacobian
`t ^ (n - 1)` in `n` coordinates. -/
theorem lintegral_orthant_eq_lintegral_orthantSliceMeasure (hS : S.Nonempty)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in univ.pi fun _ => Ioi 0, f x =
      ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Fintype.card ι - 1)) * f (t • x))
        ∂orthantSliceMeasure S := by
  classical
  obtain ⟨i, hi⟩ := hS
  rw [lintegral_orthant_eq_lintegral_piSplitAt S i hf, orthantSliceMeasure_eq_map hi,
    lintegral_map (Measurable.lintegral_prod_right (by fun_prop)) (by fun_prop)]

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

/-- **The Cheng–Wu theorem.** The integral of a function that is homogeneous of degree minus the
number of coordinates is the same over all slices of the positive orthant. -/
theorem lintegral_orthantSliceMeasure_eq_of_homogeneous {T : Finset ι} (hS : S.Nonempty)
    (hT : T.Nonempty) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      ENNReal.ofReal (t ^ Fintype.card ι) * f (t • x) = f x) :
    ∫⁻ x, f x ∂orthantSliceMeasure S = ∫⁻ x, f x ∂orthantSliceMeasure T := by
  -- Both integrals are the integral of `f x * u * exp (-u)` over the orthant, `u = ∑ i ∈ T, x i`.
  have key {R : Finset ι} (hR : R.Nonempty) :
      ∫⁻ x in univ.pi fun _ => Ioi 0, f x * ENNReal.ofReal (∑ i ∈ T, x i) *
        ENNReal.ofReal (Real.exp (-∑ i ∈ T, x i)) = ∫⁻ x, f x ∂orthantSliceMeasure R := by
    have hsum (t : ℝ) (x : ι → ℝ) : ∑ i ∈ T, (t • x) i = t * ∑ i ∈ T, x i := by
      simp [Finset.mul_sum]
    rw [lintegral_orthant_mul_exp_neg hR one_pos (by fun_prop) (by fun_prop)
      (fun t ht x hx => ?_) (fun t _ x _ => hsum t x), Real.Gamma_one, ENNReal.ofReal_one, one_mul]
    · refine lintegral_congr_ae
        ((ae_orthantSliceMeasure_pos_and_sum_eq_one hR).mono fun x hx => ?_)
      have hu : 0 < ∑ i ∈ T, x i := Finset.sum_pos (fun i _ => hx.1 i) hT
      dsimp only
      rw [ENNReal.rpow_neg_one, mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top, mul_one]
    · rw [hsum, ENNReal.ofReal_mul ht.le, ← hhom t ht x hx, Real.rpow_one]
      ring
  rw [← key hS, key hT]

/-- **The slice of the orthant in two coordinates** is the open unit interval, and the slice
measure is Lebesgue measure on it. -/
theorem orthantSliceMeasure_univ_fin_two :
    orthantSliceMeasure (Finset.univ : Finset (Fin 2)) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun t => ![t, 1 - t] := by
  let _ : Unique {j : Fin 2 // j ≠ 1} := ⟨⟨⟨0, by decide⟩⟩, fun j => Subtype.ext (by grind)⟩
  have he := volume_preserving_piUnique fun _ : {j : Fin 2 // j ≠ 1} => ℝ
  have hD : {y : {j : Fin 2 // j ≠ 1} → ℝ |
      (∀ j, 0 < y j) ∧ ∑ j with j.val ∈ (Finset.univ : Finset (Fin 2)), y j < 1} =
      MeasurableEquiv.piUnique (fun _ : {j : Fin 2 // j ≠ 1} => ℝ) ⁻¹' Ioo 0 1 := by
    ext y
    simp [Unique.forall_iff]
  rw [orthantSliceMeasure_eq_map (Finset.mem_univ 1), hD,
    ← (he.restrict_preimage measurableSet_Ioo).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  congr 1
  ext y j
  fin_cases j
  · simpa using congrArg y (Unique.eq_default _)
  · simp

end EpsilonEridani

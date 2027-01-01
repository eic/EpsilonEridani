/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.RealEmission
import EpsilonEridani.Mathematics.TailIntegral

/-!
# Pairs of partons from a leading-order splitting

As the scale rises, a parton `j` of the target splits as `j → i + k`. The rate per unit of log
scale, and per `α_s / 2π`, for finding `i` at the momentum fraction `x` and the emitted `k` at `w`
is

`G_ik(x, w) = ∑_j R_{j → ik}(x / (x + w)) f_j(x + w) / (x + w)`,

where the parent carries `x + w` and `i` keeps the fraction `x / (x + w)` of it
(`splittingPairDensity`). The momentum of the emitted partons is fixed by the evolution kernels
alone (`splittingMomentum_eq_sub`):

`∑_k ∫₀^{1-x} w G_ik(x, w) dw = (1 - x) ∑_j (P_ij ⊗ f_j)(x) - ∑_j (P_ij ⊗ (1 - y) f_j)(x)`.

The test function at `x` of the density `(y - x) f y`, with `y - x` the momentum of the emitted
parton, vanishes at `z = 1`. Where the integrals converge, this removes the subtraction of the plus
prescription and the `δ(1 - z)` term, and keeps the ordinary pole `p / (1 - z)`.

## Main definitions

* `splittingPairDensity c f i k x w`: the density `G_ik(x, w)` of the pair of partons.
* `splittingMomentum c f i x`: the momentum of the partons emitted together with `i` at `x`.

## Main results

* `one_sub_mul_convolve_loKernelMatrix_sub`, `splittingMomentum_eq_sub`: the momentum balance of one
  kernel, and the momentum of the emitted partons, where the integrals converge.
* `splittingPairDensity_swap`: the exchange of the two partons.
* `splittingMomentum_pos`: when the emitted partons carry positive momentum.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive
  hard processes in QCD*, Phys. Lett. B323 (1994) 201.
* G. Camici, M. Grazzini and L. Trentadue, *Fracture functions and jet calculus*, Phys. Lett. B439
  (1998) 382, §3, eq. (29): the momentum balance of one splitting, integrated over `z`.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-! ### The momentum balance -/

/-- On a test function `φ` with `φ 1 = 0`, every entry of the leading-order kernel matrix acts as
the integral against the unregularised kernel, when `φ z / z` is integrable on `[0, 1]`, as well as
`φ z / (1 - z)` for an entry with a plus part. -/
theorem loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero (s t : Species Flavor)
    {φ : ℝ → ℝ} (h1 : φ 1 = 0) (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    loKernelMatrix c s t φ = ∫ z in (0 : ℝ)..1, loUnregularizedKernelMatrix c s t z * φ z := by
  simp only [loKernelMatrix_def, loUnregularizedKernelMatrix_apply]
  exact flavorBlindMatrix_induction₃ (p := fun (C : CoefficientFunctional) (r : ℝ → ℝ) (a : ℝ) =>
      IntervalIntegrable (fun z => r z * φ z) volume 0 1 →
      (a = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) →
      C φ = ∫ z in (0 : ℝ)..1, (r z + a * (1 - z)⁻¹) * φ z) (fun _ _ => by simp)
    ((pqq c).pairing_eq_integral_of_apply_one_eq_zero h1)
    ((pqg c).pairing_eq_integral_of_apply_one_eq_zero h1)
    ((pgq c).pairing_eq_integral_of_apply_one_eq_zero h1)
    ((pgg c).pairing_eq_integral_of_apply_one_eq_zero h1) s t
    (intervalIntegrable_flavorBlindMatrix_regular_mul c s t hφ) hφ₁

/-- **The momentum balance of the leading-order kernels.** At `0 < x ≤ 1` let the test function of
`f` be integrable and, if `x < 1` and the entry has a plus part, let the integral of
`[1 / (1 - z)]₊` in the convolution with `f` converge. Then
`(1 - x) (P_st ⊗ f)(x) - (P_st ⊗ (1 - y) f)(x)` is the integral of the unregularised kernel weighted
by the momentum `y - x` of the emitted parton, with `y = x / z`. The weight vanishes at `z = 1`,
which removes the plus subtraction and the `δ(1 - z)` term and keeps the pole. Integrated over `z`
at fixed `y` and summed over the emitted species, this is eq. (29) of Camici et al. -/
theorem one_sub_mul_convolve_loKernelMatrix_sub (s t : Species Flavor) {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1)
    (hplus : x < 1 → flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction f x z - f x)) volume 0 1) :
    (1 - x) * CoefficientFunctional.convolve (loKernelMatrix c s t) f x -
        CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (1 - y) * f y) x =
      ∫ z in (0 : ℝ)..1, loUnregularizedKernelMatrix c s t z *
        mellinTestFunction (fun y => (y - x) * f y) x z := by
  have hψ := intervalIntegrable_mellinTestFunction_sub_mul_div hx.1 hf
  have hψ₁ := intervalIntegrable_inv_one_sub_mul_mellinTestFunction_sub_mul hx.1 hf
  have h1 : mellinTestFunction (fun y => (y - x) * f y) x 1 = 0 := by
    rw [mellinTestFunction_one _ hx.2, sub_self, zero_mul]
  have hφ₁ : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
      (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ *
        (((1 - x) • mellinTestFunction f x) z - ((1 - x) • mellinTestFunction f x) 1))
          volume 0 1 := by
    rcases hx.2.eq_or_lt with rfl | hx1
    · exact .inr (by simp)
    refine (hplus hx1).imp_right fun h => (h.const_mul (1 - x)).congr fun z _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mellinTestFunction_one f hx.2]
    ring
  have hcancel : CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (1 - y) * f y) x =
      (1 - x) * CoefficientFunctional.convolve (loKernelMatrix c s t) f x -
        CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (y - x) * f y) x := by
    simp only [CoefficientFunctional.convolve_def, mellinTestFunction_one_sub_mul,
      mellinTestFunction_const_mul]
    rw [loKernelMatrix_apply_sub c s t
      (((intervalIntegrable_mellinTestFunction_div hx.1 hf).const_mul (1 - x)).congr fun z _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]) hψ
      (hφ₁.imp_right fun h => ⟨h, by simpa only [h1, sub_zero] using hψ₁⟩),
      loKernelMatrix_apply_smul]
  rw [hcancel, sub_sub_cancel, CoefficientFunctional.convolve_def,
    loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero c s t h1 hψ (.inr hψ₁)]

/-! ### The pair of partons -/

variable [Fintype Flavor]

/-- The density `G_ik(x, w) = ∑_j R_{j → ik}(x / (x + w)) f_j(x + w) / (x + w)` of pairs of a parton
`i` of momentum fraction `x` and an emitted parton `k` of momentum fraction `w`, per unit of log
scale and per `α_s / 2π`, for parton densities `f`. -/
noncomputable def splittingPairDensity (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    (x w : ℝ) : ℝ :=
  (∑ j, loSplittingFunction c i j k (x / (x + w)) * f j (x + w)) / (x + w)

/-- Unfolding lemma for `splittingPairDensity`. -/
theorem splittingPairDensity_apply (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    (x w : ℝ) : splittingPairDensity c f i k x w =
      (∑ j, loSplittingFunction c i j k (x / (x + w)) * f j (x + w)) / (x + w) :=
  (rfl)

/-- When the densities vanish above `1`, the parent parton carries at most the momentum of the
target, so `G_ik(x, w) = 0` for `w > 1 - x`. -/
theorem splittingPairDensity_eq_zero_of_one_sub_lt {f : Species Flavor → ℝ → ℝ}
    (hf : ∀ j y, 1 < y → f j y = 0) (i k : Species Flavor) {x w : ℝ} (hxw : 1 - x < w) :
    splittingPairDensity c f i k x w = 0 := by
  simp [splittingPairDensity_apply, hf _ (x + w) (by linarith)]

/-- The density is symmetric under the exchange of the two partons. -/
theorem splittingPairDensity_swap (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor) {x w : ℝ}
    (hx : 0 < x) (hw : 0 < w) :
    splittingPairDensity c f i k x w = splittingPairDensity c f k i w x := by
  have hxw : 0 < x + w := add_pos hx hw
  have hz : 1 - x / (x + w) = w / (x + w) := by field_simp; ring
  simp only [splittingPairDensity_apply, add_comm w x, loSplittingFunction_swap c i _ k
    ⟨div_pos hx hxw, (div_lt_one hxw).2 (by linarith)⟩, hz]

/-- Summed over the emitted species, the density involves the unregularised kernels. -/
@[simp]
theorem sum_splittingPairDensity (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x w : ℝ) :
    ∑ k, splittingPairDensity c f i k x w =
      (∑ j, loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w)) / (x + w) := by
  simp only [splittingPairDensity_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_loSplittingFunction]

/-- The momentum `∑_k ∫₀^{1-x} w G_ik(x, w) dw` of the partons emitted together with a parton `i` of
momentum fraction `x`, per unit of log scale and per `α_s / 2π`. -/
noncomputable def splittingMomentum (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) : ℝ :=
  ∑ k, ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w

/-- Unfolding lemma for `splittingMomentum`. -/
theorem splittingMomentum_apply (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) :
    splittingMomentum c f i x = ∑ k, ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w :=
  (rfl)

/-- The momentum of the emitted parton in the splitting variable `z = x / (x + w)`, with the
Jacobian of the substitution. -/
private theorem mul_splittingPairDensity_comp (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) :
    (x / z ^ 2) • ((x / z - x) * splittingPairDensity c f i k x (x / z - x)) =
      ∑ j, loSplittingFunction c i j k z * mellinTestFunction (fun y => (y - x) * f j y) x z := by
  have hz0 : z ≠ 0 := (hx.trans_le hz).ne'
  have hx0 := hx.ne'
  simp only [smul_eq_mul, splittingPairDensity_apply, add_sub_cancel, div_div_cancel₀ hx0,
    mellinTestFunction_of_le _ hz, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- The momentum integrand `w G_ik(x, w)` is integrable on `[0, 1 - x]` at `0 < x`, when the
test function of each density at `x` is integrable: the factor `w` cancels the soft singularity of
the splitting functions. -/
theorem integrableOn_mul_splittingPairDensity {f : Species Flavor → ℝ → ℝ} (i k : Species Flavor)
    {x : ℝ} (hx : 0 < x) (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1) :
    IntegrableOn (fun w => w * splittingPairDensity c f i k x w) (Icc 0 (1 - x)) := by
  rw [integrableOn_Icc_iff_div_sq_smul_comp_div_sub _ hx le_rfl, add_zero, div_self hx.ne',
    integrableOn_congr_fun (fun z (hz : z ∈ Icc x 1) =>
      mul_splittingPairDensity_comp c f i k hx hz.1) measurableSet_Icc]
  refine IntegrableOn.mono_set (t := Icc 0 1) ?_ (Icc_subset_Icc_left hx.le)
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  simpa only [← Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ =>
    intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul c i j k hx (hf j)

/-- **The momentum of the emitted partons is fixed by the evolution kernels**: at `0 < x ≤ 1`, when
for `x < 1` the integral of `[1 / (1 - z)]₊` in the convolution with each density converges,
`∑_k ∫₀^{1-x} w G_ik(x, w) dw = (1 - x) ∑_j (P_ij ⊗ f_j)(x) - ∑_j (P_ij ⊗ (1 - y) f_j)(x)`. This is
eq. (29) of Camici et al. in the form that applies at fixed `x` to arbitrary densities. -/
theorem splittingMomentum_eq_sub {f : Species Flavor → ℝ → ℝ} (i : Species Flavor) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf : ∀ j, x < 1 → IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction (f j) x z - f j x)) volume 0 1) :
    splittingMomentum c f i x = (1 - x) * dglapGenerator (loKernelMatrix c) f i x -
        dglapGenerator (loKernelMatrix c) (fun j y => (1 - y) * f j y) i x := by
  have hφ (j : Species Flavor) :=
    intervalIntegrable_mellinTestFunction_of_plusOneMinus_integrand hx.2 (hf j)
  have hint (j k : Species Flavor) :=
    intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul c i j k hx.1 (hφ j)
  have htail (k : Species Flavor) : ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w =
      ∫ z in Icc x 1, ∑ j, loSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2), ← integral_Icc_eq_integral_Ioc,
      setIntegral_Icc_eq_setIntegral_div_sq_smul_comp_div_sub _ hx.1 le_rfl, add_zero,
      div_self hx.1.ne']
    exact setIntegral_congr_fun measurableSet_Icc
      fun z hz => mul_splittingPairDensity_comp c f i k hx.1 hz.1
  have hunit (k : Species Flavor) : ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w =
      ∑ j, ∫ z in (0 : ℝ)..1, loSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
    rw [htail, setIntegral_Icc_eq_intervalIntegral_of_eq_zero hx.1.le zero_le_one fun z hz => by
      simp [mellinTestFunction_of_lt _ hz.2],
      intervalIntegral.integral_finsetSum fun j _ => hint j k]
  rw [splittingMomentum_apply, Finset.sum_congr rfl fun k _ => hunit k, Finset.sum_comm,
    dglapGenerator_apply, dglapGenerator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_sub_mul_convolve_loKernelMatrix_sub c i j hx (hφ j) fun hx1 => .inr (hf j hx1),
    ← intervalIntegral.integral_finsetSum fun k _ => hint j k]
  simp only [← Finset.sum_mul, sum_loSplittingFunction]

/-- The Mellin transform of `G_ik(x, ·)` at index two, its momentum integral, converges at `0 < x`,
when the densities vanish above `1` and the test function of each density at `x` is integrable. -/
theorem mellinDisConvergent_splittingPairDensity {f : Species Flavor → ℝ → ℝ}
    (hf1 : ∀ j y, 1 < y → f j y = 0) (i k : Species Flavor) {x : ℝ} (hx : 0 < x)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1) :
    MellinDisConvergent (splittingPairDensity c f i k x) ((1 : ℕ) + 1) := by
  rw [mellinDisConvergent_natCast_add_one_iff]
  refine ((integrableOn_mul_splittingPairDensity c i k hx hf).of_forall_sdiff_eq_zero
    measurableSet_Ioc fun w hw => ?_).congr_fun (fun w _ => by rw [pow_one]) measurableSet_Ioc
  rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf1 i k
    (not_le.1 fun h => hw.2 ⟨hw.1.1.le, h⟩), mul_zero]

variable {f : Species Flavor → ℝ → ℝ} {i : Species Flavor} {x : ℝ}

/-- `G_ik(x, w) ≥ 0` if the products of the unregularised kernels `P_ij` and the densities `f_j` are
non-negative at the momentum `x + w ≥ 0` of the parent. -/
theorem splittingPairDensity_nonneg (k : Species Flavor) {w : ℝ} (hxw : 0 ≤ x + w)
    (h : ∀ j, 0 ≤ loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w)) :
    0 ≤ splittingPairDensity c f i k x w := by
  rw [splittingPairDensity_apply]
  exact div_nonneg (Finset.sum_nonneg fun j _ => loSplittingFunction_mul_nonneg c k (h j)) hxw

/-- The partons emitted together with `i` carry positive momentum if the products `P_ij f_j` of the
unregularised kernels and the densities are non-negative above `x`, one of them is positive on a set
of positive measure there, and the test function of each density at `x` is integrable. The density
of `i` itself may vanish, as for a quark that only comes from the splitting of gluons. -/
theorem splittingMomentum_pos (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (h : ∀ j, ∀ y ∈ Ioo x 1, 0 ≤ loUnregularizedKernelMatrix c i j (x / y) * f j y)
    {j : Species Flavor}
    (hj : 0 < volume {y ∈ Ioo x 1 | 0 < loUnregularizedKernelMatrix c i j (x / y) * f j y}) :
    0 < splittingMomentum c f i x := by
  have hint (k : Species Flavor) :=
    (integrableOn_mul_splittingPairDensity c i k hx.1 hf).mono_set Ioo_subset_Icc_self
  have hy {w : ℝ} (hw : w ∈ Ioo 0 (1 - x)) : x + w ∈ Ioo x 1 :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  simp only [splittingMomentum_apply, intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le),
    integral_Ioc_eq_integral_Ioo]
  rw [← integral_finsetSum _ fun k _ => hint k, setIntegral_pos_iff_support_of_nonneg_ae
    ?_ (integrable_finsetSum _ fun k _ => hint k)]
  · rw [← measure_preimage_add volume x] at hj
    refine hj.trans_le (measure_mono fun w hw => ?_)
    have hw0 : w ∈ Ioo 0 (1 - x) := ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    refine ⟨ne_of_gt ?_, hw0⟩
    simp only [← Finset.mul_sum, sum_splittingPairDensity]
    exact mul_pos hw0.1 (div_pos (Finset.sum_pos' (fun l _ => h l _ hw.1)
      ⟨j, Finset.mem_univ _, hw.2⟩) (hx.1.trans hw.1.1))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact Finset.sum_nonneg fun k _ => mul_nonneg hw.1.le (splittingPairDensity_nonneg c k
      (hx.1.trans (hy hw).1).le fun j => h j _ (hy hw))

/-- The diagonal case of `splittingMomentum_pos`: the product `P_ii f_i` is positive above `x`, as
for a positive density with `loUnregularizedKernelMatrix_self_pos_of_ne_gluon` or
`loUnregularizedKernelMatrix_gluon_gluon_pos`. -/
theorem splittingMomentum_pos_of_self_pos (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (h : ∀ j, ∀ y ∈ Ioo x 1, 0 ≤ loUnregularizedKernelMatrix c i j (x / y) * f j y)
    (hi : ∀ y ∈ Ioo x 1, 0 < loUnregularizedKernelMatrix c i i (x / y) * f i y) :
    0 < splittingMomentum c f i x :=
  splittingMomentum_pos c hx hf h (j := i) <| by
    rw [sep_eq_self_iff_mem_true.2 hi, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hx.2)

end EpsilonEridani.QFT.Factorization.Evolution

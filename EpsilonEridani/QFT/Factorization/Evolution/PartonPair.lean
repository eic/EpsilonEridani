/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator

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

* `splittingMomentum_eq_sub`: the momentum of the emitted partons, where the integrals converge,
  from the momentum balance `one_sub_mul_convolve_loKernelMatrix_sub` of one kernel.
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

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]

/-- The density `G_ik(x, w) = ∑_j R_{j → ik}(x / (x + w)) f_j(x + w) / (x + w)` of pairs of a parton
`i` of momentum fraction `x` and an emitted parton `k` of momentum fraction `w`, per unit of log
scale and per `α_s / 2π`, for parton densities `f`. -/
noncomputable def splittingPairDensity (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    (x w : ℝ) : ℝ :=
  (∑ j, loSpacelikeSplittingFunction c i j k (x / (x + w)) * f j (x + w)) / (x + w)

/-- Unfolding lemma for `splittingPairDensity`. -/
theorem splittingPairDensity_apply (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    (x w : ℝ) : splittingPairDensity c f i k x w =
      (∑ j, loSpacelikeSplittingFunction c i j k (x / (x + w)) * f j (x + w)) / (x + w) :=
  (rfl)

/-- When the densities vanish above `1`, the parent parton carries at most the momentum of the
target, so `G_ik(x, w) = 0` for `w > 1 - x`. -/
theorem splittingPairDensity_eq_zero_of_one_sub_lt {f : Species Flavor → ℝ → ℝ}
    (hf : ∀ j y, 1 < y → f j y = 0) (i k : Species Flavor) {x w : ℝ} (hxw : 1 - x < w) :
    splittingPairDensity c f i k x w = 0 := by
  simp [splittingPairDensity_apply, hf _ (x + w) (by linarith)]

/-- Summed over the emitted species, the density involves the unregularised kernels. -/
@[simp]
theorem sum_splittingPairDensity (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x w : ℝ) :
    ∑ k, splittingPairDensity c f i k x w =
      (∑ j, loSpacelikeUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w)) / (x + w) := by
  simp only [splittingPairDensity_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_loSpacelikeSplittingFunction]

/-- The momentum `∑_k ∫₀^{1-x} w G_ik(x, w) dw` of the partons emitted together with a parton `i` of
momentum fraction `x`, per unit of log scale and per `α_s / 2π`. -/
noncomputable def splittingMomentum (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) : ℝ :=
  ∑ k, ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w

/-- Unfolding lemma for `splittingMomentum`. -/
theorem splittingMomentum_apply (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) :
    splittingMomentum c f i x = ∑ k, ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w :=
  (rfl)

/-- The pair density in the splitting variable `z = x / (x + w)`, with the Jacobian `x / z²` of the
substitution: `(x / z²) G_ik(x, x / z - x) = ∑_j R_{j → ik}(z) f_j(x / z) / z`. -/
theorem div_sq_mul_splittingPairDensity_div_sub (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    {x z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) :
    x / z ^ 2 * splittingPairDensity c f i k x (x / z - x) =
      (∑ j, loSpacelikeSplittingFunction c i j k z * f j (x / z)) / z := by
  rw [splittingPairDensity_apply, add_sub_cancel, div_div_cancel₀ hx]
  field_simp

private theorem mul_splittingPairDensity_comp (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) :
    (x / z ^ 2) • ((x / z - x) * splittingPairDensity c f i k x (x / z - x)) =
      ∑ j, loSpacelikeSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
  rw [smul_eq_mul, mul_left_comm,
    div_sq_mul_splittingPairDensity_div_sub c f i k hx.ne' (hx.trans_le hz).ne', Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mellinTestFunction_sub_mul, mellinTestFunction_of_le _ hz]
  ring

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
    intervalIntegrable_loSpacelikeSplittingFunction_mul_mellinTestFunction_sub_mul c i j k hx (hf j)

/-- **The momentum of the emitted partons is fixed by the evolution kernels**: at `0 < x ≤ 1`, when
the test function of each density other than `f_i` is integrable and, for `x < 1`, the integral of
`[1 / (1 - z)]₊` in the convolution with the density `f_i` of the observed parton converges,
`∑_k ∫₀^{1-x} w G_ik(x, w) dw = (1 - x) ∑_j (P_ij ⊗ f_j)(x) - ∑_j (P_ij ⊗ (1 - y) f_j)(x)`. This is
eq. (29) of Camici et al. in the form that applies at fixed `x` to arbitrary densities. -/
theorem splittingMomentum_eq_sub {f : Species Flavor → ℝ → ℝ} (i : Species Flavor) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : ∀ j ≠ i, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (hplus : x < 1 → IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction (f i) x z - f i x)) volume 0 1) :
    splittingMomentum c f i x = (1 - x) * dglapGenerator (loKernelMatrix c) f i x -
        dglapGenerator (loKernelMatrix c) (fun j y => (1 - y) * f j y) i x := by
  have hint (j k : Species Flavor) :=
    intervalIntegrable_loSpacelikeSplittingFunction_mul_mellinTestFunction_sub_mul c i j k hx.1
      (intervalIntegrable_mellinTestFunction_of_ne hx.2 hf hplus j)
  have htail (k : Species Flavor) : ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w =
      ∫ z in Icc x 1, ∑ j, loSpacelikeSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2), ← integral_Icc_eq_integral_Ioc,
      setIntegral_Icc_eq_setIntegral_div_sq_smul_comp_div_sub _ hx.1 le_rfl, add_zero,
      div_self hx.1.ne']
    exact setIntegral_congr_fun measurableSet_Icc
      fun z hz => mul_splittingPairDensity_comp c f i k hx.1 hz.1
  have hunit (k : Species Flavor) : ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w =
      ∑ j, ∫ z in (0 : ℝ)..1, loSpacelikeSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
    rw [htail, setIntegral_Icc_eq_intervalIntegral_of_eq_zero hx.1.le zero_le_one fun z hz => by
      simp [mellinTestFunction_of_lt _ hz.2],
      intervalIntegral.integral_finsetSum fun j _ => hint j k]
  rw [splittingMomentum_apply, Finset.sum_congr rfl fun k _ => hunit k, Finset.sum_comm,
    dglapGenerator_apply, dglapGenerator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_sub_mul_convolve_loKernelMatrix_sub c i j hx
      (intervalIntegrable_mellinTestFunction_of_ne hx.2 hf hplus j) fun hx1 => (eq_or_ne i j).elim
      (fun h => .inr (h ▸ hplus hx1)) fun h => .inl (flavorBlindMatrix_plusCoeff_eq_zero_of_ne c h),
    ← intervalIntegral.integral_finsetSum fun k _ => hint j k]
  simp only [← Finset.sum_mul, sum_loSpacelikeSplittingFunction]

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

/-- The partons emitted together with `i` carry positive momentum if the products `P_ij f_j` of the
unregularised kernels and the densities are non-negative almost everywhere above `x`, one of them is
positive on a set of positive measure there, and the test function of each density at `x` is
integrable. The density of `i` itself may vanish, as for a quark that only comes from the splitting
of gluons. The product with `j = i` is positive where `f_i` is, for `C_F > 0` if `i` is a quark or
an antiquark (`loSpacelikeUnregularizedKernelMatrix_self_of_ne_gluon`), for `C_A > 0` if it is a
gluon (`loSpacelikeUnregularizedKernelMatrix_gluon_gluon`). -/
theorem splittingMomentum_pos (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (h : ∀ j, ∀ᵐ y ∂volume.restrict (Ioo x 1),
      0 ≤ loSpacelikeUnregularizedKernelMatrix c i j (x / y) * f j y) {j : Species Flavor}
    (hj : 0 < volume {y ∈ Ioo x 1 |
      0 < loSpacelikeUnregularizedKernelMatrix c i j (x / y) * f j y}) :
    0 < splittingMomentum c f i x := by
  have hint (k : Species Flavor) :=
    (integrableOn_mul_splittingPairDensity c i k hx.1 hf).mono_set Ioo_subset_Icc_self
  -- The signs at the momentum `y = x + w` of the parent, for almost every `w`.
  have hw : ∀ᵐ w, w ∈ Ioo 0 (1 - x) → ∀ j,
      0 ≤ loSpacelikeUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w) := by
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).1 (ae_all_iff.2 h))] with w hw hw0
    exact hw ⟨by linarith [hw0.1], by linarith [hw0.2]⟩
  simp only [splittingMomentum_apply, intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le),
    integral_Ioc_eq_integral_Ioo]
  rw [← integral_finsetSum _ fun k _ => hint k, setIntegral_pos_iff_support_of_nonneg_ae
    ?_ (integrable_finsetSum _ fun k _ => hint k)]
  · rw [← measure_preimage_add volume x] at hj
    refine hj.trans_le (measure_mono_ae ?_)
    filter_upwards [hw] with w hsign hwj
    have hw0 : w ∈ Ioo 0 (1 - x) := ⟨by linarith [hwj.1.1], by linarith [hwj.1.2]⟩
    refine ⟨ne_of_gt ?_, hw0⟩
    simp only [← Finset.mul_sum, sum_splittingPairDensity]
    exact mul_pos hw0.1 (div_pos (Finset.sum_pos' (fun l _ => hsign hw0 l)
      ⟨j, Finset.mem_univ _, hwj.2⟩) (hx.1.trans hwj.1.1))
  · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hw,
      ae_restrict_mem measurableSet_Ioo] with w hsign hw0
    simp only [← Finset.mul_sum, sum_splittingPairDensity, Pi.zero_apply]
    exact mul_nonneg hw0.1.le (div_nonneg (Finset.sum_nonneg fun l _ => hsign l)
      (add_pos hx.1 hw0.1).le)

end EpsilonEridani.QFT.Factorization.Evolution

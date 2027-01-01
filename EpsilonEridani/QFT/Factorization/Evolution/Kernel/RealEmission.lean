/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder

/-!
# Leading-order splitting functions for real emission

At `z < 1` a leading-order splitting `a → b(z) + k(1 - z)` is a real emission, and its rate is an
ordinary function of `z`: the spacelike kernel `P_ba` without the plus prescription and without the
`δ(1 - z)` term. Observables that detect the emitted parton `k` see these functions, whereas the
evolution of the densities sees the regularised kernels. The splittings are those of
`Species.IsCollinearSplitting`; they conserve the net flavour, so `a` and `b` determine `k`.

## Main definitions

* `loUnregularizedKernelMatrix c`: the leading-order kernels at `z < 1`, as functions.
* `loSplittingFunction c b a k z`: the splitting function of `a → b(z) + k(1 - z)`, zero when this
  is not a collinear splitting.

## Main results

* `loUnregularizedKernelMatrix_self_of_ne_gluon` and the lemmas after it: its entries and signs.
* `sum_loSplittingFunction`, `loSplittingFunction_swap`: the sum over the emitted species gives the
  unregularised kernel, and the exchange of the two daughters is `z ↦ 1 - z`.
* `intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul`: integrability against a
  density weighted by the momentum of the emitted parton.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977) 298.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3 and ch. 5.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order kernels at `z < 1`, as functions of `z`: the regular part of each kernel plus
`p / (1 - z)`, with `p` the coefficient of its plus distribution. The entry in row `s` and column
`t` belongs to finding `s` inside `t`, as in the spacelike `loKernelMatrix`. -/
noncomputable def loUnregularizedKernelMatrix : Matrix (Species Flavor) (Species Flavor) (ℝ → ℝ) :=
  Matrix.of fun s t z =>
    flavorBlindMatrix (pqq c).regular (pqg c).regular (pgq c).regular (pgg c).regular s t z +
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t * (1 - z)⁻¹

/-- Unfolding lemma for `loUnregularizedKernelMatrix`, whose body is not exposed. -/
theorem loUnregularizedKernelMatrix_apply (s t : Species Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c s t z =
      flavorBlindMatrix (pqq c).regular (pqg c).regular (pgq c).regular (pgg c).regular s t z +
        flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
          s t * (1 - z)⁻¹ :=
  (rfl)

/-- The unregularised kernels are integrable against `φ` on `[0, 1]` when `φ z / z` is, as well as
`φ z / (1 - z)` for an entry with a plus part. -/
theorem intervalIntegrable_loUnregularizedKernelMatrix_mul (s t : Species Flavor)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    IntervalIntegrable (fun z => loUnregularizedKernelMatrix c s t z * φ z) volume 0 1 := by
  have hp : IntervalIntegrable (fun z => flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff
      (pgq c).plusCoeff (pgg c).plusCoeff s t * ((1 - z)⁻¹ * φ z)) volume 0 1 :=
    hφ₁.elim (fun h => by simp only [h, zero_mul, intervalIntegrable_const]) fun h => h.const_mul _
  refine ((intervalIntegrable_flavorBlindMatrix_regular_mul c s t hφ).add hp).congr fun z _ => ?_
  rw [loUnregularizedKernelMatrix_apply]
  ring

/-- The unregularised kernel for finding a quark or an antiquark in itself is
`C_F (1 + z²) / (1 - z)`. -/
theorem loUnregularizedKernelMatrix_self_of_ne_gluon {s : Species Flavor} (hs : s ≠ .gluon) {z : ℝ}
    (hz : z ≠ 1) : loUnregularizedKernelMatrix c s s z = c.cF * ((1 + z ^ 2) / (1 - z)) := by
  have h := pqq_plusCoeff_mul_inv_add_regular c hz
  rw [add_comm] at h
  cases s <;> first | exact (hs rfl).elim | simpa [loUnregularizedKernelMatrix_apply] using h

/-- At leading order distinct quarks and antiquarks are not found in each other. -/
@[simp]
theorem loUnregularizedKernelMatrix_eq_zero_of_ne {s t : Species Flavor} (hs : s ≠ .gluon)
    (ht : t ≠ .gluon) (hst : s ≠ t) (z : ℝ) : loUnregularizedKernelMatrix c s t z = 0 := by
  cases s <;> cases t <;> simp_all [loUnregularizedKernelMatrix_apply]

/-- At leading order `s` is not found in `t` unless `t` splits into `s` and another parton. -/
theorem loUnregularizedKernelMatrix_eq_zero_of_forall_not_isCollinearSplitting
    {s t : Species Flavor} (h : ∀ k, ¬ IsCollinearSplitting t s k) (z : ℝ) :
    loUnregularizedKernelMatrix c s t z = 0 := by
  refine loUnregularizedKernelMatrix_eq_zero_of_ne c ?_ ?_ ?_ z <;> rintro rfl
  · cases t
    exacts [h _ (.swap (.quark _)), h _ (.swap (.antiquark _)), h _ .gluon]
  · cases s
    exacts [h _ (.quarkPair _), h _ (.swap (.quarkPair _)), h _ .gluon]
  · cases s
    exacts [h _ (.quark _), h _ (.antiquark _), h _ .gluon]

/-- The unregularised kernel for finding a quark or an antiquark in a gluon is
`T_F (z² + (1 - z)²)`. -/
@[simp]
theorem loUnregularizedKernelMatrix_gluon_right {s : Species Flavor} (hs : s ≠ .gluon) (z : ℝ) :
    loUnregularizedKernelMatrix c s .gluon z = c.tF * (z ^ 2 + (1 - z) ^ 2) := by
  cases s <;> first | exact (hs rfl).elim | simp [loUnregularizedKernelMatrix_apply, pqg_regular]

/-- The unregularised kernel for finding a gluon in a quark or an antiquark is
`C_F (1 + (1 - z)²) / z`. -/
@[simp]
theorem loUnregularizedKernelMatrix_gluon_left {t : Species Flavor} (ht : t ≠ .gluon) (z : ℝ) :
    loUnregularizedKernelMatrix c .gluon t z = c.cF * (1 + (1 - z) ^ 2) / z := by
  cases t <;> first | exact (ht rfl).elim | simp [loUnregularizedKernelMatrix_apply, pgq_regular]

/-- The unregularised kernel for finding a gluon in a gluon is
`2 C_A (z / (1 - z) + (1 - z) / z + z (1 - z))`. -/
theorem loUnregularizedKernelMatrix_gluon_gluon {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    loUnregularizedKernelMatrix (Flavor := Flavor) c .gluon .gluon z =
      2 * c.cA * (z / (1 - z) + (1 - z) / z + z * (1 - z)) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  simp only [loUnregularizedKernelMatrix_apply, flavorBlindMatrix_gluon_gluon, pgg_regular,
    pgg_plusCoeff]
  field_simp
  ring

/-- For non-negative colour factors the unregularised kernels are non-negative on `0 < z < 1`. -/
theorem loUnregularizedKernelMatrix_nonneg (hF : 0 ≤ c.cF) (hA : 0 ≤ c.cA) (hTF : 0 ≤ c.tF)
    (s t : Species Flavor) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 ≤ loUnregularizedKernelMatrix c s t z := by
  have hz0 := hz.1
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  have hgg := loUnregularizedKernelMatrix_gluon_gluon (Flavor := Flavor) c hz0.ne' hz.2.ne
  have hqq := pqq_plusCoeff_mul_inv_add_regular c hz.2.ne
  rw [add_comm] at hqq
  simp only [loUnregularizedKernelMatrix_apply, flavorBlindMatrix_gluon_gluon] at hgg ⊢
  refine flavorBlindMatrix_induction₂ (p := fun (r : ℝ → ℝ) (a : ℝ) => 0 ≤ r z + a * (1 - z)⁻¹)
    (by simp) ?_ ?_ ?_ ?_ s t
  · rw [hqq]; positivity
  · simp only [pqg_regular, pqg_plusCoeff]; positivity
  · simp only [pgq_regular, pgq_plusCoeff]; positivity
  · rw [hgg]; positivity

/-- For `C_F > 0` the unregularised kernel for finding a quark or an antiquark in itself is positive
on `0 < z < 1`. -/
theorem loUnregularizedKernelMatrix_self_pos_of_ne_gluon (hF : 0 < c.cF) {s : Species Flavor}
    (hs : s ≠ .gluon) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < loUnregularizedKernelMatrix c s s z := by
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  rw [loUnregularizedKernelMatrix_self_of_ne_gluon c hs hz.2.ne]
  positivity

/-- For `C_A > 0` the unregularised kernel for finding a gluon in a gluon is positive on
`0 < z < 1`. -/
theorem loUnregularizedKernelMatrix_gluon_gluon_pos (hA : 0 < c.cA) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < loUnregularizedKernelMatrix (Flavor := Flavor) c .gluon .gluon z := by
  have hz0 := hz.1
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  rw [loUnregularizedKernelMatrix_gluon_gluon c hz0.ne' hz.2.ne]
  positivity

open Classical in
/-- The leading-order splitting function of `a → b(z) + k(1 - z)`, in which `b` carries the fraction
`z` of the momentum of `a` and the emitted parton `k` the rest: the unregularised kernel for finding
`b` in `a` if `a` splits into `b` and `k`, and zero otherwise. -/
noncomputable def loSplittingFunction (b a k : Species Flavor) (z : ℝ) : ℝ :=
  if IsCollinearSplitting a b k then loUnregularizedKernelMatrix c b a z else 0

open Classical in
/-- Unfolding lemma for `loSplittingFunction`, whose body is not exposed. -/
theorem loSplittingFunction_def (b a k : Species Flavor) (z : ℝ) : loSplittingFunction c b a k z =
    if IsCollinearSplitting a b k then loUnregularizedKernelMatrix c b a z else 0 :=
  (rfl)

/-- The splitting function of a collinear splitting is the unregularised kernel. -/
@[simp]
theorem loSplittingFunction_eq_kernel_of_isCollinearSplitting {a b k : Species Flavor}
    (h : IsCollinearSplitting a b k) (z : ℝ) :
    loSplittingFunction c b a k z = loUnregularizedKernelMatrix c b a z :=
  ite_eq_left h

/-- The splitting function vanishes unless `a` splits into `b` and `k`. -/
@[simp]
theorem loSplittingFunction_eq_zero_of_not_isCollinearSplitting {a b k : Species Flavor}
    (h : ¬ IsCollinearSplitting a b k) (z : ℝ) : loSplittingFunction c b a k z = 0 :=
  ite_eq_right h

/-- **The emitted parton is determined by flavour conservation**: summed over its species, the
splitting functions give the unregularised kernel. -/
@[simp]
theorem sum_loSplittingFunction [Fintype Flavor] (b a : Species Flavor) (z : ℝ) :
    ∑ k, loSplittingFunction c b a k z = loUnregularizedKernelMatrix c b a z := by
  by_cases h : ∃ k, IsCollinearSplitting a b k
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k, loSplittingFunction_eq_kernel_of_isCollinearSplitting c hk]
    · refine fun k' _ hk' =>
        loSplittingFunction_eq_zero_of_not_isCollinearSplitting c (fun h => hk' ?_) z
      exact netFlavor_injective (add_left_cancel (h.netFlavor_add.trans hk.netFlavor_add.symm))
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ =>
      loSplittingFunction_eq_zero_of_not_isCollinearSplitting c (h k) z,
      loUnregularizedKernelMatrix_eq_zero_of_forall_not_isCollinearSplitting c h]

/-- **Exchange of the daughters**: on `0 < z < 1` the splitting functions of `a → b(z) + k(1 - z)`
and of `a → k(1 - z) + b(z)` agree. -/
theorem loSplittingFunction_swap (b a k : Species Flavor) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    loSplittingFunction c b a k z = loSplittingFunction c k a b (1 - z) := by
  by_cases h : IsCollinearSplitting a b k
  swap
  · rw [loSplittingFunction_eq_zero_of_not_isCollinearSplitting c h,
      loSplittingFunction_eq_zero_of_not_isCollinearSplitting c (h ∘ .swap)]
  rw [loSplittingFunction_eq_kernel_of_isCollinearSplitting c h,
    loSplittingFunction_eq_kernel_of_isCollinearSplitting c h.swap]
  induction h generalizing z with
  | quark i | antiquark i =>
    rw [loUnregularizedKernelMatrix_self_of_ne_gluon c (by simp) hz.2.ne]
    simp [mul_div_assoc]
  | gluon =>
    rw [loUnregularizedKernelMatrix_gluon_gluon c hz.1.ne' hz.2.ne,
      loUnregularizedKernelMatrix_gluon_gluon c (sub_pos.2 hz.2).ne' (by linarith [hz.1])]
    ring
  | quarkPair i => simp [add_comm]
  | swap _ ih => simpa using (ih ⟨sub_pos.2 hz.2, sub_lt_self 1 hz.1⟩).symm

/-- The product of a splitting function with `r` is non-negative if that of the unregularised kernel
with `r` is; for `r = 1`, the splitting function is non-negative if the kernel is. -/
theorem loSplittingFunction_mul_nonneg {b a : Species Flavor} (k : Species Flavor) {z r : ℝ}
    (h : 0 ≤ loUnregularizedKernelMatrix c b a z * r) : 0 ≤ loSplittingFunction c b a k z * r := by
  by_cases hs : IsCollinearSplitting a b k
  · rwa [loSplittingFunction_eq_kernel_of_isCollinearSplitting c hs]
  · rw [loSplittingFunction_eq_zero_of_not_isCollinearSplitting c hs, zero_mul]

/-- The splitting function of `a → b(z) + k(1 - z)`, weighted by the momentum `y - x` of the emitted
parton at `y = x / z`, is integrable against `f` at `0 < x` when the test function of `f` is
integrable: the weight cancels the soft singularity at `z = 1`. -/
theorem intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul
    (b a k : Species Flavor) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1) :
    IntervalIntegrable (fun z => loSplittingFunction c b a k z *
      mellinTestFunction (fun y => (y - x) * f y) x z) volume 0 1 := by
  by_cases h : IsCollinearSplitting a b k
  · simpa only [loSplittingFunction_eq_kernel_of_isCollinearSplitting c h] using
      intervalIntegrable_loUnregularizedKernelMatrix_mul c b a
        (intervalIntegrable_mellinTestFunction_sub_mul_div hx hf)
        (.inr (intervalIntegrable_inv_one_sub_mul_mellinTestFunction_sub_mul hx hf))
  · simp [loSplittingFunction_eq_zero_of_not_isCollinearSplitting c h]

end EpsilonEridani.QFT.Factorization.Evolution

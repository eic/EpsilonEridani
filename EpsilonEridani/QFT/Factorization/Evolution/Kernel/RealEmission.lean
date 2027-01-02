/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder

/-!
# Leading-order splitting functions for real emission

For `0 < z < 1` a leading-order splitting `a → b(z) + k(1 - z)` is a real emission, and its rate is
an ordinary function of `z`: the spacelike kernel `P_ba` without the plus prescription and without
the `δ(1 - z)` term. Observables that detect the emitted parton `k` see these functions, whereas the
evolution of the densities sees the regularised kernels. The splittings are those of
`Species.IsCollinearSplitting`; they conserve the net flavour, so `a` and `b` determine `k`. The
definitions are functions on all of `ℝ`, with this meaning only on `0 < z < 1`.

## Main definitions

* `loSpacelikeUnregularizedKernelMatrix c`: the leading-order kernels off `z = 1`, as functions.
* `loSpacelikeSplittingFunction c b a k z`: the splitting function of `a → b(z) + k(1 - z)`, zero
  when this is not a collinear splitting.

## Main results

* `one_sub_mul_convolve_loKernelMatrix_sub`: the momentum balance of a leading-order kernel.
* `loSpacelikeUnregularizedKernelMatrix_self_of_ne_gluon` and the lemmas after it: the entries.
* `sum_loSpacelikeSplittingFunction`: the sum over the emitted species is the unregularised kernel.
* `intervalIntegrable_loSpacelikeSplittingFunction_mul_mellinTestFunction_sub_mul`: integrability
  against a density weighted by the momentum of the emitted parton.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977) 298.
* G. Camici, M. Grazzini and L. Trentadue, *Fracture functions and jet calculus*, Phys. Lett. B439
  (1998) 382, eq. (29).
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3 and ch. 5.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order kernels off `z = 1`, as functions of `z ∈ ℝ`: the regular part of each kernel
plus `p / (1 - z)`, with `p` the coefficient of its plus distribution. On `0 < z < 1` they are the
rates of real emission. The entry in row `s` and column `t` belongs to finding `s` inside `t`, as in
the spacelike `loKernelMatrix`. -/
noncomputable def loSpacelikeUnregularizedKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) (ℝ → ℝ) :=
  Matrix.of fun s t z =>
    flavorBlindMatrix (pqq c).regular (pqg c).regular (pgq c).regular (pgg c).regular s t z +
      flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
        s t * (1 - z)⁻¹

/-- Unfolding lemma for `loSpacelikeUnregularizedKernelMatrix`, whose body is not exposed. -/
theorem loSpacelikeUnregularizedKernelMatrix_apply (s t : Species Flavor) (z : ℝ) :
    loSpacelikeUnregularizedKernelMatrix c s t z =
      flavorBlindMatrix (pqq c).regular (pqg c).regular (pgq c).regular (pgg c).regular s t z +
        flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff (pgg c).plusCoeff
          s t * (1 - z)⁻¹ :=
  (rfl)

/-- The unregularised kernels are integrable against `φ` on `[0, 1]` when `φ z / z` is, as well as
`φ z / (1 - z)` for an entry with a plus part. -/
theorem intervalIntegrable_loSpacelikeUnregularizedKernelMatrix_mul (s t : Species Flavor)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    IntervalIntegrable (fun z =>
      loSpacelikeUnregularizedKernelMatrix c s t z * φ z) volume 0 1 := by
  have hp : IntervalIntegrable (fun z => flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff
      (pgq c).plusCoeff (pgg c).plusCoeff s t * ((1 - z)⁻¹ * φ z)) volume 0 1 :=
    hφ₁.elim (fun h => by simp only [h, zero_mul, intervalIntegrable_const]) fun h => h.const_mul _
  refine ((intervalIntegrable_flavorBlindMatrix_loKernel_regular_mul c s t hφ).add hp).congr
    fun z _ => ?_
  rw [loSpacelikeUnregularizedKernelMatrix_apply]
  ring

/-- **The momentum balance of the leading-order kernels**: under the convergence hypotheses of
`KernelForm.one_sub_mul_convolve_pairing_sub`, `(1 - x) (P_st ⊗ f)(x) - (P_st ⊗ (1 - y) f)(x)` is
the integral of the unregularised kernel weighted by the momentum `y - x` of the emitted parton,
with `y = x / z`. The weight vanishes at `z = 1`, which removes the plus subtraction and the
`δ(1 - z)` term and keeps the pole. Integrated over `z` at fixed `y`, this is eq. (29) of Camici et
al., summed over the emitted species. -/
theorem one_sub_mul_convolve_loKernelMatrix_sub (s t : Species Flavor) {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1)
    (hplus : x < 1 → flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨ IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction f x z - f x)) volume 0 1) :
    (1 - x) * CoefficientFunctional.convolve (loKernelMatrix c s t) f x -
        CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (1 - y) * f y) x =
      ∫ z in (0 : ℝ)..1, loSpacelikeUnregularizedKernelMatrix c s t z *
        mellinTestFunction (fun y => (y - x) * f y) x z := by
  simp only [loKernelMatrix_eq_flavorBlindMatrix, loSpacelikeUnregularizedKernelMatrix_apply]
  exact one_sub_mul_convolve_flavorBlindMatrix_pairing_sub s t hx hf
    (intervalIntegrable_flavorBlindMatrix_loKernel_regular_mul c s t
      (intervalIntegrable_mellinTestFunction_div hx.1 hf)) hplus

/-- The unregularised kernel for finding a quark or an antiquark in itself is
`C_F (1 + z²) / (1 - z)`. -/
@[simp]
theorem loSpacelikeUnregularizedKernelMatrix_self_of_ne_gluon {s : Species Flavor} (hs : s ≠ .gluon)
    {z : ℝ} (hz : z ≠ 1) :
    loSpacelikeUnregularizedKernelMatrix c s s z = c.cF * ((1 + z ^ 2) / (1 - z)) := by
  have h := pqq_plusCoeff_mul_inv_add_regular c hz
  rw [add_comm] at h
  cases s <;>
    first | exact (hs rfl).elim | simpa [loSpacelikeUnregularizedKernelMatrix_apply] using h

/-- At leading order distinct quarks and antiquarks are not found in each other. -/
@[simp]
theorem loSpacelikeUnregularizedKernelMatrix_eq_zero_of_ne_gluon_of_ne_gluon_of_ne
    {s t : Species Flavor} (hs : s ≠ .gluon) (ht : t ≠ .gluon) (hst : s ≠ t) (z : ℝ) :
    loSpacelikeUnregularizedKernelMatrix c s t z = 0 := by
  cases s <;> cases t <;> simp_all [loSpacelikeUnregularizedKernelMatrix_apply]

/-- At leading order `s` is not found in `t` unless `t` splits into `s` and another parton. -/
theorem loSpacelikeUnregularizedKernelMatrix_eq_zero_of_forall_not_isCollinearSplitting
    {s t : Species Flavor} (h : ∀ k, ¬ IsCollinearSplitting t s k) (z : ℝ) :
    loSpacelikeUnregularizedKernelMatrix c s t z = 0 := by
  refine loSpacelikeUnregularizedKernelMatrix_eq_zero_of_ne_gluon_of_ne_gluon_of_ne c ?_ ?_ ?_ z <;>
    rintro rfl
  · cases t
    exacts [h _ (.swap (.quark _)), h _ (.swap (.antiquark _)), h _ .gluon]
  · cases s
    exacts [h _ (.quarkPair _), h _ (.swap (.quarkPair _)), h _ .gluon]
  · cases s
    exacts [h _ (.quark _), h _ (.antiquark _), h _ .gluon]

/-- The unregularised kernel for finding a quark or an antiquark in a gluon is
`T_F (z² + (1 - z)²)`. -/
@[simp]
theorem loSpacelikeUnregularizedKernelMatrix_gluon_right {s : Species Flavor} (hs : s ≠ .gluon)
    (z : ℝ) : loSpacelikeUnregularizedKernelMatrix c s .gluon z = c.tF * (z ^ 2 + (1 - z) ^ 2) := by
  cases s <;>
    first | exact (hs rfl).elim | simp [loSpacelikeUnregularizedKernelMatrix_apply, pqg_regular]

/-- The unregularised kernel for finding a gluon in a quark or an antiquark is
`C_F (1 + (1 - z)²) / z`. -/
@[simp]
theorem loSpacelikeUnregularizedKernelMatrix_gluon_left {t : Species Flavor} (ht : t ≠ .gluon)
    (z : ℝ) : loSpacelikeUnregularizedKernelMatrix c .gluon t z = c.cF * (1 + (1 - z) ^ 2) / z := by
  cases t <;>
    first | exact (ht rfl).elim | simp [loSpacelikeUnregularizedKernelMatrix_apply, pgq_regular]

/-- The unregularised kernel for finding a gluon in a gluon is
`2 C_A (z / (1 - z) + (1 - z) / z + z (1 - z))`. -/
@[simp]
theorem loSpacelikeUnregularizedKernelMatrix_gluon_gluon {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    loSpacelikeUnregularizedKernelMatrix (Flavor := Flavor) c .gluon .gluon z =
      2 * c.cA * (z / (1 - z) + (1 - z) / z + z * (1 - z)) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  simp only [loSpacelikeUnregularizedKernelMatrix_apply, flavorBlindMatrix_gluon_gluon, pgg_regular,
    pgg_plusCoeff]
  field_simp
  ring

open Classical in
/-- The leading-order splitting function of `a → b(z) + k(1 - z)`, in which `b` carries the fraction
`z` of the momentum of `a` and the emitted parton `k` the rest: the unregularised kernel for finding
`b` in `a` if `a` splits into `b` and `k`, and zero otherwise. -/
noncomputable def loSpacelikeSplittingFunction (b a k : Species Flavor) (z : ℝ) : ℝ :=
  if IsCollinearSplitting a b k then loSpacelikeUnregularizedKernelMatrix c b a z else 0

/-- The splitting function of a collinear splitting is the unregularised kernel. -/
@[simp]
theorem loSpacelikeSplittingFunction_eq_kernel_of_isCollinearSplitting {a b k : Species Flavor}
    (h : IsCollinearSplitting a b k) (z : ℝ) :
    loSpacelikeSplittingFunction c b a k z = loSpacelikeUnregularizedKernelMatrix c b a z :=
  ite_eq_left h

/-- The splitting function vanishes unless `a` splits into `b` and `k`. -/
@[simp]
theorem loSpacelikeSplittingFunction_eq_zero_of_not_isCollinearSplitting {a b k : Species Flavor}
    (h : ¬ IsCollinearSplitting a b k) (z : ℝ) : loSpacelikeSplittingFunction c b a k z = 0 :=
  ite_eq_right h

/-- **The emitted parton is determined by flavour conservation**: summed over its species, the
splitting functions give the unregularised kernel. -/
@[simp]
theorem sum_loSpacelikeSplittingFunction [Fintype Flavor] (b a : Species Flavor) (z : ℝ) :
    ∑ k, loSpacelikeSplittingFunction c b a k z = loSpacelikeUnregularizedKernelMatrix c b a z := by
  by_cases h : ∃ k, IsCollinearSplitting a b k
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k, loSpacelikeSplittingFunction_eq_kernel_of_isCollinearSplitting c hk]
    · refine fun k' _ hk' =>
        loSpacelikeSplittingFunction_eq_zero_of_not_isCollinearSplitting c (fun h => hk' ?_) z
      exact netFlavor_injective (add_left_cancel (h.netFlavor_add.trans hk.netFlavor_add.symm))
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ =>
      loSpacelikeSplittingFunction_eq_zero_of_not_isCollinearSplitting c (h k) z,
      loSpacelikeUnregularizedKernelMatrix_eq_zero_of_forall_not_isCollinearSplitting c h]

/-- The splitting function of `a → b(z) + k(1 - z)`, weighted by the momentum `y - x` of the emitted
parton at `y = x / z`, is integrable against `f` at `0 < x` when the test function of `f` is
integrable: the weight cancels the soft singularity at `z = 1`. -/
theorem intervalIntegrable_loSpacelikeSplittingFunction_mul_mellinTestFunction_sub_mul
    (b a k : Species Flavor) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1) :
    IntervalIntegrable (fun z => loSpacelikeSplittingFunction c b a k z *
      mellinTestFunction (fun y => (y - x) * f y) x z) volume 0 1 := by
  by_cases h : IsCollinearSplitting a b k
  · simpa only [loSpacelikeSplittingFunction_eq_kernel_of_isCollinearSplitting c h] using
      intervalIntegrable_loSpacelikeUnregularizedKernelMatrix_mul c b a
        (intervalIntegrable_mellinTestFunction_sub_mul_div hx hf)
        (.inr (intervalIntegrable_inv_one_sub_mul_mellinTestFunction_sub_mul hx hf))
  · simp [loSpacelikeSplittingFunction_eq_zero_of_not_isCollinearSplitting c h]

end EpsilonEridani.QFT.Factorization.Evolution

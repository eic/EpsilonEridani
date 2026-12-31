/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Generator

/-!
# Leading-order splitting functions for real emission

At `z < 1` a leading-order splitting `a → b(z) + k(1 - z)` is a real emission, and its rate is an
ordinary function of `z`: the kernel `P_ba` without the plus prescription and without the `δ(1 - z)`
term. For the four channels it is the regular part plus `p / (1 - z)`, with `p` the coefficient of
`[1 / (1 - z)]₊` in the normal form of the kernel. Observables that detect the emitted parton `k`
see these functions, whereas the evolution of the densities sees the regularised kernels.

The leading-order splittings are the collinear splittings of `Species.IsCollinearSplitting`, which
conserve the net flavour. The emitted parton is therefore determined by `a` and `b`, and the sum
over the emitted species recovers the unregularised kernel matrix (`sum_loSplittingFunction`).

On a test function that vanishes at `z = 1` the plus prescription and the `δ(1 - z)` term have no
effect, so there the regularised and the unregularised kernels agree. The test function at `x` of
the density `(y - x) f y` is of this kind. This gives the momentum balance of the leading-order
kernels (`one_sub_mul_convolve_loKernelMatrix_sub`):

`(1 - x) (P_st ⊗ f)(x) - (P_st ⊗ (1 - y) f)(x) = ∫ₓ¹ R_st(z) (x / z - x) f(x / z) dz / z`

where `R_st` is the unregularised kernel and `x / z - x` is the momentum of the emitted parton.

## Main definitions

* `loUnregularizedKernelMatrix c`: the leading-order kernels at `z < 1`, as functions.
* `loSplittingFunction c b a k z`: the splitting function of `a → b(z) + k(1 - z)`, zero when this
  is not a collinear splitting.

## Main results

* `loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero`: on test functions vanishing at `z = 1`
  the leading-order kernels act as the unregularised functions.
* `loUnregularizedKernelMatrix_quark_quark`, `loUnregularizedKernelMatrix_quark_gluon`,
  `loUnregularizedKernelMatrix_gluon_quark`, `loUnregularizedKernelMatrix_gluon_gluon`: the four
  kernels, with their antiquark analogues and the vanishing entries.
* `loUnregularizedKernelMatrix_nonneg`, `loSplittingFunction_nonneg`: non-negativity on
  `0 < z < 1`; `loSplittingFunction_mul_nonneg`: that of a product with the splitting function, from
  the product with the kernel. `loUnregularizedKernelMatrix_self_pos_of_ne_gluon` and
  `loUnregularizedKernelMatrix_gluon_gluon_pos`: positivity of the diagonal entries.
* `sum_loSplittingFunction`: the sum over the emitted species.
* `one_sub_mul_convolve_loKernelMatrix_sub`: the momentum balance of the leading-order kernels.
  `intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul`: the integrability of
  its integrand for each emitted species.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977) 298.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3 and ch. 5.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-! ### The unregularised kernels -/

/-- The leading-order kernels at `z < 1`, as functions of `z`: in each flavour-blind channel the
regular part of the kernel plus `p / (1 - z)`, with `p` the coefficient of its plus distribution.
The entry in row `s` and column `t` belongs to finding `s` inside `t`, as in `loKernelMatrix`. -/
noncomputable def loUnregularizedKernelMatrix : Matrix (Species Flavor) (Species Flavor) (ℝ → ℝ) :=
  flavorBlindMatrix (fun z => (pqq c).regular z + (pqq c).plusCoeff * (1 - z)⁻¹)
    (fun z => (pqg c).regular z + (pqg c).plusCoeff * (1 - z)⁻¹)
    (fun z => (pgq c).regular z + (pgq c).plusCoeff * (1 - z)⁻¹)
    (fun z => (pgg c).regular z + (pgg c).plusCoeff * (1 - z)⁻¹)

/-- Unfolding lemma for `loUnregularizedKernelMatrix`, whose body is not exposed. -/
theorem loUnregularizedKernelMatrix_def :
    loUnregularizedKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (fun z => (pqq c).regular z + (pqq c).plusCoeff * (1 - z)⁻¹)
        (fun z => (pqg c).regular z + (pqg c).plusCoeff * (1 - z)⁻¹)
        (fun z => (pgq c).regular z + (pgq c).plusCoeff * (1 - z)⁻¹)
        (fun z => (pgg c).regular z + (pgg c).plusCoeff * (1 - z)⁻¹) :=
  (rfl)

/-- On a test function `φ` with `φ 1 = 0`, every entry of the leading-order kernel matrix acts as
the integral against the unregularised kernel, when `φ z / z` and `φ z / (1 - z)` are integrable on
`[0, 1]`. -/
theorem loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero (s t : Species Flavor)
    {φ : ℝ → ℝ} (h1 : φ 1 = 0) (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    loKernelMatrix c s t φ = ∫ z in (0 : ℝ)..1, loUnregularizedKernelMatrix c s t z * φ z := by
  rw [loKernelMatrix_def, loUnregularizedKernelMatrix_def]
  exact flavorBlindMatrix_induction₂
    (p := fun (C : CoefficientFunctional) (r : ℝ → ℝ) => C φ = ∫ z in (0 : ℝ)..1, r z * φ z)
    (by simp)
    ((pqq c).pairing_eq_integral_of_apply_one_eq_zero h1
      (intervalIntegrable_pqq_regular_mul c hφ.of_div_id) hφ₁)
    ((pqg c).pairing_eq_integral_of_apply_one_eq_zero h1
      (intervalIntegrable_pqg_regular_mul c hφ.of_div_id) hφ₁)
    ((pgq c).pairing_eq_integral_of_apply_one_eq_zero h1
      (intervalIntegrable_pgq_regular_mul c hφ) hφ₁)
    ((pgg c).pairing_eq_integral_of_apply_one_eq_zero h1
      (intervalIntegrable_pgg_regular_mul c hφ) hφ₁) s t

/-- The unregularised kernels are integrable against `φ` on `[0, 1]` when `φ z / z` and
`φ z / (1 - z)` are. -/
theorem intervalIntegrable_loUnregularizedKernelMatrix_mul (s t : Species Flavor)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    IntervalIntegrable (fun z => loUnregularizedKernelMatrix c s t z * φ z) volume 0 1 := by
  have key {P : KernelForm} (hP : IntervalIntegrable (fun z => P.regular z * φ z) volume 0 1) :
      IntervalIntegrable (fun z => (P.regular z + P.plusCoeff * (1 - z)⁻¹) * φ z) volume 0 1 :=
    (hP.add (hφ₁.const_mul P.plusCoeff)).congr fun z _ => by ring
  rw [loUnregularizedKernelMatrix_def]
  exact flavorBlindMatrix_induction
    (p := fun r : ℝ → ℝ => IntervalIntegrable (fun z => r z * φ z) volume 0 1) (by simp)
    (key (intervalIntegrable_pqq_regular_mul c hφ.of_div_id))
    (key (intervalIntegrable_pqg_regular_mul c hφ.of_div_id))
    (key (intervalIntegrable_pgq_regular_mul c hφ))
    (key (intervalIntegrable_pgg_regular_mul c hφ)) s t

/-- The unregularised kernel for finding a quark in the same quark is `C_F (1 + z²) / (1 - z)`. -/
theorem loUnregularizedKernelMatrix_quark_quark (q : Flavor) {z : ℝ} (hz : z ≠ 1) :
    loUnregularizedKernelMatrix c (.quark q) (.quark q) z = c.cF * ((1 + z ^ 2) / (1 - z)) := by
  rw [loUnregularizedKernelMatrix_def, flavorBlindMatrix_quark_quark, ite_eq_left rfl, add_comm,
    pqq_plusCoeff_mul_inv_add_regular c hz]

/-- The unregularised kernel for finding an antiquark in the same antiquark is that of a quark,
`C_F (1 + z²) / (1 - z)`. -/
theorem loUnregularizedKernelMatrix_antiquark_antiquark (q : Flavor) {z : ℝ} (hz : z ≠ 1) :
    loUnregularizedKernelMatrix c (.antiquark q) (.antiquark q) z =
      c.cF * ((1 + z ^ 2) / (1 - z)) := by
  rw [loUnregularizedKernelMatrix_def, flavorBlindMatrix_antiquark_antiquark, ite_eq_left rfl,
    add_comm, pqq_plusCoeff_mul_inv_add_regular c hz]

/-- At leading order a quark is not found in a quark of another flavour. -/
@[simp]
theorem loUnregularizedKernelMatrix_quark_quark_of_ne {p q : Flavor} (h : p ≠ q) (z : ℝ) :
    loUnregularizedKernelMatrix c (.quark p) (.quark q) z = 0 := by
  simp [loUnregularizedKernelMatrix_def, h]

/-- At leading order an antiquark is not found in an antiquark of another flavour. -/
@[simp]
theorem loUnregularizedKernelMatrix_antiquark_antiquark_of_ne {p q : Flavor} (h : p ≠ q) (z : ℝ) :
    loUnregularizedKernelMatrix c (.antiquark p) (.antiquark q) z = 0 := by
  simp [loUnregularizedKernelMatrix_def, h]

/-- At leading order a quark is not found in an antiquark. -/
@[simp]
theorem loUnregularizedKernelMatrix_quark_antiquark (p q : Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c (.quark p) (.antiquark q) z = 0 := by
  simp [loUnregularizedKernelMatrix_def]

/-- At leading order an antiquark is not found in a quark. -/
@[simp]
theorem loUnregularizedKernelMatrix_antiquark_quark (p q : Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c (.antiquark p) (.quark q) z = 0 := by
  simp [loUnregularizedKernelMatrix_def]

/-- The unregularised kernel for finding a quark in a gluon is `T_F (z² + (1 - z)²)`. -/
@[simp]
theorem loUnregularizedKernelMatrix_quark_gluon (q : Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c (.quark q) .gluon z = c.tF * (z ^ 2 + (1 - z) ^ 2) := by
  simp [loUnregularizedKernelMatrix_def, pqg_regular]

/-- The unregularised kernel for finding an antiquark in a gluon is `T_F (z² + (1 - z)²)`. -/
@[simp]
theorem loUnregularizedKernelMatrix_antiquark_gluon (q : Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c (.antiquark q) .gluon z = c.tF * (z ^ 2 + (1 - z) ^ 2) := by
  simp [loUnregularizedKernelMatrix_def, pqg_regular]

/-- The unregularised kernel for finding a gluon in a quark is `C_F (1 + (1 - z)²) / z`. -/
@[simp]
theorem loUnregularizedKernelMatrix_gluon_quark (q : Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c .gluon (.quark q) z = c.cF * (1 + (1 - z) ^ 2) / z := by
  simp [loUnregularizedKernelMatrix_def, pgq_regular]

/-- The unregularised kernel for finding a gluon in an antiquark is `C_F (1 + (1 - z)²) / z`. -/
@[simp]
theorem loUnregularizedKernelMatrix_gluon_antiquark (q : Flavor) (z : ℝ) :
    loUnregularizedKernelMatrix c .gluon (.antiquark q) z = c.cF * (1 + (1 - z) ^ 2) / z := by
  simp [loUnregularizedKernelMatrix_def, pgq_regular]

/-- The unregularised kernel for finding a gluon in a gluon is
`2 C_A (z / (1 - z) + (1 - z) / z + z (1 - z))`. -/
theorem loUnregularizedKernelMatrix_gluon_gluon {z : ℝ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    loUnregularizedKernelMatrix (Flavor := Flavor) c .gluon .gluon z =
      2 * c.cA * (z / (1 - z) + (1 - z) / z + z * (1 - z)) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  simp only [loUnregularizedKernelMatrix_def, flavorBlindMatrix_gluon_gluon, pgg_regular,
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
  rw [loUnregularizedKernelMatrix_def, flavorBlindMatrix_gluon_gluon] at hgg
  rw [loUnregularizedKernelMatrix_def]
  refine flavorBlindMatrix_induction (p := fun r : ℝ → ℝ => 0 ≤ r z) le_rfl ?_ ?_ ?_ ?_ s t
  · rw [add_comm, pqq_plusCoeff_mul_inv_add_regular c hz.2.ne]
    positivity
  · simp only [pqg_regular, pqg_plusCoeff]
    positivity
  · simp only [pgq_regular, pgq_plusCoeff]
    positivity
  · rw [hgg]
    positivity

/-- For `C_F > 0` the unregularised kernel for finding a quark or an antiquark in itself is positive
on `0 < z < 1`. -/
theorem loUnregularizedKernelMatrix_self_pos_of_ne_gluon (hF : 0 < c.cF) {s : Species Flavor}
    (hs : s ≠ .gluon) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < loUnregularizedKernelMatrix c s s z := by
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  rcases s with q | q | _
  · rw [loUnregularizedKernelMatrix_quark_quark c q hz.2.ne]
    positivity
  · rw [loUnregularizedKernelMatrix_antiquark_antiquark c q hz.2.ne]
    positivity
  · exact (hs rfl).elim

/-- For `C_A > 0` the unregularised kernel for finding a gluon in a gluon is positive on
`0 < z < 1`. -/
theorem loUnregularizedKernelMatrix_gluon_gluon_pos (hA : 0 < c.cA) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < loUnregularizedKernelMatrix (Flavor := Flavor) c .gluon .gluon z := by
  have hz0 := hz.1
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  rw [loUnregularizedKernelMatrix_gluon_gluon c hz0.ne' hz.2.ne]
  positivity

/-! ### The splitting functions -/

open Classical in
/-- The leading-order splitting function of `a → b(z) + k(1 - z)`, in which `b` carries the fraction
`z` of the momentum of `a` and the emitted parton `k` the rest: the unregularised kernel for finding
`b` in `a` if `a` splits into `b` and `k`, and zero otherwise. -/
noncomputable def loSplittingFunction (b a k : Species Flavor) (z : ℝ) : ℝ :=
  if IsCollinearSplitting a b k then loUnregularizedKernelMatrix c b a z else 0

/-- The splitting function of a collinear splitting is the unregularised kernel. -/
theorem loSplittingFunction_of_isCollinearSplitting {a b k : Species Flavor}
    (h : IsCollinearSplitting a b k) (z : ℝ) :
    loSplittingFunction c b a k z = loUnregularizedKernelMatrix c b a z :=
  ite_eq_left h

/-- The splitting function vanishes unless `a` splits into `b` and `k`. -/
theorem loSplittingFunction_of_not_isCollinearSplitting {a b k : Species Flavor}
    (h : ¬ IsCollinearSplitting a b k) (z : ℝ) : loSplittingFunction c b a k z = 0 :=
  ite_eq_right h

/-- **The emitted parton is determined by flavour conservation**: summed over its species, the
splitting functions give the unregularised kernel. -/
@[simp]
theorem sum_loSplittingFunction [Fintype Flavor] (b a : Species Flavor) (z : ℝ) :
    ∑ k, loSplittingFunction c b a k z = loUnregularizedKernelMatrix c b a z := by
  by_cases h : ∃ k, IsCollinearSplitting a b k
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k, loSplittingFunction_of_isCollinearSplitting c hk]
    · refine fun k' _ hk' => loSplittingFunction_of_not_isCollinearSplitting c (fun h => hk' ?_) z
      exact netFlavor_injective (add_left_cancel (h.netFlavor_add.trans hk.netFlavor_add.symm))
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero fun k _ => loSplittingFunction_of_not_isCollinearSplitting c (h k) z]
    rcases b with i | i | _ <;> rcases a with j | j | _
    · exact (loUnregularizedKernelMatrix_quark_quark_of_ne c (by rintro rfl; exact h _ (.quark i))
        z).symm
    · simp
    · exact (h _ (.quarkPair i)).elim
    · simp
    · exact (loUnregularizedKernelMatrix_antiquark_antiquark_of_ne c
        (by rintro rfl; exact h _ (.antiquark i)) z).symm
    · exact (h _ (IsCollinearSplitting.quarkPair i).swap).elim
    · exact (h _ (IsCollinearSplitting.quark j).swap).elim
    · exact (h _ (IsCollinearSplitting.antiquark j).swap).elim
    · exact (h _ .gluon).elim

/-- The product of a splitting function with `r` is non-negative if that of the unregularised kernel
with `r` is. -/
theorem loSplittingFunction_mul_nonneg {b a : Species Flavor} (k : Species Flavor) {z r : ℝ}
    (h : 0 ≤ loUnregularizedKernelMatrix c b a z * r) : 0 ≤ loSplittingFunction c b a k z * r := by
  by_cases hs : IsCollinearSplitting a b k
  · rwa [loSplittingFunction_of_isCollinearSplitting c hs]
  · rw [loSplittingFunction_of_not_isCollinearSplitting c hs, zero_mul]

/-- For non-negative colour factors the splitting functions are non-negative on `0 < z < 1`. -/
theorem loSplittingFunction_nonneg (hF : 0 ≤ c.cF) (hA : 0 ≤ c.cA) (hTF : 0 ≤ c.tF)
    (b a k : Species Flavor) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 ≤ loSplittingFunction c b a k z := by
  simpa only [mul_one] using loSplittingFunction_mul_nonneg c k (r := 1)
    (by simpa only [mul_one] using loUnregularizedKernelMatrix_nonneg c hF hA hTF b a hz)

/-- The splitting functions are integrable against `φ` on `[0, 1]` when `φ z / z` and
`φ z / (1 - z)` are. -/
theorem intervalIntegrable_loSplittingFunction_mul (b a k : Species Flavor)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * φ z) volume 0 1) :
    IntervalIntegrable (fun z => loSplittingFunction c b a k z * φ z) volume 0 1 := by
  by_cases h : IsCollinearSplitting a b k
  · simpa only [loSplittingFunction_of_isCollinearSplitting c h] using
      intervalIntegrable_loUnregularizedKernelMatrix_mul c b a hφ hφ₁
  · simp [loSplittingFunction_of_not_isCollinearSplitting c h]

/-! ### The momentum balance -/

/-- The splitting function of `a → b(z) + k(1 - z)`, weighted by the momentum `y - x` of the emitted
parton at `y = x / z`, is integrable against `f` at `0 < x` when the test function of `f` is
integrable: the weight cancels the soft singularity at `z = 1`. -/
theorem intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul
    (b a k : Species Flavor) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1) :
    IntervalIntegrable (fun z => loSplittingFunction c b a k z *
      mellinTestFunction (fun y => (y - x) * f y) x z) volume 0 1 :=
  intervalIntegrable_loSplittingFunction_mul c b a k
    (intervalIntegrable_mellinTestFunction_sub_mul_div hx hf)
    (intervalIntegrable_inv_one_sub_mul_mellinTestFunction_sub_mul hx hf)

/-- **The momentum balance of the leading-order kernels.** At `0 < x ≤ 1`, let the integral of
`[1 / (1 - z)]₊` in the convolution with `f` converge if `x < 1`. The convolution with `f` times the
momentum `1 - x` left after the splitting, minus that with `f` times the momentum `1 - y` left
before it, is the integral of the unregularised kernel weighted by the momentum `y - x` of the
emitted parton, with `y = x / z`: the plus distribution and the `δ(1 - z)` term cancel. -/
theorem one_sub_mul_convolve_loKernelMatrix_sub (s t : Species Flavor) {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : x < 1 → IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction f x z - f x)) volume 0 1) :
    (1 - x) * CoefficientFunctional.convolve (loKernelMatrix c s t) f x -
        CoefficientFunctional.convolve (loKernelMatrix c s t) (fun y => (1 - y) * f y) x =
      ∫ z in (0 : ℝ)..1, loUnregularizedKernelMatrix c s t z *
        mellinTestFunction (fun y => (y - x) * f y) x z := by
  have hφ := intervalIntegrable_mellinTestFunction_of_plusOneMinus_integrand hx.2 hf
  have hψ₁ := intervalIntegrable_inv_one_sub_mul_mellinTestFunction_sub_mul hx.1 hφ
  have h1 : mellinTestFunction (fun y => (y - x) * f y) x 1 = 0 := by
    rw [mellinTestFunction_one _ hx.2, sub_self, zero_mul]
  rw [CoefficientFunctional.convolve_def, CoefficientFunctional.convolve_def,
    mellinTestFunction_one_sub_mul,
    loKernelMatrix_apply_mellinTestFunction_sub c s t hx ?_ ?_,
    mellinTestFunction_const_mul, loKernelMatrix_apply_smul, sub_sub_cancel,
    loKernelMatrix_apply_eq_integral_of_apply_one_eq_zero c s t h1
      (intervalIntegrable_mellinTestFunction_sub_mul_div hx.1 hφ) hψ₁]
  · rcases hx.2.eq_or_lt with rfl | hx1
    · simp [mellinTestFunction_eq_ite]
    refine ((hf hx1).const_mul (1 - x)).congr fun z _ => ?_
    simp only [mellinTestFunction_const_mul, Pi.smul_apply, smul_eq_mul]
    ring
  · simpa only [sub_self, zero_mul, sub_zero] using hψ₁

end Evolution
end Factorization
end QFT
end EpsilonEridani

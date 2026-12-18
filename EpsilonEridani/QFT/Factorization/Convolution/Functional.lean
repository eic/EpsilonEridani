/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Algebra

/-!
# Coefficient functions as functionals on test functions

A coefficient function of collinear factorisation is not, in general, a function of the
momentum fraction `z`. The Born coefficient of deep-inelastic scattering is `e² δ(1 - z)` and
the higher orders contain plus distributions such as `[1 / (1 - z)]₊`. This module introduces
the type `CoefficientFunctional` of functionals on test functions `ℝ → ℝ` of the momentum
fraction, which holds both, and relates it to the function-valued kernels of
`EpsilonEridani.QFT.Factorization.Convolution.Basic` and `.Collinear`.

## Main definitions

* `CoefficientFunctional`: functionals `(ℝ → ℝ) → ℝ` on test functions of the momentum
  fraction. The plus functional `EpsilonEridani.plusFunctional K` already has this type.
* `CoefficientFunctional.ofRegular K`: integration against a function `K` on `[0, 1]`.
* `CoefficientFunctional.deltaAtOne c`: the functional `c δ(1 - z)`, sending `φ` to `c * φ 1`.
* `Convolution.mellinTestFunction f x`: the test function `z ↦ f (x / z) / z` on `[x, ∞)`,
  extended by zero.
* `CoefficientFunctional.convolve C f x`: the collinear convolution
  `(C ⊗ f) (x) = C (mellinTestFunction f x)` of a coefficient functional with a density.
* `CoefficientFunctional.conv C D`: the product `(C ⋆ D) (φ) = C (z ↦ D (w ↦ φ (z * w)))` of two
  coefficient functionals, used when the density is itself a functional (a parton in a parton).

## Main results

* `CoefficientFunctional.convolve_deltaAtOne`: `δ(1 - z)` convolves as multiplication,
  `convolve (deltaAtOne c) f x = c * f x` for `x ≤ 1`.
* `CoefficientFunctional.ofRegular_apply_eq_convolveAt`: `ofRegular K` is the integral operator
  `convolveAt` of the kernel `(x, z) ↦ K z`.
* `CoefficientFunctional.convolve_ofRegular_eq_mellinConv`: for `0 < x`, convolving with
  `ofRegular K` is the Mellin convolution `mellinConv K f x`.
* `Convolution.IsCollinearKernel.convolveAt_eq_convolve_ofRegular`: for `0 < x`, the
  convolution against a collinear kernel with coefficient function `C` is the convolution with
  the functional `ofRegular C`.
* `CoefficientFunctional.tendsto_ofRegular_pow`: the moments `∫₀¹ K z zⁿ dz` of an integrable
  kernel tend to zero.
* `CoefficientFunctional.not_exists_forall_ofRegular_pow_eq_deltaAtOne`: for `c ≠ 0` no
  integrable kernel has the moments of `c δ(1 - z)`, so for `c ≠ 0`, `deltaAtOne c` is not
  `ofRegular K` for any `K` integrable on `[0, 1]`.
* `CoefficientFunctional.conv_assoc`, `CoefficientFunctional.conv_deltaAtOne`,
  `CoefficientFunctional.deltaAtOne_one_conv`: the product of functionals is associative with
  unit `deltaAtOne 1`, with no hypothesis on the functionals. More generally
  `CoefficientFunctional.deltaAtOne_conv`: `conv (deltaAtOne c) D = c • D`.

## Implementation notes

`CoefficientFunctional` is an `abbrev` for the full function type, so that sums and scalar
multiples of coefficient functionals are the pointwise ones. `ofRegular K` is additive on test
functions against which `K` is integrable (`ofRegular_apply_add`), but not in general, so
linearity is not imposed on the type. The splitting kernels in normal form,
`EpsilonEridani.QFT.Factorization.Evolution.KernelForm`, are the coefficient functionals
`ofRegular r + p • plusOneMinus + deltaAtOne d`
(`KernelForm.pairing_eq_ofRegular_add_plusOneMinus_add_deltaAtOne`).

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace EpsilonEridani
namespace QFT
namespace Factorization

/-- A coefficient function of the momentum fraction, as a functional on test functions
`φ : ℝ → ℝ`. A function `K` is the coefficient functional `CoefficientFunctional.ofRegular K`,
the plus distributions are the coefficient functionals `EpsilonEridani.plusFunctional K`, and
`c δ(1 - z)` is `CoefficientFunctional.deltaAtOne c`, which for `c ≠ 0` is not `ofRegular K` for
any integrable `K` (`CoefficientFunctional.not_exists_forall_ofRegular_pow_eq_deltaAtOne`). -/
abbrev CoefficientFunctional : Type := (ℝ → ℝ) → ℝ

namespace Convolution

/-- The test function against which a coefficient functional is paired to form the collinear
convolution at `x`: `z ↦ f (x / z) / z` on `[x, ∞)` and `0` below `x`. -/
def mellinTestFunction (f : ℝ → ℝ) (x : ℝ) : ℝ → ℝ :=
  (Ici x).indicator fun z => f (x / z) / z

/-- Defining equation of `mellinTestFunction`. -/
theorem mellinTestFunction_def (f : ℝ → ℝ) (x : ℝ) :
    mellinTestFunction f x = (Ici x).indicator fun z => f (x / z) / z :=
  (rfl)

/-- At and above `x`, the test function of the collinear convolution is `f (x / z) / z`. -/
@[simp]
theorem mellinTestFunction_of_le (f : ℝ → ℝ) {x z : ℝ} (hxz : x ≤ z) :
    mellinTestFunction f x z = f (x / z) / z :=
  indicator_of_mem (mem_Ici.mpr hxz) _

/-- Below `x`, the test function of the collinear convolution vanishes. -/
@[simp]
theorem mellinTestFunction_of_lt (f : ℝ → ℝ) {x z : ℝ} (hzx : z < x) :
    mellinTestFunction f x z = 0 :=
  indicator_of_notMem (fun h : z ∈ Ici x => not_le.mpr hzx h) _

/-- At the endpoint `z = 1`, the test function of the collinear convolution at `x ≤ 1` is the
density at `x`. Not `@[simp]`: `simp` already proves it from `mellinTestFunction_of_le` and
`div_one`. -/
theorem mellinTestFunction_one (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    mellinTestFunction f x 1 = f x := by
  rw [mellinTestFunction_of_le f hx, div_one, div_one]

/-- For `0 < x`, the test function of the collinear convolution is the collinear kernel
`collinearKernel f` at `x`, so the `collinearKernel`/`convolveAt` API applies to it. -/
theorem mellinTestFunction_eq_collinearKernel (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    mellinTestFunction f x = collinearKernel f x := by
  funext z
  rcases le_or_gt x z with hxz | hzx
  · rw [mellinTestFunction_of_le f hxz, collinearKernel_of_mem f (hx.trans_le hxz) hxz,
      div_eq_inv_mul]
  · rw [mellinTestFunction_of_lt f hzx, collinearKernel_of_lt f hzx]

end Convolution

namespace CoefficientFunctional

open EpsilonEridani.QFT.Factorization.Convolution

/-!
## The generators
-/

/-- The coefficient functional of a regular kernel `K`: integration against `K` on `[0, 1]`,
`φ ↦ ∫_{[0,1]} K z * φ z dz`. -/
def ofRegular (K : ℝ → ℝ) : CoefficientFunctional :=
  fun φ => ∫ z in Icc (0 : ℝ) 1, K z * φ z

/-- The coefficient functional `c δ(1 - z)`, sending a test function `φ` to `c * φ 1`. -/
def deltaAtOne (c : ℝ) : CoefficientFunctional :=
  fun φ => c * φ 1

/-- Defining equation of `ofRegular`. -/
@[simp]
theorem ofRegular_apply (K φ : ℝ → ℝ) :
    ofRegular K φ = ∫ z in Icc (0 : ℝ) 1, K z * φ z :=
  (rfl)

/-- Defining equation of `deltaAtOne`. -/
@[simp]
theorem deltaAtOne_apply (c : ℝ) (φ : ℝ → ℝ) : deltaAtOne c φ = c * φ 1 :=
  (rfl)

/-- The zero kernel gives the zero functional. -/
@[simp]
theorem ofRegular_zero : ofRegular 0 = 0 := by
  ext φ
  simp

/-- `ofRegular` is homogeneous in the kernel, with no integrability hypothesis. -/
@[simp]
theorem ofRegular_smul (a : ℝ) (K : ℝ → ℝ) : ofRegular (a • K) = a • ofRegular K := by
  ext φ
  simp only [ofRegular_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- `ofRegular` is additive in the kernel on a test function `φ` against which both kernels are
integrable on `[0, 1]`. -/
theorem ofRegular_add_apply {K L φ : ℝ → ℝ} (hK : IntegrableOn (K * φ) (Icc 0 1))
    (hL : IntegrableOn (L * φ) (Icc 0 1)) :
    ofRegular (K + L) φ = ofRegular K φ + ofRegular L φ := by
  simp only [ofRegular_apply, Pi.add_apply, add_mul]
  exact integral_add hK hL

/-- The functional of a kernel `K` is additive on test functions `φ`, `ψ` against which `K` is
integrable on `[0, 1]`. -/
theorem ofRegular_apply_add {K φ ψ : ℝ → ℝ} (hφ : IntegrableOn (K * φ) (Icc 0 1))
    (hψ : IntegrableOn (K * ψ) (Icc 0 1)) :
    ofRegular K (φ + ψ) = ofRegular K φ + ofRegular K ψ := by
  simp only [ofRegular_apply, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

/-- `0 δ(1 - z)` is the zero functional. -/
@[simp]
theorem deltaAtOne_zero : deltaAtOne 0 = 0 := by
  ext φ
  simp

/-- `deltaAtOne` is additive in its coefficient. Not `@[simp]`: it would split
`conv (deltaAtOne (c + d)) D` into `c • D + d • D` rather than `deltaAtOne_conv`'s
`(c + d) • D`. -/
theorem deltaAtOne_add (c d : ℝ) : deltaAtOne (c + d) = deltaAtOne c + deltaAtOne d := by
  ext φ
  simp [add_mul]

/-- `deltaAtOne` is homogeneous in its coefficient. Not `@[simp]`, for the same reason as
`deltaAtOne_add`. -/
theorem deltaAtOne_mul (a c : ℝ) : deltaAtOne (a * c) = a • deltaAtOne c := by
  ext φ
  simp [mul_assoc]

/-- The coefficient functional of a regular kernel is the integral operator `convolveAt` of the
kernel `(x, z) ↦ K z`, which does not depend on its first argument, at any point `x`. -/
theorem ofRegular_apply_eq_convolveAt (K φ : ℝ → ℝ) (x : ℝ) :
    ofRegular K φ = convolveAt (fun _ z => K z) φ x := by
  simp only [ofRegular_apply, convolveAt, integrand]

/-!
## The convolution with a density
-/

/-- The collinear convolution `(C ⊗ f) (x)` of a coefficient functional `C` with a density `f`:
`C` paired with the test function `z ↦ f (x / z) / z` on `[x, ∞)`. For a regular kernel and
`0 < x` this is `mellinConv K f x`, which is `∫_x^1 (dz / z) K z f (x / z)` for `x ≤ 1` and `0`
above `1` (`convolve_ofRegular_eq_mellinConv`). -/
def convolve (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  C (mellinTestFunction f x)

/-- Defining equation of `convolve`. -/
theorem convolve_def (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve C f x = C (mellinTestFunction f x) :=
  (rfl)

/-- The convolution is additive in the coefficient functional. -/
@[simp]
theorem convolve_add (C D : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (C + D) f x = convolve C f x + convolve D f x :=
  (rfl)

/-- The convolution is homogeneous in the coefficient functional. -/
@[simp]
theorem convolve_smul (a : ℝ) (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (a • C) f x = a * convolve C f x :=
  (rfl)

/-- The zero functional convolves to zero. -/
@[simp]
theorem convolve_zero (f : ℝ → ℝ) (x : ℝ) : convolve 0 f x = 0 :=
  (rfl)

/-- The convolution commutes with negation of the coefficient functional. -/
@[simp]
theorem convolve_neg (C : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (-C) f x = -convolve C f x :=
  (rfl)

/-- The convolution is subtractive in the coefficient functional. -/
@[simp]
theorem convolve_sub (C D : CoefficientFunctional) (f : ℝ → ℝ) (x : ℝ) :
    convolve (C - D) f x = convolve C f x - convolve D f x :=
  (rfl)

/-- **The Born term convolves as multiplication.** Convolution with `c δ(1 - z)` multiplies the
density by `c` at every `x ≤ 1`. -/
@[simp]
theorem convolve_deltaAtOne (c : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    convolve (deltaAtOne c) f x = c * f x := by
  rw [convolve_def, deltaAtOne_apply, mellinTestFunction_one f hx]

/-- Above `x = 1` the convolution with `c δ(1 - z)` vanishes. -/
@[simp]
theorem convolve_deltaAtOne_of_one_lt (c : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 1 < x) :
    convolve (deltaAtOne c) f x = 0 := by
  rw [convolve_def, deltaAtOne_apply, mellinTestFunction_of_lt f hx, mul_zero]

/-- **The embedding of regular kernels.** For `0 < x`, the convolution with the functional of an
arbitrary kernel `K` is the Mellin convolution
`mellinConv K f x = ∫_x^1 (dz / z) K z f (x / z)` on `(0, 1]` and `0` above `1`. No
integrability hypothesis is needed. At `x ≤ 0` the two need not agree, since `mellinConv` is
truncated to `(0, 1]`. -/
theorem convolve_ofRegular_eq_mellinConv (K f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    convolve (ofRegular K) f x = mellinConv K f x := by
  -- Both sides are `convolveAt (collinearKernel f) K x`, the left one up to `mul_comm`.
  have h : convolve (ofRegular K) f x = convolveAt (collinearKernel f) K x := by
    simp only [convolve_def, mellinTestFunction_eq_collinearKernel f hx, ofRegular_apply,
      convolveAt, integrand, mul_comm]
  rw [h]
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (mellinConv_apply_eq_convolveAt_of_mem K f ⟨hx, hx1⟩).symm
  · rw [convolveAt_collinearKernel_eq_zero_of_one_lt f K hx1,
      mellinConv_apply_eq_zero_of_notMem K f fun h => not_le.mpr hx1 h.2]

/-!
## The Born term is not a regular kernel
-/

/-- **The moments of a regular coefficient functional vanish at large order.** For `K`
integrable on `[0, 1]`, `∫₀¹ K z zⁿ dz → 0` as `n → ∞`, whereas every moment of `c δ(1 - z)`
is `c`. -/
theorem tendsto_ofRegular_pow {K : ℝ → ℝ} (hK : IntegrableOn K (Icc 0 1)) :
    Tendsto (fun n : ℕ => ofRegular K fun z => z ^ n) atTop (𝓝 0) := by
  simp_rw [ofRegular_apply, integral_Icc_eq_integral_Ico]
  have hK' : IntegrableOn K (Ico 0 1) := hK.mono_set Ico_subset_Icc_self
  -- Dominated convergence with bound `‖K‖`: `zⁿ → 0` on `[0, 1)`, and `|zⁿ| ≤ 1` there.
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ico (0 : ℝ) 1))
    (F := fun (n : ℕ) z => K z * z ^ n) (f := fun _ => 0) (fun z => ‖K z‖)
    (fun n => hK'.aestronglyMeasurable.mul (continuous_pow n).aestronglyMeasurable) hK'.norm
    (fun n => (ae_restrict_mem measurableSet_Ico).mono fun z hz => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hz.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hz.1 hz.2.le))
    ((ae_restrict_mem measurableSet_Ico).mono fun z hz => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 hz.2).const_mul (K z))
  simpa using h

/-- **The Born coefficient function is not a regular kernel.** For `c ≠ 0` no kernel `K`
integrable on `[0, 1]` has the moments `∫₀¹ K z zⁿ dz = c` of `c δ(1 - z)` for every `n`. -/
theorem not_exists_forall_ofRegular_pow_eq_deltaAtOne {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Icc 0 1) ∧
      ∀ n : ℕ, ofRegular K (fun z => z ^ n) = deltaAtOne c fun z => z ^ n := by
  rintro ⟨K, hK, hmom⟩
  have hconst : (fun n : ℕ => ofRegular K fun z => z ^ n) = fun _ => c := by
    funext n
    rw [hmom n, deltaAtOne_apply, one_pow, mul_one]
  have hlim := tendsto_ofRegular_pow hK
  rw [hconst] at hlim
  exact hc (tendsto_nhds_unique tendsto_const_nhds hlim)

/-!
## The product of coefficient functionals
-/

/-- The product `(C ⋆ D) (φ) = C (z ↦ D (w ↦ φ (z * w)))` of two coefficient functionals: the
Mellin convolution of two distributions in the momentum fraction, defined by duality as the
pairing of `C(z) D(w)` with `φ (z * w)`. It replaces `convolve` when the density is itself a
functional, as the density of a parton in a parton is: `deltaAtOne 1` at lowest order, with plus
distributions at higher orders. -/
def conv (C D : CoefficientFunctional) : CoefficientFunctional :=
  fun φ => C fun z => D fun w => φ (z * w)

/-- Defining equation of `conv`. -/
@[simp]
theorem conv_apply (C D : CoefficientFunctional) (φ : ℝ → ℝ) :
    conv C D φ = C fun z => D fun w => φ (z * w) :=
  (rfl)

/-- The product is additive in its left factor, for arbitrary functionals. -/
@[simp]
theorem add_conv (C C' D : CoefficientFunctional) : conv (C + C') D = conv C D + conv C' D :=
  (rfl)

/-- The zero functional is a left zero of the product, for arbitrary functionals. -/
@[simp]
theorem zero_conv (D : CoefficientFunctional) : conv 0 D = 0 :=
  (rfl)

/-- The product is homogeneous in its left factor, for arbitrary functionals. -/
@[simp]
theorem smul_conv (a : ℝ) (C D : CoefficientFunctional) : conv (a • C) D = a • conv C D :=
  (rfl)

/-- The product commutes with negation of its left factor, for arbitrary functionals. -/
@[simp]
theorem neg_conv (C D : CoefficientFunctional) : conv (-C) D = -conv C D :=
  (rfl)

/-- The product is subtractive in its left factor, for arbitrary functionals. -/
@[simp]
theorem sub_conv (C D E : CoefficientFunctional) : conv (C - D) E = conv C E - conv D E :=
  (rfl)

/-- The product of coefficient functionals is associative, for arbitrary functionals. -/
theorem conv_assoc (C D E : CoefficientFunctional) :
    conv (conv C D) E = conv C (conv D E) := by
  ext φ
  simp [mul_assoc]

/-- `δ(1 - z)` is a right unit for the product of coefficient functionals. -/
@[simp]
theorem conv_deltaAtOne (C : CoefficientFunctional) : conv C (deltaAtOne 1) = C := by
  ext φ
  simp

/-- Multiplying by `c δ(1 - z)` on the left scales a coefficient functional by `c`, for arbitrary
functionals. -/
@[simp]
theorem deltaAtOne_conv (c : ℝ) (D : CoefficientFunctional) : conv (deltaAtOne c) D = c • D := by
  ext φ
  simp

/-- `δ(1 - z)` is a left unit for the product of coefficient functionals. -/
theorem deltaAtOne_one_conv (D : CoefficientFunctional) : conv (deltaAtOne 1) D = D := by
  rw [deltaAtOne_conv, one_smul]

end CoefficientFunctional

namespace Convolution

open EpsilonEridani.QFT.Factorization.CoefficientFunctional

/-- **The embedding of collinear kernels.** For `0 < x`, the integral operator `convolveAt` of a
kernel equal to `z⁻¹ * C (x / z)` for `x ≤ z` and `0 < z` and zero elsewhere
(`IsCollinearKernel K C`) is the convolution with the coefficient functional `ofRegular C`. -/
theorem IsCollinearKernel.convolveAt_eq_convolve_ofRegular
    {K : Kernel} {C : ℝ → ℝ} (h : IsCollinearKernel K C) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    convolveAt K f x = convolve (ofRegular C) f x := by
  rw [convolve_ofRegular_eq_mellinConv C f hx]
  rcases le_or_gt x 1 with hx1 | hx1
  · exact h.convolveAt_eq_mellinConv_of_mem f ⟨hx, hx1⟩
  · rw [h.convolveAt_eq, convolveAt_collinearKernel_eq_zero_of_one_lt C f hx1,
      mellinConv_apply_eq_zero_of_notMem C f fun h => not_le.mpr hx1 h.2]

end Convolution

end Factorization
end QFT
end EpsilonEridani

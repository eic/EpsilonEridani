/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.MetricSpace.Holder
import EpsilonEridani.Mathematics.Topology.MetricSpace.HolderExtensions
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The plus-prescription convolution of a two-variable kernel

A two-variable kernel `K(x, z)`, such as an evolution kernel of a distribution amplitude on the
unit interval or of a generalised parton distribution on a range of the momentum fraction, is
often too singular on the diagonal `x = z` for the convolution `∫ K(x, z) f(z) dz` of
`EpsilonEridani.QFT.Factorization.Convolution.convolveAt` to converge.
Its plus prescription
`[K(x, z)]₊ = K(x, z) - δ(x - z) ∫ K(t, z) dt` subtracts, at each point, the total weight that
the kernel carries away from that point, and the convolution with it is

  `([K]₊ ⊗ f)(x) = ∫ [K(x, z) f(z) - K(z, x) f(x)] dz`.

The two terms are combined under one integral, which can converge when neither does on its own.
This is `plusConvolveAt μ K f x`, for any measure `μ` over which the evolution runs: Lebesgue
measure restricted to the unit interval for a distribution amplitude, or to the region `[-ξ, ξ]`
of the momentum fraction for a generalised parton distribution. On the unit interval, when both
terms converge separately, it is
`convolveAt K f x - (∫₀¹ K(z, x) dz) f(x)`.

The integrand `K(x, z) f(z) - K(z, x) f(x)` is antisymmetric under exchange of `x` and `z`. Hence,
when it is integrable on the square, the plus-prescription convolution integrates to zero over
`μ`: the operator annihilates the functional `f ↦ ∫ f`. An evolution it generates would conserve
`∫ f`; no evolution is constructed here. A function `f` in detailed balance with the kernel,
`K(x, z) f(z) = K(z, x) f(x)` for `μ`-almost every `z`, is annihilated at `x`.

Integrating against a test function `q` instead of `1` gives the transpose of the operator,
`q ↦ ∫ K(z, x) (q(z) - q(x)) dμ(z)`, in which the subtraction acts on the test function. It exists
for a kernel as singular as `1 / |x - z|` whenever `q` is regular enough, and it vanishes at
constant `q`, which is the previous statement. This is `plusTranspose μ K q x`, with the same
measure as the operator it transposes.

The operator `f ↦ plusConvolveAt μ K f x` is homogeneous for every `f`, and additive on functions
whose plus-prescription integrands are integrable. The same holds for the
map `K ↦ plusConvolveAt μ K f x` on kernels.

## Main definitions

* `EpsilonEridani.QFT.Factorization.Convolution.plusConvolveAt`: the convolution of the plus
  prescription of a kernel with a function, for an arbitrary measure.
* `EpsilonEridani.QFT.Factorization.Convolution.plusTranspose`: the transpose of the plus
  prescription of a kernel, for an arbitrary measure.

## Main statements

* `plusConvolveAt_congr`: the plus-prescription convolution depends only on the kernel and the
  function almost everywhere, and on the value `f(x)`.
* `plusConvolveAt_add`, `plusConvolveAt_sub`, `plusConvolveAt_smul`, `plusConvolveAt_neg`:
  linearity in the function.
* `plusConvolveAt_add_kernel`, `plusConvolveAt_sub_kernel`, `plusConvolveAt_smul_kernel`,
  `plusConvolveAt_neg_kernel`: linearity in the kernel.
* `plusConvolveAt_eq_convolveAt_sub`: on the unit interval, when both terms converge, the
  plus-prescription convolution is the convolution minus the subtraction term.
* `plusConvolveAt_eq_zero_of_mul_eq_mul`: a function in detailed balance with the kernel at `x`,
  almost everywhere, is annihilated at `x`.
* `integral_plusConvolveAt_eq_zero`: the plus-prescription convolution integrates to zero over
  the measure.
* `integral_mul_plusConvolveAt`: the transpose of the plus-prescription convolution,
  `∫ q(x) ([K]₊ ⊗ f)(x) dμ(x) = ∫ f(x) ∫ K(z, x) (q(z) - q(x)) dμ(z) dμ(x)`.
* `plusTranspose_const`: the transpose annihilates constants.
* `plusTranspose_add`, `plusTranspose_sub`, `plusTranspose_smul`, `plusTranspose_neg`: linearity of
  the transpose in the test function; the same names with the suffix `_kernel` give linearity in the
  kernel.
* `integrableOn_mul_sub_of_holderOnWith`: the integrand of the transpose is integrable for a kernel
  bounded by `B / |z - x|` and a Hölder continuous test function.

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, for the plus prescription of a two-variable evolution
  kernel.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

open MeasureTheory Set

/-- The **plus-prescription convolution** `([K]₊ ⊗ f)(x) = ∫ [K(x, z) f(z) - K(z, x) f(x)] dμ(z)`
of a two-variable kernel `K` with a function `f`, with respect to a measure `μ`, where
`[K(x, z)]₊ = K(x, z) - δ(x - z) ∫ K(t, z) dμ(t)`. Typical measures are Lebesgue measure
restricted to the unit interval, for a distribution amplitude, or to the region `[-ξ, ξ]` of the
momentum fraction, for a generalised parton distribution. -/
def plusConvolveAt (μ : Measure ℝ) (K : Kernel) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, (K x z * f z - K z x * f x) ∂μ

theorem plusConvolveAt_def (μ : Measure ℝ) (K : Kernel) (f : ℝ → ℝ) (x : ℝ) :
    plusConvolveAt μ K f x = ∫ z, (K x z * f z - K z x * f x) ∂μ :=
  (rfl)

variable {K : Kernel} {f g : ℝ → ℝ} {x : ℝ} {μ : Measure ℝ}

/-- The plus-prescription convolution at `x` depends only on `K(x, ·)`, `K(·, x)` and `f` almost
everywhere, and on the value `f(x)`. -/
theorem plusConvolveAt_congr {K' : Kernel}
    (hK : (fun z => K x z) =ᵐ[μ] fun z => K' x z)
    (hK' : (fun z => K z x) =ᵐ[μ] fun z => K' z x)
    (hf : f =ᵐ[μ] g) (hx : f x = g x) :
    plusConvolveAt μ K f x = plusConvolveAt μ K' g x := by
  rw [plusConvolveAt_def, plusConvolveAt_def]
  refine integral_congr_ae ?_
  filter_upwards [hK, hK', hf] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, hx]

/-- The plus-prescription convolution of the zero function vanishes. -/
@[simp]
theorem plusConvolveAt_zero (μ : Measure ℝ) (K : Kernel) (x : ℝ) : plusConvolveAt μ K 0 x = 0 := by
  simp [plusConvolveAt_def]

/-- The plus-prescription convolution with the zero kernel vanishes. -/
@[simp]
theorem plusConvolveAt_zero_kernel (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) :
    plusConvolveAt μ 0 f x = 0 := by
  simp [plusConvolveAt_def]

/-- Homogeneity in the function. -/
@[simp]
theorem plusConvolveAt_smul (μ : Measure ℝ) (K : Kernel) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    plusConvolveAt μ K (c • f) x = c * plusConvolveAt μ K f x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, ← integral_const_mul]
  congr 1 with z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation in the function. -/
@[simp]
theorem plusConvolveAt_neg (μ : Measure ℝ) (K : Kernel) (f : ℝ → ℝ) (x : ℝ) :
    plusConvolveAt μ K (-f) x = -plusConvolveAt μ K f x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, ← integral_neg]
  congr 1 with z
  simp only [Pi.neg_apply]
  ring

/-- Additivity in the function, when both plus-prescription integrands are integrable. -/
theorem plusConvolveAt_add
    (hf : Integrable (fun z => K x z * f z - K z x * f x) μ)
    (hg : Integrable (fun z => K x z * g z - K z x * g x) μ) :
    plusConvolveAt μ K (f + g) x = plusConvolveAt μ K f x + plusConvolveAt μ K g x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, plusConvolveAt_def, ← integral_add hf hg]
  congr 1 with z
  simp only [Pi.add_apply]
  ring

/-- Subtractivity in the function, when both plus-prescription integrands are integrable. -/
theorem plusConvolveAt_sub
    (hf : Integrable (fun z => K x z * f z - K z x * f x) μ)
    (hg : Integrable (fun z => K x z * g z - K z x * g x) μ) :
    plusConvolveAt μ K (f - g) x = plusConvolveAt μ K f x - plusConvolveAt μ K g x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, plusConvolveAt_def, ← integral_sub hf hg]
  congr 1 with z
  simp only [Pi.sub_apply]
  ring

/-- Homogeneity in the kernel. -/
@[simp]
theorem plusConvolveAt_smul_kernel (μ : Measure ℝ) (c : ℝ) (K : Kernel) (f : ℝ → ℝ) (x : ℝ) :
    plusConvolveAt μ (c • K) f x = c * plusConvolveAt μ K f x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, ← integral_const_mul]
  congr 1 with z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation in the kernel. -/
@[simp]
theorem plusConvolveAt_neg_kernel (μ : Measure ℝ) (K : Kernel) (f : ℝ → ℝ) (x : ℝ) :
    plusConvolveAt μ (-K) f x = -plusConvolveAt μ K f x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, ← integral_neg]
  congr 1 with z
  simp only [Pi.neg_apply]
  ring

/-- Additivity in the kernel, when both plus-prescription integrands are integrable. -/
theorem plusConvolveAt_add_kernel {K' : Kernel}
    (hK : Integrable (fun z => K x z * f z - K z x * f x) μ)
    (hK' : Integrable (fun z => K' x z * f z - K' z x * f x) μ) :
    plusConvolveAt μ (K + K') f x = plusConvolveAt μ K f x + plusConvolveAt μ K' f x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, plusConvolveAt_def, ← integral_add hK hK']
  congr 1 with z
  simp only [Pi.add_apply]
  ring

/-- Subtractivity in the kernel, when both plus-prescription integrands are integrable. -/
theorem plusConvolveAt_sub_kernel {K' : Kernel}
    (hK : Integrable (fun z => K x z * f z - K z x * f x) μ)
    (hK' : Integrable (fun z => K' x z * f z - K' z x * f x) μ) :
    plusConvolveAt μ (K - K') f x = plusConvolveAt μ K f x - plusConvolveAt μ K' f x := by
  rw [plusConvolveAt_def, plusConvolveAt_def, plusConvolveAt_def, ← integral_sub hK hK']
  congr 1 with z
  simp only [Pi.sub_apply]
  ring

/-- On the unit interval, when the kernel convolution and the subtraction term converge
separately, the plus-prescription convolution is
`∫₀¹ K(x, z) f(z) dz - (∫₀¹ K(z, x) dz) f(x)`. -/
theorem plusConvolveAt_eq_convolveAt_sub
    (hf : IntegrableOn (fun z => K x z * f z) (Icc 0 1))
    (hK : IntegrableOn (fun z => K z x * f x) (Icc 0 1)) :
    plusConvolveAt (volume.restrict (Icc (0 : ℝ) 1)) K f x =
      convolveAt K f x - (∫ z in Icc (0 : ℝ) 1, K z x) * f x := by
  rw [plusConvolveAt_def, integral_sub hf hK, integral_mul_const]
  simp only [convolveAt, integrand]

/-- A function in detailed balance with the kernel at `x`, `K(x, z) f(z) = K(z, x) f(x)` for
`μ`-almost every `z`, is annihilated by the plus-prescription convolution
at `x`. -/
theorem plusConvolveAt_eq_zero_of_mul_eq_mul
    (h : ∀ᵐ z ∂μ, K x z * f z = K z x * f x) :
    plusConvolveAt μ K f x = 0 := by
  rw [plusConvolveAt_def]
  exact integral_eq_zero_of_ae (h.mono fun z hz => sub_eq_zero.2 hz)

/-- **Annihilation of the integral functional.** When the integrand `K(x, z) f(z) - K(z, x) f(x)` is
integrable on the square, the plus-prescription convolution integrates to zero over `μ`, because
the integrand is antisymmetric under the exchange of `x` and `z`. -/
theorem integral_plusConvolveAt_eq_zero [SFinite μ]
    (h : Integrable (fun p : ℝ × ℝ => K p.1 p.2 * f p.2 - K p.2 p.1 * f p.1) (μ.prod μ)) :
    ∫ x, plusConvolveAt μ K f x ∂μ = 0 := by
  simp_rw [plusConvolveAt_def]
  rw [integral_integral h]
  set g : ℝ × ℝ → ℝ := fun p => K p.1 p.2 * f p.2 - K p.2 p.1 * f p.1
  -- Exchanging the two variables preserves the product measure and negates the integrand.
  have hswap : ∫ p, g p ∂μ.prod μ = -∫ p, g p ∂μ.prod μ :=
    calc ∫ p, g p ∂μ.prod μ = ∫ p, g p.swap ∂μ.prod μ := (integral_prod_swap g).symm
      _ = ∫ p, -g p ∂μ.prod μ := integral_congr_ae (Filter.Eventually.of_forall fun p => by
          simp only [g, Prod.fst_swap, Prod.snd_swap, neg_sub])
      _ = -∫ p, g p ∂μ.prod μ := integral_neg g
  linarith

/-! ### The transpose -/

/-- The **transpose of the plus prescription** of a two-variable kernel `K` with respect to a
measure `μ`, `q ↦ ∫ K(z, x) (q(z) - q(x)) dμ(z)`, acting on a test function `q`. The subtraction
removes the singularity of `K` on the diagonal when `q` is regular enough
(`integrableOn_mul_sub_of_holderOnWith`). For the same measure it is the transpose of
`plusConvolveAt μ K` (`integral_mul_plusConvolveAt`). -/
def plusTranspose (μ : Measure ℝ) (K : Kernel) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, K z x * (q z - q x) ∂μ

/-- Unfolds `plusTranspose`, whose body is not exposed. -/
theorem plusTranspose_def (μ : Measure ℝ) (K : Kernel) (q : ℝ → ℝ) (x : ℝ) :
    plusTranspose μ K q x = ∫ z, K z x * (q z - q x) ∂μ :=
  (rfl)

variable {q r : ℝ → ℝ}

/-- The transpose at `x` depends only on `K(·, x)` and `q` almost everywhere, and on the value
`q(x)`. -/
theorem plusTranspose_congr {K' : Kernel} (hK : (fun z => K z x) =ᵐ[μ] fun z => K' z x)
    (hq : q =ᵐ[μ] r) (hx : q x = r x) : plusTranspose μ K q x = plusTranspose μ K' r x := by
  rw [plusTranspose_def, plusTranspose_def]
  refine integral_congr_ae ?_
  filter_upwards [hK, hq] with z h₁ h₂
  rw [h₁, h₂, hx]

/-- The transpose of the plus prescription annihilates constants. -/
@[simp]
theorem plusTranspose_const (μ : Measure ℝ) (K : Kernel) (a x : ℝ) :
    plusTranspose μ K (fun _ => a) x = 0 := by
  simp [plusTranspose_def]

/-- The transpose of the plus prescription maps the zero function to zero. -/
@[simp]
theorem plusTranspose_zero (μ : Measure ℝ) (K : Kernel) (x : ℝ) : plusTranspose μ K 0 x = 0 :=
  plusTranspose_const μ K 0 x

/-- The transpose of the plus prescription of the zero kernel vanishes. -/
@[simp]
theorem plusTranspose_zero_kernel (μ : Measure ℝ) (q : ℝ → ℝ) (x : ℝ) :
    plusTranspose μ 0 q x = 0 := by
  simp [plusTranspose_def]

/-- Homogeneity of the transpose in the test function. -/
@[simp]
theorem plusTranspose_smul (μ : Measure ℝ) (K : Kernel) (a : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    plusTranspose μ K (a • q) x = a * plusTranspose μ K q x := by
  simp only [plusTranspose_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm _ a,
    integral_const_mul]

/-- The transpose commutes with negation of the test function. -/
@[simp]
theorem plusTranspose_neg (μ : Measure ℝ) (K : Kernel) (q : ℝ → ℝ) (x : ℝ) :
    plusTranspose μ K (-q) x = -plusTranspose μ K q x := by
  rw [← neg_one_smul ℝ q, plusTranspose_smul, neg_one_mul]

/-- Additivity of the transpose in the test function, when both integrands are integrable. -/
theorem plusTranspose_add (hq : Integrable (fun z => K z x * (q z - q x)) μ)
    (hr : Integrable (fun z => K z x * (r z - r x)) μ) :
    plusTranspose μ K (q + r) x = plusTranspose μ K q x + plusTranspose μ K r x := by
  simp only [plusTranspose_def, ← integral_add hq hr, Pi.add_apply, add_sub_add_comm, ← mul_add]

/-- Subtractivity of the transpose in the test function, when both integrands are integrable. -/
theorem plusTranspose_sub (hq : Integrable (fun z => K z x * (q z - q x)) μ)
    (hr : Integrable (fun z => K z x * (r z - r x)) μ) :
    plusTranspose μ K (q - r) x = plusTranspose μ K q x - plusTranspose μ K r x := by
  simp only [plusTranspose_def, ← integral_sub hq hr, Pi.sub_apply, sub_sub_sub_comm, ← mul_sub]

/-- Homogeneity of the transpose in the kernel. -/
@[simp]
theorem plusTranspose_smul_kernel (μ : Measure ℝ) (a : ℝ) (K : Kernel) (q : ℝ → ℝ) (x : ℝ) :
    plusTranspose μ (a • K) q x = a * plusTranspose μ K q x := by
  simp only [plusTranspose_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- The transpose commutes with negation of the kernel. -/
@[simp]
theorem plusTranspose_neg_kernel (μ : Measure ℝ) (K : Kernel) (q : ℝ → ℝ) (x : ℝ) :
    plusTranspose μ (-K) q x = -plusTranspose μ K q x := by
  rw [← neg_one_smul ℝ K, plusTranspose_smul_kernel, neg_one_mul]

/-- Additivity of the transpose in the kernel, when both integrands are integrable. -/
theorem plusTranspose_add_kernel {K' : Kernel}
    (hK : Integrable (fun z => K z x * (q z - q x)) μ)
    (hK' : Integrable (fun z => K' z x * (q z - q x)) μ) :
    plusTranspose μ (K + K') q x = plusTranspose μ K q x + plusTranspose μ K' q x := by
  simp only [plusTranspose_def, ← integral_add hK hK', Pi.add_apply, ← add_mul]

/-- Subtractivity of the transpose in the kernel, when both integrands are integrable. -/
theorem plusTranspose_sub_kernel {K' : Kernel}
    (hK : Integrable (fun z => K z x * (q z - q x)) μ)
    (hK' : Integrable (fun z => K' z x * (q z - q x)) μ) :
    plusTranspose μ (K - K') q x = plusTranspose μ K q x - plusTranspose μ K' q x := by
  simp only [plusTranspose_def, ← integral_sub hK hK', Pi.sub_apply, ← sub_mul]

/-- **Integrability of the integrand of the transpose.** Let `K(·, x)` be no more singular than
`B / |z - x|` on a bounded measurable set `s` containing `x`. For `q` that is `(C, ρ)`-Hölder on `s`
with `0 < ρ`, the integrand `K(z, x) (q(z) - q(x))` is integrable on `s`: the Hölder condition
reduces the singularity to `|z - x| ^ (ρ - 1)`. -/
theorem integrableOn_mul_sub_of_holderOnWith {s : Set ℝ} {B : ℝ} {C ρ : NNReal}
    (hs : Bornology.IsBounded s) (hsm : MeasurableSet s) (hx : x ∈ s)
    (hK : AEStronglyMeasurable (fun z => K z x) (volume.restrict s))
    (hB : ∀ᵐ z ∂volume.restrict s, |K z x| * |z - x| ≤ B) (hq : HolderOnWith C ρ q s)
    (hρ : 0 < ρ) : IntegrableOn (fun z => K z x * (q z - q x)) s := by
  refine memLp_one_iff_integrable.1
    (hs.memLp_of_ae_norm_le_mul_norm_sub_rpow (s := (ρ : ℝ) - 1) (C := B * C)
      ENNReal.one_ne_top ?_ x
      (hK.mul (((hq.continuousOn hρ).aestronglyMeasurable hsm).sub aestronglyMeasurable_const)) ?_)
  · rw [Module.finrank_self, Nat.cast_one, ENNReal.toReal_one, mul_one]
    linarith [NNReal.coe_pos.2 hρ]
  · filter_upwards [hB, ae_restrict_mem hsm, ae_restrict_of_ae (Measure.ae_ne volume x)]
      with z hBz hz hzx
    have hzx' : 0 < |z - x| := abs_pos.2 (sub_ne_zero.2 hzx)
    have hH : |q z - q x| / |z - x| ≤ C * |z - x| ^ ((ρ : ℝ) - 1) := by
      simpa only [Real.dist_eq] using hq.dist_div_dist_le hz hx
    calc ‖K z x * (q z - q x)‖ = |K z x| * |q z - q x| := by rw [Real.norm_eq_abs, abs_mul]
      _ = |K z x| * |z - x| * (|q z - q x| / |z - x|) := by field_simp
      _ ≤ |K z x| * |z - x| * (C * |z - x| ^ ((ρ : ℝ) - 1)) := by gcongr
      _ ≤ B * (C * |z - x| ^ ((ρ : ℝ) - 1)) := by gcongr
      _ = B * C * |z - x| ^ ((ρ : ℝ) - 1) := by ring
      _ = B * C * ‖x - z‖ ^ ((ρ : ℝ) - 1) := by rw [Real.norm_eq_abs, abs_sub_comm x z]

/-- **The transpose of the plus-prescription convolution.** For a test function `q`,
`∫ q(x) ([K]₊ ⊗ f)(x) dμ(x) = ∫ f(x) ∫ K(z, x) (q(z) - q(x)) dμ(z) dμ(x)`, when the integrands of
both sides are integrable on the square. -/
theorem integral_mul_plusConvolveAt [SFinite μ]
    (hf : Integrable (fun p : ℝ × ℝ => q p.1 * (K p.1 p.2 * f p.2 - K p.2 p.1 * f p.1)) (μ.prod μ))
    (hq : Integrable (fun p : ℝ × ℝ => f p.1 * (K p.2 p.1 * (q p.2 - q p.1))) (μ.prod μ)) :
    ∫ x, q x * plusConvolveAt μ K f x ∂μ = ∫ x, f x * plusTranspose μ K q x ∂μ := by
  -- The difference of the two integrands is the plus-prescription integrand of the kernel
  -- `q(x) K(x, z)`, whose integral vanishes.
  let L : Kernel := fun x z => q x * K x z
  have hL : ∀ p : ℝ × ℝ, L p.1 p.2 * f p.2 - L p.2 p.1 * f p.1 =
      q p.1 * (K p.1 p.2 * f p.2 - K p.2 p.1 * f p.1) -
        f p.1 * (K p.2 p.1 * (q p.2 - q p.1)) := fun p => by
    simp only [L]
    ring
  have hLint : Integrable (fun p : ℝ × ℝ => L p.1 p.2 * f p.2 - L p.2 p.1 * f p.1) (μ.prod μ) :=
    (hf.sub hq).congr (ae_of_all _ fun p => (hL p).symm)
  have h0 := integral_plusConvolveAt_eq_zero hLint
  simp_rw [plusConvolveAt_def, plusTranspose_def] at h0 ⊢
  rw [integral_integral hLint] at h0
  simp_rw [hL] at h0
  rw [integral_sub hf hq, sub_eq_zero, integral_prod _ hf, integral_prod _ hq] at h0
  simpa only [integral_const_mul] using h0

end Convolution
end Factorization
end QFT
end EpsilonEridani

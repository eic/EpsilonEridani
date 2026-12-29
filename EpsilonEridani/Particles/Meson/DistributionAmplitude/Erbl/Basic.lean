/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrability.BasicExtensions
public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.PlusPrescription
public import EpsilonEridani.QFT.QCD.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.RealExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Typeclasses.NullSingletonClassExtensions
import EpsilonEridani.Mathematics.MeasureTheory.UnitIntervalUniform
import EpsilonEridani.Mathematics.Topology.MetricSpace.HolderExtensions

/-!
# The leading-order ERBL kernel

The scale dependence of the leading-twist distribution amplitude `φ(u, μ²)` of a pseudoscalar
meson is governed, at leading order, by the Efremov–Radyushkin–Brodsky–Lepage (ERBL) equation

  `μ² ∂φ(u, μ²) / ∂μ² = (α_s / (2π)) ∫₀¹ V(u, v) φ(v, μ²) dv`,

normalised to `α_s / (2π)` as the DGLAP kernels of
`EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder` are. The kernel is
`V(u, v) = C_F [V₀(u, v)]₊`, with the two-region unsubtracted kernel

  `V₀(u, v) = (u / v) (1 + 1 / (v - u))` for `u < v`,
  `V₀(u, v) = ((1 - u) / (1 - v)) (1 + 1 / (u - v))` for `v < u`,

and the plus prescription `[V₀(u, v)]₊ = V₀(u, v) - δ(u - v) ∫₀¹ V₀(t, v) dt`. The unsubtracted
kernel has a non-integrable singularity `1 / |u - v|` on the diagonal, and only the subtracted
combination converges. The kernel `V₀` is `erblKernel`, an instance of the two-variable kernel type
`EpsilonEridani.QFT.Factorization.Convolution.Kernel`. The operator `erbl c φ u` is `C_F` times its
plus-prescription convolution `EpsilonEridani.QFT.Factorization.Convolution.plusConvolveAt` with
`φ`, so the subtraction is explicit.

The kernel is in detailed balance with the weight `u (1 - u)`:
`V₀(u, v) v (1 - v) = V₀(v, u) u (1 - u)` on the unit square (`erblKernel_mul_mul_one_sub_comm`).
Detailed balance gives the zero mode; the annihilation of `∫₀¹` combines the antisymmetry of the
plus-prescription integrand with its integrability on the square, proved from the kernel's
endpoint and Hölder bounds.

* The asymptotic amplitude `6 u (1 - u)` is annihilated by the operator on the unit interval
  (`erbl_asymptotic`). It is therefore a stationary solution of the evolution equation.
* For every amplitude Hölder continuous on `[0, 1]` with a positive exponent, the
  plus-prescription integrand is integrable on the unit square
  (`integrable_erblKernel_mul_sub_erblKernel_mul`), and the operator integrates to zero over the
  unit interval (`setIntegral_Icc_erbl_eq_zero`): the operator annihilates the functional
  `φ ↦ ∫₀¹ φ(u) du`. This is the infinitesimal form of the conservation of the unit normalisation
  by the evolution semigroup of
  `EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Semigroup`.

The integrand is also integrable on the unit interval at each `u ∈ (0, 1)`
(`integrableOn_erblKernel_mul_sub_erblKernel_mul`), so the operator is linear there on such
amplitudes (`erbl_add`, `erbl_sub`); it is homogeneous on every amplitude (`erbl_smul`,
`erbl_neg`, `erbl_zero`).

On the open unit square, where `u (1 - u)` and `v (1 - v)` do not vanish, detailed balance says
that `V₀(u, v) / (u (1 - u))` is symmetric under `u ↔ v`, which is the symmetry of the
operator on the space weighted by `1 / (u (1 - u))` in which the weighted Gegenbauer polynomials
`u (1 - u) C_n^{(3/2)}(2u - 1)` are orthogonal. That these are eigenfunctions of the operator,
with eigenvalues the non-singlet moments `γ_qq(n + 1)`, is proved in
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Eigenfunction`.

## Main definitions

* `EpsilonEridani.Particles.Meson.erblKernel`: the unsubtracted two-region kernel `V₀(u, v)`.
* `EpsilonEridani.Particles.Meson.erbl`: the leading-order ERBL operator
  `φ ↦ C_F [V₀]₊ ⊗ φ`.

## Main statements

* `erblKernel_mul_mul_one_sub_comm`: detailed balance with the weight `u (1 - u)`.
* `measurable_uncurry_erblKernel`, `measurable_erblKernel_left`, `measurable_erblKernel_right`:
  joint and separate measurability of the kernel.
* `abs_erblKernel_mul_abs_sub_le`: `|V₀(u, v)| |u - v| ≤ 2` on the unit square.
* `erbl_asymptotic`: the asymptotic amplitude is a zero mode of the ERBL operator.
* `erblKernel_mul_sub_erblKernel_mul_eq`, `plusConvolveAt_erblKernel_mul_mul_one_sub`,
  `erbl_mul_mul_one_sub`: on the unit interval, the operator applied to `v (1 - v) g(v)` is
  `C_F u (1 - u) ∫₀¹ V₀(v, u) (g(v) - g(u)) dv`.
* `erblKernel_one_sub_one_sub_of_ne`, `erblKernel_one_sub_one_sub`, `erbl_comp_one_sub`: the kernel
  is invariant, and the operator equivariant, under the reflection `u ↦ 1 - u`.
* `erbl_one_sub_of_forall_one_sub_eq`, `DistributionAmplitude.IsReflectionInvariant.erbl_one_sub`:
  the operator maps reflection-invariant functions and amplitudes to reflection-invariant
  functions.
* `integrable_erblKernel_mul_sub_erblKernel_mul`: integrability of the plus-prescription
  integrand on the unit square for an amplitude Hölder continuous on `[0, 1]`.
* `integrableOn_erblKernel_mul_sub_erblKernel_mul`: integrability of the plus-prescription
  integrand on the unit interval at each `u ∈ (0, 1)`.
* `setIntegral_Icc_erbl_eq_zero`: the ERBL operator integrates to zero over the unit interval.
* `erbl_add`, `erbl_sub`, `erbl_smul`, `erbl_neg`, `erbl_zero`: linearity of the ERBL operator.

## References

* A. V. Efremov and A. V. Radyushkin, *Factorization and asymptotical behaviour of pion form
  factor in QCD*, Phys. Lett. B **94** (1980) 245.
* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, for the kernel `V₀` and its plus prescription.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open MeasureTheory Set QFT.Factorization.Convolution QFT.QCD

/-- The **unsubtracted leading-order ERBL kernel**
`V₀(u, v) = (u / v) (1 + 1 / (v - u))` for `u < v` and
`V₀(u, v) = ((1 - u) / (1 - v)) (1 + 1 / (u - v))` for `v ≤ u`, as a function of the quark
fraction `u` after and `v` before the evolution step. It is singular like `1 / |u - v|` on the
diagonal, and enters the evolution only through its plus prescription. On the diagonal `v = u`,
where `1 / (u - v)` is Lean's junk value `1 / 0 = 0`, the kernel takes the value
`(1 - u) / (1 - u)`; this single point is irrelevant to every integral. -/
def erblKernel : Kernel := fun u v =>
  if u < v then u / v * (1 + 1 / (v - u)) else (1 - u) / (1 - v) * (1 + 1 / (u - v))

variable {u v : ℝ}

/-- The kernel on `u < v`. -/
@[simp]
theorem erblKernel_of_lt (h : u < v) : erblKernel u v = u / v * (1 + 1 / (v - u)) := by
  simp only [erblKernel, h, ↓reduceIte]

/-- The kernel on `v ≤ u`. -/
@[simp]
theorem erblKernel_of_ge (h : v ≤ u) :
    erblKernel u v = (1 - u) / (1 - v) * (1 + 1 / (u - v)) := by
  simp only [erblKernel, h.not_gt, ↓reduceIte]

/-- **Detailed balance.** On the unit square the kernel satisfies
`V₀(u, v) v (1 - v) = V₀(v, u) u (1 - u)`. -/
theorem erblKernel_mul_mul_one_sub_comm (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    erblKernel u v * (v * (1 - v)) = erblKernel v u * (u * (1 - u)) := by
  wlog h : u < v generalizing u v
  · rcases (not_lt.1 h).eq_or_lt with rfl | h
    · rfl
    · exact (this hv hu h).symm
  have hv0 : v ≠ 0 := (hu.1.trans_lt h).ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.2 (h.trans_le hv.2)).ne'
  rw [erblKernel_of_lt h, erblKernel_of_ge h.le]
  field_simp

/-- The **leading-order ERBL operator** `(V φ)(u) = C_F ∫₀¹ [V₀(u, v) φ(v) - V₀(v, u) φ(u)] dv`,
the convolution of `C_F [V₀]₊` with `φ` over the unit interval, normalised to `α_s / (2π)`. -/
def erbl (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  c.cF * plusConvolveAt (volume.restrict (Icc (0 : ℝ) 1)) erblKernel φ u

/-- The ERBL operator is `C_F` times the plus-prescription convolution of `V₀`. -/
theorem erbl_def (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) :
    erbl c φ u = c.cF * plusConvolveAt (volume.restrict (Icc (0 : ℝ) 1)) erblKernel φ u :=
  (rfl)

/-- The ERBL operator as an integral over the unit interval. -/
theorem erbl_eq_integral (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) :
    erbl c φ u = c.cF * ∫ v in Icc (0 : ℝ) 1, (erblKernel u v * φ v - erblKernel v u * φ u) := by
  rw [erbl_def, plusConvolveAt_def]

/-- The asymptotic amplitude `6 u (1 - u)` is a **zero mode** of the ERBL operator on the unit
interval, at every scale. -/
@[simp]
theorem erbl_asymptotic (c : ColorFactors) (hu : u ∈ Icc (0 : ℝ) 1) (Q2 : ℝ) :
    erbl c (DistributionAmplitude.asymptotic · Q2) u = 0 := by
  rw [erbl, plusConvolveAt_eq_zero_of_mul_eq_mul
    (ae_restrict_of_forall_mem measurableSet_Icc fun v hv => ?_), mul_zero]
  rw [DistributionAmplitude.asymptotic_apply_of_mem hv,
    DistributionAmplitude.asymptotic_apply_of_mem hu]
  linear_combination 6 * erblKernel_mul_mul_one_sub_comm hu hv

/-- **Factoring out the weight.** On the unit square, detailed balance turns the
plus-prescription integrand of `v (1 - v) g(v)` into `u (1 - u)` times `V₀(v, u) (g(v) - g(u))`. -/
theorem erblKernel_mul_sub_erblKernel_mul_eq (g : ℝ → ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    erblKernel u v * (v * (1 - v) * g v) - erblKernel v u * (u * (1 - u) * g u) =
      u * (1 - u) * (erblKernel v u * (g v - g u)) := by
  linear_combination g v * erblKernel_mul_mul_one_sub_comm hu hv

/-- On the unit interval, the plus-prescription convolution of `V₀` with `v (1 - v) g(v)` is
`u (1 - u)` times `∫₀¹ V₀(v, u) (g(v) - g(u)) dv`, by detailed balance. -/
theorem plusConvolveAt_erblKernel_mul_mul_one_sub (g : ℝ → ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    plusConvolveAt (volume.restrict (Icc (0 : ℝ) 1)) erblKernel (fun v => v * (1 - v) * g v) u =
      u * (1 - u) * plusTranspose (volume.restrict (Icc (0 : ℝ) 1)) erblKernel g u := by
  rw [plusConvolveAt_def, plusTranspose_def, setIntegral_congr_fun measurableSet_Icc fun v hv =>
    erblKernel_mul_sub_erblKernel_mul_eq g hu hv, integral_const_mul]

/-- On the unit interval, the ERBL operator applied to `v (1 - v) g(v)` is `C_F u (1 - u)` times
`∫₀¹ V₀(v, u) (g(v) - g(u)) dv`, by detailed balance. -/
theorem erbl_mul_mul_one_sub (c : ColorFactors) (g : ℝ → ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    erbl c (fun v => v * (1 - v) * g v) u =
      c.cF * (u * (1 - u) * plusTranspose (volume.restrict (Icc 0 1)) erblKernel g u) := by
  rw [erbl_def, plusConvolveAt_erblKernel_mul_mul_one_sub g hu]

/-! ### Reflection -/

/-- Off the diagonal the kernel is invariant under the reflection `(u, v) ↦ (1 - u, 1 - v)`, which
exchanges its two regions. -/
theorem erblKernel_one_sub_one_sub_of_ne (h : u ≠ v) :
    erblKernel (1 - u) (1 - v) = erblKernel u v := by
  rcases h.lt_or_gt with h | h
  · rw [erblKernel_of_ge (by linarith), erblKernel_of_lt h]
    ring
  · rw [erblKernel_of_lt (by linarith), erblKernel_of_ge h.le]
    ring

/-- For `u ≠ 0, 1` and every `v` the kernel is invariant under the reflection
`(u, v) ↦ (1 - u, 1 - v)`, including on the diagonal `v = u`, where both sides take the junk
value `1`. -/
theorem erblKernel_one_sub_one_sub (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    erblKernel (1 - u) (1 - v) = erblKernel u v := by
  rcases eq_or_ne u v with rfl | h
  · have hu1' : 1 - u ≠ 0 := sub_ne_zero.2 hu1.symm
    rw [erblKernel_of_ge le_rfl, erblKernel_of_ge le_rfl]
    simp only [sub_sub_cancel, sub_self, div_zero, add_zero, mul_one, div_self hu0, div_self hu1']
  · exact erblKernel_one_sub_one_sub_of_ne h

/-- The ERBL operator commutes with the reflection `u ↦ 1 - u` of the amplitude: the operator
applied to `φ(1 - ·)` at `u` is the operator applied to `φ` at `1 - u`. -/
theorem erbl_comp_one_sub (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) :
    erbl c (fun x => φ (1 - x)) u = erbl c φ (1 - u) := by
  rw [erbl_eq_integral, erbl_eq_integral]
  congr 1
  -- Off `v = u` the integrand at `v` is the integrand for `φ` at `1 - u`, evaluated at `1 - v`.
  have h : (fun v => erblKernel u v * φ (1 - v) - erblKernel v u * φ (1 - u)) =ᵐ[volume]
      fun v => erblKernel (1 - u) (1 - v) * φ (1 - v) - erblKernel (1 - v) (1 - u) * φ (1 - u) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) u)] with v hv
    rw [Set.mem_singleton_iff] at hv
    rw [erblKernel_one_sub_one_sub_of_ne (Ne.symm hv), erblKernel_one_sub_one_sub_of_ne hv]
  -- The reflection `v ↦ 1 - v` preserves Lebesgue measure on `[0, 1]`.
  rw [integral_congr_ae (ae_restrict_of_ae h)]
  exact measurePreserving_one_sub_volume_restrict_Icc.integral_comp
    (measurableEmbedding_subLeft (1 : ℝ))
    fun w => erblKernel (1 - u) w * φ w - erblKernel w (1 - u) * φ (1 - u)

/-- For a function invariant under `x ↦ 1 - x`, the ERBL operator applied to it is again invariant
under `u ↦ 1 - u`. -/
theorem erbl_one_sub_of_forall_one_sub_eq (c : ColorFactors) {φ : ℝ → ℝ}
    (h : ∀ x, φ (1 - x) = φ x) (u : ℝ) : erbl c φ (1 - u) = erbl c φ u := by
  rw [← erbl_comp_one_sub]
  exact congrArg (erbl c · u) (funext h)

/-- The ERBL operator maps a reflection-invariant amplitude, at each scale `Q²`, to a function
invariant under `u ↦ 1 - u`. -/
theorem DistributionAmplitude.IsReflectionInvariant.erbl_one_sub {φ : DistributionAmplitude}
    (h : φ.IsReflectionInvariant) (c : ColorFactors) (Q2 u : ℝ) :
    erbl c (φ · Q2) (1 - u) = erbl c (φ · Q2) u :=
  erbl_one_sub_of_forall_one_sub_eq c (fun x => (isReflectionInvariant_iff φ).1 h x Q2) u

/-! ### Measurability -/

/-- The kernel `V₀` is jointly measurable. -/
@[fun_prop]
theorem measurable_uncurry_erblKernel : Measurable (Function.uncurry erblKernel) := by
  unfold Function.uncurry erblKernel
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) (by fun_prop)

/-- The kernel `V₀(u, ·)` is measurable for each `u`. -/
@[fun_prop]
theorem measurable_erblKernel_left (u : ℝ) : Measurable (erblKernel u) :=
  measurable_uncurry_erblKernel.of_uncurry_left

/-- The kernel `V₀(·, v)` is measurable for each `v`. -/
@[fun_prop]
theorem measurable_erblKernel_right (v : ℝ) : Measurable fun u => erblKernel u v :=
  measurable_uncurry_erblKernel.of_uncurry_right

/-! ### The singularity on the diagonal -/

/-- The singularity of the kernel on the diagonal is no worse than `2 / |u - v|` on the unit
square. -/
theorem abs_erblKernel_mul_abs_sub_le (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |erblKernel u v| * |u - v| ≤ 2 := by
  -- The reflection `(u, v) ↦ (1 - u, 1 - v)` exchanges the regions `u < v` and `v < u`.
  wlog h : u < v generalizing u v
  · rcases (not_lt.1 h).eq_or_lt with rfl | h
    · simp
    · have h' := this (Icc.one_sub_mem hu) (Icc.one_sub_mem hv) (sub_lt_sub_left h 1)
      rwa [erblKernel_one_sub_one_sub_of_ne h.ne', sub_sub_sub_cancel_left, abs_sub_comm] at h'
  have hv0 : 0 < v := hu.1.trans_lt h
  have hvu : v - u ≠ 0 := (sub_pos.2 h).ne'
  have he : erblKernel u v * (u - v) = -(u / v * (v - u + 1)) := by
    rw [erblKernel_of_lt h]
    field_simp
    ring
  rw [← abs_mul, he, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hu.1 hv0.le) (by linarith))]
  calc u / v * (v - u + 1) ≤ 1 * 2 := by
        gcongr
        · exact (div_le_one hv0).2 h.le
        · linarith [hu.1, hv.2]
    _ = 2 := one_mul 2

/-! ### Annihilation of the normalisation functional -/

/-- On `0 < u < v < 1` the plus-prescription integrand splits into a difference quotient and two
endpoint terms. -/
private theorem erblKernel_mul_sub_erblKernel_mul_of_lt (φ : ℝ → ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h : u < v) :
    erblKernel u v * φ v - erblKernel v u * φ u =
      (φ v - φ u) / (v - u) - (1 - u) * φ v / v + v * φ u / (1 - u) := by
  have hv0 : v ≠ 0 := hv.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have hvu : v - u ≠ 0 := (sub_pos.2 h).ne'
  rw [erblKernel_of_lt h, erblKernel_of_ge h.le]
  field_simp
  ring

/-- The bound on the plus-prescription integrand for `0 < u < v < 1`, for an amplitude that is
`(C, r)`-Hölder and bounded by `M` on the unit interval. -/
private theorem abs_erblKernel_mul_sub_erblKernel_mul_le_of_lt {φ : ℝ → ℝ} {C r : NNReal} {M : ℝ}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖φ x‖ ≤ M)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : u < v) :
    |erblKernel u v * φ v - erblKernel v u * φ u| ≤
      C * (v - u) ^ ((r : ℝ) - 1) + M * (u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) +
        M * ((1 - v) ^ (-(1 / 2) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ)) := by
  have hu' := Ioo_subset_Icc_self hu
  have hv' := Ioo_subset_Icc_self hv
  have hvu : 0 < v - u := sub_pos.2 h
  have hMu : |φ u| ≤ M := by simpa only [Real.norm_eq_abs] using hM u hu'
  have hMv : |φ v| ≤ M := by simpa only [Real.norm_eq_abs] using hM v hv'
  rw [erblKernel_mul_sub_erblKernel_mul_of_lt φ hu hv h]
  -- The difference quotient is bounded through the Hölder condition.
  have h₁ : |(φ v - φ u) / (v - u)| ≤ C * (v - u) ^ ((r : ℝ) - 1) := by
    simpa only [Real.dist_eq, abs_div, abs_of_pos hvu] using hφ.dist_div_dist_le hv' hu'
  -- The endpoint terms at `v → 0` and at `u → 1`.
  have h₂ : |(1 - u) * φ v / v| ≤ M * (u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) :=
    abs_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half hu.1 h.le <| (abs_mul _ _).trans_le <|
      (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)).trans hMv
  have h₃ : |v * φ u / (1 - u)| ≤ M * ((1 - v) ^ (-(1 / 2) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ)) :=
    abs_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half (sub_pos.2 hv.2)
      (sub_le_sub_left h.le 1) <| (abs_mul _ _).trans_le <|
        (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hv.1], hv.2.le⟩)).trans hMu
  calc _ ≤ |(φ v - φ u) / (v - u) - (1 - u) * φ v / v| + |v * φ u / (1 - u)| := abs_add_le _ _
    _ ≤ |(φ v - φ u) / (v - u)| + |(1 - u) * φ v / v| + |v * φ u / (1 - u)| := by
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by gcongr

/-- The bound on the plus-prescription integrand on the open unit square, for an amplitude that
is `(C, r)`-Hölder and bounded by `M` on the unit interval. The bound is symmetric in `u` and
`v`. -/
private theorem abs_erblKernel_mul_sub_erblKernel_mul_le {φ : ℝ → ℝ} {C r : NNReal} {M : ℝ}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖φ x‖ ≤ M)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    |erblKernel u v * φ v - erblKernel v u * φ u| ≤
      C * |u - v| ^ ((r : ℝ) - 1) + M * (u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) +
        M * ((1 - u) ^ (-(1 / 2) : ℝ) * (1 - v) ^ (-(1 / 2) : ℝ)) := by
  rcases lt_trichotomy u v with h | rfl | h
  · rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 h)]
    exact (abs_erblKernel_mul_sub_erblKernel_mul_le_of_lt hφ hM hu hv h).trans_eq (by ring)
  · -- On the diagonal the integrand vanishes and the bound is a sum of nonnegative terms.
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    have h₂ := Real.rpow_nonneg hu.1.le (-(1 / 2) : ℝ)
    have h₃ := Real.rpow_nonneg (sub_pos.2 hu.2).le (-(1 / 2) : ℝ)
    simp only [sub_self, abs_zero]
    exact add_nonneg (add_nonneg (mul_nonneg C.coe_nonneg (Real.rpow_nonneg le_rfl _))
      (mul_nonneg hM0 (mul_nonneg h₂ h₂))) (mul_nonneg hM0 (mul_nonneg h₃ h₃))
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
    exact (abs_erblKernel_mul_sub_erblKernel_mul_le_of_lt hφ hM hv hu h).trans_eq (by ring)

/-- For an amplitude `(C, r)`-Hölder on the unit interval with `0 < r`, a bound `M` on the
amplitude gives the domination of the plus-prescription integrand on the open unit square. -/
private theorem exists_abs_erblKernel_mul_sub_erblKernel_mul_le {φ : ℝ → ℝ} {C r : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) :
    ∃ M : ℝ, ∀ ⦃u v : ℝ⦄, u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
      |erblKernel u v * φ v - erblKernel v u * φ u| ≤
        C * |u - v| ^ ((r : ℝ) - 1) + M * (u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) +
          M * ((1 - u) ^ (-(1 / 2) : ℝ) * (1 - v) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn hr)
  exact ⟨M, fun _ _ hu hv => abs_erblKernel_mul_sub_erblKernel_mul_le hφ hM hu hv⟩

/-- For an amplitude `(C, r)`-Hölder on the unit interval with `0 < r`, the plus-prescription
integrand `V₀(u, v) φ(v) - V₀(v, u) φ(u)` of the ERBL operator is integrable on the unit
square. -/
theorem integrable_erblKernel_mul_sub_erblKernel_mul {φ : ℝ → ℝ} {C r : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 - erblKernel p.2 p.1 * φ p.1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  obtain ⟨M, hM⟩ := exists_abs_erblKernel_mul_sub_erblKernel_mul_le hφ hr
  have hφm : AEStronglyMeasurable φ (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hφ.continuousOn hr).aestronglyMeasurable measurableSet_Icc
  -- The dominating function `C |u - v|^(r - 1) + M (u v)^(-1/2) + M ((1 - u) (1 - v))^(-1/2)` is
  -- integrable.
  have h₀ := integrable_abs_sub_rpow_prod_Icc (s := (r : ℝ) - 1)
    (by linarith [NNReal.coe_pos.2 hr]) 0 1 0 1
  have h₁ := integrableOn_rpow_Icc (by norm_num : (-1 : ℝ) < -(1 / 2)) 0 1
  have h₂ := integrableOn_sub_rpow_Icc (by norm_num : (-1 : ℝ) < -(1 / 2)) 0 1
  have hg := ((h₀.const_mul C).add ((h₁.mul_prod h₁).const_mul M)).add
    ((h₂.mul_prod h₂).const_mul M)
  refine hg.mono' ((measurable_uncurry_erblKernel.aestronglyMeasurable.mul hφm.comp_snd).sub
    ((measurable_uncurry_erblKernel.comp measurable_swap).aestronglyMeasurable.mul hφm.comp_fst)) ?_
  -- Off the boundary of the square the integrand is bounded by the dominating function.
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_restrict_Icc_mem_Ioo,
    Measure.quasiMeasurePreserving_snd.ae ae_restrict_Icc_mem_Ioo] with p hp1 hp2
  rw [Real.norm_eq_abs]
  refine (hM hp1 hp2).trans_eq ?_
  simp only [Pi.add_apply]

/-- For an amplitude `(C, r)`-Hölder on the unit interval with `0 < r`, the plus-prescription
integrand `v ↦ V₀(u, v) φ(v) - V₀(v, u) φ(u)` of the ERBL operator at `u ∈ (0, 1)` is integrable on
the unit interval. -/
theorem integrableOn_erblKernel_mul_sub_erblKernel_mul {φ : ℝ → ℝ} {C r : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => erblKernel u v * φ v - erblKernel v u * φ u) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := exists_abs_erblKernel_mul_sub_erblKernel_mul_le hφ hr
  -- The dominating function `C |u - v|^(r - 1) + M (u v)^(-1/2) + M ((1 - u) (1 - v))^(-1/2)` is
  -- integrable in `v`.
  have h₀ : IntegrableOn (fun v : ℝ => |u - v| ^ ((r : ℝ) - 1)) (Icc 0 1) := by
    simpa only [Real.norm_eq_abs] using TauCeti.integrableOn_norm_sub_rpow_of_isBounded (E := ℝ)
      (mu := volume) (by rw [Module.finrank_self, Nat.cast_one]; linarith [NNReal.coe_pos.2 hr])
      (Metric.isBounded_Icc 0 1) u
  have hg := ((h₀.const_mul C).add ((integrableOn_rpow_Icc (by norm_num : (-1 : ℝ) < -(1 / 2))
    0 1).const_mul (M * u ^ (-(1 / 2) : ℝ)))).add ((integrableOn_sub_rpow_Icc
    (by norm_num : (-1 : ℝ) < -(1 / 2)) 0 1).const_mul (M * (1 - u) ^ (-(1 / 2) : ℝ)))
  refine Integrable.mono' hg (((measurable_erblKernel_left u).aestronglyMeasurable.mul
    ((hφ.continuousOn hr).aestronglyMeasurable measurableSet_Icc)).sub
    ((measurable_erblKernel_right u).aestronglyMeasurable.mul aestronglyMeasurable_const)) ?_
  -- Off the endpoints the integrand is bounded by the dominating function.
  filter_upwards [ae_restrict_Icc_mem_Ioo] with v hv
  rw [Real.norm_eq_abs]
  refine (hM hu hv).trans_eq ?_
  simp only [Pi.add_apply]
  ring

/-- For an amplitude `(C, r)`-Hölder on the unit interval with `0 < r`, the ERBL operator
integrates to zero over the unit interval: the operator annihilates the functional
`φ ↦ ∫₀¹ φ(u) du`. -/
theorem setIntegral_Icc_erbl_eq_zero (c : ColorFactors) {φ : ℝ → ℝ} {C r : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) :
    ∫ u in Icc (0 : ℝ) 1, erbl c φ u = 0 := by
  simp_rw [erbl]
  rw [integral_const_mul, integral_plusConvolveAt_eq_zero
    (integrable_erblKernel_mul_sub_erblKernel_mul hφ hr), mul_zero]

/-! ### Linearity -/

/-- The ERBL operator annihilates the zero amplitude. -/
@[simp]
theorem erbl_zero (c : ColorFactors) (u : ℝ) : erbl c 0 u = 0 := by
  rw [erbl, plusConvolveAt_zero, mul_zero]

/-- Homogeneity of the ERBL operator. -/
@[simp]
theorem erbl_smul (c : ColorFactors) (a : ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    erbl c (a • φ) u = a * erbl c φ u := by
  rw [erbl, erbl, plusConvolveAt_smul, mul_left_comm]

/-- The ERBL operator commutes with negation of the amplitude. -/
@[simp]
theorem erbl_neg (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) : erbl c (-φ) u = -erbl c φ u := by
  rw [erbl, erbl, plusConvolveAt_neg, mul_neg]

/-- Additivity of the ERBL operator at `u ∈ (0, 1)` on amplitudes Hölder on the unit interval. -/
theorem erbl_add (c : ColorFactors) {φ ψ : ℝ → ℝ} {C r C' r' : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) (hψ : HolderOnWith C' r' ψ (Icc 0 1))
    (hr' : 0 < r') (hu : u ∈ Ioo (0 : ℝ) 1) :
    erbl c (φ + ψ) u = erbl c φ u + erbl c ψ u := by
  rw [erbl, erbl, erbl, plusConvolveAt_add (integrableOn_erblKernel_mul_sub_erblKernel_mul hφ hr hu)
    (integrableOn_erblKernel_mul_sub_erblKernel_mul hψ hr' hu), mul_add]

/-- Subtractivity of the ERBL operator at `u ∈ (0, 1)` on amplitudes Hölder on the unit
interval. -/
theorem erbl_sub (c : ColorFactors) {φ ψ : ℝ → ℝ} {C r C' r' : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) (hψ : HolderOnWith C' r' ψ (Icc 0 1))
    (hr' : 0 < r') (hu : u ∈ Ioo (0 : ℝ) 1) :
    erbl c (φ - ψ) u = erbl c φ u - erbl c ψ u := by
  rw [erbl, erbl, erbl, plusConvolveAt_sub (integrableOn_erblKernel_mul_sub_erblKernel_mul hφ hr hu)
    (integrableOn_erblKernel_mul_sub_erblKernel_mul hψ hr' hu), mul_sub]

end Meson
end Particles
end EpsilonEridani

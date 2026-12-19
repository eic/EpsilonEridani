/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.PlusPrescription
public import EpsilonEridani.QFT.QCD.Basic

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
It gives the first of two facts proved here; the second rests only on the plus prescription.

* The asymptotic amplitude `6 u (1 - u)` is annihilated by the operator on the unit interval
  (`erbl_asymptotic`). It is therefore a stationary solution of the evolution equation.
* For every amplitude Hölder continuous on `[0, 1]` with a positive exponent, the
  plus-prescription integrand is integrable on the unit square
  (`integrable_erblKernel_mul_sub_erblKernel_mul`), and the operator integrates to zero over the
  unit interval (`integral_erbl_eq_zero`): the operator annihilates the functional
  `φ ↦ ∫₀¹ φ(u) du`. Preservation of the unit normalisation under evolution follows from this once
  the evolution semigroup is constructed; that is not done here.

The integrand is also integrable on the unit interval at each `u ∈ (0, 1)`
(`integrableOn_erblKernel_mul_sub_erblKernel_mul`), so the operator is linear there on such
amplitudes (`erbl_add`, `erbl_sub`); it is homogeneous on every amplitude (`erbl_smul`,
`erbl_neg`, `erbl_zero`).

On the open unit square, where `u (1 - u)` and `v (1 - v)` do not vanish, detailed balance says
that `V₀(u, v) / (u (1 - u))` is symmetric under `u ↔ v`, which is the symmetry of the
operator on the space weighted by `1 / (u (1 - u))` in which the weighted Gegenbauer polynomials
`u (1 - u) C_n^{(3/2)}(2u - 1)` are orthogonal. Their eigenvalues, the non-singlet moments
`γ_qq(n + 1)`, are not computed here.

## Main definitions

* `EpsilonEridani.Particles.Meson.erblKernel`: the unsubtracted two-region kernel `V₀(u, v)`.
* `EpsilonEridani.Particles.Meson.erbl`: the leading-order ERBL operator
  `φ ↦ C_F [V₀]₊ ⊗ φ`.

## Main statements

* `erblKernel_mul_mul_one_sub_comm`: detailed balance with the weight `u (1 - u)`.
* `erbl_asymptotic`: the asymptotic amplitude is a zero mode of the ERBL operator.
* `integrable_erblKernel_mul_sub_erblKernel_mul`: integrability of the plus-prescription
  integrand on the unit square for an amplitude Hölder continuous on `[0, 1]`.
* `integrableOn_erblKernel_mul_sub_erblKernel_mul`: integrability of the plus-prescription
  integrand on the unit interval at each `u ∈ (0, 1)`.
* `integral_erbl_eq_zero`: the ERBL operator integrates to zero over the unit interval.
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
diagonal, and enters the evolution only through its plus prescription. -/
def erblKernel : Kernel := fun u v =>
  if u < v then u / v * (1 + 1 / (v - u)) else (1 - u) / (1 - v) * (1 + 1 / (u - v))

variable {u v : ℝ}

/-- The kernel on `u < v`. -/
@[simp]
theorem erblKernel_of_lt (h : u < v) : erblKernel u v = u / v * (1 + 1 / (v - u)) := by
  simp only [erblKernel, h, ↓reduceIte]

/-- The kernel on `v ≤ u`. -/
@[simp]
theorem erblKernel_of_le (h : v ≤ u) :
    erblKernel u v = (1 - u) / (1 - v) * (1 + 1 / (u - v)) := by
  simp only [erblKernel, h.not_gt, ↓reduceIte]

/-- **Detailed balance.** On the unit square the kernel satisfies
`V₀(u, v) v (1 - v) = V₀(v, u) u (1 - u)`. -/
theorem erblKernel_mul_mul_one_sub_comm (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    erblKernel u v * (v * (1 - v)) = erblKernel v u * (u * (1 - u)) := by
  rcases lt_trichotomy u v with h | rfl | h
  · have hv0 : v ≠ 0 := (hu.1.trans_lt h).ne'
    have hu1 : 1 - u ≠ 0 := (sub_pos.2 (h.trans_le hv.2)).ne'
    rw [erblKernel_of_lt h, erblKernel_of_le h.le]
    field_simp
  · rfl
  · have hu0 : u ≠ 0 := (hv.1.trans_lt h).ne'
    have hv1 : 1 - v ≠ 0 := (sub_pos.2 (h.trans_le hu.2)).ne'
    rw [erblKernel_of_lt h, erblKernel_of_le h.le]
    field_simp

/-- The **leading-order ERBL operator** `(V φ)(u) = C_F ∫₀¹ [V₀(u, v) φ(v) - V₀(v, u) φ(u)] dv`,
the convolution of `C_F [V₀]₊` with `φ`, normalised to `α_s / (2π)`. -/
def erbl (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  c.cF * plusConvolveAt erblKernel φ u

theorem erbl_def (c : ColorFactors) (φ : ℝ → ℝ) (u : ℝ) :
    erbl c φ u = c.cF * ∫ v in Icc (0 : ℝ) 1, (erblKernel u v * φ v - erblKernel v u * φ u) := by
  rw [erbl, plusConvolveAt_def]

/-- The asymptotic amplitude `6 u (1 - u)` is a **zero mode** of the ERBL operator on the unit
interval, at every scale. -/
theorem erbl_asymptotic (c : ColorFactors) (hu : u ∈ Icc (0 : ℝ) 1) (Q2 : ℝ) :
    erbl c (DistributionAmplitude.asymptotic · Q2) u = 0 := by
  rw [erbl, plusConvolveAt_eq_zero_of_mul_eq_mul
    (ae_restrict_of_forall_mem measurableSet_Icc fun v hv => ?_), mul_zero]
  rw [DistributionAmplitude.asymptotic_apply_of_mem hv,
    DistributionAmplitude.asymptotic_apply_of_mem hu]
  linear_combination 6 * erblKernel_mul_mul_one_sub_comm hu hv

/-! ### Conservation of the normalisation -/

/-- On `0 < u < v < 1` the plus-prescription integrand splits into a difference quotient and two
endpoint terms. -/
private theorem erblKernel_mul_sub_erblKernel_mul_of_lt (φ : ℝ → ℝ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h : u < v) :
    erblKernel u v * φ v - erblKernel v u * φ u =
      (φ v - φ u) / (v - u) - (1 - u) * φ v / v + v * φ u / (1 - u) := by
  have hv0 : v ≠ 0 := hv.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have hvu : v - u ≠ 0 := (sub_pos.2 h).ne'
  rw [erblKernel_of_lt h, erblKernel_of_le h.le]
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
  have hu1 : 0 < 1 - u := sub_pos.2 hu.2
  have hMu : |φ u| ≤ M := hM u hu'
  have hMv : |φ v| ≤ M := hM v hv'
  -- For `0 < a ≤ b`, `1 / b ≤ a ^ (-1/2) b ^ (-1/2)`: this dominates both endpoint terms.
  have key {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      b⁻¹ ≤ a ^ (-(1 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ) := by
    have hb : 0 < b := ha.trans_le hab
    calc b⁻¹ = b ^ (-(1 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_add hb, ← Real.rpow_neg_one]
          congr 1
          norm_num
      _ ≤ a ^ (-(1 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num))
            (Real.rpow_nonneg hb.le _)
  rw [erblKernel_mul_sub_erblKernel_mul_of_lt φ hu hv h]
  -- The difference quotient is bounded through the Hölder condition.
  have h₁ : |(φ v - φ u) / (v - u)| ≤ C * (v - u) ^ ((r : ℝ) - 1) := by
    rw [abs_div, abs_of_pos hvu, Real.rpow_sub_one hvu.ne', mul_div_assoc',
      div_le_div_iff_of_pos_right hvu]
    simpa [Real.dist_eq, abs_of_pos hvu] using hφ.dist_le hv' hu'
  -- The endpoint term at `v → 0`.
  have h₂ : |(1 - u) * φ v / v| ≤ M * (u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_pos hu1, abs_of_pos hv.1, div_eq_mul_inv]
    calc (1 - u) * |φ v| * v⁻¹ ≤ 1 * M * v⁻¹ := by
          gcongr
          · exact (inv_pos.2 hv.1).le
          · linarith [hu.1]
      _ ≤ M * (u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (key hu.1 h.le)
            ((abs_nonneg _).trans hMv)
  -- The endpoint term at `u → 1`.
  have h₃ : |v * φ u / (1 - u)| ≤ M * ((1 - v) ^ (-(1 / 2) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_pos hv.1, abs_of_pos hu1, div_eq_mul_inv]
    calc v * |φ u| * (1 - u)⁻¹ ≤ 1 * M * (1 - u)⁻¹ := by
          gcongr
          exact hv.2.le
      _ ≤ M * ((1 - v) ^ (-(1 / 2) : ℝ) * (1 - u) ^ (-(1 / 2) : ℝ)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (key (sub_pos.2 hv.2) (by linarith))
            ((abs_nonneg _).trans hMu)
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
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    have h₁ := Real.rpow_nonneg (abs_nonneg (u - u)) ((r : ℝ) - 1)
    have h₂ := Real.rpow_nonneg hu.1.le (-(1 / 2) : ℝ)
    have h₃ := Real.rpow_nonneg (sub_pos.2 hu.2).le (-(1 / 2) : ℝ)
    rw [sub_self, abs_zero]
    positivity
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
    exact (abs_erblKernel_mul_sub_erblKernel_mul_le_of_lt hφ hM hv hu h).trans_eq (by ring)

/-- `|t| ^ s` is interval integrable for `-1 < s`. -/
private theorem intervalIntegrable_abs_rpow {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t| ^ s) volume a b := by
  -- On each side of `0`, `|t| ^ s` is `t ^ s` or `(-t) ^ s`.
  have h (c : ℝ) : IntervalIntegrable (fun t : ℝ => |t| ^ s) volume 0 c := by
    rcases le_total 0 c with hc | hc
    · refine (intervalIntegral.intervalIntegrable_rpow' hs).congr fun t ht => ?_
      rw [uIoc_of_le hc] at ht
      simp only [abs_of_pos ht.1]
    · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := -c) hs).comp_sub_left 0
      simp only [zero_sub, sub_zero, neg_neg] at this
      refine this.congr fun t ht => ?_
      rw [uIoc_of_ge hc] at ht
      simp only [abs_of_nonpos ht.2]
  exact (h a).symm.trans (h b)

/-- `|u - v| ^ s` is integrable on the unit square for `-1 < s`. -/
private theorem integrable_abs_sub_rpow {s : ℝ} (hs : -1 < s) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ s)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  -- `|u - v| ^ s` is the convolution integrand of `1` with `|t| ^ s` cut off to `[-1, 1]`.
  have hg : Integrable ((Icc (-1 : ℝ) 1).indicator fun t => |t| ^ s) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
        (intervalIntegrable_abs_rpow hs (-1) 1))
  have h := ((integrable_const (1 : ℝ) : Integrable _ μ).convolution_integrand
    (ContinuousLinearMap.mul ℝ ℝ) hg).restrict (s := Icc 0 1 ×ˢ univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  refine h.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p h₁ h₂
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  exact indicator_of_mem (show p.1 - p.2 ∈ Icc (-1 : ℝ) 1 from
    ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) _

/-- For an amplitude `(C, r)`-Hölder on the unit interval with `0 < r`, the plus-prescription
integrand `V₀(u, v) φ(v) - V₀(v, u) φ(u)` of the ERBL operator is integrable on the unit
square. -/
theorem integrable_erblKernel_mul_sub_erblKernel_mul {φ : ℝ → ℝ} {C r : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 - erblKernel p.2 p.1 * φ p.1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn hr)
  have hφm : AEStronglyMeasurable φ μ :=
    (hφ.continuousOn hr).aestronglyMeasurable measurableSet_Icc
  have hKm : Measurable fun p : ℝ × ℝ => erblKernel p.1 p.2 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) (by fun_prop)
  have hKm' : Measurable fun p : ℝ × ℝ => erblKernel p.2 p.1 :=
    hKm.comp measurable_swap
  -- The dominating function `C |u - v|^(r - 1) + M (u v)^(-1/2) + M ((1 - u) (1 - v))^(-1/2)` is
  -- integrable.
  have h₁ : Integrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h₂ : Integrable (fun x : ℝ => (1 - x) ^ (-(1 / 2) : ℝ)) μ := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    rw [sub_zero, sub_self] at this
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 this.symm
  have h₀ := integrable_abs_sub_rpow (s := (r : ℝ) - 1) (by linarith [NNReal.coe_pos.2 hr])
  have hg := ((h₀.const_mul C).add ((h₁.mul_prod h₁).const_mul M)).add
    ((h₂.mul_prod h₂).const_mul M)
  refine hg.mono' ((hKm.aestronglyMeasurable.mul hφm.comp_snd).sub
    (hKm'.aestronglyMeasurable.mul hφm.comp_fst)) ?_
  -- Off the boundary of the square the integrand is bounded by the dominating function.
  have hIoo : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).mem_iff] with x hx h using h.2 hx
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hIoo,
    Measure.quasiMeasurePreserving_snd.ae hIoo] with p hp1 hp2
  rw [Real.norm_eq_abs]
  exact abs_erblKernel_mul_sub_erblKernel_mul_le hφ hM hp1 hp2

/-- For an amplitude `(C, r)`-Hölder on the unit interval with `0 < r`, the plus-prescription
integrand `v ↦ V₀(u, v) φ(v) - V₀(v, u) φ(u)` of the ERBL operator at `u ∈ (0, 1)` is integrable on
the unit interval. -/
theorem integrableOn_erblKernel_mul_sub_erblKernel_mul {φ : ℝ → ℝ} {C r : NNReal}
    (hφ : HolderOnWith C r φ (Icc 0 1)) (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun v => erblKernel u v * φ v - erblKernel v u * φ u) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn hr)
  have hφm : AEStronglyMeasurable φ (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hφ.continuousOn hr).aestronglyMeasurable measurableSet_Icc
  have hKm : Measurable fun v => erblKernel u v :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) (by fun_prop)
  have hKm' : Measurable fun v => erblKernel v u :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop)
  -- The dominating function `C |u - v|^(r - 1) + M (u v)^(-1/2) + M ((1 - u) (1 - v))^(-1/2)` is
  -- integrable in `v`.
  have h₀ : IntegrableOn (fun v : ℝ => |u - v| ^ ((r : ℝ) - 1)) (Icc 0 1) := by
    have := (intervalIntegrable_abs_rpow (s := (r : ℝ) - 1)
      (by linarith [NNReal.coe_pos.2 hr]) (u - 1) u).comp_sub_left u
    rw [sub_sub_cancel, sub_self] at this
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 this.symm
  have h₁ : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h₂ : IntegrableOn (fun v : ℝ => (1 - v) ^ (-(1 / 2) : ℝ)) (Icc 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    rw [sub_zero, sub_self] at this
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 this.symm
  have hg := ((h₀.const_mul C).add (h₁.const_mul (M * u ^ (-(1 / 2) : ℝ)))).add
    (h₂.const_mul (M * (1 - u) ^ (-(1 / 2) : ℝ)))
  refine Integrable.mono' hg ((hKm.aestronglyMeasurable.mul hφm).sub
    (hKm'.aestronglyMeasurable.mul aestronglyMeasurable_const)) ?_
  -- Off the endpoints the integrand is bounded by the dominating function.
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).mem_iff] with v hv h
  rw [Real.norm_eq_abs]
  refine (abs_erblKernel_mul_sub_erblKernel_mul_le hφ hM hu (h.2 hv)).trans_eq ?_
  simp only [Pi.add_apply]
  ring

/-- **Conservation of the integral.** For an amplitude `(C, r)`-Hölder on the unit interval with
`0 < r`, the ERBL operator integrates to zero over the unit interval: the generator annihilates
the functional `φ ↦ ∫₀¹ φ(u) du`. -/
theorem integral_erbl_eq_zero (c : ColorFactors) {φ : ℝ → ℝ} {C r : NNReal}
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

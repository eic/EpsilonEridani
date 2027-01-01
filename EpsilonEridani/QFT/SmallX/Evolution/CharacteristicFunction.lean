/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.RealExtensions
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.GaussSeriesExtensions
import EpsilonEridani.Mathematics.Data.Nat.Cast.BasicExtensions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The leading-order BFKL characteristic function

The leading-order BFKL characteristic function is

```
χ(γ) = 2 ψ(1) - ψ(γ) - ψ(1 - γ),
```

with `ψ = Γ'/Γ` the digamma function. In the forward, azimuthally symmetric sector, for real
`0 < γ < 1`, `αbar χ(γ)` is the eigenvalue of `SmallX.bfklOperator` on the power `(‖x - y‖²) ^ γ`
of the dipole size. For real `γ` outside this interval and `x ≠ y`, the integral defining the
operator on this power does not converge. For complex `γ` in the *fundamental strip*
`0 < Re γ < 1`, the analogous relation refers to the complex-linear extension of the operator.
This file defines and studies `χ` on both domains.

On the real interval `(0, 1)`, `χ` is strictly convex and symmetric about its unique minimum at
`γ = 1/2`, where `χ(1/2) = 4 log 2`. Times `αbar` this is the hard Pomeron intercept. The curvature
`χ''(1/2) = 28 ζ(3)` at the minimum is the coefficient that sets the rate of diffusion in the
logarithm of the dipole size. At the ends of the interval `χ` diverges like `1 / γ` and
`1 / (1 - γ)`, the collinear poles that BFKL evolution shares with double-logarithmic DGLAP
evolution. Granted the eigenvalue equation, which is not proved here, the eigenvalues `αbar χ(γ)`
with `αbar > 0` are therefore unbounded above on the real interval.

## Main definitions

- `SmallX.bfklChiComplex`: the characteristic function `χ` on `ℂ`.
- `SmallX.bfklChi`: the characteristic function `χ`, on the real axis.

## Main results

- `SmallX.ofReal_bfklChi`: the complex characteristic function restricts to `χ` on the real axis.
- `SmallX.bfklChiComplex_one_sub`, `SmallX.bfklChi_one_sub`: the symmetry `χ(1 - γ) = χ(γ)`.
- `SmallX.bfklChiComplex_conj`: the complex characteristic function commutes with conjugation.
- `SmallX.analyticAt_bfklChiComplex`: the complex characteristic function is analytic away from
  the integers.
- `SmallX.bfklChi_one_half`: the value `χ(1/2) = 4 log 2`.
- `SmallX.strictConvexOn_bfklChi`: `χ` is strictly convex on `(0, 1)`.
- `SmallX.bfklChi_one_half_lt`, `SmallX.isMinOn_bfklChi`: `γ = 1/2` is the unique minimum of `χ`
  on `(0, 1)`.
- `SmallX.iteratedDeriv_bfklChi`: the derivatives of `χ` in terms of those of `ψ`.
- `SmallX.iteratedDeriv_two_bfklChi_one_half`: the curvature `χ''(1/2) = 28 ζ(3)`, as an identity
  of real numbers; `SmallX.ofReal_iteratedDeriv_two_bfklChi_one_half` is the same identity in `ℂ`.
  It is positive by `SmallX.iteratedDeriv_two_bfklChi_one_half_pos`.
- `SmallX.tendsto_bfklChi_sub_inv_nhdsNE_zero`: `χ(γ) = 1 / γ + o(1)` as `γ → 0`.
- `SmallX.tendsto_bfklChi_nhdsGT_zero`, `SmallX.tendsto_bfklChi_nhdsLT_one`: `χ` tends to `+∞` at
  both ends of the real interval `(0, 1)`.

## References

- E. A. Kuraev, L. N. Lipatov and V. S. Fadin, *Sov. Phys. JETP* **45** (1977) 199.
- I. I. Balitsky and L. N. Lipatov, *Sov. J. Nucl. Phys.* **28** (1978) 822.
- Yu. V. Kovchegov and E. Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 3 and 4.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Filter Real Set
open scoped ComplexConjugate Topology

/-- The leading-order BFKL characteristic function on `ℂ`, given by
`χ(γ) = 2 ψ(1) - ψ(γ) - ψ(1 - γ)`. At the integer poles the value follows Lean's digamma
convention. -/
def bfklChiComplex (γ : ℂ) : ℂ :=
  2 * Complex.digamma 1 - Complex.digamma γ - Complex.digamma (1 - γ)

/-- The complex characteristic function in terms of the digamma function. -/
theorem bfklChiComplex_def (γ : ℂ) :
    bfklChiComplex γ = 2 * Complex.digamma 1 - Complex.digamma γ - Complex.digamma (1 - γ) := (rfl)

/-- The complex characteristic function is symmetric under `γ ↦ 1 - γ`. -/
@[simp]
theorem bfklChiComplex_one_sub (γ : ℂ) : bfklChiComplex (1 - γ) = bfklChiComplex γ := by
  simp only [bfklChiComplex, sub_sub_cancel]
  ring

/-- The complex characteristic function commutes with complex conjugation. -/
@[simp]
theorem bfklChiComplex_conj (γ : ℂ) : bfklChiComplex (conj γ) = conj (bfklChiComplex γ) := by
  simp only [bfklChiComplex_def, map_sub, map_mul, map_ofNat, ← Complex.digamma_conj, map_one]

/-- The complex characteristic function is analytic away from its integer poles. -/
@[fun_prop]
theorem analyticAt_bfklChiComplex {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) :
    AnalyticAt ℂ bfklChiComplex γ := by
  have h₀ := TauCeti.ne_neg_natCast_of_forall_ne_intCast hγ
  have h₁ := TauCeti.one_sub_ne_neg_natCast_of_forall_ne_intCast hγ
  exact (analyticAt_const.sub (Complex.analyticAt_digamma h₀)).sub
    ((Complex.analyticAt_digamma h₁).comp (analyticAt_const.sub analyticAt_id))

/-- The **leading-order BFKL characteristic function** `χ(γ) = 2 ψ(1) - ψ(γ) - ψ(1 - γ)`, with `ψ`
the digamma function. Its poles are the integers; there its value is a junk value. -/
def bfklChi (γ : ℝ) : ℝ :=
  2 * digamma 1 - digamma γ - digamma (1 - γ)

variable {γ : ℝ}

theorem bfklChi_def (γ : ℝ) : bfklChi γ = 2 * digamma 1 - digamma γ - digamma (1 - γ) := (rfl)

/-- The complex BFKL characteristic function at real `γ` equals the real value `bfklChi γ`. -/
@[simp, norm_cast]
theorem ofReal_bfklChi (γ : ℝ) : (bfklChi γ : ℂ) = bfklChiComplex γ := by
  rw [bfklChi_def, bfklChiComplex]
  simp [← Complex.digamma_ofReal]

/-- The characteristic function is symmetric about `γ = 1/2`. -/
@[simp]
theorem bfklChi_one_sub (γ : ℝ) : bfklChi (1 - γ) = bfklChi γ := by
  apply Complex.ofReal_injective
  simpa only [ofReal_bfklChi, Complex.ofReal_sub, Complex.ofReal_one] using
    bfklChiComplex_one_sub (γ : ℂ)

/-- The value at the symmetry point: `χ(1/2) = 4 log 2`. -/
theorem bfklChi_one_half : bfklChi (1 / 2) = 4 * log 2 := by
  rw [bfklChi_def, sub_half, digamma_one, digamma_one_half]
  ring

/-! ### Derivatives -/

/-- The characteristic function is smooth, indeed analytic, away from its poles, the integers. -/
@[fun_prop]
theorem contDiffAt_bfklChi {n : WithTop ℕ∞} (hγ : ∀ n : ℤ, γ ≠ n) : ContDiffAt ℝ n bfklChi γ := by
  have h₀ := TauCeti.ne_neg_natCast_of_forall_ne_intCast hγ
  have h₁ := TauCeti.one_sub_ne_neg_natCast_of_forall_ne_intCast hγ
  exact (contDiffAt_const.sub (contDiffAt_digamma h₀)).sub
    ((contDiffAt_digamma h₁).fun_comp γ (contDiffAt_const.sub contDiffAt_id))

/-- The derivatives of the characteristic function away from the integers:
`χ⁽ᵏ⁾(γ) = -ψ⁽ᵏ⁾(γ) - (-1)ᵏ ψ⁽ᵏ⁾(1 - γ)` for `k ≥ 1`. -/
theorem iteratedDeriv_bfklChi {k : ℕ} (hk : 0 < k) (hγ : ∀ n : ℤ, γ ≠ n) :
    iteratedDeriv k bfklChi γ =
      -iteratedDeriv k digamma γ - (-1) ^ k * iteratedDeriv k digamma (1 - γ) := by
  have h₀ := TauCeti.ne_neg_natCast_of_forall_ne_intCast hγ
  have h₁ := TauCeti.one_sub_ne_neg_natCast_of_forall_ne_intCast hγ
  have h : bfklChi = fun t ↦ (2 * digamma 1 - digamma t) - digamma (1 - t) := funext bfklChi_def
  rw [h, iteratedDeriv_fun_sub (contDiffAt_const.sub (contDiffAt_digamma h₀))
    ((contDiffAt_digamma h₁).fun_comp γ (contDiffAt_const.sub contDiffAt_id)),
    iteratedDeriv_const_sub hk, iteratedDeriv_neg, iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul]

/-- The derivative of the characteristic function away from the integers:
`χ'(γ) = ψ'(1 - γ) - ψ'(γ)`. -/
theorem deriv_bfklChi (hγ : ∀ n : ℤ, γ ≠ n) :
    deriv bfklChi γ = deriv digamma (1 - γ) - deriv digamma γ := by
  have h := iteratedDeriv_bfklChi one_pos hγ
  simp only [iteratedDeriv_one] at h
  rw [h]
  ring

/-- The symmetry point `γ = 1/2` is a critical point of the characteristic function. -/
theorem deriv_bfklChi_one_half : deriv bfklChi (1 / 2) = 0 := by
  rw [deriv_bfklChi (TauCeti.ne_intCast_of_mem_Ioo_zero_one ⟨by norm_num, by norm_num⟩),
    sub_half, sub_self]

/-- **The diffusion coefficient**: `χ''(1/2) = 28 ζ(3)`, as an identity of real numbers. -/
theorem iteratedDeriv_two_bfklChi_one_half :
    iteratedDeriv 2 bfklChi (1 / 2) = 28 * (riemannZeta 3).re := by
  have hψ : ((iteratedDeriv 2 digamma (1 / 2) : ℝ) : ℂ) = -14 * riemannZeta 3 := by
    rw [← TauCeti.iteratedDeriv_digamma_ofReal 2 (ne_neg_natCast_of_pos one_half_pos),
      ← Complex.polygamma_def]
    push_cast
    rw [Complex.polygamma_apply_one_half one_le_two]
    norm_num
  have hre : iteratedDeriv 2 digamma (1 / 2) = -14 * (riemannZeta 3).re := by
    simpa using congrArg Complex.re hψ
  rw [iteratedDeriv_bfklChi two_pos
    (TauCeti.ne_intCast_of_mem_Ioo_zero_one ⟨by norm_num, by norm_num⟩), sub_half, hre]
  ring

/-- The diffusion coefficient `χ''(1/2) = 28 ζ(3)`, as an identity of complex numbers. -/
theorem ofReal_iteratedDeriv_two_bfklChi_one_half :
    ((iteratedDeriv 2 bfklChi (1 / 2) : ℝ) : ℂ) = 28 * riemannZeta 3 := by
  rw [iteratedDeriv_two_bfklChi_one_half]
  push_cast
  rw [TauCeti.ofReal_riemannZeta_re (Complex.im_ofNat 3)]

/-- The curvature of the characteristic function at `γ = 1/2` is positive, so the minimum there is
nondegenerate. -/
theorem iteratedDeriv_two_bfklChi_one_half_pos : 0 < iteratedDeriv 2 bfklChi (1 / 2) := by
  have hζ : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (x := 3) (by norm_num)
  rw [iteratedDeriv_two_bfklChi_one_half]
  positivity

/-! ### Convexity and the minimum on the unit interval -/

/-- **The characteristic function is strictly convex** on the open unit interval. -/
theorem strictConvexOn_bfklChi : StrictConvexOn ℝ (Ioo 0 1) bfklChi := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) (fun γ hγ ↦ ?_) ?_
  · exact (contDiffAt_bfklChi (n := 0)
      (TauCeti.ne_intCast_of_mem_Ioo_zero_one hγ)).continuousAt.continuousWithinAt
  · -- `χ'(γ) = ψ'(1 - γ) - ψ'(γ)` increases strictly because `ψ'` decreases strictly.
    rw [interior_Ioo]
    intro a ha b hb hab
    rw [deriv_bfklChi (TauCeti.ne_intCast_of_mem_Ioo_zero_one ha),
      deriv_bfklChi (TauCeti.ne_intCast_of_mem_Ioo_zero_one hb)]
    have h₁ := strictAntiOn_deriv_digamma (mem_Ioi.2 ha.1) (mem_Ioi.2 hb.1) hab
    have h₂ := strictAntiOn_deriv_digamma (mem_Ioi.2 (sub_pos.2 hb.2)) (mem_Ioi.2 (sub_pos.2 ha.2))
      (sub_lt_sub_left hab 1)
    linarith

/-- Off the symmetry point, the characteristic function exceeds its value there:
`χ(1/2) < χ(γ)` for `γ ∈ (0, 1)`, `γ ≠ 1/2`. -/
theorem bfklChi_one_half_lt (hγ : γ ∈ Ioo (0 : ℝ) 1) (hne : γ ≠ 1 / 2) :
    bfklChi (1 / 2) < bfklChi γ := by
  -- `1/2` is the midpoint of `γ` and `1 - γ`, at which `χ` takes the same value.
  have h := strictConvexOn_bfklChi.2 hγ (y := 1 - γ) ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    (fun h ↦ hne (by linarith)) one_half_pos one_half_pos (add_halves 1)
  simp only [bfklChi_one_sub, smul_eq_mul] at h
  rw [show 1 / 2 * γ + 1 / 2 * (1 - γ) = 1 / 2 by ring] at h
  linarith

/-- On the open unit interval the characteristic function is minimal at `γ = 1/2`. -/
theorem isMinOn_bfklChi : IsMinOn bfklChi (Ioo 0 1) (1 / 2) := fun γ hγ ↦ by
  rcases eq_or_ne γ (1 / 2) with rfl | hne
  · exact le_rfl
  · exact (bfklChi_one_half_lt hγ hne).le

/-! ### The collinear poles -/

/-- **The collinear pole**: `χ(γ) - 1 / γ → 0` as `γ → 0`. -/
theorem tendsto_bfklChi_sub_inv_nhdsNE_zero :
    Tendsto (fun γ ↦ bfklChi γ - γ⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  -- By the recurrence, `χ(γ) - 1 / γ = 2 ψ(1) - ψ(γ + 1) - ψ(1 - γ)`, which is regular at `0`.
  have hψ : ContinuousAt digamma 1 :=
    (differentiableAt_digamma (ne_neg_natCast_of_pos one_pos)).continuousAt
  have hc : Tendsto (fun γ : ℝ ↦ 2 * digamma 1 - digamma (γ + 1) - digamma (1 - γ)) (𝓝 0)
      (𝓝 (2 * digamma 1 - digamma 1 - digamma 1)) :=
    (tendsto_const_nhds.sub (hψ.tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ (by simp)))).sub
      (hψ.tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  rw [show 2 * digamma 1 - digamma 1 - digamma 1 = 0 by ring] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds neg_one_lt_zero)]
    with γ hne hγ
  rw [bfklChi_def, digamma_apply_add_one (ne_neg_natCast_of_neg_one_lt_of_ne_zero hγ hne)]
  ring

/-- The characteristic function tends to `+∞` at the lower end of the unit interval. -/
theorem tendsto_bfklChi_nhdsGT_zero : Tendsto bfklChi (𝓝[>] 0) atTop := by
  have h := (tendsto_bfklChi_sub_inv_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)).add_atTop
    tendsto_inv_nhdsGT_zero
  simpa using h

/-- The characteristic function tends to `+∞` at the upper end of the unit interval. -/
theorem tendsto_bfklChi_nhdsLT_one : Tendsto bfklChi (𝓝[<] 1) atTop := by
  have h : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact sub_pos.2 hγ
  simpa [Function.comp_def] using tendsto_bfklChi_nhdsGT_zero.comp h

end SmallX
end QFT
end EpsilonEridani

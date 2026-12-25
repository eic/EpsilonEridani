/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Gamma.RealExtensions
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues

/-!
# The leading-order BFKL characteristic function

The leading-order BFKL characteristic function is

```
χ(γ) = 2 ψ(1) - ψ(γ) - ψ(1 - γ),
```

with `ψ = Γ'/Γ` the digamma function. In the forward, azimuthally symmetric sector, `αbar χ(γ)` is
the eigenvalue of the leading-order BFKL operator (`SmallX.bfklOperator`) on the power
`(‖x - y‖²) ^ γ` of the dipole size; this file studies the function `χ` itself and does not prove
the eigenvalue equation.

On the open unit interval, the *fundamental strip*, `χ` is strictly convex and symmetric about
`γ = 1/2`, where it has its unique minimum `χ(1/2) = 4 log 2`. Times `αbar` this is the hard
Pomeron intercept. The curvature `χ''(1/2) = 28 ζ(3)` at the minimum is the coefficient that sets
the rate of diffusion in the logarithm of the dipole size. At the ends of the strip `χ` diverges
like `1 / γ` and `1 / (1 - γ)`, the collinear poles that BFKL evolution shares with
double-logarithmic DGLAP evolution, so the eigenvalues of the BFKL operator are unbounded.

## Main definitions

- `SmallX.bfklChi`: the characteristic function `χ`, on the real axis.

## Main results

- `SmallX.ofReal_bfklChi`: the defining combination of complex digamma functions is real at real
  `γ`, and equals `χ(γ)`.
- `SmallX.bfklChi_one_sub`: the symmetry `χ(1 - γ) = χ(γ)`.
- `SmallX.bfklChi_one_half`: the value `χ(1/2) = 4 log 2`.
- `SmallX.strictConvexOn_bfklChi`: `χ` is strictly convex on `(0, 1)`.
- `SmallX.bfklChi_one_half_lt`, `SmallX.isMinOn_bfklChi`: `γ = 1/2` is the unique minimum of `χ`
  on `(0, 1)`.
- `SmallX.iteratedDeriv_bfklChi`: the derivatives of `χ` in terms of those of `ψ`.
- `SmallX.ofReal_iteratedDeriv_two_bfklChi_one_half`: the curvature `χ''(1/2) = 28 ζ(3)`,
  positive by `SmallX.iteratedDeriv_two_bfklChi_one_half_pos`.
- `SmallX.tendsto_bfklChi_sub_inv_nhdsNE_zero`: `χ(γ) = 1 / γ + o(1)` as `γ → 0`.
- `SmallX.tendsto_bfklChi_nhdsGT_zero`, `SmallX.tendsto_bfklChi_nhdsLT_one`: `χ` tends to `+∞` at
  both ends of the strip.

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
open scoped Topology

/-- The **leading-order BFKL characteristic function** `χ(γ) = 2 ψ(1) - ψ(γ) - ψ(1 - γ)`, with `ψ`
the digamma function. Its poles are the integers; there its value is a junk value. -/
def bfklChi (γ : ℝ) : ℝ :=
  2 * digamma 1 - digamma γ - digamma (1 - γ)

variable {γ : ℝ}

theorem bfklChi_def (γ : ℝ) : bfklChi γ = 2 * digamma 1 - digamma γ - digamma (1 - γ) := (rfl)

/-- At real `γ` the combination `2 ψ(1) - ψ(γ) - ψ(1 - γ)` of complex digamma functions is real, and
equals `χ(γ)`. -/
theorem ofReal_bfklChi (γ : ℝ) :
    (bfklChi γ : ℂ) =
      2 * Complex.digamma 1 - Complex.digamma γ - Complex.digamma (1 - γ) := by
  rw [bfklChi_def, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  simp only [Complex.digamma_ofReal]
  push_cast
  rfl

/-- The characteristic function is symmetric about `γ = 1/2`. -/
@[simp]
theorem bfklChi_one_sub (γ : ℝ) : bfklChi (1 - γ) = bfklChi γ := by
  rw [bfklChi_def, bfklChi_def, sub_sub_cancel]
  ring

/-- The value at the symmetry point: `χ(1/2) = 4 log 2`. -/
theorem bfklChi_one_half : bfklChi (1 / 2) = 4 * log 2 := by
  rw [bfklChi_def, sub_half, digamma_one, digamma_one_half]
  ring

/-! ### Derivatives -/

/-- Away from the integers, neither `γ` nor `1 - γ` is a pole of the digamma function. -/
private theorem ne_neg_natCast_and_one_sub (hγ : ∀ n : ℤ, γ ≠ n) :
    (∀ m : ℕ, γ ≠ -m) ∧ ∀ m : ℕ, 1 - γ ≠ -m :=
  ⟨fun m h ↦ hγ (-m) (by simpa using h), fun m h ↦ hγ (m + 1) (by push_cast; linarith)⟩

/-- A point of the open unit interval is not an integer. -/
private theorem ne_intCast_of_mem_Ioo (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℤ) : γ ≠ n := by
  rintro rfl
  have h₀ : 0 < n := by exact_mod_cast hγ.1
  have h₁ : n < 1 := by exact_mod_cast hγ.2
  omega

/-- Away from the integers, the reflected digamma function `t ↦ ψ(1 - t)` is smooth. -/
private theorem contDiffAt_digamma_one_sub {n : WithTop ℕ∞} (hγ : ∀ m : ℕ, 1 - γ ≠ -m) :
    ContDiffAt ℝ n (fun t ↦ digamma (1 - t)) γ :=
  (contDiffAt_digamma hγ).comp γ (contDiffAt_const.sub contDiffAt_id)

/-- The characteristic function is smooth, indeed analytic, away from its poles, the integers. -/
@[fun_prop]
theorem contDiffAt_bfklChi {n : WithTop ℕ∞} (hγ : ∀ n : ℤ, γ ≠ n) : ContDiffAt ℝ n bfklChi γ := by
  obtain ⟨h₀, h₁⟩ := ne_neg_natCast_and_one_sub hγ
  exact (contDiffAt_const.sub (contDiffAt_digamma h₀)).sub (contDiffAt_digamma_one_sub h₁)

/-- The derivatives of the characteristic function away from the integers:
`χ⁽ᵏ⁾(γ) = -ψ⁽ᵏ⁾(γ) - (-1)ᵏ ψ⁽ᵏ⁾(1 - γ)` for `k ≥ 1`. -/
theorem iteratedDeriv_bfklChi {k : ℕ} (hk : 0 < k) (hγ : ∀ n : ℤ, γ ≠ n) :
    iteratedDeriv k bfklChi γ =
      -iteratedDeriv k digamma γ - (-1) ^ k * iteratedDeriv k digamma (1 - γ) := by
  obtain ⟨h₀, h₁⟩ := ne_neg_natCast_and_one_sub hγ
  have h : bfklChi = fun t ↦ (2 * digamma 1 - digamma t) - digamma (1 - t) := funext bfklChi_def
  rw [h, iteratedDeriv_fun_sub (contDiffAt_const.sub (contDiffAt_digamma h₀))
    (contDiffAt_digamma_one_sub h₁),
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
  rw [deriv_bfklChi (ne_intCast_of_mem_Ioo ⟨by norm_num, by norm_num⟩), sub_half, sub_self]

/-- **The diffusion coefficient**: `χ''(1/2) = 28 ζ(3)`. -/
theorem ofReal_iteratedDeriv_two_bfklChi_one_half :
    ((iteratedDeriv 2 bfklChi (1 / 2) : ℝ) : ℂ) = 28 * riemannZeta 3 := by
  have hψ : ((iteratedDeriv 2 digamma (1 / 2) : ℝ) : ℂ) = -14 * riemannZeta 3 := by
    rw [← TauCeti.iteratedDeriv_digamma_ofReal 2 (ne_neg_natCast_of_pos one_half_pos),
      ← Complex.polygamma_def]
    push_cast
    rw [Complex.polygamma_apply_one_half one_le_two]
    norm_num
  rw [iteratedDeriv_bfklChi two_pos (ne_intCast_of_mem_Ioo ⟨by norm_num, by norm_num⟩), sub_half]
  push_cast
  rw [hψ]
  ring

/-- The curvature of the characteristic function at `γ = 1/2` is positive, so the minimum there is
nondegenerate. -/
theorem iteratedDeriv_two_bfklChi_one_half_pos : 0 < iteratedDeriv 2 bfklChi (1 / 2) := by
  have hζ : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (x := 3) (by norm_num)
  have h := congrArg Complex.re ofReal_iteratedDeriv_two_bfklChi_one_half
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at h
  rw [h]
  positivity

/-! ### Convexity and the minimum on the unit interval -/

/-- **The characteristic function is strictly convex** on the open unit interval. -/
theorem strictConvexOn_bfklChi : StrictConvexOn ℝ (Ioo 0 1) bfklChi := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) (fun γ hγ ↦ ?_) ?_
  · exact (contDiffAt_bfklChi (n := 0)
      (ne_intCast_of_mem_Ioo hγ)).continuousAt.continuousWithinAt
  · -- `χ'(γ) = ψ'(1 - γ) - ψ'(γ)` increases strictly because `ψ'` decreases strictly.
    rw [interior_Ioo]
    intro a ha b hb hab
    rw [deriv_bfklChi (ne_intCast_of_mem_Ioo ha), deriv_bfklChi (ne_intCast_of_mem_Ioo hb)]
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
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds neg_one_lt_zero one_pos)]
    with γ hne hγ
  have hreg : ∀ m : ℕ, γ ≠ -m := by
    rintro (_ | m) h
    · exact hne (by simpa using h)
    · push_cast at h
      linarith [hγ.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [bfklChi_def, digamma_apply_add_one hreg]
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

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.OneLoopCoupling
public import EpsilonEridani.QFT.Factorization.Evolution.SingletSolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Moment evolution with a one-loop coupling: powers of the coupling ratio

In moment space the DGLAP evolution operator from log scale `τ₀` to `τ` is the exponential
`exp (T γ(N))` of the integrated coupling `T = ∫_{τ₀}^{τ} α_s / (2π)` times the
anomalous-dimension matrix (`momentEvolution`). When the coupling runs at one loop the integral is
elementary, and the exponential becomes a power of the ratio of the coupling at the two scales.

The splitting kernels, hence `γ(N)`, are normalised to `α_s / (2π)`, while the one-loop
renormalisation-group equation `da₄/dτ = -β₀ a₄²` is stated for `a₄ = α_s / (4π)`, the
normalisation in which `β₀ = (11/3) C_A - (4/3) T_F n_f`. The integrand of `T` is therefore
`α_s / (2π) = 2 a₄`, and separating variables in the renormalisation-group equation gives

  `T = ∫_{τ₀}^{τ} 2 a₄ = (2/β₀) log (1 + β₀ a₄(τ₀) (τ - τ₀)) = -(2/β₀) log (α_s(τ) / α_s(τ₀))`.

The exponent of the familiar power law is thus `-2 γ(N) / β₀`, with the factor two coming from the
two normalisations and derived here, not quoted:

  `exp (T γ) = (α_s(τ) / α_s(τ₀)) ^ (-2 γ / β₀)`.

The hypothesis on the coupling is that `a₄ = α_s / (4π)` solves the one-loop equation
(`IsOneLoopRGSolution`) on a set of log scales. For the integrated coupling and the power laws
between two scales the set is the closed interval between `τ₀` and `τ`; for the positivity of the
coupling ratio it is any preconnected set containing `τ₀`; for the derivative and the continuity of
the coupling, and for the logarithmic primitive wherever the coupling ratio is nonzero, it is
arbitrary; and for the divergence of the integrated coupling it is the half line above `τ₀`. The
positivity of the coupling ratio, the integrated-coupling formula in terms of the ratio, the power
laws and the divergence assume in addition that `a₄(τ₀) ≠ 0`, which excludes the identically zero
solution, the only one vanishing somewhere on a preconnected set, while the logarithmic primitive
assumes only that the coupling ratio is nonzero at the point considered. A solution nonzero at
`τ₀` cannot reach its Landau pole or change sign there, so the coupling ratio is positive and its
complex power is the principal one.

## Main statements

* `integratedCouplingLogScale_eq_neg_two_div_mul_log_div_of_isOneLoopRGSolution`,
  `integratedCouplingLogScale_eq_two_div_mul_log_of_isOneLoopRGSolution`: the integrated
  coupling of a one-loop coupling, as a logarithm of the coupling ratio and of the one-loop
  denominator.
* `tendsto_integratedCouplingLogScale_atTop_of_isOneLoopRGSolution`: for `β₀ > 0` the integrated
  one-loop coupling grows without bound with the scale.
* `exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution`:
  `exp (T w) = (α_s(τ) / α_s(τ₀)) ^ (-(2/β₀) w)` for every complex `w`;
  `exp_mul_integratedCouplingLogScale_of_isOneLoopRGSolution` is the same with real powers, for a
  real exponent.
* `IsMomentSolution.apply_eq_cpow_mul_of_isOneLoopRGSolution`: a channel that receives no
  contribution from the other channels, such as a non-singlet one, evolves as
  `F(τ) = (α_s(τ) / α_s(τ₀)) ^ (-2 γ(N) / β₀) F(τ₀)`.
* `div_pos_of_isOneLoopRGSolution`: the coupling ratio `α_s(τ) / α_s(τ₀)` is positive.
* `hasDerivWithinAt_neg_two_div_mul_log_div_of_isOneLoopRGSolution`: for `β₀ ≠ 0`,
  `-(2/β₀) log (α_s / α_s(τ₀))` is a primitive of `α_s / (2π)` where the ratio is nonzero.
* `IsMomentSolution.apply_eq_rpow_mul_of_isOneLoopRGSolution`: for a real anomalous dimension
  `γ(N)` the power is the real power of the positive coupling ratio.
* `IsMomentSolution.apply_eq_rpow_mul_of_gamma_eq_gammaQQ_two`: a channel whose anomalous
  dimension is the leading-order non-singlet momentum value `γ_qq(2) = -(4/3) C_F` evolves as the
  real power `(α_s(τ) / α_s(τ₀)) ^ (8 C_F / (3 β₀))`. Here `γ_qq(2)` is the kernel's momentum
  moment in the literature's convention `∫ x ^ (N - 1) P`; in the moment-space convention it is
  the anomalous dimension at `momentumMomentIndex = 1`.
* `momentEvolution_eq_of_gamma_eq_gammaS_of_isOneLoopRGSolution`: off the degenerate locus of the
  singlet matrix, the leading-order singlet evolution operator is
  `(α_s(τ) / α_s(τ₀)) ^ (-2 γ_+ / β₀) P_+ + (α_s(τ) / α_s(τ₀)) ^ (-2 γ_- / β₀) P_-`;
  `momentEvolution_eq_of_gamma_eq_gammaS_of_discr_eq_zero_of_isOneLoopRGSolution` is the
  Jordan-block form on that locus.

## References

* D. J. Gross and F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9 (1974)
  980, for the power-law scaling of moments.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3, for the leading-order moment solution in this form.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Filter Set Real Topology

variable {a : ℝ → ℝ} {β₀ τ₀ τ : ℝ}

/-! ### The integrated one-loop coupling -/

/-- **The one-loop coupling ratio is positive.** If `a / (4π)` solves the one-loop
renormalisation-group equation on a preconnected set of log scales containing `τ₀` and `τ`, and
`a(τ₀) ≠ 0`, the coupling does not change sign on the set, so the ratio `a(τ) / a(τ₀)` is positive.
This is what turns the complex powers of the coupling ratio below into real powers for real
exponents. -/
theorem div_pos_of_isOneLoopRGSolution {s : Set ℝ}
    (ha : IsOneLoopRGSolution β₀ s fun t => a t / (4 * π)) (hs : IsPreconnected s) (hτ₀ : τ₀ ∈ s)
    (hτ : τ ∈ s) (h₀ : a τ₀ ≠ 0) :
    0 < a τ / a τ₀ := by
  have h := ha.div_pos hs hτ₀ hτ (div_ne_zero h₀ (by positivity))
  rwa [div_div_div_cancel_right₀ (by positivity)] at h

/-- **The derivative of a one-loop coupling.** If `a / (4π)` solves the one-loop
renormalisation-group equation on a set of log scales, then the coupling itself has derivative
`-β₀ a² / (4π)` within the set. -/
theorem hasDerivWithinAt_of_isOneLoopRGSolution {s : Set ℝ}
    (ha : IsOneLoopRGSolution β₀ s fun t => a t / (4 * π)) (hτ : τ ∈ s) :
    HasDerivWithinAt a (-β₀ * a τ ^ 2 / (4 * π)) s τ := by
  refine (((isOneLoopRGSolution_iff.1 ha) τ hτ).const_mul (4 * π)).congr_deriv ?_
    |>.congr_of_mem (fun t _ => ?_) hτ
  · field_simp
  · field_simp

/-- A coupling `a` for which `a / (4π)` solves the one-loop renormalisation-group equation on a set
of log scales is continuous there. -/
theorem continuousOn_of_isOneLoopRGSolution {s : Set ℝ}
    (ha : IsOneLoopRGSolution β₀ s fun t => a t / (4 * π)) : ContinuousOn a s :=
  fun _ hτ => (hasDerivWithinAt_of_isOneLoopRGSolution ha hτ).continuousWithinAt

/-- **The logarithm of the coupling ratio is a primitive of the coupling.** If `a / (4π)` solves
the one-loop renormalisation-group equation with `β₀ ≠ 0` on a set of log scales, then
`-(2/β₀) log (a / a(τ₀))` has derivative `a / (2π)` within the set wherever the ratio `a / a(τ₀)`
is nonzero. The reference scale `τ₀` need not lie in the set; when it does and the set is
preconnected, the ratio is positive by `div_pos_of_isOneLoopRGSolution`. -/
theorem hasDerivWithinAt_neg_two_div_mul_log_div_of_isOneLoopRGSolution {s : Set ℝ}
    (hβ : β₀ ≠ 0) (ha : IsOneLoopRGSolution β₀ s fun t => a t / (4 * π)) (hτ : τ ∈ s)
    (hr : a τ / a τ₀ ≠ 0) :
    HasDerivWithinAt (fun t => -(2 / β₀) * Real.log (a t / a τ₀)) (a τ / (2 * π)) s τ := by
  have hda : HasDerivWithinAt a (-β₀ * a τ ^ 2 / (4 * π)) s τ :=
    hasDerivWithinAt_of_isOneLoopRGSolution ha hτ
  refine (((hda.div_const (a τ₀)).log hr).const_mul (-(2 / β₀))).congr_deriv ?_
  obtain ⟨_, _⟩ := div_ne_zero_iff.1 hr
  field_simp
  ring

/-- **The integrated one-loop coupling as a logarithm of the coupling ratio.** If `a / (4π)`
solves the one-loop renormalisation-group equation between `τ₀` and `τ`, with `β₀ ≠ 0` and
`a(τ₀) ≠ 0` (excluding the identically zero solution, whose coupling ratio is undefined), then
`∫_{τ₀}^{τ} a / (2π) = -(2/β₀) log (a(τ) / a(τ₀))`: the logarithm of the coupling ratio is a
primitive of the coupling
(`hasDerivWithinAt_neg_two_div_mul_log_div_of_isOneLoopRGSolution`), which vanishes at `τ₀`. -/
theorem integratedCouplingLogScale_eq_neg_two_div_mul_log_div_of_isOneLoopRGSolution
    (hβ : β₀ ≠ 0) (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => a s / (4 * π))
    (h₀ : a τ₀ ≠ 0) :
    integratedCouplingLogScale a τ₀ τ = -(2 / β₀) * Real.log (a τ / a τ₀) := by
  -- the coupling ratio is positive, so the logarithmic primitive is defined, between `τ₀` and `τ`
  have hpos (t : ℝ) (ht : t ∈ uIcc τ₀ τ) : 0 < a t / a τ₀ :=
    div_pos_of_isOneLoopRGSolution ha isPreconnected_uIcc left_mem_uIcc ht h₀
  have hprim (t : ℝ) (ht : t ∈ uIcc τ₀ τ) :
      HasDerivWithinAt (fun t => -(2 / β₀) * Real.log (a t / a τ₀)) (a t / (2 * π))
        (uIcc τ₀ τ) t :=
    hasDerivWithinAt_neg_two_div_mul_log_div_of_isOneLoopRGSolution hβ ha ht (hpos t ht).ne'
  rw [integratedCouplingLogScale_def,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun t =>
      -(2 / β₀) * Real.log (a t / a τ₀)) (f' := fun t => a t / (2 * π))
      (fun t ht => (hprim t ht).continuousWithinAt)
      (fun t ht => ((hprim t (Ioo_subset_Icc_self ht)).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)).hasDerivWithinAt)
      ((continuousOn_of_isOneLoopRGSolution ha).div_const (2 * π)).intervalIntegrable,
    div_self h₀, Real.log_one]
  ring

/-- **The integrated one-loop coupling.** If `a₄ = a / (4π)` solves the one-loop
renormalisation-group equation `da₄/dτ = -β₀ a₄²` between `τ₀` and `τ`, with `β₀ ≠ 0`, then
`∫_{τ₀}^{τ} a / (2π) = (2/β₀) log (1 + β₀ a₄(τ₀) (τ - τ₀))`. For `a(τ₀) ≠ 0` this is the logarithm
of the coupling ratio; a coupling vanishing at `τ₀` vanishes between `τ₀` and `τ`, and both sides
are zero. -/
theorem integratedCouplingLogScale_eq_two_div_mul_log_of_isOneLoopRGSolution (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => a s / (4 * π)) :
    integratedCouplingLogScale a τ₀ τ =
      2 / β₀ * Real.log (1 + β₀ * (a τ₀ / (4 * π)) * (τ - τ₀)) := by
  rcases eq_or_ne (a τ₀) 0 with h₀ | h₀
  · -- the only solution vanishing at `τ₀` is the identically zero one
    have hzero : ∀ t ∈ uIcc τ₀ τ, a t = 0 := fun t ht => by
      have h := ha.eqOn_oneLoopA4LogScale isPreconnected_uIcc left_mem_uIcc ht
      simp only [h₀, zero_div, oneLoopA4LogScale_zero_reference] at h
      exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
    rw [integratedCouplingLogScale_def,
      intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by simp [hzero t ht]]
    simp [h₀]
  · rw [integratedCouplingLogScale_eq_neg_two_div_mul_log_div_of_isOneLoopRGSolution hβ ha h₀]
    -- `a(τ) / a(τ₀)` is the inverse of the one-loop denominator
    have hr : a τ / a τ₀ = (1 + β₀ * (a τ₀ / (4 * π)) * (τ - τ₀))⁻¹ := by
      have h := ha.div_eq_inv isPreconnected_uIcc left_mem_uIcc right_mem_uIcc
        (div_ne_zero h₀ (by positivity))
      rwa [div_div_div_cancel_right₀ (by positivity)] at h
    rw [hr, Real.log_inv]
    ring

/-- **The integrated one-loop coupling diverges at large scales.** If `a / (4π)` solves the one-loop
renormalisation-group equation with `β₀ > 0` at all log scales above `τ₀`, and `a(τ₀) ≠ 0`, then
`∫_{τ₀}^{τ} a / (2π) → ∞` as `τ → ∞`: the coupling tends to zero too slowly to be integrable. -/
theorem tendsto_integratedCouplingLogScale_atTop_of_isOneLoopRGSolution (hβ : 0 < β₀)
    (ha : IsOneLoopRGSolution β₀ (Ici τ₀) fun s => a s / (4 * π)) (h₀ : a τ₀ ≠ 0) :
    Tendsto (integratedCouplingLogScale a τ₀) atTop atTop := by
  have hsub {τ : ℝ} (hτ : τ₀ ≤ τ) : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => a s / (4 * π) :=
    isOneLoopRGSolution_iff.2 <|
      (isOneLoopRGSolution_iff.1 ha).mono (uIcc_of_le hτ ▸ Icc_subset_Ici_self)
  -- the coupling ratio tends to zero from above
  have hr : Tendsto (fun τ => a τ / a τ₀) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (ha.tendsto_atTop_zero hβ.ne').div_const (a τ₀ / (4 * π))
      rw [zero_div] at h
      exact h.congr fun τ => div_div_div_cancel_right₀ (by positivity) _ _
    · filter_upwards [eventually_ge_atTop τ₀] with τ hτ
      exact div_pos_of_isOneLoopRGSolution ha isPreconnected_Ici self_mem_Ici hτ h₀
  refine ((tendsto_log_nhdsGT_zero.comp hr).const_mul_atBot_of_neg
    (neg_lt_zero.2 (div_pos two_pos hβ))).congr' ?_
  filter_upwards [eventually_ge_atTop τ₀] with τ hτ
  exact (integratedCouplingLogScale_eq_neg_two_div_mul_log_div_of_isOneLoopRGSolution hβ.ne'
    (hsub hτ) h₀).symm

/-- **The evolution exponential at one loop is a power of the coupling ratio.** If `a / (4π)`
solves the one-loop renormalisation-group equation between `τ₀` and `τ`, with `β₀ ≠ 0` and
`a(τ₀) ≠ 0`, then for every complex `w`,
`exp ((∫_{τ₀}^{τ} a / (2π)) w) = (a(τ) / a(τ₀)) ^ (-(2/β₀) w)`, with the principal power of the
positive ratio. -/
theorem exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => a s / (4 * π)) (h₀ : a τ₀ ≠ 0) (w : ℂ) :
    Complex.exp (integratedCouplingLogScale a τ₀ τ * w) =
      ((a τ / a τ₀ : ℝ) : ℂ) ^ (-(2 / β₀) * w) := by
  have hpos := div_pos_of_isOneLoopRGSolution ha isPreconnected_uIcc left_mem_uIcc right_mem_uIcc h₀
  rw [integratedCouplingLogScale_eq_neg_two_div_mul_log_div_of_isOneLoopRGSolution hβ ha h₀,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne'),
    ← Complex.ofReal_log hpos.le]
  -- the two exponents agree
  congr 1
  push_cast
  ring

/-- **The evolution exponential at one loop is a real power of the coupling ratio** for a real
exponent: if `a / (4π)` solves the one-loop renormalisation-group equation between `τ₀` and `τ`,
with `β₀ ≠ 0` and `a(τ₀) ≠ 0`, then `exp (g ∫_{τ₀}^{τ} a / (2π)) = (a(τ) / a(τ₀)) ^ (-(2/β₀) g)`. -/
theorem exp_mul_integratedCouplingLogScale_of_isOneLoopRGSolution (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => a s / (4 * π)) (h₀ : a τ₀ ≠ 0) (g : ℝ) :
    Real.exp (g * integratedCouplingLogScale a τ₀ τ) = (a τ / a τ₀) ^ (-(2 / β₀) * g) := by
  have hpos : 0 < a τ / a τ₀ :=
    div_pos_of_isOneLoopRGSolution ha isPreconnected_uIcc left_mem_uIcc right_mem_uIcc h₀
  have h := exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution hβ ha h₀ (g : ℂ)
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_exp, Complex.ofReal_cpow hpos.le]
  push_cast at h ⊢
  rw [← h]
  congr 1
  ring

/-! ### The evolved moments -/

/-- **The one-loop power law for an unmixed channel.** If the off-diagonal entries of row `i` of
the anomalous-dimension matrix at `N` vanish (a non-singlet channel, for instance) and
`α_s / (4π)` solves the one-loop renormalisation-group equation between `τ₀` and `τ`, with
`β₀ ≠ 0` and `α_s(τ₀) ≠ 0`, then channel `i` of a moment-space solution evolves as the power
`F(τ) i = (α_s(τ) / α_s(τ₀)) ^ (-(2/β₀) γ_ii(N)) F(τ₀) i`. -/
theorem IsMomentSolution.apply_eq_cpow_mul_of_isOneLoopRGSolution {ι : Type} [Fintype ι]
    {S : DglapMomentSystem ι} {N : ℂ} {F : ℝ → ι → ℂ} (hF : IsMomentSolution S N F) {i : ι}
    (h : ∀ j, j ≠ i → S.gamma N i j = 0) (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => S.alphaSLogScale s / (4 * π))
    (h₀ : S.alphaSLogScale τ₀ ≠ 0) :
    F τ i = ((S.alphaSLogScale τ / S.alphaSLogScale τ₀ : ℝ) : ℂ) ^ (-(2 / β₀) * S.gamma N i i) *
      F τ₀ i := by
  rw [hF.apply_eq_exp_mul_of_gamma_row_apply_eq_zero_of_ne h τ₀ τ,
    exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution hβ ha h₀]

/-- **The one-loop power law for an unmixed channel with a real anomalous dimension.** If the
off-diagonal entries of row `i` of the anomalous-dimension matrix at `N` vanish, its diagonal
entry is a real number `g`, and `α_s / (4π)` solves the one-loop renormalisation-group equation
between `τ₀` and `τ`, with `β₀ ≠ 0` and `α_s(τ₀) ≠ 0`, then channel `i` of a moment-space solution
evolves as the real power `F(τ) i = (α_s(τ) / α_s(τ₀)) ^ (-(2/β₀) g) F(τ₀) i`. -/
theorem IsMomentSolution.apply_eq_rpow_mul_of_isOneLoopRGSolution {ι : Type} [Fintype ι]
    {S : DglapMomentSystem ι} {N : ℂ} {F : ℝ → ι → ℂ} (hF : IsMomentSolution S N F) {i : ι}
    (h : ∀ j, j ≠ i → S.gamma N i j = 0) {g : ℝ} (hγ : S.gamma N i i = g) (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => S.alphaSLogScale s / (4 * π))
    (h₀ : S.alphaSLogScale τ₀ ≠ 0) :
    F τ i = (((S.alphaSLogScale τ / S.alphaSLogScale τ₀) ^ (-(2 / β₀) * g) : ℝ) : ℂ) *
      F τ₀ i := by
  rw [hF.apply_eq_exp_mul_of_gamma_row_apply_eq_zero_of_ne h τ₀ τ, hγ,
    ← exp_mul_integratedCouplingLogScale_of_isOneLoopRGSolution hβ ha h₀, Complex.ofReal_exp,
    Complex.ofReal_mul, mul_comm (g : ℂ)]

/-- **The non-singlet momentum moment at one loop.** If channel `i` is unmixed at the index `N`
and its anomalous dimension there is the leading-order non-singlet momentum value
`γ_qq(2) = -(4/3) C_F`, and `α_s / (4π)` solves the one-loop renormalisation-group equation
between `τ₀` and `τ`, with `β₀ ≠ 0` and `α_s(τ₀) ≠ 0`, then its moment evolves as the real power
`F(τ) i = (α_s(τ) / α_s(τ₀)) ^ (8 C_F / (3 β₀)) F(τ₀) i`.

`γ_qq(2)` is the kernel's momentum moment in the literature's convention `∫ x ^ (N - 1) P`, so
for a moment-space system in the convention of `EpsilonEridani.Particles.Parton.PDF.mellinMoment`
the index is `N = momentumMomentIndex = 1`. -/
theorem IsMomentSolution.apply_eq_rpow_mul_of_gamma_eq_gammaQQ_two {ι : Type} [Fintype ι]
    {c : QCD.ColorFactors} {S : DglapMomentSystem ι} {N : ℂ} {F : ℝ → ι → ℂ}
    (hF : IsMomentSolution S N F) {i : ι} (h : ∀ j, j ≠ i → S.gamma N i j = 0)
    (hγ : S.gamma N i i = gammaQQ c 2) (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => S.alphaSLogScale s / (4 * π))
    (h₀ : S.alphaSLogScale τ₀ ≠ 0) :
    F τ i = (((S.alphaSLogScale τ / S.alphaSLogScale τ₀) ^ (8 * c.cF / (3 * β₀)) : ℝ) : ℂ) *
      F τ₀ i := by
  have hγ' : S.gamma N i i = ((-(4 / 3 * c.cF) : ℝ) : ℂ) := by
    rw [hγ, gammaQQ_two]
    push_cast
    ring
  rw [hF.apply_eq_rpow_mul_of_isOneLoopRGSolution h hγ' hβ ha h₀,
    show -(2 / β₀) * -(4 / 3 * c.cF) = 8 * c.cF / (3 * β₀) by ring]

/-- **The leading-order singlet evolution operator at one loop.** For a moment-space system whose
anomalous-dimension matrix at `N` is the singlet matrix `γ^S(N)`, off its degenerate locus, if
`α_s / (4π)` solves the one-loop renormalisation-group equation between `τ₀` and `τ`, with
`β₀ ≠ 0` and `α_s(τ₀) ≠ 0`, the evolution operator from `τ₀` to `τ` is
`(α_s(τ) / α_s(τ₀)) ^ (-(2/β₀) γ_+(N)) P_+(N) + (α_s(τ) / α_s(τ₀)) ^ (-(2/β₀) γ_-(N)) P_-(N)`. -/
theorem momentEvolution_eq_of_gamma_eq_gammaS_of_isOneLoopRGSolution (c : QCD.ColorFactors)
    {S : DglapMomentSystem (Fin 2)} {N : ℂ} (hS : S.gamma N = gammaS c N)
    (h : (gammaS c N).discr ≠ 0) (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => S.alphaSLogScale s / (4 * π))
    (h₀ : S.alphaSLogScale τ₀ ≠ 0) :
    momentEvolution S N τ₀ τ =
      ((S.alphaSLogScale τ / S.alphaSLogScale τ₀ : ℝ) : ℂ) ^ (-(2 / β₀) * gammaPlus c N) •
          singletProjPlus c N +
        ((S.alphaSLogScale τ / S.alphaSLogScale τ₀ : ℝ) : ℂ) ^ (-(2 / β₀) * gammaMinus c N) •
          singletProjMinus c N := by
  rw [momentEvolution_eq_of_gamma_eq_gammaS c hS h,
    exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution hβ ha h₀,
    exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution hβ ha h₀]

/-- **The leading-order singlet evolution operator at one loop, on the degenerate locus.** For a
moment-space system whose anomalous-dimension matrix at `N` is the singlet matrix `γ^S(N)`, where
the discriminant of `γ^S(N)` vanishes, if `α_s / (4π)` solves the one-loop renormalisation-group
equation between `τ₀` and `τ`, with `β₀ ≠ 0` and `α_s(τ₀) ≠ 0`, the evolution operator from `τ₀`
to `τ` is the Jordan-block form `r ^ (-(2/β₀) γ_+(N)) (1 + T (γ^S(N) - γ_+(N)))`, with
`r = α_s(τ) / α_s(τ₀)` and `T = -(2/β₀) log r` the integrated coupling. -/
theorem momentEvolution_eq_of_gamma_eq_gammaS_of_discr_eq_zero_of_isOneLoopRGSolution
    (c : QCD.ColorFactors) {S : DglapMomentSystem (Fin 2)} {N : ℂ} (hS : S.gamma N = gammaS c N)
    (h : (gammaS c N).discr = 0) (hβ : β₀ ≠ 0)
    (ha : IsOneLoopRGSolution β₀ (uIcc τ₀ τ) fun s => S.alphaSLogScale s / (4 * π))
    (h₀ : S.alphaSLogScale τ₀ ≠ 0) :
    momentEvolution S N τ₀ τ =
      ((S.alphaSLogScale τ / S.alphaSLogScale τ₀ : ℝ) : ℂ) ^ (-(2 / β₀) * gammaPlus c N) •
        (1 + ((-(2 / β₀) * Real.log (S.alphaSLogScale τ / S.alphaSLogScale τ₀) : ℝ) : ℂ) •
          (gammaS c N - Matrix.scalar (Fin 2) (gammaPlus c N))) := by
  rw [momentEvolution_eq_of_gamma_eq_gammaS_of_discr_eq_zero c hS h,
    exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution hβ ha h₀,
    integratedCouplingLogScale_eq_neg_two_div_mul_log_div_of_isOneLoopRGSolution hβ ha h₀]

end Evolution
end Factorization
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.Helicity.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.PowerLaw
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Leading-order evolution of the first moments of the helicity densities

At the first moment the leading-order polarised singlet anomalous-dimension matrix is
`Δγ^S(1) = !![0, 0; (3/2) C_F, β₀ / 2]` (`deltaGammaS_one`). Its quark row vanishes and it is
lower triangular, so the moment-space evolution of the pair `(ΔΣ, Δg)` of first moments of the
quark helicity singlet and the gluon helicity is explicit.

* The first moment `ΔΣ` of the quark helicity singlet is independent of the scale, for every
  running coupling.
* With `T = ∫_{τ₀}^{τ} α_s / (2π)` the integrated coupling and `E = exp (T β₀ / 2)`, the gluon
  first moment evolves as `Δg(τ) = E Δg(τ₀) + (3 C_F / β₀) (E - 1) ΔΣ`, provided `β₀ ≠ 0`.
* At one loop `E = α_s(τ₀) / α_s(τ)`, so `Δg` grows like `1 / α_s`, logarithmically in the scale,
  and the combination `α_s (Δg + (3 C_F / β₀) ΔΣ)` is independent of the scale.

The last two statements concern the gluon helicity `ΔG` of the nucleon spin decomposition: they are
the leading-order input for the statement that `α_s ΔG` tends to a constant as `α_s → 0`, so that
`ΔG` grows logarithmically rather than settling to a finite fraction of the nucleon spin. The limit
itself is not stated here.

The statements are about a moment-space system whose anomalous-dimension matrix at its index `N`
is `Δγ^S(1)`. In the convention of `EpsilonEridani.Particles.Parton.PDF.mellinMoment` the first
moment `∫ Δf dx` sits at `N = valenceMomentIndex`, and the literature's index `1` is the argument
of `deltaGammaS`.

## Main statements

* `IsMomentSolution.apply_zero_eq_of_gamma_eq_deltaGammaS_one`: the first moment of `ΔΣ` is
  conserved.
* `momentEvolution_eq_of_gamma_eq_deltaGammaS_one`: the evolution operator at the first moment.
* `IsMomentSolution.apply_one_eq_of_gamma_eq_deltaGammaS_one`: the closed form of `Δg`.
* `IsMomentSolution.alphaSLogScale_mul_add_eq_of_gamma_eq_deltaGammaS_one_of_isOneLoopRGSolution`:
  at one loop, `α_s (Δg + (3 C_F / β₀) ΔΣ)` is independent of the scale.

## References

* G. Altarelli and G. G. Ross, *The anomalous gluon contribution to polarized leptoproduction*,
  Phys. Lett. B 212 (1988) 391.
* M. Glück, E. Reya, M. Stratmann and W. Vogelsang, *Next-to-leading order radiative parton model
  analysis of polarized deep inelastic lepton-nucleon scattering*, Phys. Rev. D 53 (1996) 4775,
  arXiv:hep-ph/9508347.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Matrix Set Real

variable {c : QCD.ColorFactors} {S : DglapMomentSystem (Fin 2)} {N : ℂ} {F : ℝ → Fin 2 → ℂ}

/-- `Δγ^S(1)` is annihilated by `X (X - β₀ / 2)`, its characteristic polynomial. -/
private theorem deltaGammaS_one_sub_mul_sub_eq_zero (c : QCD.ColorFactors) :
    (deltaGammaS c 1 - scalar (Fin 2) ((QCD.beta0 c : ℂ) / 2)) *
      (deltaGammaS c 1 - scalar (Fin 2) 0) = 0 := by
  rw [deltaGammaS_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Conservation of the first moment of the quark helicity singlet.** For a moment-space system
whose anomalous-dimension matrix at `N` is the leading-order polarised singlet matrix at the first
moment, `Δγ^S(1)`, the `ΔΣ` component of every solution is independent of the scale: the quark row
of `Δγ^S(1)` vanishes. -/
theorem IsMomentSolution.apply_zero_eq_of_gamma_eq_deltaGammaS_one (hF : IsMomentSolution S N F)
    (hS : S.gamma N = deltaGammaS c 1) (τ₀ τ : ℝ) : F τ 0 = F τ₀ 0 := by
  have hrow : ∀ j, j ≠ 0 → S.gamma N 0 j = 0 := by
    intro j hj
    obtain rfl : j = 1 := by omega
    simp [hS]
  rw [hF.apply_eq_exp_mul_of_gamma_row_apply_eq_zero_of_ne hrow τ₀ τ, hS, deltaGammaS_zero_zero,
    gammaQQ_one, mul_zero, Complex.exp_zero, one_mul]

/-- **The leading-order evolution operator at the first moment.** For a moment-space system whose
anomalous-dimension matrix at `N` is `Δγ^S(1)`, with `β₀ ≠ 0`, the evolution operator from `τ₀`
to `τ` is `!![1, 0; (3 C_F / β₀) (E - 1), E]`, with `E = exp (T β₀ / 2)` and
`T = ∫_{τ₀}^{τ} α_s / (2π)` the integrated coupling. -/
theorem momentEvolution_eq_of_gamma_eq_deltaGammaS_one (hS : S.gamma N = deltaGammaS c 1)
    (hβ : QCD.beta0 c ≠ 0) (τ₀ τ : ℝ) :
    momentEvolution S N τ₀ τ =
      !![1, 0;
        3 * c.cF / QCD.beta0 c *
          (Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * (QCD.beta0 c / 2)) - 1),
        Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * (QCD.beta0 c / 2))] := by
  have hβ' : (QCD.beta0 c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ
  have hab : (QCD.beta0 c : ℂ) / 2 ≠ 0 := div_ne_zero hβ' two_ne_zero
  rw [momentEvolution_def, hS, Matrix.exp_smul_eq_of_sub_mul_sub_eq_zero hab
    (deltaGammaS_one_sub_mul_sub_eq_zero c), ← Complex.exp_eq_exp_ℂ, mul_zero,
    Complex.exp_zero, one_smul, deltaGammaS_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hβ]
  -- only the gluon-from-quark entry is left
  ring

/-- **The gluon first moment at leading order.** For a moment-space system whose
anomalous-dimension matrix at `N` is `Δγ^S(1)`, with `β₀ ≠ 0`, the `Δg` component of a solution
evolves as `Δg(τ) = E Δg(τ₀) + (3 C_F / β₀) (E - 1) ΔΣ(τ₀)`, with `E = exp (T β₀ / 2)` and
`T = ∫_{τ₀}^{τ} α_s / (2π)` the integrated coupling. -/
theorem IsMomentSolution.apply_one_eq_of_gamma_eq_deltaGammaS_one (hF : IsMomentSolution S N F)
    (hS : S.gamma N = deltaGammaS c 1) (hβ : QCD.beta0 c ≠ 0) (τ₀ τ : ℝ) :
    F τ 1 =
      Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * (QCD.beta0 c / 2)) *
          F τ₀ 1 +
        3 * c.cF / QCD.beta0 c *
          (Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * (QCD.beta0 c / 2)) -
            1) * F τ₀ 0 := by
  rw [hF.eq_momentEvolution_mulVec τ₀ τ, momentEvolution_eq_of_gamma_eq_deltaGammaS_one hS hβ,
    mulVec_fin_two]
  simp only [cons_val_one, cons_val_zero, of_apply, cons_val', empty_val',
    cons_val_fin_one]
  ring

/-- **The scale-independent combination at one loop.** For a moment-space system whose
anomalous-dimension matrix at `N` is `Δγ^S(1)`, if `α_s / (4π)` solves the one-loop
renormalisation-group equation with the same `β₀ ≠ 0` between `τ₀` and `τ`, and
`α_s(τ₀) ≠ 0`, then `α_s (Δg + (3 C_F / β₀) ΔΣ)` takes the same value at `τ₀` and at `τ`. -/
theorem
    IsMomentSolution.alphaSLogScale_mul_add_eq_of_gamma_eq_deltaGammaS_one_of_isOneLoopRGSolution
    (hF : IsMomentSolution S N F) (hS : S.gamma N = deltaGammaS c 1) (hβ : QCD.beta0 c ≠ 0)
    {τ₀ τ : ℝ}
    (ha : IsOneLoopRGSolution (QCD.beta0 c) (uIcc τ₀ τ) fun s => S.alphaSLogScale s / (4 * π))
    (h₀ : S.alphaSLogScale τ₀ ≠ 0) :
    S.alphaSLogScale τ * (F τ 1 + 3 * c.cF / QCD.beta0 c * F τ 0) =
      S.alphaSLogScale τ₀ * (F τ₀ 1 + 3 * c.cF / QCD.beta0 c * F τ₀ 0) := by
  have hβ' : (QCD.beta0 c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ
  have hpos := div_pos_of_isOneLoopRGSolution ha isPreconnected_uIcc left_mem_uIcc right_mem_uIcc h₀
  have hτ : S.alphaSLogScale τ ≠ 0 := fun h => by simp [h] at hpos
  -- at one loop the growth factor `exp (T β₀ / 2)` is the inverse coupling ratio
  have hE : Complex.exp (integratedCouplingLogScale S.alphaSLogScale τ₀ τ * (QCD.beta0 c / 2)) =
      S.alphaSLogScale τ₀ / S.alphaSLogScale τ := by
    rw [exp_integratedCouplingLogScale_mul_of_isOneLoopRGSolution hβ ha h₀,
      show -(2 / (QCD.beta0 c : ℂ)) * (QCD.beta0 c / 2) = -1 by field_simp, Complex.cpow_neg_one]
    push_cast
    rw [inv_div]
  rw [hF.apply_one_eq_of_gamma_eq_deltaGammaS_one hS hβ τ₀ τ,
    hF.apply_zero_eq_of_gamma_eq_deltaGammaS_one hS τ₀ τ, hE]
  have hτ' : (S.alphaSLogScale τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  field_simp
  ring

end Evolution
end Factorization
end QFT
end EpsilonEridani

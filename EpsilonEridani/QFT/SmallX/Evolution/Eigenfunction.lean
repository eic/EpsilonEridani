/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.CharacteristicFunction
public import EpsilonEridani.QFT.SmallX.Evolution.DipoleKernel
import EpsilonEridani.Mathematics.MeasureTheory.Integral.RieszPotential.Composition
import EpsilonEridani.Mathematics.SpecialFunctions.Exp.Limits
import EpsilonEridani.Mathematics.SpecialFunctions.Gamma.Digamma.Extensions
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Powers of the dipole size are eigenfunctions of the BFKL operator

For `0 < γ < 1` the power `(‖x - y‖²) ^ γ` of the dipole size is an eigenfunction of the
leading-order BFKL operator at fixed coupling,

```
(αbar / (2 π)) ∫ d²z ‖x - y‖² / (‖x - z‖² ‖z - y‖²)
    ((‖x - z‖²) ^ γ + (‖z - y‖²) ^ γ - (‖x - y‖²) ^ γ) = αbar χ(γ) (‖x - y‖²) ^ γ,
```

with `χ(γ) = 2 ψ(1) - ψ(γ) - ψ(1 - γ)` the BFKL characteristic function (`SmallX.bfklChi`). These
are the eigenfunctions of the forward, azimuthally symmetric sector: they do not depend on the
impact parameter or on the orientation of the dipole. The amplitude `(‖x - y‖²) ^ γ` therefore
evolves with rapidity by the factor `exp (αbar χ(γ) Y)`. For `αbar > 0` this is growth, slowest at
`γ = 1/2`, where the rate is the hard Pomeron intercept `4 αbar log 2` (`SmallX.bfklChi_one_half`).

The power amplitudes are unbounded in the dipole size, so they are not elements of the dipole space
`SmallX.dipoleSpace` and the eigenvalue equation is an identity between functions of the two
endpoints. For the same reason the convergence of the integral is proved here separately, rather
than taken from `SmallX.integrable_dipoleKernel_mul_bfklBracket`, which is about bounded amplitudes.

The real and virtual terms of the integral diverge separately at `z = x` and `z = y`. They are
evaluated with the kernel raised to the power `1 - ε`, by the composition formula for Riesz kernels
(`EpsilonEridani.integral_norm_sub_rpow_mul_norm_sub_rpow`). Each is then a ratio of Gamma functions
with a simple pole at `ε = 0`; the poles cancel, and the finite remainder is `χ(γ)`.

## Main definitions

- `SmallX.powerAmplitude`: the amplitude `(‖x - y‖²) ^ γ`.

## Main results

- `SmallX.integrable_dipoleKernel_mul_bfklBracket_powerAmplitude`: the BFKL integral of a power
  amplitude converges for `0 < γ < 1`.
- `SmallX.bfklOperator_powerAmplitude`: the eigenvalue equation.
- `SmallX.hasDerivAt_exp_smul_powerAmplitude`: the solution of the BFKL equation that starts from a
  power amplitude.

## References

- E. A. Kuraev, L. N. Lipatov and V. S. Fadin, *Sov. Phys. JETP* **45** (1977) 199.
- L. N. Lipatov, *Sov. Phys. JETP* **63** (1986) 904.
- A. H. Mueller, *Nucl. Phys.* **B415** (1994) 373.
- Yu. V. Kovchegov and E. Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 3 and 4.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Filter MeasureTheory Metric Real Set
open scoped Topology

/-! ### Power amplitudes -/

/-- The **power amplitude** `(‖x - y‖²) ^ γ` of the dipole size. -/
def powerAmplitude (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖x - y‖ ^ 2) ^ γ

variable {γ : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}

lemma powerAmplitude_def (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    powerAmplitude γ x y = (‖x - y‖ ^ 2) ^ γ := (rfl)

/-- The power amplitude as a power of the dipole size itself. -/
theorem powerAmplitude_eq_norm_rpow (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    powerAmplitude γ x y = ‖x - y‖ ^ (2 * γ) := by
  rw [powerAmplitude_def, ← rpow_natCast, ← rpow_mul (norm_nonneg _), Nat.cast_ofNat]

/-- For `γ ≠ 0` the value of the power amplitude at coincident endpoints is `0`. For `γ < 0` this is
only the convention `0 ^ γ = 0`: the amplitude diverges as the dipole size tends to zero. -/
@[simp]
theorem powerAmplitude_self (hγ : γ ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    powerAmplitude γ x x = 0 := by
  simp [powerAmplitude_def, zero_rpow hγ]

/-- The power amplitude is symmetric under exchange of the endpoints. -/
theorem powerAmplitude_comm (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    powerAmplitude γ x y = powerAmplitude γ y x := by
  rw [powerAmplitude_def, powerAmplitude_def, norm_sub_rev]

/-- The power amplitude is non-negative. -/
theorem powerAmplitude_nonneg (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ powerAmplitude γ x y := by
  rw [powerAmplitude_def]
  positivity

private lemma measurable_bfklBracket_powerAmplitude (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable (bfklBracket (powerAmplitude γ) x y) := by
  simp only [funext (bfklBracket_def _ x y), powerAmplitude_def]
  fun_prop

/-! ### The regularised integral -/

/-- The Gamma-function factor of the planar Riesz composition formula. -/
private def planarFactor (a b : ℝ) : ℝ :=
  Gamma a * Gamma b * Gamma (1 - a - b) / (Gamma (1 - a) * Gamma (1 - b) * Gamma (a + b))

private lemma planarFactor_comm (a b : ℝ) : planarFactor a b = planarFactor b a := by
  rw [planarFactor, planarFactor, sub_right_comm, add_comm a b]
  ring

private lemma integrable_planar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (hxy : x ≠ y) :
    Integrable fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - z‖ ^ (2 * a - 2) * ‖z - y‖ ^ (2 * b - 2) := by
  simpa using integrable_norm_sub_rpow_mul_norm_sub_rpow ha hb (by simpa using hab) hxy

private lemma integral_planar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (hxy : x ≠ y) :
    ∫ z : EuclideanSpace ℝ (Fin 2), ‖x - z‖ ^ (2 * a - 2) * ‖z - y‖ ^ (2 * b - 2) =
      π * planarFactor a b * ‖x - y‖ ^ (2 * (a + b) - 2) := by
  simpa [planarFactor] using
    integral_norm_sub_rpow_mul_norm_sub_rpow ha hb (by simpa using hab) hxy

/-- Off the endpoints, the BFKL integrand with the kernel raised to the power `1 - ε` is a
combination of three products of Riesz kernels. -/
private lemma regularised_eq {ε : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) :
    dipoleKernel x y z ^ (1 - ε) * bfklBracket (powerAmplitude γ) x y z =
      ‖x - y‖ ^ (2 - 2 * ε) *
        (‖x - z‖ ^ (2 * (γ + ε) - 2) * ‖z - y‖ ^ (2 * ε - 2) +
          ‖x - z‖ ^ (2 * ε - 2) * ‖z - y‖ ^ (2 * (γ + ε) - 2) -
            ‖x - y‖ ^ (2 * γ) * (‖x - z‖ ^ (2 * ε - 2) * ‖z - y‖ ^ (2 * ε - 2))) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hp : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx.symm)
  have hq : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  have hker : dipoleKernel x y z ^ (1 - ε) =
      ‖x - y‖ ^ (2 - 2 * ε) * (‖x - z‖ ^ (2 * ε - 2) * ‖z - y‖ ^ (2 * ε - 2)) := by
    have hsq {t : ℝ} (ht : 0 < t) : (t ^ 2) ^ (1 - ε) = t ^ (2 - 2 * ε) := by
      rw [← rpow_natCast, ← rpow_mul ht.le]
      congr 1
      push_cast
      ring
    have hneg : 2 * ε - 2 = -(2 - 2 * ε) := by ring
    rw [dipoleKernel_def, div_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity), hsq hr, hsq hp, hsq hq, hneg, rpow_neg hp.le,
      rpow_neg hq.le, div_eq_mul_inv, mul_inv]
  have hadd {t : ℝ} (ht : 0 < t) : t ^ (2 * (γ + ε) - 2) = t ^ (2 * γ) * t ^ (2 * ε - 2) := by
    rw [← rpow_add ht]
    congr 1
    ring
  rw [hker, bfklBracket_def, powerAmplitude_eq_norm_rpow, powerAmplitude_eq_norm_rpow,
    powerAmplitude_eq_norm_rpow, hadd hp, hadd hq]
  ring

/-- The regularised BFKL integrand is integrable. -/
private lemma integrable_regularised {ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγε : γ + 2 * ε < 1)
    (hxy : x ≠ y) :
    Integrable fun z ↦ dipoleKernel x y z ^ (1 - ε) * bfklBracket (powerAmplitude γ) x y z := by
  refine Integrable.congr (((integrable_planar (a := γ + ε) (b := ε) (by linarith) hε
    (by linarith) hxy).add (integrable_planar (a := ε) (b := γ + ε) hε (by linarith)
    (by linarith) hxy)).sub ((integrable_planar hε hε (by linarith) hxy).const_mul
      (‖x - y‖ ^ (2 * γ))) |>.const_mul (‖x - y‖ ^ (2 - 2 * ε))) ?_
  filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume y] with z hzx hzy
  rw [regularised_eq hxy hzx hzy]
  rfl

/-- The regularised BFKL integral in terms of Gamma functions. -/
private lemma integral_regularised {ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγε : γ + 2 * ε < 1)
    (hxy : x ≠ y) :
    ∫ z, dipoleKernel x y z ^ (1 - ε) * bfklBracket (powerAmplitude γ) x y z =
      π * ‖x - y‖ ^ (2 * γ + 2 * ε) * (2 * planarFactor (γ + ε) ε - planarFactor ε ε) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h₁ := integrable_planar (a := γ + ε) (b := ε) (by linarith) hε (by linarith) hxy
  have h₂ := integrable_planar (a := ε) (b := γ + ε) hε (by linarith) (by linarith) hxy
  have h₃ := integrable_planar hε hε (by linarith) hxy
  have hae : ∀ᵐ z, dipoleKernel x y z ^ (1 - ε) * bfklBracket (powerAmplitude γ) x y z =
      ‖x - y‖ ^ (2 - 2 * ε) *
        (‖x - z‖ ^ (2 * (γ + ε) - 2) * ‖z - y‖ ^ (2 * ε - 2) +
          ‖x - z‖ ^ (2 * ε - 2) * ‖z - y‖ ^ (2 * (γ + ε) - 2) -
            ‖x - y‖ ^ (2 * γ) * (‖x - z‖ ^ (2 * ε - 2) * ‖z - y‖ ^ (2 * ε - 2))) := by
    filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume y] with z hzx hzy
    exact regularised_eq hxy hzx hzy
  have h₁₂ : Integrable fun z ↦ ‖x - z‖ ^ (2 * (γ + ε) - 2) * ‖z - y‖ ^ (2 * ε - 2) +
      ‖x - z‖ ^ (2 * ε - 2) * ‖z - y‖ ^ (2 * (γ + ε) - 2) := h₁.add h₂
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub h₁₂ (h₃.const_mul _), integral_add h₁ h₂, integral_const_mul,
    integral_planar (by linarith) hε (by linarith) hxy,
    integral_planar hε (by linarith) (by linarith) hxy, integral_planar hε hε (by linarith) hxy,
    planarFactor_comm ε (γ + ε)]
  have e₁ : ‖x - y‖ ^ (2 * γ + 2 * ε) =
      ‖x - y‖ ^ (2 - 2 * ε) * ‖x - y‖ ^ (2 * (γ + ε + ε) - 2) := by
    rw [← rpow_add hr]
    congr 1
    ring
  have e₂ : ‖x - y‖ ^ (2 * (γ + ε + ε) - 2) =
      ‖x - y‖ ^ (2 * γ) * ‖x - y‖ ^ (2 * (ε + ε) - 2) := by
    rw [← rpow_add hr]
    congr 1
    ring
  rw [e₁, add_comm ε (γ + ε), e₂]
  ring

/-! ### Removing the regulator -/

/-- The derivative at `ε = 0` of `log Γ` along a line, the form in which it enters the exponents of
`two_mul_planarFactor_sub`. -/
private lemma hasDerivAt_log_Gamma_line {c : ℝ} (hc : 0 < c) (m : ℝ) :
    HasDerivAt (fun ε ↦ log (Gamma (c + m * ε))) (m * digamma c) 0 := by
  have hl : HasDerivAt (fun ε : ℝ ↦ c + m * ε) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul m).const_add c
  simpa using hasDerivAt_log_Gamma_comp hl (by simpa using ne_neg_natCast_of_pos hc)

/-- The regularised eigenvalue without its poles in `ε`: `ε` times the real factor and `ε / 2` times
the virtual factor are exponentials of combinations of `log Γ` that vanish at `ε = 0`. -/
private lemma two_mul_planarFactor_sub {ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγε : γ + 2 * ε < 1) :
    2 * planarFactor (γ + ε) ε - planarFactor ε ε =
      2 * ((exp (log (Gamma (1 + 1 * ε)) + log (Gamma (γ + 1 * ε)) +
        log (Gamma (1 - γ + -2 * ε)) - log (Gamma (1 + -1 * ε)) - log (Gamma (1 - γ + -1 * ε)) -
        log (Gamma (γ + 2 * ε))) - 1) / ε) -
      2 * ((exp (2 * log (Gamma (1 + 1 * ε)) + log (Gamma (1 + -2 * ε)) -
        2 * log (Gamma (1 + -1 * ε)) - log (Gamma (1 + 2 * ε))) - 1) / ε) := by
  have g₁ : Gamma ε = Gamma (1 + 1 * ε) / ε := by
    rw [one_mul, add_comm, Gamma_add_one hε.ne', mul_div_cancel_left₀ _ hε.ne']
  have g₂ : Gamma (ε + ε) = Gamma (1 + 2 * ε) / (2 * ε) := by
    rw [add_comm 1, Gamma_add_one (by positivity), mul_div_cancel_left₀ _ (by positivity), two_mul]
  -- The other arguments of `Γ`, written as `c + m * ε`.
  have a₁ : γ + ε + ε = γ + 2 * ε := by ring
  have a₂ : 1 - (γ + ε) - ε = 1 - γ + -2 * ε := by ring
  have a₃ : 1 - (γ + ε) = 1 - γ + -1 * ε := by ring
  have a₄ : 1 - ε - ε = 1 + -2 * ε := by ring
  have a₅ : 1 - ε = 1 + -1 * ε := by ring
  have a₆ : γ + ε = γ + 1 * ε := by ring
  rw [planarFactor, planarFactor, g₁, g₂, a₁, a₂, a₃, a₄, a₅, a₆]
  have p₁ : 0 < Gamma (1 + 1 * ε) := Gamma_pos_of_pos (by linarith)
  have p₂ : 0 < Gamma (γ + 1 * ε) := Gamma_pos_of_pos (by linarith)
  have p₃ : 0 < Gamma (1 - γ + -2 * ε) := Gamma_pos_of_pos (by linarith)
  have p₄ : 0 < Gamma (1 + -1 * ε) := Gamma_pos_of_pos (by linarith)
  have p₅ : 0 < Gamma (1 - γ + -1 * ε) := Gamma_pos_of_pos (by linarith)
  have p₆ : 0 < Gamma (γ + 2 * ε) := Gamma_pos_of_pos (by linarith)
  have p₇ : 0 < Gamma (1 + -2 * ε) := Gamma_pos_of_pos (by linarith)
  have p₈ : 0 < Gamma (1 + 2 * ε) := Gamma_pos_of_pos (by linarith)
  -- From here on only the positivity of the eight values of `Γ` matters.
  generalize Gamma (1 + 1 * ε) = G₁ at *
  generalize Gamma (γ + 1 * ε) = G₂ at *
  generalize Gamma (1 - γ + -2 * ε) = G₃ at *
  generalize Gamma (1 + -1 * ε) = G₄ at *
  generalize Gamma (1 - γ + -1 * ε) = G₅ at *
  generalize Gamma (γ + 2 * ε) = G₆ at *
  generalize Gamma (1 + -2 * ε) = G₇ at *
  generalize Gamma (1 + 2 * ε) = G₈ at *
  simp only [exp_add, exp_sub, two_mul (log _), exp_log, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈]
  field_simp
  ring

/-- **The cancellation of the poles in the regulator.** The real-emission factor and the virtual
factor each diverge like `2 / ε`; their difference tends to `2 χ(γ)`. -/
private lemma tendsto_planarFactor (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε ↦ 2 * planarFactor (γ + ε) ε - planarFactor ε ε) (𝓝[>] 0)
      (𝓝 (2 * bfklChi γ)) := by
  have hγ₁ : 0 < 1 - γ := sub_pos.2 hγ.2
  -- The derivatives at `ε = 0` of the two exponents in `two_mul_planarFactor_sub`.
  have hL := ((((hasDerivAt_log_Gamma_line one_pos 1).fun_add
    (hasDerivAt_log_Gamma_line hγ.1 1)).fun_add (hasDerivAt_log_Gamma_line hγ₁ (-2))).fun_sub
    (hasDerivAt_log_Gamma_line one_pos (-1))).fun_sub
    (hasDerivAt_log_Gamma_line hγ₁ (-1)) |>.fun_sub (hasDerivAt_log_Gamma_line hγ.1 2)
  have hM := (((hasDerivAt_log_Gamma_line one_pos 1).const_mul 2).fun_add
    (hasDerivAt_log_Gamma_line one_pos (-2))).fun_sub
    ((hasDerivAt_log_Gamma_line one_pos (-1)).const_mul 2) |>.fun_sub
    (hasDerivAt_log_Gamma_line one_pos 2)
  have h := (((tendsto_exp_comp_sub_one_div hL (by simp)).const_mul 2).sub
    ((tendsto_exp_comp_sub_one_div hM (by simp)).const_mul 2)).mono_left (nhdsGT_le_nhdsNE 0)
  simp only [zero_add] at h
  have hlim : 2 * bfklChi γ = 2 * (1 * digamma 1 + 1 * digamma γ + -2 * digamma (1 - γ) -
      -1 * digamma 1 - -1 * digamma (1 - γ) - 2 * digamma γ) -
      2 * (2 * (1 * digamma 1) + -2 * digamma 1 - 2 * (-1 * digamma 1) - 2 * digamma 1) := by
    rw [bfklChi_def]
    ring
  rw [hlim]
  refine h.congr' ?_
  have hhalf : 0 < (1 - γ) / 2 := half_pos hγ₁
  filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
  exact (two_mul_planarFactor_sub hγ.1 hε.1 (by linarith [hε.2])).symm

/-! ### Convergence of the BFKL integral -/

/-- The bracket of a power amplitude vanishes at the quark like a power of the distance. -/
private lemma abs_bfklBracket_powerAmplitude_le (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ ball x (‖x - y‖ / 2)) :
    |bfklBracket (powerAmplitude γ) x y z| ≤
      ((‖x - y‖ / 2) ^ γ + (5 / 2 * ‖x - y‖) ^ γ) * ‖x - z‖ ^ γ := by
  rw [mem_ball, dist_comm, dist_eq_norm] at hz
  have h₁ : |‖z - y‖ - ‖x - y‖| ≤ ‖x - z‖ := by
    simpa [norm_sub_rev z x] using abs_norm_sub_norm_le (z - y) (x - y)
  have h₂ : |‖z - y‖ ^ 2 - ‖x - y‖ ^ 2| ≤ 5 / 2 * ‖x - y‖ * ‖x - z‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    have := (abs_le.1 h₁).2
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by positivity)
  have h₃ : |(‖z - y‖ ^ 2) ^ γ - (‖x - y‖ ^ 2) ^ γ| ≤ (5 / 2 * ‖x - y‖) ^ γ * ‖x - z‖ ^ γ := by
    rw [← mul_rpow (by positivity) (norm_nonneg _)]
    exact (abs_rpow_sub_rpow_le (by positivity) (by positivity) hγ₀.le hγ₁).trans
      (rpow_le_rpow (abs_nonneg _) h₂ hγ₀.le)
  have h₄ : (‖x - z‖ ^ 2) ^ γ ≤ (‖x - y‖ / 2) ^ γ * ‖x - z‖ ^ γ := by
    rw [← mul_rpow (by positivity) (norm_nonneg _), sq]
    gcongr
  rw [bfklBracket_def, powerAmplitude_def, powerAmplitude_def, powerAmplitude_def, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity), add_mul]
  exact add_le_add h₄ h₃

/-- Away from the two endpoints the BFKL integrand of a power amplitude is integrable: there the
kernel is bounded, so it is dominated by a multiple of its power `1 - ε` with `ε = (1 - γ) / 4`. -/
private lemma integrableOn_compl_union_ball_powerAmplitude (hγ : γ ∈ Ioo (0 : ℝ) 1) (hxy : x ≠ y)
    {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z ↦ dipoleKernel x y z * bfklBracket (powerAmplitude γ) x y z)
      (ball x δ ∪ ball y δ)ᶜ := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set ε := (1 - γ) / 4 with hε
  have hε₀ : 0 < ε := by linarith [hγ.2]
  obtain ⟨B, hB⟩ : ∃ B, B = ‖x - y‖ ^ 2 / (δ ^ 2 * δ ^ 2) := ⟨_, rfl⟩
  have hB₀ : 0 < B := by rw [hB]; positivity
  refine ((integrable_regularised hγ.1 hε₀ (by linarith [hγ.2]) hxy).norm.const_mul
    (B ^ ε)).integrableOn.mono' ((measurable_dipoleKernel x y).mul
      (measurable_bfklBracket_powerAmplitude γ x y)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.union measurableSet_ball).compl] with z hz
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hz
  obtain ⟨hzx, hzy⟩ := hz
  rw [norm_sub_rev] at hzx
  have hk : 0 < dipoleKernel x y z := by
    rw [dipoleKernel_def]
    have := hδ.trans_le hzx
    have := hδ.trans_le hzy
    positivity
  have hkB : dipoleKernel x y z ≤ B := by
    rw [dipoleKernel_def, hB]
    gcongr
  have hsplit : dipoleKernel x y z ≤ B ^ ε * dipoleKernel x y z ^ (1 - ε) := by
    calc dipoleKernel x y z = dipoleKernel x y z ^ ε * dipoleKernel x y z ^ (1 - ε) := by
          rw [← rpow_add hk, add_sub_cancel, rpow_one]
      _ ≤ _ := by gcongr
  rw [norm_mul, norm_mul, norm_of_nonneg hk.le, norm_of_nonneg (rpow_nonneg hk.le (1 - ε)),
    ← mul_assoc]
  gcongr

/-- **Convergence of the BFKL integral on powers of the dipole size.** For `0 < γ < 1` the BFKL
integrand of the unbounded amplitude `(‖x - y‖²) ^ γ` is integrable over the transverse plane. The
condition `0 < γ` makes the bracket vanish at the two endpoints, and `γ < 1` makes the integrand
decay fast enough at large emission distance. -/
theorem integrable_dipoleKernel_mul_bfklBracket_powerAmplitude (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun z ↦ dipoleKernel x y z * bfklBracket (powerAmplitude γ) x y z := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- Near an endpoint, stated so that it applies at the quark and, by symmetry, at the antiquark.
  have hnear {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
      IntegrableOn (fun z ↦ dipoleKernel u v z * bfklBracket (powerAmplitude γ) u v z)
        (ball u (‖u - v‖ / 2)) :=
    integrableOn_dipoleKernel_mul_ball (half_lt_self (norm_pos_iff.2 (sub_ne_zero.2 huv)))
      (measurable_bfklBracket_powerAmplitude γ u v).aestronglyMeasurable (by positivity) hγ.1
      fun z hz ↦ abs_bfklBracket_powerAmplitude_le hγ.1 hγ.2.le hz
  have hy := hnear hxy.symm
  simp only [dipoleKernel_comm y x, bfklBracket_comm (powerAmplitude_comm γ) y x,
    norm_sub_rev y x] at hy
  rw [← integrableOn_univ, ← union_compl_self (ball x (‖x - y‖ / 2) ∪ ball y (‖x - y‖ / 2))]
  exact ((hnear hxy).union hy).union (integrableOn_compl_union_ball_powerAmplitude hγ hxy
    (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))))

/-- The regularised BFKL integrals converge to the BFKL integral as the regulator is removed. -/
private lemma tendsto_integral_regularised (hγ : γ ∈ Ioo (0 : ℝ) 1) (hxy : x ≠ y) :
    Tendsto (fun ε : ℝ ↦ ∫ z, dipoleKernel x y z ^ (1 - ε) * bfklBracket (powerAmplitude γ) x y z)
      (𝓝[>] 0) (𝓝 (∫ z, dipoleKernel x y z * bfklBracket (powerAmplitude γ) x y z)) := by
  have hm := measurable_bfklBracket_powerAmplitude γ x y
  set ε₀ := (1 - γ) / 4 with hε₀
  have hpos : 0 < ε₀ := by linarith [hγ.2]
  -- For `0 < ε ≤ ε₀`, `k ^ (1 - ε) ≤ k ^ (1 - ε₀) + k`.
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖dipoleKernel x y z ^ (1 - ε₀) * bfklBracket (powerAmplitude γ) x y z‖ +
      ‖dipoleKernel x y z * bfklBracket (powerAmplitude γ) x y z‖)
    (.of_forall fun ε ↦ (((measurable_dipoleKernel x y).pow_const _).mul hm).aestronglyMeasurable)
    ?_ ((integrable_regularised hγ.1 hpos (by linarith [hγ.2]) hxy).norm.add
      (integrable_dipoleKernel_mul_bfklBracket_powerAmplitude hγ x y).norm) (ae_of_all _ fun z ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    refine ae_of_all _ fun z ↦ ?_
    have hε₁ : ε₀ < 1 := by linarith [hγ.1]
    have hk := dipoleKernel_nonneg x y z
    rw [norm_mul, norm_mul, norm_mul, ← add_mul, norm_of_nonneg hk,
      norm_of_nonneg (rpow_nonneg hk (1 - ε)), norm_of_nonneg (rpow_nonneg hk (1 - ε₀))]
    gcongr
    rcases hk.eq_or_lt with h | h
    · have hne : 1 - ε ≠ 0 := by linarith [hε.2]
      have hne₀ : 1 - ε₀ ≠ 0 := by linarith
      simp [← h, zero_rpow hne, zero_rpow hne₀]
    · simpa using rpow_le_rpow_add_rpow_of_mem_Icc h (p := 1 - ε) (p₁ := 1 - ε₀) (p₂ := 1)
        ⟨by linarith [hε.2], by linarith [hε.1]⟩
  · refine Tendsto.mul_const _ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have h : ContinuousAt (fun ε : ℝ ↦ dipoleKernel x y z ^ (1 - ε)) 0 :=
      (continuousAt_const_rpow' (by norm_num)).comp (f := fun ε : ℝ ↦ 1 - ε) (by fun_prop)
    simpa using h.tendsto

/-! ### The eigenvalue equation -/

/-- **The BFKL eigenvalue equation.** For `γ` in the fundamental strip `0 < γ < 1`, the power
`(‖x - y‖²) ^ γ` of the dipole size is an eigenfunction of the leading-order BFKL operator, with
eigenvalue `αbar χ(γ)`. -/
theorem bfklOperator_powerAmplitude (αbar : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    bfklOperator αbar (powerAmplitude γ) = (αbar * bfklChi γ) • powerAmplitude γ := by
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · simp [powerAmplitude_self hγ.1.ne']
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hrpow : Tendsto (fun ε : ℝ ↦ ‖x - y‖ ^ (2 * γ + 2 * ε)) (𝓝[>] 0)
      (𝓝 (‖x - y‖ ^ (2 * γ))) := by
    have h : Continuous fun ε : ℝ ↦ ‖x - y‖ ^ (2 * γ + 2 * ε) :=
      (continuous_const_rpow hr.ne').comp (by fun_prop)
    exact (h.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hint : ∫ z, dipoleKernel x y z * bfklBracket (powerAmplitude γ) x y z =
      π * ‖x - y‖ ^ (2 * γ) * (2 * bfklChi γ) := by
    refine tendsto_nhds_unique (tendsto_integral_regularised hγ hxy)
      (((hrpow.const_mul π).mul (tendsto_planarFactor hγ)).congr' ?_)
    have hhalf : 0 < (1 - γ) / 2 := half_pos (sub_pos.2 hγ.2)
    filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
    exact (integral_regularised hγ.1 hε.1 (by linarith [hε.2]) hxy).symm
  rw [bfklOperator_def, hint, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    powerAmplitude_eq_norm_rpow]
  field_simp

/-- **BFKL evolution of a single eigenfunction.** For `0 < γ < 1`, the amplitude
`exp (αbar χ(γ) Y) (‖x - y‖²) ^ γ` solves the leading-order BFKL equation `∂N/∂Y = K N` at every
rapidity `Y` and every pair of endpoints. -/
theorem hasDerivAt_exp_smul_powerAmplitude (αbar : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (Y : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun Y ↦ (exp (αbar * bfklChi γ * Y) • powerAmplitude γ) x y)
      (bfklOperator αbar (exp (αbar * bfklChi γ * Y) • powerAmplitude γ) x y) Y := by
  rw [bfklOperator_smul, bfklOperator_powerAmplitude αbar hγ]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := (((hasDerivAt_id Y).const_mul (αbar * bfklChi γ)).exp).mul_const (powerAmplitude γ x y)
  simpa [mul_assoc] using h

end SmallX
end QFT
end EpsilonEridani

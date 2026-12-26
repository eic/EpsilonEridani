/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import EpsilonEridani.Mathematics.Calculus.IntegralRpow

/-!
# The leading-order transversity splitting kernel

The leading-order kernel `δ_T P_qq` that evolves the transversity density `δ_T q = q↑ - q↓` of a
transversely polarised hadron, written in the normal form
`r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)` of `EpsilonEridani.QFT.Factorization.Evolution.KernelForm`
and normalised to the coupling `α_s / (2π)`:

  `δ_T P_qq(z) = C_F [2 [1/(1-z)]₊ - 2 + (3/2) δ(1-z)]`.

In the literature it is written `C_F [2z [1/(1-z)]₊ + (3/2) δ(1-z)]` (`pairing_deltaTPqq`), and
the normal form of that expression is `deltaTPqq` and nothing else
(`forall_pairing_eq_deltaTPqq_iff`). It has the plus and delta coefficients of the unpolarised
`P_qq` and differs from it in its regular part only, by `-C_F (1 - z)`
(`pairing_deltaTPqq_eq_pairing_pqq_sub`).

Transversity is chiral-odd, and there is no gluon transversity density at leading twist, so at
leading order a quark transversity density evolves as a non-singlet, with the single kernel
`δ_T P_qq` and no mixing with the gluon. The absence of the gluon density is a statement about the
twist-two operators and is not proved here.

Its moments are `δ_T γ_qq(N) = C_F [3/2 - 2 S₁(N)]` at natural `N ≥ 1` (`moment_deltaTPqq`), so
`δ_T γ_qq(N) = γ_qq(N) - C_F / (N (N + 1))` at every real `N > 0`
(`moment_deltaTPqq_eq_moment_pqq_sub`). At `N = 1` the first moment is
`δ_T γ_qq(1) = -C_F / 2` (`moment_deltaTPqq_one`). Unlike the quark-number moment
`M[P_qq](1) = 0` it does not vanish, so the first moment of a transversity density, the tensor
charge, is not conserved by evolution: it decreases as the scale increases. With the one-loop
running coupling in `α_s / (4π)` normalisation it scales as `α_s^(C_F / β₀)`, which for `SU(3)`
and `n_f = 3` is the familiar `α_s^(4/27)`.

## Main definitions

* `deltaTPqq`: the leading-order transversity kernel, for given colour factors.

## Main results

* `intervalIntegrable_deltaTPqq_regular_mul`, `locallyIntegrable_deltaTPqq_regular`: the constant
  regular part `-2 C_F` is integrable against every function integrable on `[0, 1]`, and locally
  integrable on the whole line.
* `pairing_deltaTPqq`: `δ_T P_qq` is `C_F [2z [1/(1-z)]₊ + (3/2) δ(1-z)]`.
* `forall_pairing_eq_deltaTPqq_iff`: up to the almost-everywhere class of its regular part,
  `δ_T P_qq` is the only kernel in normal form with a locally integrable regular part that acts as
  `C_F [2z [1/(1-z)]₊ + (3/2) δ(1-z)]` on test functions.
* `pairing_deltaTPqq_eq_pairing_pqq_sub`: `δ_T P_qq = P_qq - C_F (1 - z)` as distributions.
* `integral_deltaTPqq_regular_mul_pow`, `moment_deltaTPqq`: the natural moments, in terms of the
  harmonic numbers `S₁(N) = H_N`.
* `moment_deltaTPqq_eq_moment_pqq_sub`: the moments at real `N > 0`, relative to those of `P_qq`.
* `moment_deltaTPqq_one`: the first moment `-C_F / 2`.

## References

* X. Artru and M. Mekhfi, *Transversely polarized parton densities, their evolution and their
  measurement*, Z. Phys. C 45 (1990) 669.
* V. Barone, A. Drago and P. G. Ratcliffe, *Transverse polarisation of quarks in hadrons*,
  Phys. Rep. 359 (2002) 1.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory QCD TopologicalSpace
open scoped Distributions

variable (c : ColorFactors)

/-- The leading-order transversity kernel `δ_T P_qq(z) = C_F [2 [1/(1-z)]₊ - 2 + (3/2) δ(1-z)]`.
-/
noncomputable def deltaTPqq : KernelForm :=
  ⟨fun _ => -2 * c.cF, 2 * c.cF, 3 / 2 * c.cF⟩

@[simp]
theorem deltaTPqq_regular : (deltaTPqq c).regular = fun _ => -2 * c.cF :=
  (rfl)

/-- The coefficient of `[1/(1-z)]₊` in `δ_T P_qq` is `2 C_F`, as in `P_qq` (`pqq_plusCoeff`). -/
@[simp]
theorem deltaTPqq_plusCoeff : (deltaTPqq c).plusCoeff = 2 * c.cF :=
  (rfl)

/-- The coefficient of `δ(1-z)` in `δ_T P_qq` is `(3/2) C_F`, as in `P_qq` (`pqq_deltaCoeff`). -/
@[simp]
theorem deltaTPqq_deltaCoeff : (deltaTPqq c).deltaCoeff = 3 / 2 * c.cF :=
  (rfl)

/-! ### Integrability of the regular part -/

/-- The regular part `-2 C_F` of `δ_T P_qq` is constant, so it is integrable against every
function integrable on `[0, 1]`. -/
theorem intervalIntegrable_deltaTPqq_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (deltaTPqq c).regular z * φ z) volume 0 1 := by
  simpa only [deltaTPqq_regular] using hφ.const_mul (-2 * c.cF)

/-- The regular part `-2 C_F` of `δ_T P_qq` is constant, hence locally integrable on the whole
real line. -/
theorem locallyIntegrable_deltaTPqq_regular : LocallyIntegrable (deltaTPqq c).regular := by
  rw [deltaTPqq_regular]
  exact locallyIntegrable_const _

/-! ### The unregularised form -/

/-- **`δ_T P_qq` is `C_F [2z [1/(1-z)]₊ + (3/2) δ(1-z)]`.** The normal form of `δ_T P_qq` pairs
with a test function `φ` as `C_F (2 ⟨[1/(1-z)]₊, z φ⟩ + (3/2) φ 1)`, for every `φ` whose pairing
with `[1/(1-z)]₊` converges. -/
theorem pairing_deltaTPqq {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1) :
    (deltaTPqq c).pairing φ = c.cF * (2 * plusOneMinus (fun z => z * φ z) + 3 / 2 * φ 1) := by
  simp only [plusOneMinus_id_mul hφ₁, KernelForm.pairing_def, deltaTPqq_regular,
    deltaTPqq_plusCoeff, deltaTPqq_deltaCoeff, intervalIntegral.integral_const_mul]
  ring

/-- **The normal form of `C_F [2z [1/(1-z)]₊ + (3/2) δ(1-z)]` is `δ_T P_qq`.** A kernel in normal
form whose regular part is locally integrable on `(0, 1]` acts on the test functions on `(0, ∞)` as
`C_F [2z [1/(1-z)]₊ + (3/2) δ(1-z)]` if and only if its regular part is `-2 C_F` almost everywhere
on `(0, 1]`, its coefficient of `[1/(1-z)]₊` is `2 C_F` and its coefficient of `δ(1 - z)` is
`(3/2) C_F`. -/
theorem forall_pairing_eq_deltaTPqq_iff {Q : KernelForm}
    (hQ : LocallyIntegrableOn Q.regular (Set.Ioc 0 1)) :
    (∀ φ : 𝓓((⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ),
        Q.pairing φ = c.cF * (2 * plusOneMinus (fun z => z * φ z) + 3 / 2 * φ 1)) ↔
      Q.regular =ᵐ[volume.restrict (Set.Ioc 0 1)] (fun _ => -2 * c.cF) ∧
        Q.plusCoeff = 2 * c.cF ∧ Q.deltaCoeff = 3 / 2 * c.cF := by
  have hφ : ∀ φ : 𝓓((⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ),
      c.cF * (2 * plusOneMinus (fun z => z * φ z) + 3 / 2 * φ 1) = (deltaTPqq c).pairing φ :=
    fun φ => (pairing_deltaTPqq c (intervalIntegrable_plusOneMinus_integrand_of_contDiffOn
      φ.contDiff.contDiffOn (by simp))).symm
  simp only [hφ]
  rw [KernelForm.forall_pairing_eq_iff hQ
      ((locallyIntegrable_deltaTPqq_regular c).locallyIntegrableOn _),
    deltaTPqq_regular, deltaTPqq_plusCoeff, deltaTPqq_deltaCoeff]

/-- **`δ_T P_qq = P_qq - C_F (1 - z)`.** The transversity kernel differs from the unpolarised
`P_qq` only in its regular part: for every `φ` integrable on `[0, 1]`,
`⟨δ_T P_qq, φ⟩ = ⟨P_qq, φ⟩ - C_F ∫₀¹ (1 - z) φ z dz`. -/
theorem pairing_deltaTPqq_eq_pairing_pqq_sub {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    (deltaTPqq c).pairing φ = (pqq c).pairing φ - c.cF * ∫ z in (0 : ℝ)..1, (1 - z) * φ z := by
  have hreg : (∫ z in (0 : ℝ)..1, (pqq c).regular z * φ z) -
      ∫ z in (0 : ℝ)..1, (deltaTPqq c).regular z * φ z =
      c.cF * ∫ z in (0 : ℝ)..1, (1 - z) * φ z := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_pqq_regular_mul c hφ)
      (intervalIntegrable_deltaTPqq_regular_mul c hφ), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [pqq_regular, deltaTPqq_regular]
    ring
  simp only [KernelForm.pairing_def, deltaTPqq_plusCoeff, deltaTPqq_deltaCoeff, pqq_plusCoeff,
    pqq_deltaCoeff]
  linear_combination -hreg

/-! ### Moments -/

/-- The natural moments of the regular part `-2 C_F` of `δ_T P_qq`:
`∫₀¹ -2 C_F z ^ n dz = -2 C_F / (n + 1)`. -/
theorem integral_deltaTPqq_regular_mul_pow (n : ℕ) :
    ∫ z in (0 : ℝ)..1, (deltaTPqq c).regular z * z ^ n = -2 * c.cF * ((n : ℝ) + 1)⁻¹ := by
  rw [deltaTPqq_regular, intervalIntegral.integral_const_mul, integral_pow]
  simp

/-- The transversity moment `δ_T γ_qq(N) = C_F [3/2 - 2 S₁(N)]`, for `N ≥ 1`. -/
theorem moment_deltaTPqq {N : ℕ} (hN : N ≠ 0) :
    (deltaTPqq c).moment N = c.cF * (3 / 2 - 2 * harmonic N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [Nat.succ_eq_add_one, Nat.cast_add_one, KernelForm.moment_natCast_add_one,
    KernelForm.pairing_pow, integral_deltaTPqq_regular_mul_pow]
  simp only [deltaTPqq_plusCoeff, deltaTPqq_deltaCoeff, harmonic_succ]
  push_cast
  field_simp
  ring

/-- **The transversity moments relative to the unpolarised ones.**
`δ_T γ_qq(N) = γ_qq(N) - C_F / (N (N + 1))` at every real `N > 0`: the difference is the moment of
the regular part `-C_F (1 - z)` by which the two kernels differ. -/
theorem moment_deltaTPqq_eq_moment_pqq_sub {N : ℝ} (hN : 0 < N) :
    (deltaTPqq c).moment N = (pqq c).moment N - c.cF / (N * (N + 1)) := by
  have hint : ∫ z in (0 : ℝ)..1, (1 - z) * z ^ (N - 1) =
      1 / (N - 1 + 1) + -1 / (N - 1 + 2) + 0 / (N - 1 + 3) + 0 / (N - 1 + 4) :=
    (intervalIntegral.integral_congr fun z _ => by ring).trans
      (integral_cubic_mul_rpow _ _ _ _ (by linarith : (-1 : ℝ) < N - 1))
  have h1 : N + 1 ≠ 0 := by intro h; linarith
  have hpow : IntervalIntegrable (fun z : ℝ => z ^ (N - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [KernelForm.moment_def, KernelForm.moment_def, pairing_deltaTPqq_eq_pairing_pqq_sub c hpow,
    hint, show N - 1 + 1 = N by ring, show N - 1 + 2 = N + 1 by ring]
  field_simp
  ring

/-- **The tensor charge is not conserved.** The first moment of the transversity kernel is
`δ_T γ_qq(1) = -C_F / 2`, whereas the quark-number moment of `P_qq` vanishes
(`moment_pqq_one`). -/
@[simp]
theorem moment_deltaTPqq_one : (deltaTPqq c).moment 1 = -(c.cF / 2) := by
  rw [show (deltaTPqq c).moment 1 = (deltaTPqq c).moment ((1 : ℕ) : ℝ) by norm_num,
    moment_deltaTPqq c one_ne_zero, harmonic_one]
  push_cast
  ring

end Evolution
end Factorization
end QFT
end EpsilonEridani

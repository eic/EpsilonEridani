/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import EpsilonEridani.Mathematics.Calculus.IntegralRpow

/-!
# The leading-order helicity splitting kernels

The leading-order kernels `ΔP_ab` that evolve the helicity densities `Δf = f₊ - f₋` of a
longitudinally polarised hadron. They are written in the normal form
`r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)` of `EpsilonEridani.QFT.Factorization.Evolution.KernelForm`,
normalised to the coupling `α_s / (2π)`, and `ΔP_ab` is the kernel for finding parton `a` inside
parton `b`, as for the unpolarised kernels of `Evolution/Kernel/LeadingOrder.lean`:

* `ΔP_gq(z) = C_F (2 - z)`;
* `ΔP_qg(z) = T_F (2z - 1)` per flavour, and `2 n_f` times this in the singlet sector;
* `ΔP_gg(z) = 2 C_A [[1/(1-z)]₊ - 2z + 1] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`.

The helicity quark-to-quark kernel is the unpolarised one, `ΔP_qq = P_qq`: the massless
quark-gluon vertex conserves the quark helicity, so a quark never flips its helicity by emitting a
gluon and the helicity difference of the `q → q` splitting is its sum. Its normal form is
therefore `pqq`, and its moments and the vanishing `Δγ_qq(1) = M[P_qq](1) = 0` are `moment_pqq`
and `moment_pqq_one`. Like `ΔP_qq`, `ΔP_gg` has the plus and delta coefficients of its
unpolarised counterpart `P_gg`: the soft gluon singularity and the virtual corrections do not see
the helicity. The two kernels differ in their regular parts only.

The moments `Δγ_ab(N) = M[ΔP_ab](N)` are computed in closed form: at every real `N > 0` for the
three kernels without a plus part, and at natural `N ≥ 1` for `ΔP_gg`, whose moment involves the
harmonic numbers. None of the regular parts is singular at `z = 0`, so unlike `γ_gq` and `γ_gg`
the helicity moments have no pole at `N = 1`. There they give the first moments
`Δγ_gq(1) = (3/2) C_F`, `Δγ_qg(1) = 0` and `Δγ_gg(1) = β₀ / 2`. Together with `Δγ_qq(1) = 0`,
the vanishing of `Δγ_qg(1)` says that the quark row of the leading-order polarised singlet matrix
vanishes at `N = 1`. This is why, at this order, the first moment of the quark helicity singlet
`ΔΣ` neither evolves on its own nor receives a contribution from the gluon helicity `Δg`.

At the supersymmetric point `C_F = C_A = 2 n_f T_F` the helicity kernels satisfy the same relation
as the unpolarised ones,

  `ΔP_qq + ΔP_gq = 2 n_f ΔP_qg + ΔP_gg`,

as distributions on the momentum-fraction interval and hence for the moments at every real
`N > 0`. It is a consistency check at the supersymmetric point only: it constrains the kernels
along that line of colour factors, so it does not see an error proportional to `C_A - C_F` or to
`C_A - 2 n_f T_F`.

## Main definitions

* `deltaPgq`, `deltaPqg`, `deltaPgg`: the leading-order helicity kernels, for given colour factors.
* `deltaPqgSinglet`: the singlet-normalised helicity quark-in-gluon kernel `2 n_f ΔP_qg`.

## Main results

* `deltaPgg_deltaCoeff_eq_beta0_div_two`: the delta coefficient of `ΔP_gg` is `β₀ / 2`.
* `intervalIntegrable_deltaPgq_regular_mul`, `intervalIntegrable_deltaPqgSinglet_regular_mul`,
  `intervalIntegrable_deltaPgg_regular_mul`: the regular parts of `ΔP_gq`, `2 n_f ΔP_qg` and
  `ΔP_gg` are integrable against every function integrable on `[0, 1]`.
* `locallyIntegrable_deltaPgq_regular`, `locallyIntegrable_deltaPqgSinglet_regular`,
  `locallyIntegrable_deltaPgg_regular`: these regular parts are locally integrable on the whole
  line.
* `moment_deltaPgq`, `moment_deltaPqg`, `moment_deltaPqgSinglet`: the moments in closed form at
  every real `N > 0`, as rational functions of `N`.
* `integral_deltaPgg_regular_mul_pow`, `moment_deltaPgg`: the natural moments of `ΔP_gg`, in terms
  of the harmonic numbers `S₁(N) = H_N`.
* `moment_deltaPgq_one`, `moment_deltaPqg_one`, `moment_deltaPqgSinglet_one`,
  `moment_deltaPgg_one`: the first moments.
* `pairing_pqq_add_deltaPgq_eq_deltaPqgSinglet_add_deltaPgg_of_isSupersymmetric`: the
  supersymmetric relation of the helicity kernels, as distributions.
* the supersymmetric relation of the helicity moments, at every real `N > 0`:
  `moment_pqq_add_moment_deltaPgq_eq_moment_deltaPqgSinglet_add_moment_deltaPgg_of_isSupersymmetric`

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298, for the helicity kernels.
* B. Lampe and E. Reya, *Spin physics and polarized structure functions*, Phys. Rep. 332 (2000) 1,
  for the moments.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory QCD

variable (c : ColorFactors)

/-! ### The helicity kernels -/

/-- The leading-order helicity gluon-in-quark kernel `ΔP_gq(z) = C_F (2 - z)`. It has no plus or
delta part, and unlike `P_gq` it is not singular at `z = 0`. -/
noncomputable def deltaPgq : KernelForm :=
  ⟨fun z => c.cF * (2 - z), 0, 0⟩

/-- The leading-order helicity quark-in-gluon kernel per flavour, `ΔP_qg(z) = T_F (2z - 1)`. -/
noncomputable def deltaPqg : KernelForm :=
  ⟨fun z => c.tF * (2 * z - 1), 0, 0⟩

/-- The singlet-normalised helicity quark-in-gluon kernel `2 n_f ΔP_qg`: a gluon splits into each
of the `n_f` active quark flavours and their antiquarks. -/
noncomputable def deltaPqgSinglet : KernelForm :=
  (2 * c.nF) • deltaPqg c

/-- The leading-order helicity gluon-to-gluon kernel
`ΔP_gg(z) = 2 C_A [[1/(1-z)]₊ - 2z + 1] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`. Its plus and
delta coefficients are those of `P_gg`; its regular part `2 C_A (1 - 2z)` is not singular at
`z = 0`, unlike that of `P_gg`. -/
noncomputable def deltaPgg : KernelForm :=
  ⟨fun z => 2 * c.cA * (1 - 2 * z), 2 * c.cA, 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF⟩

@[simp]
theorem deltaPgq_regular : (deltaPgq c).regular = fun z => c.cF * (2 - z) :=
  (rfl)

@[simp]
theorem deltaPgq_plusCoeff : (deltaPgq c).plusCoeff = 0 :=
  (rfl)

@[simp]
theorem deltaPgq_deltaCoeff : (deltaPgq c).deltaCoeff = 0 :=
  (rfl)

@[simp]
theorem deltaPqg_regular : (deltaPqg c).regular = fun z => c.tF * (2 * z - 1) :=
  (rfl)

@[simp]
theorem deltaPqg_plusCoeff : (deltaPqg c).plusCoeff = 0 :=
  (rfl)

@[simp]
theorem deltaPqg_deltaCoeff : (deltaPqg c).deltaCoeff = 0 :=
  (rfl)

/-- The singlet-normalised `ΔP_qg` is `2 n_f` times the per-flavour one. -/
theorem deltaPqgSinglet_def : deltaPqgSinglet c = (2 * c.nF) • deltaPqg c :=
  (rfl)

/-- The regular part of the singlet-normalised `ΔP_qg` is `2 n_f T_F (2z - 1)`. -/
@[simp]
theorem deltaPqgSinglet_regular :
    (deltaPqgSinglet c).regular = fun z => 2 * c.nF * c.tF * (2 * z - 1) := by
  funext z
  simp only [deltaPqgSinglet_def, KernelForm.smul_regular, deltaPqg_regular]
  ring

@[simp]
theorem deltaPqgSinglet_plusCoeff : (deltaPqgSinglet c).plusCoeff = 0 := by
  simp [deltaPqgSinglet_def]

@[simp]
theorem deltaPqgSinglet_deltaCoeff : (deltaPqgSinglet c).deltaCoeff = 0 := by
  simp [deltaPqgSinglet_def]

@[simp]
theorem deltaPgg_regular : (deltaPgg c).regular = fun z => 2 * c.cA * (1 - 2 * z) :=
  (rfl)

/-- The coefficient of `[1/(1-z)]₊` in `ΔP_gg` is `2 C_A`, as in `P_gg` (`pgg_plusCoeff`). -/
@[simp]
theorem deltaPgg_plusCoeff : (deltaPgg c).plusCoeff = 2 * c.cA :=
  (rfl)

/-- The coefficient of `δ(1-z)` in `ΔP_gg` is `(11/6) C_A - (2/3) n_f T_F`, as in `P_gg`
(`pgg_deltaCoeff`). -/
@[simp]
theorem deltaPgg_deltaCoeff : (deltaPgg c).deltaCoeff = 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF :=
  (rfl)

/-- The coefficient of `δ(1-z)` in `ΔP_gg` is half the one-loop beta-function coefficient,
`β₀ / 2 = (11/6) C_A - (2/3) n_f T_F`, as for `P_gg` (`pgg_deltaCoeff_eq_beta0_div_two`). -/
theorem deltaPgg_deltaCoeff_eq_beta0_div_two : (deltaPgg c).deltaCoeff = beta0 c / 2 := by
  rw [deltaPgg_deltaCoeff, beta0]
  ring

/-! ### Integrability of the regular parts -/

/-- The regular part `C_F (2 - z)` of `ΔP_gq` is continuous, hence bounded on `[0, 1]`, so it is
integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_deltaPgq_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (deltaPgq c).regular z * φ z) volume 0 1 := by
  simpa only [deltaPgq_regular] using
    hφ.continuousOn_mul (g := fun z => c.cF * (2 - z)) (by fun_prop)

/-- The regular part `2 n_f T_F (2z - 1)` of `2 n_f ΔP_qg` is continuous, hence bounded on
`[0, 1]`, so it is integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_deltaPqgSinglet_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (deltaPqgSinglet c).regular z * φ z) volume 0 1 := by
  simpa only [deltaPqgSinglet_regular] using
    hφ.continuousOn_mul (g := fun z => 2 * c.nF * c.tF * (2 * z - 1)) (by fun_prop)

/-- The regular part `2 C_A (1 - 2z)` of `ΔP_gg` is continuous, hence bounded on `[0, 1]`, so it
is integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_deltaPgg_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (deltaPgg c).regular z * φ z) volume 0 1 := by
  simpa only [deltaPgg_regular] using
    hφ.continuousOn_mul (g := fun z => 2 * c.cA * (1 - 2 * z)) (by fun_prop)

/-- The regular part `C_F (2 - z)` of `ΔP_gq` is continuous, hence locally integrable on the
whole real line. -/
theorem locallyIntegrable_deltaPgq_regular : LocallyIntegrable (deltaPgq c).regular := by
  rw [deltaPgq_regular]
  exact (by fun_prop : Continuous fun z : ℝ => c.cF * (2 - z)).locallyIntegrable

/-- The regular part `2 n_f T_F (2z - 1)` of `2 n_f ΔP_qg` is continuous, hence locally integrable
on the whole real line. -/
theorem locallyIntegrable_deltaPqgSinglet_regular :
    LocallyIntegrable (deltaPqgSinglet c).regular := by
  rw [deltaPqgSinglet_regular]
  exact (by fun_prop : Continuous fun z : ℝ => 2 * c.nF * c.tF * (2 * z - 1)).locallyIntegrable

/-- The regular part `2 C_A (1 - 2z)` of `ΔP_gg` is continuous, hence locally integrable on the
whole real line. -/
theorem locallyIntegrable_deltaPgg_regular : LocallyIntegrable (deltaPgg c).regular := by
  rw [deltaPgg_regular]
  exact (by fun_prop : Continuous fun z : ℝ => 2 * c.cA * (1 - 2 * z)).locallyIntegrable

/-! ### Moments in closed form -/

/-- The helicity gluon-in-quark moment `Δγ_gq(N) = C_F (N + 2) / (N (N + 1))`, at every real
`N > 0`. -/
theorem moment_deltaPgq {N : ℝ} (hN : 0 < N) :
    (deltaPgq c).moment N = c.cF * (N + 2) / (N * (N + 1)) := by
  have hint : ∫ z in (0 : ℝ)..1, c.cF * (2 - z) * z ^ (N - 1) =
      2 * c.cF / (N - 1 + 1) + -c.cF / (N - 1 + 2) + 0 / (N - 1 + 3) + 0 / (N - 1 + 4) :=
    (intervalIntegral.integral_congr fun z _ => by ring).trans
      (integral_cubic_mul_rpow _ _ _ _ (by linarith : (-1 : ℝ) < N - 1))
  have h1 : N + 1 ≠ 0 := by intro h; linarith
  rw [KernelForm.moment_def, KernelForm.pairing_def]
  simp only [deltaPgq_regular, hint, deltaPgq_plusCoeff, deltaPgq_deltaCoeff, zero_mul, add_zero]
  rw [show N - 1 + 1 = N by ring, show N - 1 + 2 = N + 1 by ring]
  field_simp
  ring

/-- The per-flavour helicity quark-in-gluon moment `Δγ_qg(N) = T_F (N - 1) / (N (N + 1))`, at
every real `N > 0`. -/
theorem moment_deltaPqg {N : ℝ} (hN : 0 < N) :
    (deltaPqg c).moment N = c.tF * (N - 1) / (N * (N + 1)) := by
  have hint : ∫ z in (0 : ℝ)..1, c.tF * (2 * z - 1) * z ^ (N - 1) =
      -c.tF / (N - 1 + 1) + 2 * c.tF / (N - 1 + 2) + 0 / (N - 1 + 3) + 0 / (N - 1 + 4) :=
    (intervalIntegral.integral_congr fun z _ => by ring).trans
      (integral_cubic_mul_rpow _ _ _ _ (by linarith : (-1 : ℝ) < N - 1))
  have h1 : N + 1 ≠ 0 := by intro h; linarith
  rw [KernelForm.moment_def, KernelForm.pairing_def]
  simp only [deltaPqg_regular, hint, deltaPqg_plusCoeff, deltaPqg_deltaCoeff, zero_mul, add_zero]
  rw [show N - 1 + 1 = N by ring, show N - 1 + 2 = N + 1 by ring]
  field_simp
  ring

/-- The singlet helicity quark-in-gluon moment
`2 n_f Δγ_qg(N) = 2 n_f T_F (N - 1) / (N (N + 1))`, at every real `N > 0`. -/
theorem moment_deltaPqgSinglet {N : ℝ} (hN : 0 < N) :
    (deltaPqgSinglet c).moment N = 2 * c.nF * c.tF * (N - 1) / (N * (N + 1)) := by
  rw [deltaPqgSinglet_def, KernelForm.moment_smul, moment_deltaPqg c hN]
  ring

/-- The natural moments of the regular part `2 C_A (1 - 2z)` of `ΔP_gg`:
`∫₀¹ 2 C_A (1 - 2z) z ^ n dz = 2 C_A (1/(n + 1) - 2/(n + 2))`. -/
theorem integral_deltaPgg_regular_mul_pow (n : ℕ) :
    ∫ z in (0 : ℝ)..1, (deltaPgg c).regular z * z ^ n =
      2 * c.cA * (((n : ℝ) + 1)⁻¹ - 2 * ((n : ℝ) + 2)⁻¹) := by
  have hint : ∫ z in (0 : ℝ)..1, 2 * c.cA * (1 - 2 * z) * z ^ n =
      2 * c.cA / (n + 1) + -(4 * c.cA) / (n + 2) + 0 / (n + 3) + 0 / (n + 4) :=
    (intervalIntegral.integral_congr fun z _ => by simp only [Real.rpow_natCast]; ring).trans
      (integral_cubic_mul_rpow _ _ _ _ (neg_one_lt_zero.trans_le n.cast_nonneg))
  rw [deltaPgg_regular, hint]
  ring

/-- The helicity gluon-to-gluon moment
`Δγ_gg(N) = 2 C_A [-S₁(N) + 2/(N (N + 1))] + (11/6) C_A - (2/3) n_f T_F`, for `N ≥ 1`. -/
theorem moment_deltaPgg {N : ℕ} (hN : N ≠ 0) :
    (deltaPgg c).moment N =
      2 * c.cA * (-harmonic N + 2 / (N * (N + 1))) + 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [Nat.succ_eq_add_one, Nat.cast_add_one, KernelForm.moment_natCast_add_one,
    KernelForm.pairing_pow, integral_deltaPgg_regular_mul_pow]
  simp only [deltaPgg_plusCoeff, deltaPgg_deltaCoeff, harmonic_succ]
  push_cast
  field_simp
  ring

/-! ### First moments -/

/-- The first moment of the helicity gluon-in-quark kernel, `Δγ_gq(1) = (3/2) C_F`. -/
@[simp]
theorem moment_deltaPgq_one : (deltaPgq c).moment 1 = 3 / 2 * c.cF := by
  rw [moment_deltaPgq c one_pos]
  ring

/-- The first moment of the per-flavour helicity quark-in-gluon kernel vanishes,
`Δγ_qg(1) = 0`: `∫₀¹ (2z - 1) dz = 0`. -/
@[simp]
theorem moment_deltaPqg_one : (deltaPqg c).moment 1 = 0 := by
  rw [moment_deltaPqg c one_pos]
  ring

/-- The first moment of the singlet helicity quark-in-gluon kernel vanishes,
`2 n_f Δγ_qg(1) = 0`. Together with `Δγ_qq(1) = 0` (`moment_pqq_one`) this is the vanishing of
the quark row of the leading-order polarised singlet matrix at `N = 1`. -/
@[simp]
theorem moment_deltaPqgSinglet_one : (deltaPqgSinglet c).moment 1 = 0 := by
  rw [deltaPqgSinglet_def, KernelForm.moment_smul, moment_deltaPqg_one, mul_zero]

/-- The first moment of the helicity gluon-to-gluon kernel is half the one-loop beta-function
coefficient, `Δγ_gg(1) = β₀ / 2`: the `C_A` terms of the regular and plus parts cancel, leaving
the delta coefficient. -/
@[simp]
theorem moment_deltaPgg_one : (deltaPgg c).moment 1 = beta0 c / 2 := by
  rw [show (deltaPgg c).moment 1 = (deltaPgg c).moment (((0 : ℕ) : ℝ) + 1) by norm_num,
    KernelForm.moment_natCast_add_one, KernelForm.pairing_pow, integral_deltaPgg_regular_mul_pow,
    deltaPgg_plusCoeff, deltaPgg_deltaCoeff_eq_beta0_div_two, harmonic_zero]
  norm_num

/-! ### The supersymmetric relation -/

variable {c}

/-- **The supersymmetric relation of the helicity kernels, as distributions.** At the
supersymmetric point `C_F = C_A = 2 n_f T_F`, the quark column and the gluon column of the
leading-order polarised singlet kernel matrix have the same sum,
`ΔP_qq + ΔP_gq = 2 n_f ΔP_qg + ΔP_gg`, with `ΔP_qq = P_qq`: the two sides pair equally with every
`φ` integrable on `[0, 1]`. The plus coefficients `2 C_F` and `2 C_A` agree, the delta
coefficients `(3/2) C_F` and `β₀ / 2` agree because `β₀ = 3 C_A` there, and the regular parts
both add up to `C (1 - 2z)`, with `C` the common Casimir. -/
theorem pairing_pqq_add_deltaPgq_eq_deltaPqgSinglet_add_deltaPgg_of_isSupersymmetric
    (hc : c.IsSupersymmetric) {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    (pqq c).pairing φ + (deltaPgq c).pairing φ =
      (deltaPqgSinglet c).pairing φ + (deltaPgg c).pairing φ := by
  have hreg : (∫ z in (0 : ℝ)..1, (pqq c).regular z * φ z) +
      ∫ z in (0 : ℝ)..1, (deltaPgq c).regular z * φ z =
      (∫ z in (0 : ℝ)..1, (deltaPqgSinglet c).regular z * φ z) +
        ∫ z in (0 : ℝ)..1, (deltaPgg c).regular z * φ z := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_pqq_regular_mul c hφ)
        (intervalIntegrable_deltaPgq_regular_mul c hφ),
      ← intervalIntegral.integral_add (intervalIntegrable_deltaPqgSinglet_regular_mul c hφ)
        (intervalIntegrable_deltaPgg_regular_mul c hφ)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [pqq_regular, deltaPgq_regular, deltaPqgSinglet_regular, deltaPgg_regular,
      hc.cF_eq_cA, ← hc.two_mul_nF_mul_tF_eq_cA]
    ring
  -- The delta coefficients agree because `β₀ = 3 C_A` at the supersymmetric point.
  have hdelta : (deltaPgg c).deltaCoeff = (pqq c).deltaCoeff := by
    rw [deltaPgg_deltaCoeff_eq_beta0_div_two,
      beta0_eq_three_mul_cA_of_two_mul_nF_mul_tF_eq_cA hc.two_mul_nF_mul_tF_eq_cA, pqq_deltaCoeff,
      hc.cF_eq_cA]
    ring
  simp only [KernelForm.pairing_def, hdelta, pqq_plusCoeff, deltaPgq_plusCoeff,
    deltaPgq_deltaCoeff, deltaPqgSinglet_plusCoeff, deltaPqgSinglet_deltaCoeff, deltaPgg_plusCoeff,
    hc.cF_eq_cA]
  linear_combination hreg

/-- **The supersymmetric relation of the helicity moments.** At the supersymmetric point
`C_F = C_A = 2 n_f T_F`, the leading-order helicity moments satisfy
`Δγ_qq(N) + Δγ_gq(N) = 2 n_f Δγ_qg(N) + Δγ_gg(N)` at every real `N > 0`, with
`Δγ_qq = γ_qq` the moment of `pqq`. -/
theorem
    moment_pqq_add_moment_deltaPgq_eq_moment_deltaPqgSinglet_add_moment_deltaPgg_of_isSupersymmetric
    (hc : c.IsSupersymmetric) {N : ℝ} (hN : 0 < N) :
    (pqq c).moment N + (deltaPgq c).moment N =
      (deltaPqgSinglet c).moment N + (deltaPgg c).moment N := by
  simp only [KernelForm.moment_def]
  exact pairing_pqq_add_deltaPgq_eq_deltaPqgSinglet_add_deltaPgg_of_isSupersymmetric hc
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

end Evolution
end Factorization
end QFT
end EpsilonEridani

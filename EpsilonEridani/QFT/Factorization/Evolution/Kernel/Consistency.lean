/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder

/-!
# Consistency relations of the leading-order splitting kernels

Three checks on the leading-order kernels `pqq`, `pgq`, `pqg`, `pqgSinglet`, `pgg` beyond the
conservation identities proved with them.

**Reflection symmetries.** The real-emission vertices are symmetric under the exchange
`z ↦ 1 - z` of the momentum fractions of the two daughter partons. As distributions,

  `P_qg(z) = P_qg(1 - z)`,  `P_gg(z) = P_gg(1 - z)`,  `P_gq(z) = P_qq(1 - z)`.

The first holds on the closed interval, since `P_qg` is a polynomial with no plus or delta part.
The other two hold on the open interval `(0, 1)`, that is against continuous test functions
supported there (`KernelForm.pairing_comp_one_sub_of_tsupport_subset`). There `[1 / (1 - z)]₊` is
the function `1 / (1 - z)` and `δ(1 - z)` vanishes, so `P_gg` is
`2 C_A [z / (1 - z) + (1 - z) / z + z (1 - z)]` and `P_qq` is `C_F (1 + z²) / (1 - z)`, whose
reflection is `P_gq`. The plus and delta parts of `P_qq` and `P_gg` are concentrated at `z = 1`,
and their reflections would sit at `z = 0`, where no kernel in normal form carries such terms, so
these two relations are stated on the open interval only. Nor do they hold for the regular parts
`r` of the normal forms alone: the regular part `-C_F (1 + z)` of `P_qq` does not reflect to
`P_gq`, and the plus part contributes the `1 / z` of the reflected function.

**The supersymmetric relation.** At the supersymmetric point `C_F = C_A = 2 n_f T_F`
(`EpsilonEridani.QFT.QCD.ColorFactors.IsSupersymmetric`) the quark column and the gluon column of
the singlet kernel matrix have the same sum:

  `P_qq + P_gq = 2 n_f P_qg + P_gg`

as distributions on the momentum-fraction interval. The plus coefficients `2 C_F` and `2 C_A`
agree, the delta coefficients `(3/2) C_F` and `β₀ / 2` agree because `β₀ = 3 C_A` there, and the
regular parts add up to the same function. In moment space this is
`γ_qq(N) + γ_gq(N) - 2 n_f γ_qg(N) - γ_gg(N) = 0` at every real `N > 1`, with `γ_qg` the moment of
the per-flavour kernel `P_qg`. Unlike the momentum identities, which hold at `N = 2` for every
choice of colour factors, it constrains the kernels at every `N`, though only through the
combinations of their coefficients that survive at the supersymmetric point: it cannot tell `C_F`,
`C_A` and `2 n_f T_F` apart.

**Large-`N` behaviour of the diagonal moments.** For any kernel whose regular part has moments
`O(1/N)`, the moment is `-p (log N + γ_E) + d + O(1/N)` as `N → ∞` through the natural numbers,
with `p` and `d` the coefficients of `[1 / (1 - z)]₊` and `δ(1 - z)` and `γ_E` the
Euler–Mascheroni constant
(`KernelForm.isBigO_moment_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv`).
The regular parts of `P_qq` and `P_gg` have such moments. So the moments `γ_qq(N)` and `γ_gg(N)`
fall like `-2 C log N`, with `C` the colour charge of the radiating parton, as the plus
coefficients `2 C_F` and `2 C_A` dictate: at natural `N`,

  `γ_qq(N) = -2 C_F (log N + γ_E) + (3/2) C_F + O(1/N)`,
  `γ_gg(N) = -2 C_A (log N + γ_E) + β₀ / 2 + O(1/N)`,

and in particular `γ_qq(N) = -2 C_F log N + O(1)` and `γ_gg(N) = -2 C_A log N + O(1)`. The growth
is only logarithmic, so evolution changes high moments, which govern the large-momentum-fraction
region, slowly.

## Main results

* `pairing_pqg_comp_one_sub`: `P_qg(z) = P_qg(1 - z)` as distributions on `[0, 1]`.
* `pairing_pgg_comp_one_sub_of_tsupport_subset`: `P_gg(z) = P_gg(1 - z)` as distributions on
  `(0, 1)`.
* `pairing_pqq_comp_one_sub_eq_pairing_pgq_of_tsupport_subset`: `P_gq(z) = P_qq(1 - z)` as
  distributions on `(0, 1)`.
* `pairing_pqq_add_pairing_pgq_eq_pairing_pqgSinglet_add_pairing_pgg_of_isSupersymmetric`: the
  supersymmetric relation for the pairing with any test function `φ` for which `φ z / z` is
  integrable on `[0, 1]`.
* `moment_pqq_add_moment_pgq_eq_moment_pqgSinglet_add_moment_pgg_of_isSupersymmetric`: the
  supersymmetric relation for the moments, at every real `N > 1`.
* `isBigO_moment_pqq_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv`,
  `isBigO_moment_pgg_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv`: the
  large-`N` expansions of the diagonal moments, at natural `N`, and their leading forms
  `isBigO_moment_pqq_add_two_mul_cF_mul_log_one`, `isBigO_moment_pgg_add_two_mul_cA_mul_log_one`.

## References

* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298, for the reflection symmetries of the real-emission kernels.
* Yu. L. Dokshitzer, *Calculation of the structure functions for deep inelastic scattering and
  e⁺e⁻ annihilation by perturbation theory in quantum chromodynamics*, Sov. Phys. JETP 46 (1977)
  641, for the supersymmetric relation.
* I. Antoniadis and E. G. Floratos, *On the evolution equations of supersymmetric QCD*, Nucl.
  Phys. B 191 (1981) 217.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3, for the large-`N` behaviour.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set Filter Asymptotics QCD

variable {c : ColorFactors}

/-! ### Reflection symmetries -/

/-- **`P_qg(z) = P_qg(1 - z)`.** The quark-in-gluon kernel is symmetric under the exchange
`z ↦ 1 - z` of the momentum fractions of the quark and the antiquark: `⟨P_qg, φ(1 - ·)⟩ =
⟨P_qg, φ⟩` for every `φ`. Since `P_qg` has neither a plus nor a delta part, this holds as
distributions on the closed interval `[0, 1]`, without any condition on `φ`. -/
theorem pairing_pqg_comp_one_sub (φ : ℝ → ℝ) :
    (pqg c).pairing (fun z => φ (1 - z)) = (pqg c).pairing φ := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u => c.tF * (u ^ 2 + (1 - u) ^ 2) * φ u) (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  simp only [KernelForm.pairing_def, pqg_regular, pqg_plusCoeff, pqg_deltaCoeff, zero_mul,
    add_zero]
  rw [← hsub]
  congr 1 with z
  ring

/-- **`P_gg(z) = P_gg(1 - z)` on the open interval.** Away from the endpoints the gluon-to-gluon
kernel is the function `2 C_A [z / (1 - z) + (1 - z) / z + z (1 - z)]`, which is symmetric under
the exchange `z ↦ 1 - z` of the momentum fractions of the two daughter gluons. As distributions on
`(0, 1)`, `⟨P_gg, φ(1 - ·)⟩ = ⟨P_gg, φ⟩` for every continuous `φ` with topological support in
`(0, 1)`. The symmetry is a statement about the open interval only: the plus and delta parts of
`P_gg` sit at `z = 1`, and their reflections at `z = 0` are not part of `P_gg`. -/
theorem pairing_pgg_comp_one_sub_of_tsupport_subset {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφs : tsupport φ ⊆ Ioo 0 1) :
    (pgg c).pairing (fun z => φ (1 - z)) = (pgg c).pairing φ := by
  have hgg : LocallyIntegrableOn (pgg c).regular (Ioo 0 1) := by
    have h : ∀ z ∈ Ioo (0 : ℝ) 1, z ≠ 0 := fun z hz => hz.1.ne'
    rw [pgg_regular]
    exact (by fun_prop (disch := assumption) : ContinuousOn
      (fun z : ℝ => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z))) (Ioo 0 1)).locallyIntegrableOn
      measurableSet_Ioo
  refine KernelForm.pairing_comp_one_sub_of_tsupport_subset hgg hgg
    (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_) hφ hφs
  have hz0 : z ≠ 0 := hz.1.ne'
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.2 hz.2.ne'
  simp only [pgg_regular, pgg_plusCoeff]
  field_simp
  ring

/-- **`P_gq(z) = P_qq(1 - z)` on the open interval.** Away from the endpoints the quark-to-quark
kernel is the function `C_F (1 + z²) / (1 - z)`, and its reflection `z ↦ 1 - z` is the
gluon-in-quark kernel `C_F (1 + (1 - z)²) / z`: the splitting `q → q g` read with the momentum
fraction of the gluon instead of that of the quark. As distributions on `(0, 1)`,
`⟨P_qq, φ(1 - ·)⟩ = ⟨P_gq, φ⟩` for every continuous `φ` with topological support in `(0, 1)`. The
plus and delta parts of `P_qq`, which sit at `z = 1`, have no counterpart in `P_gq`, so the
relation is stated on the open interval only. -/
theorem pairing_pqq_comp_one_sub_eq_pairing_pgq_of_tsupport_subset {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφs : tsupport φ ⊆ Ioo 0 1) :
    (pqq c).pairing (fun z => φ (1 - z)) = (pgq c).pairing φ := by
  have hqq : LocallyIntegrableOn (pqq c).regular (Ioo 0 1) := by
    rw [pqq_regular]
    exact (by fun_prop : Continuous fun z : ℝ => -c.cF * (1 + z)).continuousOn.locallyIntegrableOn
      measurableSet_Ioo
  have hgq : LocallyIntegrableOn (pgq c).regular (Ioo 0 1) := by
    have h : ∀ z ∈ Ioo (0 : ℝ) 1, z ≠ 0 := fun z hz => hz.1.ne'
    rw [pgq_regular]
    exact (by fun_prop (disch := assumption) : ContinuousOn
      (fun z : ℝ => c.cF * (1 + (1 - z) ^ 2) / z) (Ioo 0 1)).locallyIntegrableOn measurableSet_Ioo
  refine KernelForm.pairing_comp_one_sub_of_tsupport_subset hqq hgq
    (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_) hφ hφs
  have hz0 : z ≠ 0 := hz.1.ne'
  simp only [pqq_regular, pqq_plusCoeff, pgq_regular, pgq_plusCoeff, zero_mul, add_zero]
  field_simp
  ring

/-! ### The supersymmetric relation -/

/-- **The supersymmetric relation as distributions.** At the supersymmetric point
`C_F = C_A = 2 n_f T_F`, `P_qq + P_gq = 2 n_f P_qg + P_gg`: the two pair equally with every test
function `φ` for which `φ z / z` is integrable on `[0, 1]`, which makes the `1 / z` singularities
of `P_gq` and `P_gg` integrable against `φ`. -/
theorem pairing_pqq_add_pairing_pgq_eq_pairing_pqgSinglet_add_pairing_pgg_of_isSupersymmetric
    (hc : c.IsSupersymmetric) {φ : ℝ → ℝ} (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1) :
    (pqq c).pairing φ + (pgq c).pairing φ = (pqgSinglet c).pairing φ + (pgg c).pairing φ := by
  have hφ' : IntervalIntegrable φ volume 0 1 := hφ.of_div_id
  have hqq := intervalIntegrable_pqq_regular_mul c hφ'
  have hgq := intervalIntegrable_pgq_regular_mul c hφ
  have hqg := intervalIntegrable_pqgSinglet_regular_mul c hφ'
  have hgg := intervalIntegrable_pgg_regular_mul c hφ
  -- The regular parts add up to the same function on `(0, 1]`.
  have hreg : (∫ z in (0 : ℝ)..1, (pqq c).regular z * φ z) +
      ∫ z in (0 : ℝ)..1, (pgq c).regular z * φ z =
      (∫ z in (0 : ℝ)..1, (pqgSinglet c).regular z * φ z) +
        ∫ z in (0 : ℝ)..1, (pgg c).regular z * φ z := by
    rw [← intervalIntegral.integral_add hqq hgq, ← intervalIntegral.integral_add hqg hgg]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z hz => ?_)
    rw [uIoc_of_le zero_le_one] at hz
    have hz0 : z ≠ 0 := hz.1.ne'
    simp only [pqq_regular, pgq_regular, pqgSinglet_regular, pgg_regular, hc.cF_eq_cA,
      ← hc.two_mul_nF_mul_tF_eq_cA]
    field_simp
    ring
  -- The delta coefficients agree because `β₀ = 3 C_A` at the supersymmetric point.
  have hdelta : (pgg c).deltaCoeff = (pqq c).deltaCoeff := by
    rw [pgg_deltaCoeff_eq_beta0_div_two,
      beta0_eq_three_mul_cA_of_two_mul_nF_mul_tF_eq_cA hc.two_mul_nF_mul_tF_eq_cA, pqq_deltaCoeff,
      hc.cF_eq_cA]
    ring
  simp only [KernelForm.pairing_def, hdelta, pqq_plusCoeff, pgq_plusCoeff, pgq_deltaCoeff,
    pqgSinglet_plusCoeff, pqgSinglet_deltaCoeff, pgg_plusCoeff, hc.cF_eq_cA]
  linear_combination hreg

/-- **The supersymmetric relation.** At the supersymmetric point `C_F = C_A = 2 n_f T_F`, the
leading-order moments satisfy `γ_qq(N) + γ_gq(N) = 2 n_f γ_qg(N) + γ_gg(N)` at every real
`N > 1`, with `γ_qg` the moment of the per-flavour kernel `P_qg`, so that `2 n_f γ_qg` is the
moment of `pqgSinglet`. -/
theorem moment_pqq_add_moment_pgq_eq_moment_pqgSinglet_add_moment_pgg_of_isSupersymmetric
    (hc : c.IsSupersymmetric) {N : ℝ} (hN : 1 < N) :
    (pqq c).moment N + (pgq c).moment N = (pqgSinglet c).moment N + (pgg c).moment N := by
  simp only [KernelForm.moment_def]
  refine pairing_pqq_add_pairing_pgq_eq_pairing_pqgSinglet_add_pairing_pgg_of_isSupersymmetric hc
    ?_
  refine (intervalIntegral.intervalIntegrable_rpow' (r := N - 2) (by linarith)).congr
    fun z hz => ?_
  rw [uIoc_of_le zero_le_one] at hz
  rw [← Real.rpow_sub_one hz.1.ne', sub_sub, one_add_one_eq_two]

/-! ### Large-`N` behaviour of the diagonal moments -/

/-- **The large-`N` expansion of `γ_qq`.** `γ_qq(N) = -p (log N + γ_E) + d + O(1/N)` as `N → ∞`
through the natural numbers, with `γ_E` the Euler–Mascheroni constant and the coefficients
`p = 2 C_F` (`pqq_plusCoeff`) and `d = (3/2) C_F` (`pqq_deltaCoeff`) of `P_qq`. -/
theorem isBigO_moment_pqq_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv
    (c : ColorFactors) :
    (fun N : ℕ => (pqq c).moment N +
      (pqq c).plusCoeff * (Real.log N + Real.eulerMascheroniConstant) - (pqq c).deltaCoeff)
      =O[atTop] fun N : ℕ => (N : ℝ)⁻¹ :=
  -- The regular part has moments `-C_F (1/(n + 1) + 1/(n + 2))`.
  (pqq c).isBigO_moment_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv <|
    (((isBigO_natCast_add_inv_inv 1).add (isBigO_natCast_add_inv_inv 2)).const_mul_left
      (-c.cF)).congr_left fun n => (integral_pqq_regular_mul_pow c n).symm

/-- **The large-`N` expansion of `γ_gg`.** `γ_gg(N) = -p (log N + γ_E) + d + O(1/N)` as `N → ∞`
through the natural numbers, with `γ_E` the Euler–Mascheroni constant and the coefficients
`p = 2 C_A` (`pgg_plusCoeff`) and `d = β₀ / 2 = (11/6) C_A - (2/3) n_f T_F`
(`pgg_deltaCoeff_eq_beta0_div_two`) of `P_gg`. -/
theorem isBigO_moment_pgg_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv
    (c : ColorFactors) :
    (fun N : ℕ => (pgg c).moment N +
      (pgg c).plusCoeff * (Real.log N + Real.eulerMascheroniConstant) - (pgg c).deltaCoeff)
      =O[atTop] fun N : ℕ => (N : ℝ)⁻¹ := by
  refine (pgg c).isBigO_moment_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv
    ?_
  -- The regular part has moments `2 C_A (1/n - 2/(n + 1) + 1/(n + 2) - 1/(n + 3))` for `n ≥ 1`.
  refine (((((isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop).sub
    ((isBigO_natCast_add_inv_inv 1).const_mul_left 2)).add (isBigO_natCast_add_inv_inv 2)).sub
    (isBigO_natCast_add_inv_inv 3)).const_mul_left (2 * c.cA)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (integral_pgg_regular_mul_pow c hn).symm

/-- **The leading large-`N` behaviour of `γ_qq`.** `γ_qq(N) = -2 C_F log N + O(1)` as `N → ∞`
through the natural numbers. -/
theorem isBigO_moment_pqq_add_two_mul_cF_mul_log_one (c : ColorFactors) :
    (fun N : ℕ => (pqq c).moment N + 2 * c.cF * Real.log N) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
  simpa only [pqq_plusCoeff] using (pqq c).isBigO_moment_add_plusCoeff_mul_log_one
    ((isBigO_moment_pqq_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv
      c).trans (tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ))

/-- **The leading large-`N` behaviour of `γ_gg`.** `γ_gg(N) = -2 C_A log N + O(1)` as `N → ∞`
through the natural numbers. -/
theorem isBigO_moment_pgg_add_two_mul_cA_mul_log_one (c : ColorFactors) :
    (fun N : ℕ => (pgg c).moment N + 2 * c.cA * Real.log N) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
  simpa only [pgg_plusCoeff] using (pgg c).isBigO_moment_add_plusCoeff_mul_log_one
    ((isBigO_moment_pgg_add_plusCoeff_mul_log_add_eulerMascheroniConstant_sub_deltaCoeff_inv
      c).trans (tendsto_inv_atTop_nhds_zero_nat.isBigO_one ℝ))

end Evolution
end Factorization
end QFT
end EpsilonEridani

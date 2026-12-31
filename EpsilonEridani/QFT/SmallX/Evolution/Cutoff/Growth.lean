/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.LargeDipoles
public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Comparison
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.Exponential.Shift

/-!
# Growth of the BFKL solution and violation of unitarity

The linear small-`x` evolution equation, `∂N/∂Y = K N`, does not preserve the unitarity bound
`0 ≤ N x y ≤ 1` of the dipole amplitude. This file proves this for the dipole kernel with a relative
cut-off `ε > 0` on the daughter dipoles, `SmallX.cutoffSmallXSystem`, at every coupling `αbar > 0`.
The non-linear Balitsky-Kovchegov equation with the same kernel does preserve the bound
(`SmallX.mem_unitaritySet_of_isIntegralCurveOn`).

The mechanism is the evolution of large dipoles. Both daughters of a large dipole are large, except
for emission points in a small part of the plane. If `N x y` tends to `c` for large dipoles, the
bracket `N x z + N z y - N x y` tends to `c + c - c = c`, and `K N` tends to `Γ c`, with
`Γ = αbar / (2 π) * cutoffEmissionRate ε` the emission rate of the parent dipole. The solution tends
to `c exp (Γ (Y - Y₀))`. Since evolution preserves the order of amplitudes, a lower bound `c > 0`
for large dipoles is enough for the solution to exceed one for large dipoles as soon as
`Y - Y₀ > log (1 / c) / Γ`.

For an admissible initial amplitude that depends only on the size of the dipole, such a lower bound
holds as soon as the amplitude is non-zero (`SmallX.IsAdmissible.apply_le_four_mul_apply`), so its
evolution violates unitarity at a finite rapidity. For an amplitude that depends on the impact
parameter the lower bound is a hypothesis.

The rate `Γ` is also the exact exponential growth rate of the evolution operator in the supremum
norm. It is not the intercept `4 αbar log 2`, the value at `γ = 1/2` of the eigenvalue
`αbar χ(γ)` of the uncut kernel on powers `‖x - y‖ ^ (2 γ)` (`SmallX.bfklChi`). An amplitude that is
constant for large dipoles corresponds to `γ = 0`, where `χ` diverges, and `Γ` depends on the
cut-off. The rapidities in this file are therefore those of the equation at fixed `ε`.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole kernel with an ultraviolet cut-off,
and Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 3 and 4, for the
growth of the BFKL solution and its conflict with unitarity.

## Main results

- `SmallX.tendsto_toAmplitude_bfklFlow_largeDipoles`: the limit of the solution for large dipoles
  grows like `exp (Γ (Y - Y₀))`.
- `SmallX.tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole`: the example of a
  Golec-Biernat-Wüsthoff initial amplitude.
- `SmallX.norm_bfklEvolution_cutoffSmallXSystem`: the norm of the evolution operator is
  `exp (Γ (Y - Y₀))`.
- `SmallX.eventually_one_lt_toAmplitude_bfklFlow`: **the BFKL equation violates unitarity**, with an
  explicit bound on the rapidity.
- `SmallX.eventually_one_lt_toAmplitude_bfklFlow_of_mem_admissibleSet` and
  `SmallX.eventually_bfklFlow_notMem_unitaritySet`: every non-zero admissible amplitude that depends
  only on the size of the dipole violates unitarity from a finite rapidity on.
- `SmallX.not_mapsTo_bfklEvolution_admissibleSet`: evolution over any positive rapidity interval
  takes some admissible amplitude out of the unitarity set.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Filter Factorization.Evolution
open scoped Topology Nat

variable {αbar ε : ℝ}

/-! ### The BFKL operator on large dipoles -/

/-- For `u ≠ 0, 1` both daughters of a large dipole are large. -/
private theorem tendsto_daughters {u : ℂ} (h₀ : u ≠ 0) (h₁ : u ≠ 1) :
    Tendsto (fun p ↦ (p.1, emissionPoint p.1 p.2 u)) largeDipoles largeDipoles ∧
      Tendsto (fun p ↦ (emissionPoint p.1 p.2 u, p.2)) largeDipoles largeDipoles := by
  constructor <;> refine tendsto_largeDipoles_iff.2 ?_
  · simpa using tendsto_norm_sub_largeDipoles.atTop_mul_const (norm_pos_iff.2 h₀)
  · simpa using
      tendsto_norm_sub_largeDipoles.atTop_mul_const (norm_pos_iff.2 (sub_ne_zero.2 h₁))

/-- **The BFKL operator on large dipoles.** If the amplitude `N` tends to `c` for large dipoles, the
cut-off BFKL operator applied to `N` tends to `Γ c`, with `Γ` the emission rate of the parent
dipole. -/
theorem tendsto_toAmplitude_bfklKernel_largeDipoles (αbar : ℝ) (hε : 0 < ε) {N : dipoleSpace}
    {c : ℝ} (hN : Tendsto (fun p ↦ toAmplitude N p.1 p.2) largeDipoles (𝓝 c)) :
    Tendsto (fun p ↦ toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) p.1 p.2)
      largeDipoles (𝓝 (αbar / (2 * Real.pi) * cutoffEmissionRate ε * c)) := by
  have hcont := (uniformContinuous_coe_dipoleSpace N).continuous
  have hcoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) p.1 p.2 = αbar / (2 * Real.pi) *
        ∫ u, emissionProfile ε u *
          bfklBracket (toAmplitude N) p.1 p.2 (emissionPoint p.1 p.2 u) := by
    simp only [toAmplitude_cutoffSmallXSystem_bfklKernel]
    rw [integral_cutoffDipoleKernel_mul]
    intro h
    simp [bfklBracket_def, ← h]
  simp only [hcoord, mul_assoc, cutoffEmissionRate_def, ← integral_mul_const]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ emissionProfile ε u * (3 * ‖N‖)) (.of_forall fun p ↦ ?_)
    (.of_forall fun p ↦ .of_forall fun u ↦ ?_) ((integrable_emissionProfile hε).mul_const _)
    ?_).const_mul _
  · refine (measurable_emissionProfile ε).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable ((continuous_bfklBracket ?_ ?_).comp
        (continuous_emissionPoint p.1 p.2)))
    · simpa only [Function.comp_def, ← toAmplitude_apply] using
        hcont.comp (Continuous.prodMk_right p.1)
    · simpa only [Function.comp_def, ← toAmplitude_apply] using
        hcont.comp (Continuous.prodMk_left p.2)
  · rw [norm_mul, Real.norm_of_nonneg (emissionProfile_nonneg ε u)]
    exact mul_le_mul_of_nonneg_left (abs_bfklBracket_le (norm_toAmplitude_apply_le N _)
      (fun z ↦ norm_toAmplitude_apply_le N z _) _) (emissionProfile_nonneg ε u)
  · filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume (1 : ℂ)] with u h₀ h₁
    have h := tendsto_daughters h₀ h₁
    simpa [bfklBracket_def] using
      (((hN.comp h.1).add (hN.comp h.2)).sub hN).const_mul (emissionProfile ε u)

/-- **Growth of the BFKL solution on large dipoles.** If the initial amplitude tends to `c` for
large dipoles, the solution of the cut-off BFKL equation at rapidity `Y` tends to
`exp (Γ (Y - Y₀)) c`, with `Γ` the emission rate of the parent dipole. -/
theorem tendsto_toAmplitude_bfklFlow_largeDipoles (αbar : ℝ) (hε : 0 < ε) {N₀ : dipoleSpace}
    {c : ℝ} (h₀ : Tendsto (fun p ↦ toAmplitude N₀ p.1 p.2) largeDipoles (𝓝 c)) (Y₀ Y : ℝ) :
    Tendsto (fun p ↦ toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2)
      largeDipoles
      (𝓝 (Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)) * c)) := by
  set K := (cutoffSmallXSystem αbar hε).bfklKernel
  set Γ := αbar / (2 * Real.pi) * cutoffEmissionRate ε
  have hpow (n : ℕ) : Tendsto (fun p ↦ toAmplitude ((K ^ n) N₀) p.1 p.2) largeDipoles
      (𝓝 (Γ ^ n * c)) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp, mul_assoc Γ]
      exact tendsto_toAmplitude_bfklKernel_largeDipoles αbar hε ih
  have hnorm (n : ℕ) : ‖(K ^ n) N₀‖ ≤ ‖K‖ ^ n * ‖N₀‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact K.le_opNorm_of_le ih
  -- The exponential series of the solution, term by term.
  have hsum (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ * (Y - Y₀) ^ n) * toAmplitude ((K ^ n) N₀) p.1 p.2)
        (toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((Y - Y₀) • K)).mapL
      ((ContinuousLinearMap.proj p.2).comp ((ContinuousLinearMap.proj p.1).comp
        (toAmplitude.comp (ContinuousLinearMap.apply ℝ dipoleSpace N₀))))
    simpa [bfklFlow, bfklEvolution, smul_pow, mul_assoc] using h
  have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Γ * (Y - Y₀))).mul_right c
  rw [← Real.exp_eq_exp_ℝ] at hexp
  simp only [← (hsum _).tsum_eq, ← hexp.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ ↦ (n ! : ℝ)⁻¹ * (|Y - Y₀| * ‖K‖) ^ n * ‖N₀‖) ?_ (fun n ↦ ?_)
    (.of_forall fun p n ↦ ?_)
  · simpa using (NormedSpace.expSeries_summable' (𝕂 := ℝ) (|Y - Y₀| * ‖K‖)).mul_right ‖N₀‖
  · convert (hpow n).const_mul ((n ! : ℝ)⁻¹ * (Y - Y₀) ^ n) using 2
    rw [smul_eq_mul, mul_pow]
    ring
  · rw [norm_mul, norm_mul, norm_inv, norm_pow, Real.norm_natCast, Real.norm_eq_abs, mul_pow,
      mul_assoc, mul_assoc, mul_assoc]
    gcongr
    exact (norm_toAmplitude_apply_le _ _ _).trans (hnorm n)

/-- The solution of the cut-off BFKL equation that starts from a Golec-Biernat-Wüsthoff amplitude at
a non-zero saturation scale tends to `exp (Γ (Y - Y₀))` for large dipoles, with `Γ` the emission
rate of the parent dipole. For `αbar > 0` it exceeds one for large dipoles at every rapidity
`Y > Y₀`. -/
theorem tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole (αbar : ℝ) (hε : 0 < ε) {Qs : ℝ}
    (hQs : Qs ≠ 0) (Y₀ Y : ℝ) :
    Tendsto (fun p ↦ toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε)
        (golecBiernatWusthoffDipole Qs) Y₀ Y) p.1 p.2) largeDipoles
      (𝓝 (Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)))) := by
  simpa only [mul_one] using tendsto_toAmplitude_bfklFlow_largeDipoles αbar hε (c := 1)
    (by simpa only [toAmplitude_golecBiernatWusthoffDipole] using
      tendsto_golecBiernatWusthoff_largeDipoles hQs) Y₀ Y

/-! ### The growth rate -/

/-- The emission terms of the BFKL operator, without the virtual term, are bounded by twice the
emission rate of the parent dipole. -/
private theorem norm_bfklKernel_add_smul_one_le (hα : 0 ≤ αbar) (hε : 0 < ε) :
    ‖(cutoffSmallXSystem αbar hε).bfklKernel +
        (αbar / (2 * Real.pi) * cutoffEmissionRate ε) • (1 : dipoleSpace →L[ℝ] dipoleSpace)‖ ≤
      2 * (αbar / (2 * Real.pi) * cutoffEmissionRate ε) := by
  have hrate := cutoffEmissionRate_nonneg ε
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun N ↦
    dipoleSpace.norm_le_iff.2 fun x y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simpa using (by positivity :
      0 ≤ 2 * (αbar / (2 * Real.pi) * cutoffEmissionRate ε) * ‖N‖)
  have h : toAmplitude (((cutoffSmallXSystem αbar hε).bfklKernel +
      (αbar / (2 * Real.pi) * cutoffEmissionRate ε) •
        (1 : dipoleSpace →L[ℝ] dipoleSpace)) N) x y =
      αbar / (2 * Real.pi) * ∫ z, cutoffDipoleKernel ε x y z *
        (bfklBracket (toAmplitude N) x y z + toAmplitude N x y) := by
    simp only [mul_add]
    rw [integral_add (integrable_cutoffDipoleKernel_mul_bfklBracket hε N x y)
      ((integrable_cutoffDipoleKernel hε x y).mul_const _), integral_mul_const,
      integral_cutoffDipoleKernel ε hxy]
    simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, toAmplitude_cutoffSmallXSystem_bfklKernel]
    ring
  rw [h, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc αbar / (2 * Real.pi) * ‖∫ z, cutoffDipoleKernel ε x y z *
        (bfklBracket (toAmplitude N) x y z + toAmplitude N x y)‖
      ≤ αbar / (2 * Real.pi) * (cutoffEmissionRate ε * (2 * ‖N‖)) := by
        gcongr
        refine norm_integral_cutoffDipoleKernel_mul_le hε x y fun z ↦ ?_
        rw [bfklBracket_def, sub_add_cancel, two_mul]
        exact norm_add_le_of_le (norm_toAmplitude_apply_le N x z) (norm_toAmplitude_apply_le N z y)
    _ = 2 * (αbar / (2 * Real.pi) * cutoffEmissionRate ε) * ‖N‖ := by ring

/-- **The growth rate of the cut-off BFKL evolution.** In the supremum norm the evolution operator
from `Y₀` to `Y ≥ Y₀` has norm exactly `exp (Γ (Y - Y₀))`, with `Γ` the emission rate of the parent
dipole. -/
theorem norm_bfklEvolution_cutoffSmallXSystem (hα : 0 ≤ αbar) (hε : 0 < ε) {Y₀ Y : ℝ}
    (hY : Y₀ ≤ Y) :
    ‖bfklEvolution (cutoffSmallXSystem αbar hε) Y₀ Y‖ =
      Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)) := by
  have hA := norm_bfklKernel_add_smul_one_le hα hε
  set K := (cutoffSmallXSystem αbar hε).bfklKernel
  set Γ := αbar / (2 * Real.pi) * cutoffEmissionRate ε
  have hY' : 0 ≤ Y - Y₀ := sub_nonneg.2 hY
  refine le_antisymm ?_ ?_
  · have h := NormedSpace.norm_exp_smul_sub_smul_one_le ContinuousLinearMap.norm_id_le
      (K + Γ • (1 : dipoleSpace →L[ℝ] dipoleSpace)) Γ hY'
    rw [add_sub_cancel_right] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    rw [mul_comm]
    gcongr
    linarith
  · -- The Golec-Biernat-Wüsthoff amplitude has norm at most one and grows at this rate.
    refine le_of_tendsto' (tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole αbar hε
      one_ne_zero Y₀ Y) fun p ↦ ?_
    refine (le_abs_self _).trans ((norm_toAmplitude_apply_le _ _ _).trans ?_)
    exact ContinuousLinearMap.unit_le_opNorm _ _
      (norm_le_one_of_mem_admissibleSet (golecBiernatWusthoffDipole_mem_admissibleSet 1))

/-! ### Violation of unitarity -/

/-- An amplitude in the dipole space with values in `[0, 1]` that vanishes for all dipoles of size
at most `R` and tends to one for large dipoles. -/
private theorem exists_tendsto_one_of_pos {R : ℝ} (hR : 0 < R) :
    ∃ g ∈ unitaritySet,
      (∀ x y, ‖x - y‖ ≤ R → toAmplitude g x y = 0) ∧
      Tendsto (fun p ↦ toAmplitude g p.1 p.2) largeDipoles (𝓝 1) := by
  have hmax (r : ℝ) : 0 < max R r := hR.trans_le (le_max_left R r)
  have hφ₀ : Tendsto (fun r ↦ R / max R r) atTop (𝓝 0) :=
    (tendsto_atTop_mono (le_max_right R) tendsto_id).const_div_atTop R
  have hφ : Continuous fun r ↦ R / max R r :=
    continuous_const.div (by fun_prop) fun r ↦ (hmax r).ne'
  have hmem (r : ℝ) : 0 ≤ R / max R r ∧ R / max R r ≤ 1 :=
    ⟨(div_pos hR (hmax r)).le, (div_le_one (hmax r)).2 (le_max_left R r)⟩
  refine ⟨ofAmplitude _ (uniformContinuous_uncurry_one_sub_comp_norm_sub hφ hφ₀) 1
    (fun x y ↦ abs_le.2 ?_) (fun x ↦ ?_), mem_unitaritySet_iff.2 fun x y ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · constructor <;> linarith [hmem ‖x - y‖]
  · simp [max_eq_left hR.le, hR.ne']
  · constructor <;> simp [hmem ‖x - y‖]
  · simp [max_eq_left hxy, hR.ne']
  · simp only [toAmplitude_ofAmplitude]
    simpa [Function.comp_def] using (hφ₀.comp tendsto_norm_sub_largeDipoles).const_sub 1

/-- **Lower bound for the BFKL solution.** If a non-negative initial amplitude is at least `c` for
large dipoles, the solution of the cut-off BFKL equation at rapidity `Y ≥ Y₀` exceeds every number
below `exp (Γ (Y - Y₀)) c` for large dipoles, with `Γ` the emission rate of the parent dipole. -/
theorem eventually_lt_toAmplitude_bfklFlow (hα : 0 ≤ αbar) (hε : 0 < ε) {N₀ : dipoleSpace}
    (h₀ : 0 ≤ N₀) {c : ℝ} (hc : ∀ᶠ p in largeDipoles, c ≤ toAmplitude N₀ p.1 p.2) {Y₀ Y : ℝ}
    (hY : Y₀ ≤ Y) {b : ℝ}
    (hb : b < Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)) * c) :
    ∀ᶠ p in largeDipoles,
      b < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  rw [dipoleSpace.nonneg_iff] at h₀
  obtain ⟨R, hR⟩ := eventually_largeDipoles_iff.1 hc
  obtain ⟨g, hg₁, hg₀, hg⟩ := exists_tendsto_one_of_pos (lt_max_of_lt_right one_pos : 0 < max R 1)
  -- The initial amplitude is at least `c g`, and evolution preserves this order.
  have hle : c • g ≤ N₀ := toAmplitude_le_toAmplitude.1 fun x y ↦ by
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total ‖x - y‖ (max R 1) with h | h
    · simpa [hg₀ x y h] using h₀ x y
    · have hgu := mem_unitaritySet_iff.1 hg₁ x y
      have hcN : c ≤ toAmplitude N₀ x y := hR x y ((le_max_left R 1).trans h)
      rcases le_total c 0 with hc₀ | hc₀
      · exact (mul_nonpos_of_nonpos_of_nonneg hc₀ hgu.1).trans (h₀ x y)
      · exact (mul_le_of_le_one_right hc₀ hgu.2).trans hcN
  have hlim := tendsto_toAmplitude_bfklFlow_largeDipoles αbar hε (N₀ := c • g) (c := c)
    (by simpa using hg.const_mul c) Y₀ Y
  filter_upwards [hlim.eventually_const_lt hb] with p hp
  exact hp.trans_le (toAmplitude_le_toAmplitude.2 (monotone_bfklEvolution hα hε hY hle) p.1 p.2)

/-- **The BFKL equation violates unitarity.** If an initial amplitude with values in `[0, 1]` is at
least `c > 0` for large dipoles, the solution of the cut-off BFKL equation exceeds one for large
dipoles at every rapidity `Y` with `Y - Y₀ > log (1 / c) / Γ`, with `Γ` the emission rate of the
parent dipole. -/
theorem eventually_one_lt_toAmplitude_bfklFlow (hα : 0 < αbar) (hε : 0 < ε) {N₀ : dipoleSpace}
    (h₀ : N₀ ∈ unitaritySet) {c : ℝ} (hc₀ : 0 < c)
    (hc : ∀ᶠ p in largeDipoles, c ≤ toAmplitude N₀ p.1 p.2) {Y₀ Y : ℝ}
    (hY : Real.log c⁻¹ / (αbar / (2 * Real.pi) * cutoffEmissionRate ε) < Y - Y₀) :
    ∀ᶠ p in largeDipoles,
      1 < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  have hΓ : 0 < αbar / (2 * Real.pi) * cutoffEmissionRate ε :=
    mul_pos (by positivity) (cutoffEmissionRate_pos hε)
  rw [mem_unitaritySet_iff] at h₀
  have hc₁ : c ≤ 1 := by
    obtain ⟨p, hp⟩ := hc.exists
    exact hp.trans (h₀ p.1 p.2).2
  have hle : 0 ≤ Y - Y₀ :=
    (div_nonneg (Real.log_nonneg ((one_le_inv₀ hc₀).2 hc₁)) hΓ.le).trans hY.le
  refine eventually_lt_toAmplitude_bfklFlow hα.le hε
    (dipoleSpace.nonneg_iff.2 fun x y ↦ (h₀ x y).1) hc (sub_nonneg.1 hle) ?_
  rw [div_lt_iff₀' hΓ, Real.log_lt_iff_lt_exp (inv_pos.2 hc₀)] at hY
  rwa [← inv_lt_iff_one_lt_mul₀ hc₀]

/-- **The admissible set is not invariant under BFKL evolution.** Over every positive rapidity
interval the cut-off BFKL equation takes some admissible amplitude to one that violates the
unitarity bound. An example is the Golec-Biernat-Wüsthoff amplitude, which tends to one for large
dipoles. -/
theorem not_mapsTo_bfklEvolution_admissibleSet (hα : 0 < αbar) (hε : 0 < ε) {Y₀ Y : ℝ}
    (hY : Y₀ < Y) :
    ¬MapsTo (bfklEvolution (cutoffSmallXSystem αbar hε) Y₀ Y) admissibleSet unitaritySet := by
  intro h
  have hg := golecBiernatWusthoffDipole_mem_admissibleSet 1
  have hle := le_of_tendsto' (tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole αbar hε
    one_ne_zero Y₀ Y) fun p ↦ (mem_unitaritySet_iff.1 (h hg) p.1 p.2).2
  rw [Real.exp_le_one_iff] at hle
  exact hle.not_gt (mul_pos (mul_pos (by positivity) (cutoffEmissionRate_pos hε)) (sub_pos.2 hY))

/-- **Violation of unitarity by isotropic amplitudes.** Let the initial amplitude `N₀` be admissible
and depend only on the size of the dipole. If some dipole `(x, y)` scatters, the solution of the
cut-off BFKL equation exceeds one for large dipoles at every rapidity `Y` with
`Y - Y₀ > log (4 / N₀ x y) / Γ`, with `Γ` the emission rate of the parent dipole. -/
theorem eventually_one_lt_toAmplitude_bfklFlow_of_mem_admissibleSet (hα : 0 < αbar) (hε : 0 < ε)
    {N₀ : dipoleSpace} (h₀ : N₀ ∈ admissibleSet)
    (hiso : ∀ x y x' y', ‖x - y‖ = ‖x' - y'‖ → toAmplitude N₀ x y = toAmplitude N₀ x' y')
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : 0 < toAmplitude N₀ x y) {Y₀ Y : ℝ}
    (hY : Real.log (4 / toAmplitude N₀ x y) / (αbar / (2 * Real.pi) * cutoffEmissionRate ε) <
      Y - Y₀) :
    ∀ᶠ p in largeDipoles,
      1 < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  refine eventually_one_lt_toAmplitude_bfklFlow hα hε (admissibleSet_subset_unitaritySet h₀)
    (c := toAmplitude N₀ x y / 4) (by positivity)
    (eventually_largeDipoles_iff.2 ⟨‖x - y‖ / 2, fun x' y' h ↦ ?_⟩) (by rwa [inv_div])
  linarith [(mem_admissibleSet_iff.1 h₀).apply_le_four_mul_apply hiso h]

/-- **Loss of unitarity at a finite rapidity.** The solution of the cut-off BFKL equation from a
non-zero admissible amplitude that depends only on the size of the dipole violates the unitarity
bound at all sufficiently large rapidities. -/
theorem eventually_bfklFlow_notMem_unitaritySet (hα : 0 < αbar) (hε : 0 < ε)
    {N₀ : dipoleSpace} (h₀ : N₀ ∈ admissibleSet)
    (hiso : ∀ x y x' y', ‖x - y‖ = ‖x' - y'‖ → toAmplitude N₀ x y = toAmplitude N₀ x' y')
    (hne : N₀ ≠ 0) (Y₀ : ℝ) :
    ∀ᶠ Y in atTop, bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y ∉ unitaritySet := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, toAmplitude N₀ x y ≠ 0 := by
    by_contra! h
    exact hne (dipoleSpace.ext fun x y ↦ by simpa using h x y)
  have hpos := ((mem_admissibleSet_iff.1 h₀).nonneg x y).lt_of_ne' hxy
  filter_upwards [eventually_gt_atTop (Real.log (4 / toAmplitude N₀ x y) /
    (αbar / (2 * Real.pi) * cutoffEmissionRate ε) + Y₀)] with Y hY h
  obtain ⟨p, hp⟩ := (eventually_one_lt_toAmplitude_bfklFlow_of_mem_admissibleSet hα hε h₀ hiso hpos
    (lt_sub_iff_add_lt.2 hY)).exists
  exact hp.not_ge (mem_unitaritySet_iff.1 h p.1 p.2).2

end SmallX
end QFT
end EpsilonEridani

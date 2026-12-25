/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Straight Wilson line self-energy with a hard distance cutoff

For a straight spatial link of length `|z|`, the contraction of two tangent vectors with the
four-dimensional massless Euclidean Feynman-gauge propagator gives a scalar kernel proportional
to `1 / (s - t)^2`, where `s` and `t` measure distance along the link. At quadratic order in the
coupling the ordered pair of insertions has `0 ≤ t ≤ s ≤ |z|`. Excluding pairs with `s - t < a`
is a hard short-distance cutoff, with `a > 0`. The coefficient `c` absorbs the coupling squared,
the quadratic Casimir of the colour representation and the propagator normalization
`1 / (4π²)`. The self-energy is defined with the sign for which the one-loop correction to the
unit link is minus the self-energy.

This explicit regulator gives `c (|z| / a - 1 - log (|z| / a))` for `0 < a ≤ |z|`.
The coefficient of the linear divergence is `c |z|`, so the mass counterterm is `c / a`:
the linear term is `(c / a) |z|`. Subtracting it leaves a logarithmic divergence. Under
exponentiation of the self-energy, the bare line factor tends to zero for a positive coefficient
and nonzero length, while its inverse diverges. These are statements about the specified cutoff
and the exponentiated one-loop term. The regulator-dependent coefficient for a lattice action
and the all-orders exponentiation of its self-energy require additional physical input.

## References

* V. S. Dotsenko and S. N. Vergeles, *Renormalizability of phase factors in non-abelian gauge
  theory*, Nucl. Phys. B 169 (1980) 527.
* T. Ishikawa, Y.-Q. Ma, J.-W. Qiu and S. Yoshida, Phys. Rev. D 96 (2017) 094019.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Quasi

open MeasureTheory Set Filter Real
open scoped Topology Interval

/-- The ordered one-loop straight-link self-energy with a hard cutoff `a` on the distance
between insertions. The separation `z` is signed and `c` contains the coupling, colour and
propagator factors. -/
def straightLinkSelfEnergy (c a z : ℝ) : ℝ :=
  c * ∫ s in Ioc a |z|, ∫ t in 0..(s - a), (s - t) ^ (-2 : ℤ)

/-- The ordered insertion integral defining the hard-cutoff self-energy. -/
theorem straightLinkSelfEnergy_def (c a z : ℝ) :
    straightLinkSelfEnergy c a z =
      c * ∫ s in Ioc a |z|, ∫ t in 0..(s - a), (s - t) ^ (-2 : ℤ) := (rfl)

/-- The self-energy is independent of the orientation of a straight link of specified length. -/
theorem straightLinkSelfEnergy_eq_of_abs_eq (c a : ℝ) {z w : ℝ} (h : |z| = |w|) :
    straightLinkSelfEnergy c a z = straightLinkSelfEnergy c a w := by
  simp only [straightLinkSelfEnergy_def, h]

/-- The self-energy vanishes when the coupling coefficient is zero. -/
@[simp]
theorem straightLinkSelfEnergy_zero_coeff (a z : ℝ) : straightLinkSelfEnergy 0 a z = 0 := by
  simp [straightLinkSelfEnergy_def]

/-- Reversing the link orientation preserves its self-energy. -/
@[simp]
theorem straightLinkSelfEnergy_neg (c a z : ℝ) :
    straightLinkSelfEnergy c a (-z) = straightLinkSelfEnergy c a z := by
  exact straightLinkSelfEnergy_eq_of_abs_eq c a (abs_neg z)

/-- Links of length at most the cutoff have no contributing ordered insertion pairs. -/
theorem straightLinkSelfEnergy_eq_zero_of_abs_le (c : ℝ) {a z : ℝ} (h : |z| ≤ a) :
    straightLinkSelfEnergy c a z = 0 := by
  simp [straightLinkSelfEnergy_def, Ioc_eq_empty (not_lt.mpr h)]

/-- The empty link has zero self-energy at any nonnegative cutoff. -/
@[simp]
theorem straightLinkSelfEnergy_zero (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    straightLinkSelfEnergy c a 0 = 0 :=
  straightLinkSelfEnergy_eq_zero_of_abs_le c (by simpa using ha)

private theorem integral_sub_zpow_neg_two_eq {a s : ℝ} (ha : 0 < a) (has : a ≤ s) :
    ∫ t in 0..(s - a), (s - t) ^ (-2 : ℤ) = a⁻¹ - s⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-2 : ℤ)),
    sub_sub_cancel, sub_zero, integral_zpow]
  · rw [show (-2 : ℤ) + 1 = -1 by decide, show ((-2 : ℤ) : ℝ) + 1 = -1 by norm_num,
      zpow_neg_one, zpow_neg_one, div_neg, div_one, neg_sub]
  · right
    refine ⟨by norm_num, ?_⟩
    rw [uIcc_of_le has]
    exact fun h => ha.not_ge h.1

/-- At positive cutoff below the physical length, the ordered insertion integral yields a linear
term and a logarithmic endpoint term, with their coefficients fixed by the same contraction. -/
theorem straightLinkSelfEnergy_eq (c : ℝ) {a z : ℝ} (ha : 0 < a) (hz : a ≤ |z|) :
    straightLinkSelfEnergy c a z = c * (|z| / a - 1 - log (|z| / a)) := by
  rw [straightLinkSelfEnergy_def, ← intervalIntegral.integral_of_le hz]
  congr 1
  have hpos : ∀ s ∈ [[a, |z|]], 0 < s := by
    rw [uIcc_of_le hz]
    exact fun s hs => ha.trans_le hs.1
  calc
    (∫ s in a..|z|, ∫ t in 0..(s - a), (s - t) ^ (-2 : ℤ)) =
        ∫ s in a..|z|, (a⁻¹ - s⁻¹) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact integral_sub_zpow_neg_two_eq ha (uIcc_of_le hz ▸ hs).1
    _ = |z| / a - 1 - log (|z| / a) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const,
        intervalIntegral.integral_const, integral_inv_of_pos ha (ha.trans_le hz)]
      · rw [smul_eq_mul]
        field_simp [ha.ne']
      · exact (continuousOn_id.inv₀ fun s hs => (hpos s hs).ne').intervalIntegrable

/-- The closed form of the self-energy with its length and cutoff logarithms separated. -/
theorem straightLinkSelfEnergy_eq_sub_log (c : ℝ) {a z : ℝ} (ha : 0 < a) (hz : a ≤ |z|) :
    straightLinkSelfEnergy c a z = c * (|z| / a - 1 - log |z| + log a) := by
  rw [straightLinkSelfEnergy_eq c ha hz, log_div (ha.trans_le hz).ne' ha.ne']
  ring

/-- For nonnegative coefficient the self-energy is nonnegative. -/
theorem straightLinkSelfEnergy_nonneg {c : ℝ} (a z : ℝ) (hc : 0 ≤ c) :
    0 ≤ straightLinkSelfEnergy c a z := by
  rw [straightLinkSelfEnergy_def]
  exact mul_nonneg hc (setIntegral_nonneg measurableSet_Ioc fun s hs =>
    intervalIntegral.integral_nonneg (sub_nonneg.mpr hs.1.le) fun t _ =>
      zpow_neg_two_nonneg (s - t))

/-- The coefficient of the leading inverse-cutoff divergence at fixed separation. -/
theorem tendsto_mul_straightLinkSelfEnergy (c z : ℝ) :
    Tendsto (fun a => a * straightLinkSelfEnergy c a z) (𝓝[>] 0) (𝓝 (c * |z|)) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rcases eq_or_ne z 0 with rfl | hz
  · have h : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    simp only [abs_zero, mul_zero]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha'
    have hap : 0 < a := ha'
    simp [straightLinkSelfEnergy_zero c hap.le]
  have hlen : 0 < |z| := abs_pos.mpr hz
  have hlog : Tendsto (fun a : ℝ => a * log a) (𝓝[>] 0) (𝓝 0) := by
    simpa [rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h : Tendsto (fun a : ℝ => c * (|z| - a - (a * log |z| - a * log a)))
      (𝓝[>] 0) (𝓝 (c * (|z| - 0 - (0 * log |z| - 0)))) :=
    (tendsto_const_nhds.sub ha |>.sub ((ha.mul tendsto_const_nhds).sub hlog)).const_mul c
  simp only [sub_zero, zero_mul] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hlen] with a ha
  rw [straightLinkSelfEnergy_eq_sub_log c ha.1 ha.2.le]
  field_simp [ha.1.ne']
  ring

/-- Positive self-energy coefficient implies divergence to positive infinity as the cutoff
is removed at fixed nonzero separation. -/
theorem tendsto_straightLinkSelfEnergy_atTop {c z : ℝ} (hc : 0 < c) (hz : z ≠ 0) :
    Tendsto (fun a => straightLinkSelfEnergy c a z) (𝓝[>] 0) atTop := by
  have h := (tendsto_mul_straightLinkSelfEnergy c z).pos_mul_atTop
    (mul_pos hc (abs_pos.mpr hz)) tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hap : 0 < a := ha
  field_simp [hap.ne']

/-- Removing the linear mass divergence leaves an unbounded logarithmic term for positive
coefficient at fixed nonzero length. -/
theorem tendsto_straightLinkSelfEnergy_sub_linear_atBot {c z : ℝ} (hc : 0 < c) (hz : z ≠ 0) :
    Tendsto (fun a => straightLinkSelfEnergy c a z - c * |z| / a) (𝓝[>] 0) atBot := by
  have hlen : 0 < |z| := abs_pos.mpr hz
  have h : Tendsto (fun a : ℝ => (-c * (1 + log |z|)) + c * log a) (𝓝[>] 0) atBot :=
    (tendsto_atBot_add_const_left _ _ (tendsto_log_nhdsGT_zero.const_mul_atBot hc))
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hlen] with a ha
  rw [straightLinkSelfEnergy_eq_sub_log c ha.1 ha.2.le]
  ring

/-- Comparing two lengths after the linear subtraction cancels the common cutoff logarithm,
leaving a finite logarithm of their length ratio. -/
theorem straightLinkSelfEnergy_sub_sub_linear_eq (c : ℝ) {a z w : ℝ}
    (ha : 0 < a) (hz : a ≤ |z|) (hw : a ≤ |w|) :
    straightLinkSelfEnergy c a z - straightLinkSelfEnergy c a w -
      c * (|z| - |w|) / a = -c * log (|z| / |w|) := by
  have hz' : |z| ≠ 0 := (ha.trans_le hz).ne'
  have hw' : |w| ≠ 0 := (ha.trans_le hw).ne'
  rw [straightLinkSelfEnergy_eq_sub_log c ha hz, straightLinkSelfEnergy_eq_sub_log c ha hw,
    log_div hz' hw']
  ring

/-- The factor containing the linear divergence of a straight link with mass counterterm `δm`.
In the hard distance-cutoff scheme the mass counterterm is `c / a`. -/
def straightLinkMassFactor (δm z : ℝ) : ℝ := exp (-δm * |z|)

/-- The exponential form of the linear-divergence factor. -/
theorem straightLinkMassFactor_def (δm z : ℝ) :
    straightLinkMassFactor δm z = exp (-δm * |z|) := (rfl)

/-- The multiplicative linear-divergence factor is strictly positive. -/
theorem straightLinkMassFactor_pos (δm z : ℝ) : 0 < straightLinkMassFactor δm z := by
  rw [straightLinkMassFactor_def]
  exact exp_pos _

/-- The factor can be divided out for any mass counterterm. -/
@[simp]
theorem straightLinkMassFactor_ne_zero (δm z : ℝ) :
    straightLinkMassFactor δm z ≠ 0 := (straightLinkMassFactor_pos δm z).ne'

/-- The multiplicative linear-divergence factor of an empty link is one. -/
@[simp]
theorem straightLinkMassFactor_zero (δm : ℝ) : straightLinkMassFactor δm 0 = 1 := by
  simp [straightLinkMassFactor_def]

/-- At fixed mass counterterm the factor depends only on the link length, so equal-length links
have the same factor. -/
theorem straightLinkMassFactor_eq_of_abs_eq (δm : ℝ) {z w : ℝ} (h : |z| = |w|) :
    straightLinkMassFactor δm z = straightLinkMassFactor δm w := by
  simp only [straightLinkMassFactor_def, h]

/-- The factor is unchanged under reversing the link orientation. -/
@[simp]
theorem straightLinkMassFactor_neg (δm z : ℝ) :
    straightLinkMassFactor δm (-z) = straightLinkMassFactor δm z :=
  straightLinkMassFactor_eq_of_abs_eq δm (abs_neg z)

/-- With positive coefficient and nonzero separation the linear-divergence factor alone
suppresses the link in the cutoff limit. -/
theorem tendsto_straightLinkMassFactor_nhds_zero {c z : ℝ} (hc : 0 < c) (hz : z ≠ 0) :
    Tendsto (fun a => straightLinkMassFactor (c / a) z) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (mul_pos hc (abs_pos.mpr hz))
  apply (tendsto_exp_neg_atTop_nhds_zero.comp h).congr
  intro a
  simp only [Function.comp_apply, straightLinkMassFactor_def]
  congr 1
  ring

/-- Exponentiating the self-energy separates the linear mass divergence from the logarithmic
endpoint contribution. The latter remains after removing the factor with mass `c / a`. -/
theorem exp_neg_straightLinkSelfEnergy_eq (c : ℝ) {a z : ℝ} (ha : 0 < a) (hz : a ≤ |z|) :
    exp (-straightLinkSelfEnergy c a z) =
      straightLinkMassFactor (c / a) z * exp (c * (1 + log (|z| / a))) := by
  rw [straightLinkMassFactor_def, ← exp_add, straightLinkSelfEnergy_eq c ha hz]
  congr 1
  ring

/-- With positive self-energy coefficient the exponentiated bare line factor vanishes in the
cutoff limit at fixed nonzero separation. -/
theorem tendsto_exp_neg_straightLinkSelfEnergy_nhds_zero {c z : ℝ} (hc : 0 < c) (hz : z ≠ 0) :
    Tendsto (fun a => exp (-straightLinkSelfEnergy c a z)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_straightLinkSelfEnergy_atTop hc hz)

/-- The inverse of the exponentiated bare line factor diverges at fixed nonzero separation. -/
theorem tendsto_exp_straightLinkSelfEnergy_atTop {c z : ℝ} (hc : 0 < c) (hz : z ≠ 0) :
    Tendsto (fun a => exp (straightLinkSelfEnergy c a z)) (𝓝[>] 0) atTop :=
  tendsto_exp_atTop.comp (tendsto_straightLinkSelfEnergy_atTop hc hz)

/-- If the bare matrix element factorizes into the exponentiated self-energy and a remainder
with a finite limit, the bare limit is zero. The factorization and the finite limit of the
remainder are explicit hypotheses on the regularized matrix elements. -/
theorem tendsto_nhds_zero_of_exp_neg_straightLinkSelfEnergy_smul
    {E : Type*} [TopologicalSpace E] [Zero E] [SMulWithZero ℝ E] [ContinuousSMul ℝ E]
    {c z : ℝ} (hc : 0 < c) (hz : z ≠ 0) {bare residual : ℝ → E} {m : E}
    (hbare : ∀ᶠ a in 𝓝[>] 0, bare a = exp (-straightLinkSelfEnergy c a z) • residual a)
    (hm : Tendsto residual (𝓝[>] 0) (𝓝 m)) : Tendsto bare (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_exp_neg_straightLinkSelfEnergy_nhds_zero hc hz).smul hm
  rw [zero_smul] at h
  exact h.congr' (hbare.mono fun _ ha => ha.symm)

end EpsilonEridani.QFT.Lattice.Quasi

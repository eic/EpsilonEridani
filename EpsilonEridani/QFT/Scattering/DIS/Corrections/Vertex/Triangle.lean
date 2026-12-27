/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.OnShellTriangle
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The infrared logarithm of the on-shell vertex triangle

For a lepton of mass `m` and spacelike transfer `Q2 = -q²`, the scalar triangle with photon
mass `lam` has Feynman denominator `m²(x+y)² + Q2*x*y + lam²(1-x-y)` on the simplex
`x,y ≥ 0`, `x+y ≤ 1`. We use the square coordinates `s = x+y`, `t = x/(x+y)`;
the Jacobian is `s`. This is the scalar denominator in the on-shell QED vertex form factors
(see Peskin and Schroeder, *An Introduction to Quantum Field Theory*, §§6.3–6.4).

The infrared asymptotics is the instance `A(t) = m² + Q2*t*(1-t)` of
`tendsto_onShellTriangleIntegral_sub_log`. This isolates the infrared divergence at finite
lepton mass, including its finite part, without requiring the dilogarithmic evaluation of the
full vertex. The triangle is stripped of the loop normalization and numerator coefficients.
The coefficient is evaluated using `Real.integral_one_sub_sq_inv_eq_artanh` from TauCeti, then
compared to the angular average of `SoftEmission.Basic` to identify the weighted scalar-triangle
coefficient needed for infrared cancellation.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Set Filter MeasureTheory intervalIntegral Lorentz.Vector
open scoped Topology Lorentz.Vector

/-- The effective squared mass of the on-shell vertex triangle at fixed ratio of the two
fermion Feynman parameters. -/
def vertexParameterMassSq (m Q2 t : ℝ) : ℝ := m ^ 2 + Q2 * t * (1 - t)

lemma vertexParameterMassSq_def (m Q2 t : ℝ) :
    vertexParameterMassSq m Q2 t = m ^ 2 + Q2 * t * (1 - t) := (rfl)

@[simp] lemma vertexParameterMassSq_zero_transfer (m t : ℝ) :
    vertexParameterMassSq m 0 t = m ^ 2 := by simp [vertexParameterMassSq_def]

lemma sq_le_vertexParameterMassSq {m Q2 t : ℝ} (hQ : 0 ≤ Q2) (ht : t ∈ Icc 0 1) :
    m ^ 2 ≤ vertexParameterMassSq m Q2 t := by
  rw [vertexParameterMassSq_def]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hQ ht.1) (sub_nonneg.mpr ht.2))

lemma vertexParameterMassSq_pos {m Q2 t : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2)
    (ht : t ∈ Icc 0 1) : 0 < vertexParameterMassSq m Q2 t :=
  (sq_pos_of_ne_zero hm).trans_le (sq_le_vertexParameterMassSq hQ ht)

@[fun_prop] lemma continuous_vertexParameterMassSq (m Q2 : ℝ) :
    Continuous (vertexParameterMassSq m Q2) := by
  unfold vertexParameterMassSq
  fun_prop

/-- The denominator of the triangle in square Feynman coordinates `(t,s)`. -/
def vertexDenominator (m Q2 lam : ℝ) (u : ℝ × ℝ) : ℝ :=
  vertexParameterMassSq m Q2 u.1 * u.2 ^ 2 + lam ^ 2 * (1 - u.2)

lemma vertexDenominator_def (m Q2 lam : ℝ) (u : ℝ × ℝ) : vertexDenominator m Q2 lam u =
    vertexParameterMassSq m Q2 u.1 * u.2 ^ 2 + lam ^ 2 * (1 - u.2) := (rfl)

@[simp] lemma vertexDenominator_zero_transfer (m lam : ℝ) (u : ℝ × ℝ) :
    vertexDenominator m 0 lam u = m ^ 2 * u.2 ^ 2 + lam ^ 2 * (1 - u.2) := by
  rw [vertexDenominator_def, vertexParameterMassSq_zero_transfer]

@[simp] lemma vertexDenominator_zero_regulator (m Q2 : ℝ) (u : ℝ × ℝ) :
    vertexDenominator m Q2 0 u = vertexParameterMassSq m Q2 u.1 * u.2 ^ 2 := by
  simp [vertexDenominator_def]

@[fun_prop] lemma continuous_vertexDenominator (m Q2 : ℝ) :
    Continuous (fun v : ℝ × (ℝ × ℝ) => vertexDenominator m Q2 v.1 v.2) := by
  unfold vertexDenominator
  fun_prop

lemma sq_mul_sq_le_vertexDenominator {m Q2 lam : ℝ} {u : ℝ × ℝ} (hQ : 0 ≤ Q2)
    (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    m ^ 2 * u.2 ^ 2 ≤ vertexDenominator m Q2 lam u := by
  rw [vertexDenominator_def]
  exact (mul_le_mul_of_nonneg_right (sq_le_vertexParameterMassSq hQ hu.1) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2.2)))

/-- Positivity of the vertex denominator away from the zero radial parameter, even when
the photon mass vanishes. -/
lemma vertexDenominator_pos {m Q2 lam : ℝ} {u : ℝ × ℝ} (hm : m ≠ 0)
    (hQ : 0 ≤ Q2) (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    0 < vertexDenominator m Q2 lam u :=
  (mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_pos hu.2.1)).trans_le
    (sq_mul_sq_le_vertexDenominator hQ ⟨hu.1, Ioc_subset_Icc_self hu.2⟩)

/-- The ratio of the zero-transfer denominator to the denominator at spacelike transfer
has bounds independent of the photon mass when the radial parameter is positive. -/
lemma vertexDenominator_ratio_bounds {m Q2 lam : ℝ} {u : ℝ × ℝ} (hm : m ≠ 0)
    (hQ : 0 ≤ Q2) (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    m ^ 2 / (m ^ 2 + Q2) ≤ vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u ∧
    vertexDenominator m 0 lam u / vertexDenominator m Q2 lam u ≤ 1 := by
  have hd := vertexDenominator_pos hm hQ (lam := lam) hu
  have hA : vertexParameterMassSq m Q2 u.1 ≤ m ^ 2 + Q2 := by
    rw [vertexParameterMassSq_def]
    have h₁ : u.1 * (1 - u.1) ≤ 1 := by nlinarith [sq_nonneg u.1, hu.1.2]
    linarith [mul_le_mul_of_nonneg_left h₁ hQ]
  have hle : vertexDenominator m Q2 lam u ≤
      (m ^ 2 + Q2) * u.2 ^ 2 + lam ^ 2 * (1 - u.2) := by
    rw [vertexDenominator_def]
    gcongr
  constructor
  · rw [div_le_div_iff₀ (by positivity) hd, vertexDenominator_zero_transfer]
    nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg m),
      mul_nonneg hQ (mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hu.2.2))]
  · rw [div_le_one hd, vertexDenominator_zero_transfer, vertexDenominator_def]
    gcongr
    exact sq_le_vertexParameterMassSq hQ hu.1

/-- The reduced scalar vertex triangle in square Feynman-parameter coordinates, with a
photon mass regulator. The physical domain is `m ≠ 0`, `Q2 ≥ 0`, `lam > 0`. -/
def vertexTriangleIntegral (m Q2 lam : ℝ) : ℝ :=
  onShellTriangleIntegral (vertexParameterMassSq m Q2) lam

/-- The vertex triangle is the on-shell triangle with the equal-mass profile. -/
lemma vertexTriangleIntegral_eq_onShellTriangleIntegral (m Q2 lam : ℝ) :
    vertexTriangleIntegral m Q2 lam =
      onShellTriangleIntegral (vertexParameterMassSq m Q2) lam := (rfl)

lemma vertexTriangleIntegral_def (m Q2 lam : ℝ) : vertexTriangleIntegral m Q2 lam =
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      s / (vertexParameterMassSq m Q2 t * s ^ 2 + lam ^ 2 * (1 - s)) := by
  rw [vertexTriangleIntegral_eq_onShellTriangleIntegral, onShellTriangleIntegral_def]

/-- Coefficient of `log (1/lam)` in the scalar vertex triangle. -/
def vertexTriangleLogCoefficient (m Q2 : ℝ) : ℝ :=
  onShellTriangleLogCoefficient (vertexParameterMassSq m Q2)

/-- The logarithmic coefficient of the vertex triangle is that of the on-shell triangle with the
equal-mass profile. -/
lemma vertexTriangleLogCoefficient_eq_onShellTriangleLogCoefficient (m Q2 : ℝ) :
    vertexTriangleLogCoefficient m Q2 =
      onShellTriangleLogCoefficient (vertexParameterMassSq m Q2) := (rfl)

lemma vertexTriangleLogCoefficient_def (m Q2 : ℝ) : vertexTriangleLogCoefficient m Q2 =
    ∫ t in (0 : ℝ)..1, (vertexParameterMassSq m Q2 t)⁻¹ := by
  rw [vertexTriangleLogCoefficient_eq_onShellTriangleLogCoefficient,
    onShellTriangleLogCoefficient_def]

@[simp] lemma vertexTriangleLogCoefficient_zero_transfer (m : ℝ) :
    vertexTriangleLogCoefficient m 0 = (m ^ 2)⁻¹ := by
  rw [vertexTriangleLogCoefficient_eq_onShellTriangleLogCoefficient,
    funext (vertexParameterMassSq_zero_transfer m), onShellTriangleLogCoefficient_const]

/-- With a nonzero photon mass the vertex denominator is positive on the whole square. -/
lemma vertexDenominator_pos_of_regulator_ne_zero {m Q2 lam : ℝ} {u : ℝ × ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) (hlam : lam ≠ 0)
    (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : 0 < vertexDenominator m Q2 lam u := by
  rw [vertexDenominator_def]
  exact onShellTriangleDenominator_pos (vertexParameterMassSq_pos hm hQ hu.1) hlam hu.2

/-- The iterated scalar triangle integral is the integral over the square Feynman parameters. -/
theorem vertexTriangleIntegral_eq_integral_prod {m Q2 lam : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2)
    (hlam : lam ≠ 0) : vertexTriangleIntegral m Q2 lam =
    ∫ u : ℝ × ℝ, u.2 / vertexDenominator m Q2 lam u
      ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
  have hcont : ContinuousOn (fun u : ℝ × ℝ => u.2 / vertexDenominator m Q2 lam u)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    apply continuous_snd.continuousOn.div
      ((continuous_vertexDenominator m Q2).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    exact fun u hu => (vertexDenominator_pos_of_regulator_ne_zero hm hQ hlam hu).ne'
  have hint : Integrable (fun u : ℝ × ℝ => u.2 / vertexDenominator m Q2 lam u)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_prod _ hint, vertexTriangleIntegral_def, intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [intervalIntegral.integral_of_le zero_le_one, vertexDenominator_def]

/-- The finite part of the scalar triangle in the photon-mass scheme after subtracting the
logarithm in the same mass units as `lam`. -/
def vertexTriangleFinitePart (m Q2 : ℝ) : ℝ :=
  onShellTriangleFinitePart (vertexParameterMassSq m Q2)

/-- The finite part of the vertex triangle is that of the on-shell triangle with the equal-mass
profile. -/
lemma vertexTriangleFinitePart_eq_onShellTriangleFinitePart (m Q2 : ℝ) :
    vertexTriangleFinitePart m Q2 =
      onShellTriangleFinitePart (vertexParameterMassSq m Q2) := (rfl)

lemma vertexTriangleFinitePart_def (m Q2 : ℝ) : vertexTriangleFinitePart m Q2 =
    ∫ t in (0 : ℝ)..1, Real.log (vertexParameterMassSq m Q2 t) /
      (2 * vertexParameterMassSq m Q2 t) := by
  rw [vertexTriangleFinitePart_eq_onShellTriangleFinitePart, onShellTriangleFinitePart_def]

@[simp] lemma vertexTriangleFinitePart_zero_transfer (m : ℝ) :
    vertexTriangleFinitePart m 0 = Real.log (m ^ 2) / (2 * m ^ 2) := by
  rw [vertexTriangleFinitePart_eq_onShellTriangleFinitePart,
    funext (vertexParameterMassSq_zero_transfer m), onShellTriangleFinitePart_const]

/-- At fixed nonzero lepton mass and spacelike transfer the scalar triangle has exactly a
logarithmic infrared singularity, with a finite remainder given by a one-dimensional integral. -/
theorem tendsto_vertexTriangleIntegral_sub_log {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    Tendsto (fun lam => vertexTriangleIntegral m Q2 lam -
      Real.log lam⁻¹ * vertexTriangleLogCoefficient m Q2) (𝓝[>] 0)
      (𝓝 (vertexTriangleFinitePart m Q2)) := by
  simp only [vertexTriangleIntegral_eq_onShellTriangleIntegral,
    vertexTriangleLogCoefficient_eq_onShellTriangleLogCoefficient,
    vertexTriangleFinitePart_eq_onShellTriangleFinitePart]
  exact tendsto_onShellTriangleIntegral_sub_log (continuous_vertexParameterMassSq m Q2).continuousOn
    fun _ ht => vertexParameterMassSq_pos hm hQ ht

/-- The triangle logarithm coefficient in terms of the half-rapidity parameter `ρ`, whose
square is `Q2 / (4*m² + Q2)`. -/
theorem vertexTriangleLogCoefficient_eq_log {m Q2 : ℝ} (hm : m ≠ 0) (hQ : 0 < Q2) :
    let ρ := vertexHalfRapidityTanh m Q2
    vertexTriangleLogCoefficient m Q2 =
      2 * Real.log ((1 + ρ) / (1 - ρ)) / ((4 * m ^ 2 + Q2) * ρ) := by
  dsimp only
  set ρ := vertexHalfRapidityTanh m Q2
  have hsq : ρ ^ 2 = Q2 / (4 * m ^ 2 + Q2) := vertexHalfRapidityTanh_sq m hQ.le
  obtain ⟨hρ, hρ₁⟩ : ρ ∈ Ioo (0 : ℝ) 1 := vertexHalfRapidityTanh_mem_Ioo hm hQ
  let a := m ^ 2 + Q2 / 4
  have heq : ∀ t : ℝ, vertexParameterMassSq m Q2 t = a * (1 - (2 * ρ * t + -ρ) ^ 2) := by
    intro t
    have hh := (eq_div_iff (by positivity : 4 * m ^ 2 + Q2 ≠ 0)).mp hsq
    rw [vertexParameterMassSq_def]
    dsimp only [a]
    linear_combination (2 * t - 1) ^ 2 / 4 * hh
  let f (u : ℝ) := (1 - u ^ 2)⁻¹
  have hcont : ContinuousOn f (Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_
    have : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    exact this.ne'
  have hint (r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) : IntervalIntegrable f volume 0 r :=
    (hcont.mono (ordConnected_Ioo.uIcc_subset (by norm_num) hr)).intervalIntegrable
  have hpos : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ₁⟩
  have hneg : -ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsplit : (∫ u in -ρ..ρ, f u) = Real.artanh ρ - Real.artanh (-ρ) := by
    rw [← integral_interval_sub_left (hint ρ hpos) (hint (-ρ) hneg)]
    exact congrArg₂ (· - ·) (Real.integral_one_sub_sq_inv_eq_artanh hpos)
      (Real.integral_one_sub_sq_inv_eq_artanh hneg)
  have hden : 4 * m ^ 2 + Q2 = 4 * a := by dsimp [a]; ring
  calc
    _ = a⁻¹ * ∫ t in (0 : ℝ)..1, f (2 * ρ * t + -ρ) := by
      rw [vertexTriangleLogCoefficient_def, ← intervalIntegral.integral_const_mul]
      apply integral_congr
      intro t _
      simp only [heq, mul_inv, f]
    _ = a⁻¹ * ((2 * ρ)⁻¹ * ∫ u in -ρ..ρ, f u) := by
      rw [integral_comp_mul_add f (mul_ne_zero two_ne_zero hρ.ne') (-ρ)]
      have hend : 2 * ρ * 1 + -ρ = ρ := by ring
      simp only [mul_zero, zero_add, hend, smul_eq_mul]
    _ = _ := by
      rw [hsplit, Real.artanh_neg_eq_neg_artanh, Real.artanh_eq_half_log (Ioo_subset_Icc_self hpos),
        hden]
      ring_nf

/-- The soft-real logarithm coefficient equals the difference of the virtual triangle
coefficients at transfer `Q2` and zero transfer, weighted by the soft-limit Dirac numerators
`2 p·p' = 2m² + Q2` and `2m²`. The speed is the invariant relative speed for the two
on-shell momenta. -/
theorem mul_vertexTriangleLogCoefficient_sub_two_eq_chargedLineAngularAverage {m Q2 : ℝ}
    (hm : m ≠ 0) (hQ : 0 ≤ Q2) :
    (2 * m ^ 2 + Q2) * vertexTriangleLogCoefficient m Q2 - 2 =
      chargedLineAngularAverage (vertexRelativeSpeed m Q2) 1 := by
  rcases hQ.eq_or_lt with h | h
  · subst Q2
    simp [hm, vertexTriangleLogCoefficient_zero_transfer]
  have hβ := vertexRelativeSpeed_mem_Ioo hm h
  rw [chargedLineAngularAverage_one (abs_vertexRelativeSpeed_lt_one hm h.le) hβ.1.ne',
    one_add_vertexRelativeSpeed_div_one_sub_vertexRelativeSpeed hm h.le, Real.log_pow,
    vertexTriangleLogCoefficient_eq_log hm h,
    vertexRelativeSpeed_eq_two_mul_vertexHalfRapidityTanh_div_one_add_sq hm h.le]
  set ρ := vertexHalfRapidityTanh m Q2
  have hd : 0 < 4 * m ^ 2 + Q2 := by positivity
  have hρsq : ρ ^ 2 = Q2 / (4 * m ^ 2 + Q2) := vertexHalfRapidityTanh_sq m h.le
  have hρ : 0 < ρ := (vertexHalfRapidityTanh_mem_Ioo hm h).1
  have hsum : (1 + ρ ^ 2) * (4 * m ^ 2 + Q2) = 2 * (2 * m ^ 2 + Q2) := by
    rw [hρsq]
    field_simp [hd.ne']
    ring
  have hweight : 2 * m ^ 2 + Q2 = (1 + ρ ^ 2) * (4 * m ^ 2 + Q2) / 2 := by
    linarith only [hsum]
  rw [hweight]
  field_simp [hρ.ne', hd.ne', (by positivity : 1 + ρ ^ 2 ≠ 0)]
  ring

/-- For two on-shell lepton momenta the weighted virtual triangle logarithm is the
invariant null coefficient of the charged-line eikonal current. -/
theorem mul_vertexTriangleLogCoefficient_sub_two_eq_chargedLineNullCoefficient {m : ℝ}
    {p p' : Lorentz.Vector 3} (hm : m ≠ 0) (hp : ⟪p, p⟫ₘ = m ^ 2)
    (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hQ : 0 ≤ -⟪p - p', p - p'⟫ₘ) :
    2 * ⟪p, p'⟫ₘ * vertexTriangleLogCoefficient m (-⟪p - p', p - p'⟫ₘ) - 2 =
      chargedLineNullCoefficient p p' := by
  have hn : 2 * ⟪p, p'⟫ₘ = 2 * m ^ 2 + (-⟪p - p', p - p'⟫ₘ) := by
    rw [minkowskiProduct_symm p p', minkowskiProduct_eq_of_minkowskiProduct_self_eq hp' hp]
    ring
  rw [hn, chargedLineNullCoefficient_def, invariantRelativeSpeed_eq_vertexRelativeSpeed hp hp']
  exact mul_vertexTriangleLogCoefficient_sub_two_eq_chargedLineAngularAverage hm hQ

end EpsilonEridani.QFT.Scattering.DIS.Corrections

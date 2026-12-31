/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.DipoleKernel
public import EpsilonEridani.QFT.SmallX.Evolution.EmissionPoint
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import EpsilonEridani.Mathematics.MeasureTheory.Integral.DominatedConvergenceExtensions
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The dipole kernel with a cut-off on the daughter dipoles

The leading-order dipole kernel `K(x, y, z) = ‖x - y‖² / (‖x - z‖² ‖z - y‖²)`
(`SmallX.dipoleKernel`) has infinite total emission rate: neither of its singularities, at `z = x`
and at `z = y`, is integrable. This file removes them by a cut-off on the size of the daughter
dipoles and studies the resulting kernel.

The cut-off is relative. For `ε > 0` the kernel `K_ε` (`SmallX.cutoffDipoleKernel`) vanishes when a
daughter dipole `(x, z)` or `(z, y)` is smaller than `ε ‖x - y‖`, and equals `K` otherwise. Such a
cut-off respects the dilatation covariance of `K`: in the complex coordinate `u` of the emission
point that is `0` at the quark and `1` at the antiquark (`SmallX.emissionPoint`), the kernel of
every non-degenerate dipole is `‖x - y‖⁻²` times the same function

`1 / (‖u‖² ‖u - 1‖²)` for `ε ≤ ‖u‖` and `ε ≤ ‖u - 1‖`, and `0` otherwise

(`SmallX.emissionProfile`). The factor `‖x - y‖⁻²` cancels against the area element
`d²z = ‖x - y‖² d²u`, so the total emission rate is the same finite number
`SmallX.cutoffEmissionRate ε` for all non-degenerate dipoles. The kernel of a dipole of zero size
vanishes identically: such a dipole does not emit.
With a cut-off at a fixed transverse length, as in Mueller's original formulation, the rate would
grow logarithmically with the size of the parent and would not be bounded over all dipoles. The
logarithmic divergence of the uncut kernel appears in the bound
`cutoffEmissionRate ε ≤ 8 π (1 + 2 log⁺ (1 / (2 ε)))`.

The same coordinate shows that averages over the emission point of a bounded, uniformly continuous
function that vanishes when the quark, antiquark and emission point coincide are uniformly
continuous in the endpoints of the parent, down to dipoles of zero size. This is what makes
evolution with the cut-off kernel an evolution on a space of uniformly continuous amplitudes. Where
the uncut integral converges, it is the limit of the cut-off ones.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole kernel with an ultraviolet cut-off,
and Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4.

## Main definitions

- `SmallX.cutoffDipoleKernel`: the dipole kernel with a relative cut-off on the daughter dipoles.
- `SmallX.emissionProfile`: the cut-off kernel of the unit dipole, as a function of the relative
  complex coordinate of `SmallX.emissionPoint`.
- `SmallX.cutoffEmissionRate`: the total emission rate.

## Main results

- `SmallX.cutoffDipoleKernel_emissionPoint`: dilatation covariance of the cut-off kernel.
- `SmallX.integral_cutoffDipoleKernel`: all non-degenerate dipoles have the same total emission
  rate, positive by `SmallX.cutoffEmissionRate_pos` and bounded explicitly by
  `SmallX.cutoffEmissionRate_le`.
- `SmallX.integral_emissionProfile_mul_pos`: a non-negative continuous weight that is positive at
  one point outside the cut-off discs has a positive integral against the emission profile.
- `SmallX.mul_le_integral_cutoffDipoleKernel_mul` and
  `SmallX.integral_cutoffDipoleKernel_mul_le_mul`: a pointwise lower or upper bound of a function
  bounds its average over the emission point by the total emission rate times the same constant.
- `SmallX.uniformContinuous_integral_cutoffDipoleKernel_mul`: averages over the emission point of
  a bounded, uniformly continuous function that vanishes when the quark, antiquark and emission
  point coincide are uniformly continuous in the parent dipole.
- `SmallX.tendsto_integral_cutoffDipoleKernel_mul`: removal of the cut-off.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Metric Set Filter
open scoped Topology

variable {x y : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}

/-! ### The cut-off kernel -/

/-- The **cut-off dipole kernel**: the leading-order kernel `SmallX.dipoleKernel x y z`, set to
zero when a daughter dipole `(x, z)` or `(z, y)` is smaller than `ε` times the parent. -/
def cutoffDipoleKernel (ε : ℝ) (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  {w | ε * ‖x - y‖ ≤ ‖x - w‖ ∧ ε * ‖x - y‖ ≤ ‖w - y‖}.indicator (dipoleKernel x y) z

theorem cutoffDipoleKernel_def (ε : ℝ) (x y z : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleKernel ε x y z =
      {w | ε * ‖x - y‖ ≤ ‖x - w‖ ∧ ε * ‖x - y‖ ≤ ‖w - y‖}.indicator (dipoleKernel x y) z :=
  (rfl)

/-- Where both daughter dipoles are large enough, the cut-off kernel is the dipole kernel. -/
theorem cutoffDipoleKernel_of_le {z : EuclideanSpace ℝ (Fin 2)} (hx : ε * ‖x - y‖ ≤ ‖x - z‖)
    (hy : ε * ‖x - y‖ ≤ ‖z - y‖) : cutoffDipoleKernel ε x y z = dipoleKernel x y z :=
  indicator_of_mem (s := {w | ε * ‖x - y‖ ≤ ‖x - w‖ ∧ ε * ‖x - y‖ ≤ ‖w - y‖}) ⟨hx, hy⟩ _

/-- The cut-off kernel vanishes where the daughter dipole at the quark is below the cut-off. -/
theorem cutoffDipoleKernel_of_lt_left {z : EuclideanSpace ℝ (Fin 2)}
    (h : ‖x - z‖ < ε * ‖x - y‖) : cutoffDipoleKernel ε x y z = 0 := by
  simp [cutoffDipoleKernel_def, h.not_ge]

/-- The cut-off kernel vanishes where the daughter dipole at the antiquark is below the cut-off. -/
theorem cutoffDipoleKernel_of_lt_right {z : EuclideanSpace ℝ (Fin 2)}
    (h : ‖z - y‖ < ε * ‖x - y‖) : cutoffDipoleKernel ε x y z = 0 := by
  simp [cutoffDipoleKernel_def, h.not_ge]

/-- The cut-off kernel is non-negative. -/
theorem cutoffDipoleKernel_nonneg (ε : ℝ) (x y z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cutoffDipoleKernel ε x y z :=
  indicator_nonneg (fun _ _ ↦ dipoleKernel_nonneg _ _ _) _

/-- The cut-off only removes emission: the cut-off kernel is at most the dipole kernel. -/
theorem cutoffDipoleKernel_le (ε : ℝ) (x y z : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleKernel ε x y z ≤ dipoleKernel x y z :=
  indicator_le_self' (fun _ _ ↦ dipoleKernel_nonneg _ _ _) _

/-- The cut-off kernel is symmetric under exchange of the quark and the antiquark. -/
theorem cutoffDipoleKernel_comm (ε : ℝ) (x y z : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleKernel ε x y z = cutoffDipoleKernel ε y x z := by
  simp only [cutoffDipoleKernel_def, indicator_apply, mem_ofPred_eq, dipoleKernel_comm x y,
    norm_sub_rev x y, norm_sub_rev x z, norm_sub_rev z y, and_comm]

/-- A dipole of zero size does not emit. -/
@[simp]
theorem cutoffDipoleKernel_self (ε : ℝ) (x z : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleKernel ε x x z = 0 := by
  simp [cutoffDipoleKernel_def]

/-- The cut-off kernel vanishes at the quark, for every `ε`. -/
@[simp]
theorem cutoffDipoleKernel_self_left (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleKernel ε x y x = 0 := by
  simp [cutoffDipoleKernel_def, indicator_apply]

/-- The cut-off kernel vanishes at the antiquark, for every `ε`. -/
@[simp]
theorem cutoffDipoleKernel_self_right (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    cutoffDipoleKernel ε x y y = 0 := by
  simp [cutoffDipoleKernel_def, indicator_apply]

private theorem measurableSet_cutoffRegion (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet {w | ε * ‖x - y‖ ≤ ‖x - w‖ ∧ ε * ‖x - y‖ ≤ ‖w - y‖} :=
  (measurableSet_le measurable_const (by fun_prop : Measurable fun w ↦ ‖x - w‖)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun w ↦ ‖w - y‖))

/-- The cut-off kernel is measurable in the emission point. -/
@[fun_prop]
theorem measurable_cutoffDipoleKernel (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable (cutoffDipoleKernel ε x y) :=
  (measurable_dipoleKernel x y).indicator (measurableSet_cutoffRegion ε x y)

/-- The **emission profile**: the cut-off dipole kernel of the dipole with quark at `0` and
antiquark at `1`, as a function of the complex coordinate `u` of the emitted gluon,
`1 / (‖u‖² ‖u - 1‖²)` where `ε ≤ ‖u‖` and `ε ≤ ‖u - 1‖`, and `0` elsewhere. -/
def emissionProfile (ε : ℝ) (u : ℂ) : ℝ :=
  {v : ℂ | ε ≤ ‖v‖ ∧ ε ≤ ‖v - 1‖}.indicator (fun v ↦ (‖v‖ ^ 2 * ‖v - 1‖ ^ 2)⁻¹) u

theorem emissionProfile_def (ε : ℝ) (u : ℂ) : emissionProfile ε u =
    {v : ℂ | ε ≤ ‖v‖ ∧ ε ≤ ‖v - 1‖}.indicator (fun v ↦ (‖v‖ ^ 2 * ‖v - 1‖ ^ 2)⁻¹) u := (rfl)

/-- Where both daughter dipoles are large enough, the emission profile is the dipole kernel of the
unit dipole. -/
theorem emissionProfile_of_le {u : ℂ} (h₀ : ε ≤ ‖u‖) (h₁ : ε ≤ ‖u - 1‖) :
    emissionProfile ε u = (‖u‖ ^ 2 * ‖u - 1‖ ^ 2)⁻¹ :=
  indicator_of_mem (s := {v : ℂ | ε ≤ ‖v‖ ∧ ε ≤ ‖v - 1‖}) ⟨h₀, h₁⟩ _

/-- The emission profile vanishes where the daughter dipole at the quark is below the cut-off. -/
theorem emissionProfile_of_lt_left {u : ℂ} (h : ‖u‖ < ε) : emissionProfile ε u = 0 := by
  simp [emissionProfile_def, h.not_ge]

/-- The emission profile vanishes where the daughter dipole at the antiquark is below the
cut-off. -/
theorem emissionProfile_of_lt_right {u : ℂ} (h : ‖u - 1‖ < ε) : emissionProfile ε u = 0 := by
  simp [emissionProfile_def, h.not_ge]

/-- The emission profile is non-negative. -/
theorem emissionProfile_nonneg (ε : ℝ) (u : ℂ) : 0 ≤ emissionProfile ε u :=
  indicator_nonneg (fun _ _ ↦ by positivity) _

/-- The emission profile is symmetric under exchange of the quark and the antiquark. -/
@[simp]
theorem emissionProfile_one_sub (ε : ℝ) (u : ℂ) :
    emissionProfile ε (1 - u) = emissionProfile ε u := by
  simp [emissionProfile_def, indicator_apply, norm_sub_rev 1 u, and_comm, mul_comm]

/-- The emission profile is measurable. -/
@[fun_prop]
theorem measurable_emissionProfile (ε : ℝ) : Measurable (emissionProfile ε) :=
  Measurable.indicator (by fun_prop) <|
    (measurableSet_le measurable_const (by fun_prop : Measurable fun v : ℂ ↦ ‖v‖)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun v : ℂ ↦ ‖v - 1‖))

/-- **The cut-off kernel is dilatation covariant.** In the coordinate relative to the parent dipole,
the cut-off kernel of every non-degenerate dipole is `‖x - y‖⁻²` times the same function, the
emission profile. -/
theorem cutoffDipoleKernel_emissionPoint (ε : ℝ) (hxy : x ≠ y) (u : ℂ) :
    cutoffDipoleKernel ε x y (emissionPoint x y u) = (‖x - y‖ ^ 2)⁻¹ * emissionProfile ε u := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h (t : ℝ) : ε * ‖x - y‖ ≤ ‖x - y‖ * t ↔ ε ≤ t := by
    rw [mul_comm, mul_le_mul_iff_right₀ hr]
  simp only [cutoffDipoleKernel_def, emissionProfile_def, indicator_apply, mem_ofPred_eq,
    norm_sub_emissionPoint, norm_emissionPoint_sub, h, dipoleKernel_def, mul_ite, mul_zero]
  congr 1
  field_simp

/-- An integral over the emission point against the cut-off kernel is an integral over the relative
coordinate against the emission profile. This also holds for a dipole of zero size when the
integrand vanishes at its position. -/
theorem integral_cutoffDipoleKernel_mul (ε : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : x = y → g x = 0) :
    ∫ z, cutoffDipoleKernel ε x y z * g z = ∫ u, emissionProfile ε u * g (emissionPoint x y u) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [hg rfl]
  have hr : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
  have h := (measurableEmbedding_emissionPoint hxy).integral_map (μ := volume)
    fun z ↦ cutoffDipoleKernel ε x y z * g z
  rw [map_emissionPoint_volume hxy, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hr] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [cutoffDipoleKernel_emissionPoint ε hxy]
  rw [mul_assoc, mul_inv_cancel_left₀ hr]

/-! ### The total emission rate -/

/-- Majorant of the emission profile on the half-plane nearer to the quark. -/
private def quarkMajorant (ε : ℝ) (u : ℂ) : ℝ :=
  (ball 0 (1 / 2) \ closedBall 0 ε).indicator (fun v ↦ 4 * ‖v‖ ^ (-2 : ℝ)) u +
    (closedBall 0 (1 / 2))ᶜ.indicator (fun v ↦ ‖v‖ ^ (-4 : ℝ)) u

private theorem quarkMajorant_nonneg (ε : ℝ) (u : ℂ) : 0 ≤ quarkMajorant ε u :=
  add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
    (indicator_nonneg (fun _ _ ↦ by positivity) _)

private theorem le_quarkMajorant {u : ℂ} {s : ℝ} (hε : 0 < ε) (hu : ε < ‖u‖) (hu' : ‖u‖ ≠ 1 / 2)
    (hs : ‖u‖ ≤ s) (h1 : 1 ≤ ‖u‖ + s) : (‖u‖ ^ 2 * s ^ 2)⁻¹ ≤ quarkMajorant ε u := by
  have hu0 : 0 < ‖u‖ := hε.trans hu
  have h2 : ‖u‖ ^ (-2 : ℝ) = (‖u‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
  have h4 : ‖u‖ ^ (-4 : ℝ) = (‖u‖ ^ 4)⁻¹ := by rw [Real.rpow_neg hu0.le, Real.rpow_ofNat]
  rcases hu'.lt_or_gt with h | h
  · rw [quarkMajorant, indicator_of_mem (by simpa using ⟨by linarith, hu⟩),
      indicator_of_notMem (by simpa using by linarith), add_zero, h2, ← inv_inv (4 : ℝ), ← mul_inv,
      mul_comm (4 : ℝ)⁻¹]
    gcongr
    nlinarith
  · rw [quarkMajorant, indicator_of_notMem (by simpa using fun h' ↦ absurd h' (by linarith)),
      indicator_of_mem (by simpa using by linarith), zero_add, h4]
    gcongr
    nlinarith [pow_le_pow_left₀ hu0.le hs 2, sq_nonneg ‖u‖]

private theorem emissionProfile_le (hε : 0 < ε) :
    ∀ᵐ u, emissionProfile ε u ≤ quarkMajorant ε u + quarkMajorant ε (u - 1) := by
  -- The circles on which the majorant fails have measure zero.
  have hne (c : ℂ) (r : ℝ) : ∀ᵐ u : ℂ, ‖u - c‖ ≠ r := by
    simpa [ae_iff, sphere, dist_eq_norm] using Measure.addHaar_sphere volume c r
  filter_upwards [hne 0 ε, hne 1 ε, hne 0 (1 / 2), hne 1 (1 / 2)] with u h₀ h₁ h₀' h₁'
  rw [sub_zero] at h₀ h₀'
  refine indicator_apply_le' (fun hu ↦ ?_) fun _ ↦
    add_nonneg (quarkMajorant_nonneg _ _) (quarkMajorant_nonneg _ _)
  have h : 1 ≤ ‖u‖ + ‖u - 1‖ := by simpa using norm_sub_le u (u - 1)
  rcases le_total ‖u‖ ‖u - 1‖ with h' | h'
  · exact (le_quarkMajorant hε (hu.1.lt_of_ne' h₀) h₀' h' h).trans
      (le_add_of_nonneg_right (quarkMajorant_nonneg _ _))
  · rw [mul_comm]
    exact (le_quarkMajorant hε (hu.2.lt_of_ne' h₁) h₁' h' (by linarith)).trans
      (le_add_of_nonneg_left (quarkMajorant_nonneg _ _))

private theorem integrableOn_annulus (hε : 0 < ε) :
    IntegrableOn (fun v : ℂ ↦ 4 * ‖v‖ ^ (-2 : ℝ)) (ball 0 (1 / 2) \ closedBall 0 ε) := by
  simpa [IntegrableOn] using
    (TauCeti.integrableOn_annulus_norm_sub_rpow (mu := volume) (-2) (0 : ℂ) hε (1 / 2)).const_mul 4

private theorem integrableOn_compl_closedBall :
    IntegrableOn (fun v : ℂ ↦ ‖v‖ ^ (-4 : ℝ)) (closedBall 0 (1 / 2))ᶜ :=
  (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num)).2
    (by rw [Complex.finrank_real_complex]; norm_num)

private theorem integrable_quarkMajorant (hε : 0 < ε) : Integrable (quarkMajorant ε) :=
  ((integrableOn_annulus hε).integrable_indicator
    (measurableSet_ball.diff measurableSet_closedBall)).add
    (integrableOn_compl_closedBall.integrable_indicator measurableSet_closedBall.compl)

private theorem integral_quarkMajorant (hε : 0 < ε) :
    ∫ u, quarkMajorant ε u = 4 * Real.pi * (1 + 2 * Real.posLog (2 * ε)⁻¹) := by
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hs : MeasurableSet (ball (0 : ℂ) (1 / 2) \ closedBall 0 ε) :=
    measurableSet_ball.diff measurableSet_closedBall
  have hann : ∫ v in ball (0 : ℂ) (1 / 2) \ closedBall 0 ε, ‖v‖ ^ (-2 : ℝ) =
      2 * Real.pi * Real.posLog (2 * ε)⁻¹ := by
    rcases le_or_gt ε (1 / 2) with h | h
    · have := TauCeti.integral_annulus_norm_rpow_neg_finrank (E := ℂ) (mu := volume) hε h
      rw [Complex.finrank_real_complex, hball, Nat.cast_ofNat] at this
      rw [this, Real.posLog_eq_log]
      · congr 2
        field_simp
      · rw [abs_of_pos (by positivity), one_le_inv₀ (by positivity)]
        linarith
    · rw [sdiff_eq_empty.2 (ball_subset_closedBall.trans (closedBall_subset_closedBall h.le)),
        setIntegral_empty, Real.posLog_eq_zero_iff _ |>.2, mul_zero]
      rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
      linarith
  have hout : ∫ v in (closedBall (0 : ℂ) (1 / 2))ᶜ, ‖v‖ ^ (-4 : ℝ) = 4 * Real.pi := by
    rw [TauCeti.integral_norm_rpow_compl_closedBall
      (by rw [Complex.finrank_real_complex]; norm_num) (by norm_num), hball,
      Complex.finrank_real_complex, show ((2 : ℕ) : ℝ) + -4 = -(2 : ℕ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
    ring
  simp only [quarkMajorant]
  rw [integral_add ((integrableOn_annulus hε).integrable_indicator hs)
      (integrableOn_compl_closedBall.integrable_indicator measurableSet_closedBall.compl),
    integral_indicator hs, integral_indicator measurableSet_closedBall.compl, integral_const_mul,
    hann, hout]
  ring

/-- With a positive cut-off, the emission profile is integrable. -/
theorem integrable_emissionProfile (hε : 0 < ε) : Integrable (emissionProfile ε) := by
  refine ((integrable_quarkMajorant hε).add ((integrable_quarkMajorant hε).comp_sub_right 1)).mono'
    (by fun_prop) ((emissionProfile_le hε).mono fun u hu ↦ ?_)
  rwa [Real.norm_of_nonneg (emissionProfile_nonneg ε u)]

/-- The **total emission rate** of a dipole with the cut-off `ε > 0`, in units of `αbar / (2 π)`:
the integral of the cut-off kernel over the emission point, which does not depend on the
non-degenerate dipole by `SmallX.integral_cutoffDipoleKernel`. For `ε ≤ 0` nothing is cut off, the
emission profile is not integrable, and this is the junk value `0` of the Bochner integral, not the
divergent rate. -/
def cutoffEmissionRate (ε : ℝ) : ℝ :=
  ∫ u, emissionProfile ε u

theorem cutoffEmissionRate_def (ε : ℝ) : cutoffEmissionRate ε = ∫ u, emissionProfile ε u := (rfl)

/-- The total emission rate is non-negative. -/
theorem cutoffEmissionRate_nonneg (ε : ℝ) : 0 ≤ cutoffEmissionRate ε :=
  integral_nonneg (emissionProfile_nonneg ε)

/-- The integral against the emission profile of a non-negative continuous function `g` is positive
if `g` is positive at one point where both daughter dipoles are larger than the cut-off. -/
theorem integral_emissionProfile_mul_pos (hε : 0 < ε) {g : ℂ → ℝ} (hg : Continuous g)
    (hg₀ : ∀ u, 0 ≤ g u) (hi : Integrable fun u ↦ emissionProfile ε u * g u) {u₀ : ℂ}
    (h₀ : ε < ‖u₀‖) (h₁ : ε < ‖u₀ - 1‖) (hu₀ : 0 < g u₀) :
    0 < ∫ u, emissionProfile ε u * g u := by
  rw [integral_pos_iff_support_of_nonneg
    (fun u ↦ mul_nonneg (emissionProfile_nonneg ε u) (hg₀ u)) hi]
  -- The integrand is positive on an open set that contains `u₀`.
  have ho : IsOpen {u : ℂ | (ε < ‖u‖ ∧ ε < ‖u - 1‖) ∧ 0 < g u} :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℂ ↦ ‖u‖)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℂ ↦ ‖u - 1‖))).inter
      (isOpen_lt continuous_const hg)
  refine (ho.measure_pos volume ⟨u₀, ⟨h₀, h₁⟩, hu₀⟩).trans_le (measure_mono fun u hu ↦ ?_)
  have h₂ := hε.trans hu.1.1
  have h₃ := hε.trans hu.1.2
  have h₄ : 0 < g u := hu.2
  rw [Function.mem_support, emissionProfile_of_le hu.1.1.le hu.1.2.le]
  positivity

/-- With a positive cut-off the total emission rate is positive. -/
theorem cutoffEmissionRate_pos (hε : 0 < ε) : 0 < cutoffEmissionRate ε := by
  have h₀ : ε < ‖((ε + 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h₁ : ε < ‖((ε + 2 : ℝ) : ℂ) - 1‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  simpa [cutoffEmissionRate_def] using integral_emissionProfile_mul_pos hε (g := fun _ ↦ 1)
    continuous_const (fun _ ↦ zero_le_one) (by simpa using integrable_emissionProfile hε) h₀ h₁
    one_pos

/-- **Every non-degenerate dipole has the same total emission rate**: the integral of the cut-off
kernel over the emission point does not depend on the endpoints. The content is in `ε > 0`; for
`ε ≤ 0` the kernel is not integrable and both sides are `0`. -/
theorem integral_cutoffDipoleKernel (ε : ℝ) (hxy : x ≠ y) :
    ∫ z, cutoffDipoleKernel ε x y z = cutoffEmissionRate ε := by
  simpa [cutoffEmissionRate_def] using
    integral_cutoffDipoleKernel_mul ε (g := fun _ ↦ 1) fun h ↦ absurd h hxy

/-- **Explicit bound on the total emission rate**, logarithmic in the cut-off:
`8 π (1 + 2 log⁺ (1 / (2 ε)))`. -/
theorem cutoffEmissionRate_le (hε : 0 < ε) :
    cutoffEmissionRate ε ≤ 8 * Real.pi * (1 + 2 * Real.posLog (2 * ε)⁻¹) := by
  have hi := integrable_quarkMajorant hε
  calc cutoffEmissionRate ε
      ≤ ∫ u, (quarkMajorant ε u + quarkMajorant ε (u - 1)) :=
        integral_mono_ae (integrable_emissionProfile hε) (hi.add (hi.comp_sub_right 1))
          (emissionProfile_le hε)
    _ = 8 * Real.pi * (1 + 2 * Real.posLog (2 * ε)⁻¹) := by
        rw [integral_add hi (hi.comp_sub_right 1),
          integral_sub_right_eq_self (quarkMajorant ε) 1, integral_quarkMajorant hε]
        ring

/-- With a positive cut-off the kernel is integrable over the emission point: the cut-off removes
both singularities of `SmallX.dipoleKernel`. -/
theorem integrable_cutoffDipoleKernel (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (cutoffDipoleKernel ε x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [funext (cutoffDipoleKernel_self ε x)]
  have hδ : 0 < ε * ‖x - y‖ := mul_pos hε (norm_pos_iff.2 (sub_ne_zero.2 hxy))
  -- The cut-off region is the complement of two balls about the singular points.
  have hs : {w | ε * ‖x - y‖ ≤ ‖x - w‖ ∧ ε * ‖x - y‖ ≤ ‖w - y‖} =
      (ball x (ε * ‖x - y‖) ∪ ball y (ε * ‖x - y‖))ᶜ := by
    ext w
    simp [dist_eq_norm, norm_sub_rev w x]
  refine ((integrableOn_dipoleKernel_compl_union_ball x y hδ).integrable_indicator
    (measurableSet_ball.union measurableSet_ball).compl).congr (ae_of_all _ fun z ↦ ?_)
  rw [cutoffDipoleKernel_def, hs]

/-! ### Averages over the emission point -/

/-- The integral against the cut-off kernel of a function bounded by `C` is bounded by `C` times the
total emission rate. -/
theorem norm_integral_cutoffDipoleKernel_mul_le (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 2))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    ‖∫ z, cutoffDipoleKernel ε x y z * g z‖ ≤ cutoffEmissionRate ε * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rcases eq_or_ne x y with rfl | hxy
  · simpa using mul_nonneg (cutoffEmissionRate_nonneg ε) hC0
  rw [← integral_cutoffDipoleKernel ε hxy, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_cutoffDipoleKernel hε x y).mul_const C)
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (cutoffDipoleKernel_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hC z) (cutoffDipoleKernel_nonneg _ _ _ _)

/-- The integral against the cut-off kernel of a function that is at least `c` is at least `c` times
the total emission rate. A dipole of zero size does not emit, so for it the bound requires
`c ≤ 0`. -/
theorem mul_le_integral_cutoffDipoleKernel_mul (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {c : ℝ} (hg : Integrable fun z ↦ cutoffDipoleKernel ε x y z * g z) (hc : ∀ z, c ≤ g z)
    (h₀ : x = y → c ≤ 0) :
    cutoffEmissionRate ε * c ≤ ∫ z, cutoffDipoleKernel ε x y z * g z := by
  rcases eq_or_ne x y with rfl | hxy
  · simpa using mul_nonpos_of_nonneg_of_nonpos (cutoffEmissionRate_nonneg ε) (h₀ rfl)
  rw [← integral_cutoffDipoleKernel ε hxy, ← integral_mul_const]
  exact integral_mono ((integrable_cutoffDipoleKernel hε x y).mul_const _) hg fun z ↦
    mul_le_mul_of_nonneg_left (hc z) (cutoffDipoleKernel_nonneg ε x y z)

/-- The integral against the cut-off kernel of a function that is at most `c` is at most `c` times
the total emission rate. A dipole of zero size does not emit, so for it the bound requires
`0 ≤ c`. -/
theorem integral_cutoffDipoleKernel_mul_le_mul (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {c : ℝ} (hg : Integrable fun z ↦ cutoffDipoleKernel ε x y z * g z) (hc : ∀ z, g z ≤ c)
    (h₀ : x = y → 0 ≤ c) :
    ∫ z, cutoffDipoleKernel ε x y z * g z ≤ cutoffEmissionRate ε * c := by
  have h := mul_le_integral_cutoffDipoleKernel_mul hε (g := fun z ↦ -g z) (c := -c)
    (by simpa only [mul_neg] using hg.fun_neg) (fun z ↦ neg_le_neg (hc z))
    fun hxy ↦ neg_nonpos.2 (h₀ hxy)
  simpa only [mul_neg, integral_neg, neg_le_neg_iff] using h

/-- **Averages over the emission point are uniformly continuous in the parent dipole.** If `b x y z`
is bounded, uniformly continuous in the three positions together, and vanishes when they coincide,
its integral over `z` against the cut-off kernel is uniformly continuous in `(x, y)`, including at
the dipoles of zero size. -/
theorem uniformContinuous_integral_cutoffDipoleKernel_mul (hε : 0 < ε)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ b p.1.1 p.1.2 p.2) {C : ℝ}
    (hC : ∀ x y z, ‖b x y z‖ ≤ C) (h0 : ∀ x, b x x x = 0) :
    UniformContinuous (Function.uncurry fun x y ↦ ∫ z, cutoffDipoleKernel ε x y z * b x y z) := by
  have hcoord : (Function.uncurry fun x y ↦ ∫ z, cutoffDipoleKernel ε x y z * b x y z) =
      fun p ↦ ∫ u, emissionProfile ε u * b p.1 p.2 (emissionPoint p.1 p.2 u) :=
    funext fun p ↦ integral_cutoffDipoleKernel_mul ε fun h ↦ by rw [← h, h0]
  rw [hcoord]
  refine uniformContinuous_of_dominated (bound := fun u ↦ emissionProfile ε u * C) (fun p ↦ ?_)
    (fun p ↦ ae_of_all _ fun u ↦ ?_) ((integrable_emissionProfile hε).mul_const C)
    (ae_of_all _ fun u ↦ ?_)
  · have : Continuous fun u ↦ b p.1 p.2 (emissionPoint p.1 p.2 u) :=
      hb.continuous.comp (continuous_const.prodMk (continuous_emissionPoint p.1 p.2))
    exact (measurable_emissionProfile ε).aestronglyMeasurable.mul this.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (emissionProfile_nonneg ε u)]
    exact mul_le_mul_of_nonneg_left (hC _ _ _) (emissionProfile_nonneg ε u)
  · exact (hb.comp (uniformContinuous_id.prodMk (uniformContinuous_emissionPoint u))).const_mul' _

/-! ### Removing the cut-off -/

/-- As the cut-off is removed, the allowed regions of the emission point exhaust the plane up to
the two endpoints of the parent. -/
private theorem aecover_cutoffRegion (x y : EuclideanSpace ℝ (Fin 2)) :
    AECover volume (𝓝 0)
      fun ε : ℝ ↦ {w | ε * ‖x - y‖ ≤ ‖x - w‖ ∧ ε * ‖x - y‖ ≤ ‖w - y‖} where
  ae_eventually_mem := by
    have ht : Tendsto (fun ε : ℝ ↦ ε * ‖x - y‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const ‖x - y‖).tendsto (0 : ℝ)
    filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume y] with z hx hy
    exact (ht.eventually_le_const (norm_pos_iff.2 (sub_ne_zero.2 hx.symm))).and
      (ht.eventually_le_const (norm_pos_iff.2 (sub_ne_zero.2 hy)))
  measurableSet ε := measurableSet_cutoffRegion ε x y

/-- **Removal of the cut-off.** If the dipole kernel times `g` is integrable, the cut-off integrals
converge to the full one as `ε → 0`. -/
theorem tendsto_integral_cutoffDipoleKernel_mul {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Integrable fun z ↦ dipoleKernel x y z * g z) :
    Tendsto (fun ε ↦ ∫ z, cutoffDipoleKernel ε x y z * g z) (𝓝 0)
      (𝓝 (∫ z, dipoleKernel x y z * g z)) := by
  refine ((aecover_cutoffRegion x y).integral_tendsto_of_countably_generated hg).congr fun ε ↦ ?_
  rw [← integral_indicator (measurableSet_cutoffRegion ε x y)]
  simp only [cutoffDipoleKernel_def, indicator_apply, ite_mul, zero_mul]

end SmallX
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.DipoleKernel
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import EpsilonEridani.Mathematics.MeasureTheory.Integral.DominatedConvergenceExtensions
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.Haar.DistribChar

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
every dipole is the same function

`1 / (‖u‖² ‖u - 1‖²)` for `ε ≤ ‖u‖` and `ε ≤ ‖u - 1‖`, and `0` otherwise

(`SmallX.emissionProfile`). The total emission rate is therefore the same finite number
`SmallX.cutoffEmissionRate ε` for all dipoles. With a cut-off at a fixed transverse length, as in
Mueller's original formulation, the rate would grow logarithmically with the size of the parent and
would not be bounded over all dipoles. The logarithmic divergence of the uncut kernel appears in the
bound `cutoffEmissionRate ε ≤ 8 π (1 + 2 log⁺ (1 / (2 ε)))`.

The same coordinate shows that averages of a bounded, uniformly continuous function over the
emission point are uniformly continuous in the endpoints of the parent, down to dipoles of zero
size. This is what makes evolution with the cut-off kernel an evolution on a space of uniformly
continuous amplitudes. Where the uncut integral converges, it is the limit of the cut-off ones.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole kernel with an ultraviolet cut-off,
and Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4.

## Main definitions

- `SmallX.cutoffDipoleKernel`: the dipole kernel with a relative cut-off on the daughter dipoles.
- `SmallX.emissionPoint`: the transverse position with a given complex coordinate relative to a
  dipole.
- `SmallX.emissionProfile`: the cut-off kernel of the unit dipole in that coordinate.
- `SmallX.cutoffEmissionRate`: the total emission rate.

## Main results

- `SmallX.cutoffDipoleKernel_emissionPoint`: dilatation covariance of the cut-off kernel.
- `SmallX.integral_cutoffDipoleKernel`: all non-degenerate dipoles have the same total emission
  rate, bounded explicitly by `SmallX.cutoffEmissionRate_le`.
- `SmallX.uniformContinuous_integral_cutoffDipoleKernel_mul`: averages over the emission point are
  uniformly continuous in the parent dipole.
- `SmallX.tendsto_integral_cutoffDipoleKernel_mul`: removal of the cut-off.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Metric Set Filter
open scoped Topology

/-! ### The emission point in units of the parent dipole -/

/-- The identification of the transverse plane with the complex plane. -/
private def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The transverse position with complex coordinate `u` relative to the dipole `(x, y)`: the image
of `u` under the orientation-preserving similarity of the plane that takes `0` to the quark `x` and
`1` to the antiquark `y`. -/
def emissionPoint (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  x + planeEquiv.symm (u * planeEquiv (y - x))

/-- The emission point in terms of the identification of the transverse plane with `ℂ` by the
orthonormal basis `1, i`. -/
theorem emissionPoint_def (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    emissionPoint x y u = x + Complex.orthonormalBasisOneI.repr
      (u * Complex.orthonormalBasisOneI.repr.symm (y - x)) :=
  (rfl)

variable {x y : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}

/-- The relative coordinate of the quark is `0`. -/
@[simp]
theorem emissionPoint_zero (x y : EuclideanSpace ℝ (Fin 2)) : emissionPoint x y 0 = x := by
  simp [emissionPoint]

/-- The relative coordinate of the antiquark is `1`. -/
@[simp]
theorem emissionPoint_one (x y : EuclideanSpace ℝ (Fin 2)) : emissionPoint x y 1 = y := by
  simp [emissionPoint]

/-- Every emission point of a dipole of zero size is the position of the dipole. -/
@[simp]
theorem emissionPoint_self (x : EuclideanSpace ℝ (Fin 2)) (u : ℂ) : emissionPoint x x u = x := by
  simp [emissionPoint]

/-- The daughter dipole at the quark has size `‖x - y‖ ‖u‖`. -/
@[simp]
theorem norm_sub_emissionPoint (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    ‖x - emissionPoint x y u‖ = ‖x - y‖ * ‖u‖ := by
  rw [emissionPoint, sub_add_cancel_left, norm_neg, LinearIsometryEquiv.norm_map, norm_mul,
    LinearIsometryEquiv.norm_map, norm_sub_rev y x, mul_comm]

/-- The daughter dipole at the antiquark has size `‖x - y‖ ‖u - 1‖`. -/
@[simp]
theorem norm_emissionPoint_sub (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    ‖emissionPoint x y u - y‖ = ‖x - y‖ * ‖u - 1‖ := by
  have h : emissionPoint x y u - y = planeEquiv.symm ((u - 1) * planeEquiv (y - x)) := by
    rw [sub_mul, one_mul, map_sub, LinearIsometryEquiv.symm_apply_apply, emissionPoint]
    abel
  rw [h, LinearIsometryEquiv.norm_map, norm_mul, LinearIsometryEquiv.norm_map, norm_sub_rev y x,
    mul_comm]

/-- At a fixed relative coordinate, the emission point is uniformly continuous in the endpoints of
the parent dipole. -/
theorem uniformContinuous_emissionPoint (u : ℂ) :
    UniformContinuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      emissionPoint p.1 p.2 u :=
  uniformContinuous_fst.add <| planeEquiv.symm.isometry.uniformContinuous.comp <|
    (planeEquiv.isometry.uniformContinuous.comp
      (uniformContinuous_snd.sub uniformContinuous_fst)).const_mul' u

/-- The emission point is continuous in its relative coordinate. -/
@[fun_prop]
theorem continuous_emissionPoint (x y : EuclideanSpace ℝ (Fin 2)) :
    Continuous (emissionPoint x y) := by
  unfold emissionPoint
  fun_prop

/-- For a non-degenerate dipole, the relative coordinate is a homeomorphic coordinate on the plane,
so the emission point is a measurable embedding. -/
theorem measurableEmbedding_emissionPoint (hxy : x ≠ y) :
    MeasurableEmbedding (emissionPoint x y) := by
  have h0 : planeEquiv (y - x) ≠ 0 := by simpa [sub_eq_zero] using hxy.symm
  exact ((Homeomorph.mulRight₀ _ h0).trans <| planeEquiv.symm.toHomeomorph.trans <|
    Homeomorph.addLeft x).measurableEmbedding

/-- In the relative coordinate of a dipole, the area element is measured in units of the squared
dipole size. -/
theorem map_emissionPoint_volume (hxy : x ≠ y) :
    (volume : Measure ℂ).map (emissionPoint x y) =
      ENNReal.ofReal (‖x - y‖ ^ 2)⁻¹ • volume := by
  have h0 : planeEquiv (y - x) ≠ 0 := by simpa [sub_eq_zero] using hxy.symm
  have hsmul : (volume : Measure ℂ).map (Units.mk0 _ h0 • ·) =
      ENNReal.ofReal (‖x - y‖ ^ 2)⁻¹ • volume := by
    rw [Measure.map_smul_eq_inv_distribHaarChar_smul, distribHaarChar_complex_eq]
    have hnn : (‖((Units.mk0 _ h0 : ℂˣ) : ℂ)‖₊ ^ Module.finrank ℝ ℂ)⁻¹ =
        Real.toNNReal (‖x - y‖ ^ 2)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ (by positivity)]
      simp only [Units.val_mk0, Complex.finrank_real_complex, NNReal.coe_inv, NNReal.coe_pow,
        coe_nnNorm, LinearIsometryEquiv.norm_map, norm_sub_rev y x]
    rw [hnn]
    rfl
  have hiso : MeasurePreserving fun u : ℂ ↦ x + planeEquiv.symm u :=
    (measurePreserving_add_left volume x).comp planeEquiv.symm.measurePreserving
  have hcomp : emissionPoint x y =
      (fun u : ℂ ↦ x + planeEquiv.symm u) ∘ (Units.mk0 _ h0 • ·) := by
    ext1 u
    simp [emissionPoint, Units.smul_def, mul_comm]
  rw [hcomp, ← Measure.map_map hiso.measurable (measurable_const_smul _), hsmul,
    Measure.map_smul _ hiso.aemeasurable, hiso.map_eq]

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

/-- The emission profile is non-negative. -/
theorem emissionProfile_nonneg (ε : ℝ) (u : ℂ) : 0 ≤ emissionProfile ε u :=
  indicator_nonneg (fun _ _ ↦ by positivity) _

/-- The emission profile is measurable. -/
@[fun_prop]
theorem measurable_emissionProfile (ε : ℝ) : Measurable (emissionProfile ε) :=
  Measurable.indicator (by fun_prop) <|
    (measurableSet_le measurable_const (by fun_prop : Measurable fun v : ℂ ↦ ‖v‖)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun v : ℂ ↦ ‖v - 1‖))

/-- **The cut-off kernel is dilatation covariant.** In units of the parent dipole, the cut-off
kernel of every non-degenerate dipole is the same function, the emission profile. -/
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

/-- Radial majorant of the emission profile on the half-plane nearer to one endpoint. -/
private def radialBound (ε r : ℝ) : ℝ :=
  (Icc ε (1 / 2)).indicator (fun r ↦ 4 * (r ^ 2)⁻¹) r +
    (Ioi (1 / 2)).indicator (fun r ↦ (r ^ 4)⁻¹) r

private theorem radialBound_nonneg (ε r : ℝ) : 0 ≤ radialBound ε r :=
  add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)
    (indicator_nonneg (fun _ _ ↦ by positivity) _)

private theorem le_radialBound {ε r s : ℝ} (hε : 0 < ε) (hr : ε ≤ r) (hrs : r ≤ s)
    (h1 : 1 ≤ r + s) : (r ^ 2 * s ^ 2)⁻¹ ≤ radialBound ε r := by
  have hr0 : 0 < r := hε.trans_le hr
  rcases le_or_gt r (1 / 2) with h | h
  · rw [radialBound, indicator_of_mem (mem_Icc.2 ⟨hr, h⟩),
      indicator_of_notMem (notMem_Ioi.2 h), add_zero,
      ← inv_inv (4 : ℝ), ← mul_inv, mul_comm (4 : ℝ)⁻¹]
    gcongr
    nlinarith
  · rw [radialBound, indicator_of_notMem (fun h' : r ∈ Icc _ _ ↦ h.not_ge h'.2),
      indicator_of_mem (mem_Ioi.2 h), zero_add]
    gcongr
    nlinarith [pow_le_pow_left₀ hr0.le hrs 2, sq_nonneg r]

private theorem emissionProfile_le (hε : 0 < ε) (u : ℂ) :
    emissionProfile ε u ≤ radialBound ε ‖u‖ + radialBound ε ‖u - 1‖ := by
  refine indicator_apply_le' (fun hu ↦ ?_) fun _ ↦
    add_nonneg (radialBound_nonneg _ _) (radialBound_nonneg _ _)
  have h1 : 1 ≤ ‖u‖ + ‖u - 1‖ := by simpa using norm_sub_le u (u - 1)
  rcases le_total ‖u‖ ‖u - 1‖ with h | h
  · exact (le_radialBound hε hu.1 h h1).trans (le_add_of_nonneg_right (radialBound_nonneg _ _))
  · rw [mul_comm]
    exact (le_radialBound hε hu.2 h (by linarith)).trans
      (le_add_of_nonneg_left (radialBound_nonneg _ _))

/-- The radial majorant with the polar Jacobian. -/
private theorem pow_smul_radialBound {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    r ^ (Module.finrank ℝ ℂ - 1) • radialBound ε r =
      (Icc ε (1 / 2)).indicator (fun r ↦ 4 * r⁻¹) r +
        (Ioi (1 / 2)).indicator (fun r ↦ r ^ (-3 : ℝ)) r := by
  have hr : 0 < r := hr
  have h3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
  simp only [Complex.finrank_real_complex, radialBound, indicator_apply, smul_eq_mul, h3]
  split_ifs <;> field_simp <;> ring

private theorem integrableOn_Icc_inv (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ ↦ 4 * r⁻¹) (Icc ε (1 / 2)) :=
  (continuousOn_const.mul <| continuousOn_id.inv₀ fun r (hr : r ∈ Icc _ _) ↦
    (hε.trans_le hr.1).ne').integrableOn_Icc

private theorem integrableOn_Ioi_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Ioi (1 / 2)) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)

private theorem integrable_radialBound (hε : 0 < ε) :
    Integrable fun u : ℂ ↦ radialBound ε ‖u‖ := by
  rw [integrable_fun_norm_addHaar,
    integrableOn_congr_fun (fun r hr ↦ pow_smul_radialBound hr) measurableSet_Ioi]
  exact (((integrableOn_Icc_inv hε).integrable_indicator measurableSet_Icc).add
    (integrableOn_Ioi_rpow.integrable_indicator measurableSet_Ioi)).integrableOn

private theorem setIntegral_Icc_inv (hε : 0 < ε) :
    ∫ r in Icc ε (1 / 2), 4 * r⁻¹ = 4 * Real.posLog (2 * ε)⁻¹ := by
  rcases le_or_gt ε (1 / 2) with h | h
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      integral_inv_of_pos hε (by norm_num), Real.posLog_eq_log]
    · congr 2
      field_simp
    · rw [abs_of_pos (by positivity), one_le_inv₀ (by positivity)]
      linarith
  · rw [Icc_eq_empty (not_le.2 h), setIntegral_empty, Real.posLog_eq_zero_iff _ |>.2, mul_zero]
    rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
    linarith

private theorem integral_radialBound (hε : 0 < ε) :
    ∫ u : ℂ, radialBound ε ‖u‖ = 4 * Real.pi * (1 + 2 * Real.posLog (2 * ε)⁻¹) := by
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hI : Ioi (0 : ℝ) ∩ Icc ε (1 / 2) = Icc ε (1 / 2) :=
    inter_eq_right.2 fun _ hr ↦ hε.trans_le hr.1
  have hJ : Ioi (0 : ℝ) ∩ Ioi (1 / 2) = Ioi (1 / 2) :=
    inter_eq_right.2 (Ioi_subset_Ioi (by norm_num))
  rw [integral_fun_norm_addHaar, hball,
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ pow_smul_radialBound hr,
    integral_add ((integrableOn_Icc_inv hε).integrable_indicator measurableSet_Icc).integrableOn
      (integrableOn_Ioi_rpow.integrable_indicator measurableSet_Ioi).integrableOn,
    setIntegral_indicator measurableSet_Icc, setIntegral_indicator measurableSet_Ioi, hI, hJ,
    setIntegral_Icc_inv hε, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num),
    Complex.finrank_real_complex]
  have h2 : (1 / 2 : ℝ) ^ (-3 + 1 : ℝ) = 4 := by
    rw [show (-3 + 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [h2]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- With a positive cut-off, the emission profile is integrable. -/
theorem integrable_emissionProfile (hε : 0 < ε) : Integrable (emissionProfile ε) := by
  refine ((integrable_radialBound hε).add ((integrable_radialBound hε).comp_sub_right 1)).mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (emissionProfile_nonneg ε u)]
  exact emissionProfile_le hε u

/-- The **total emission rate** of a dipole with the cut-off `ε`, in units of `αbar / (2 π)`: the
integral of the cut-off kernel over the emission point, which does not depend on the dipole by
`SmallX.integral_cutoffDipoleKernel`. -/
def cutoffEmissionRate (ε : ℝ) : ℝ :=
  ∫ u, emissionProfile ε u

theorem cutoffEmissionRate_def (ε : ℝ) : cutoffEmissionRate ε = ∫ u, emissionProfile ε u := (rfl)

/-- The total emission rate is non-negative. -/
theorem cutoffEmissionRate_nonneg (ε : ℝ) : 0 ≤ cutoffEmissionRate ε :=
  integral_nonneg (emissionProfile_nonneg ε)

/-- **Every non-degenerate dipole has the same total emission rate**: the integral of the cut-off
kernel over the emission point does not depend on the endpoints. -/
theorem integral_cutoffDipoleKernel (ε : ℝ) (hxy : x ≠ y) :
    ∫ z, cutoffDipoleKernel ε x y z = cutoffEmissionRate ε := by
  simpa [cutoffEmissionRate_def] using
    integral_cutoffDipoleKernel_mul ε (g := fun _ ↦ 1) fun h ↦ absurd h hxy

/-- **Explicit bound on the total emission rate**, logarithmic in the cut-off:
`8 π (1 + 2 log⁺ (1 / (2 ε)))`. -/
theorem cutoffEmissionRate_le (hε : 0 < ε) :
    cutoffEmissionRate ε ≤ 8 * Real.pi * (1 + 2 * Real.posLog (2 * ε)⁻¹) := by
  have hi := integrable_radialBound hε
  calc cutoffEmissionRate ε
      ≤ ∫ u : ℂ, (radialBound ε ‖u‖ + radialBound ε ‖u - 1‖) :=
        integral_mono (integrable_emissionProfile hε) (hi.add (hi.comp_sub_right 1))
          (emissionProfile_le hε)
    _ = 8 * Real.pi * (1 + 2 * Real.posLog (2 * ε)⁻¹) := by
        rw [integral_add hi (hi.comp_sub_right 1),
          integral_sub_right_eq_self (fun u : ℂ ↦ radialBound ε ‖u‖) 1, integral_radialBound hε]
        ring

/-- With a positive cut-off the kernel is integrable over the emission point: the cut-off removes
both singularities of `SmallX.dipoleKernel`. -/
theorem integrable_cutoffDipoleKernel (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (cutoffDipoleKernel ε x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [funext (cutoffDipoleKernel_self ε x)]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h := (measurableEmbedding_emissionPoint hxy).integrable_map_iff (μ := volume)
    (g := cutoffDipoleKernel ε x y)
  rw [map_emissionPoint_volume hxy, integrable_smul_measure
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top] at h
  refine h.2 (((integrable_emissionProfile hε).const_mul (‖x - y‖ ^ 2)⁻¹).congr
    (ae_of_all _ fun u ↦ ?_))
  exact (cutoffDipoleKernel_emissionPoint ε hxy u).symm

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

/-- **Removal of the cut-off.** If the dipole kernel times `g` is integrable, the cut-off integrals
converge to the full one as `ε → 0`. -/
theorem tendsto_integral_cutoffDipoleKernel_mul {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Integrable fun z ↦ dipoleKernel x y z * g z) :
    Tendsto (fun ε ↦ ∫ z, cutoffDipoleKernel ε x y z * g z) (𝓝 0)
      (𝓝 (∫ z, dipoleKernel x y z * g z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖dipoleKernel x y z * g z‖)
    (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ae_of_all _ fun z ↦ ?_)
    hg.norm (ae_of_all _ fun z ↦ ?_)
  · -- The cut-off integrand is the full one restricted to the allowed region.
    refine (hg.aestronglyMeasurable.indicator (measurableSet_cutoffRegion ε x y)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [cutoffDipoleKernel_def, indicator_apply, ite_mul, zero_mul]
  · rw [norm_mul, norm_mul, Real.norm_of_nonneg (cutoffDipoleKernel_nonneg _ _ _ _),
      Real.norm_of_nonneg (dipoleKernel_nonneg _ _ _)]
    gcongr
    exact cutoffDipoleKernel_le _ _ _ _
  · refine Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
    rcases eq_or_ne (dipoleKernel x y z) 0 with h0 | h0
    · exact Eventually.of_forall fun ε ↦ h0.trans <| le_antisymm
        (cutoffDipoleKernel_nonneg ε x y z) (h0 ▸ cutoffDipoleKernel_le ε x y z)
    -- Both daughter dipoles have positive size, so the region contains `z` for small `ε`.
    have hx : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; simp at h0))
    have hy : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; simp at h0))
    have ht : Tendsto (fun ε : ℝ ↦ ε * ‖x - y‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun ε ↦ ε * ‖x - y‖)
    filter_upwards [ht.eventually_le_const hx, ht.eventually_le_const hy] with ε h₁ h₂
    exact (cutoffDipoleKernel_of_le h₁ h₂).symm

end SmallX
end QFT
end EpsilonEridani

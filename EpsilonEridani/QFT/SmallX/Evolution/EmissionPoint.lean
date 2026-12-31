/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Haar.DistribChar

/-!
# The emission point in units of the parent dipole

A colour dipole with quark at `x` and antiquark at `y` in the transverse plane emits a gluon at a
transverse position `z`. This file describes `z` by a complex coordinate `u` relative to the
dipole, which is `0` at the quark and `1` at the antiquark: `z = SmallX.emissionPoint x y u`. For
`x ≠ y`, `SmallX.emissionPoint x y` is the orientation-preserving similarity of the plane that takes
`0` to `x` and `1` to `y`; for a dipole of zero size it is constant.

In this coordinate the daughter dipoles `(x, z)` and `(z, y)` have the sizes `‖x - y‖ ‖u‖` and
`‖x - y‖ ‖u - 1‖`, and for `x ≠ y` the area element is `d²z = ‖x - y‖² d²u`. For a non-degenerate
dipole, an integral over the emission point with a kernel that is invariant under translations and
rotations and scales as the inverse square of length under dilatations, such as the leading-order
dipole kernel, thus becomes an integral over `u` with a kernel independent of the dipole.

## Main definitions

- `SmallX.emissionPoint`: the transverse position with a given complex coordinate relative to a
  dipole.

## Main results

- `SmallX.norm_sub_emissionPoint` and `SmallX.norm_emissionPoint_sub`: the sizes of the daughter
  dipoles.
- `SmallX.exists_norm_sub_eq_and_norm_sub_eq`: the two daughter dipoles can have any common size
  that is at least half the size of the parent.
- `SmallX.emissionPoint_bijective`: every position has exactly one coordinate relative to a
  non-degenerate dipole.
- `SmallX.uniformContinuous_emissionPoint`: at a fixed coordinate, the emission point is uniformly
  continuous in the endpoints of the dipole.
- `SmallX.map_emissionPoint_volume`: the area element in the relative coordinate of a
  non-degenerate dipole.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory

/-- The identification of the transverse plane with the complex plane. -/
private def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The transverse position with complex coordinate `u` relative to the dipole `(x, y)`: the image
of `u` under the orientation-preserving affine map of the plane, a similarity for `x ≠ y`, that
takes `0` to the quark `x` and `1` to the antiquark `y`. For `x = y` it is `x` for every `u`. -/
def emissionPoint (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  x + planeEquiv.symm (u * planeEquiv (y - x))

/-- The emission point in terms of the identification of the transverse plane with `ℂ` by the
orthonormal basis `1, i`. -/
theorem emissionPoint_def (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    emissionPoint x y u = x + Complex.orthonormalBasisOneI.repr
      (u * Complex.orthonormalBasisOneI.repr.symm (y - x)) :=
  (rfl)

variable {x y : EuclideanSpace ℝ (Fin 2)}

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

/-- Exchange of the quark and the antiquark takes the relative coordinate `u` to `1 - u`. -/
theorem emissionPoint_one_sub (x y : EuclideanSpace ℝ (Fin 2)) (u : ℂ) :
    emissionPoint x y (1 - u) = emissionPoint y x u := by
  apply planeEquiv.injective
  simp only [emissionPoint, map_add, map_sub, LinearIsometryEquiv.apply_symm_apply]
  ring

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

/-- Every length `r` that is at least half the size of a dipole is the common size of the two
daughter dipoles for some emission point, on the perpendicular bisector of the parent if the parent
is non-degenerate. -/
theorem exists_norm_sub_eq_and_norm_sub_eq {r : ℝ} (hr : ‖x - y‖ / 2 ≤ r) :
    ∃ z, ‖x - z‖ = r ∧ ‖z - y‖ = r := by
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (c := r) (by simpa using hr)
    exact ⟨x + v, by simpa using hv, by simpa using hv⟩
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hs : 1 / 2 ≤ r / ‖x - y‖ := by
    rw [le_div_iff₀ hd]
    linarith
  set s := r / ‖x - y‖
  have ht : 0 ≤ s ^ 2 - 1 / 4 := by nlinarith
  have h₀ : ‖(⟨1 / 2, √(s ^ 2 - 1 / 4)⟩ : ℂ)‖ = s := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt ht,
      show (1 / 2 : ℝ) * (1 / 2) + (s ^ 2 - 1 / 4) = s ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h₁ : ‖(⟨1 / 2, √(s ^ 2 - 1 / 4)⟩ - 1 : ℂ)‖ = s := by
    rw [← norm_neg, ← Complex.norm_conj]
    convert h₀ using 2
    apply Complex.ext <;> norm_num
  refine ⟨emissionPoint x y ⟨1 / 2, √(s ^ 2 - 1 / 4)⟩, ?_, ?_⟩
  · rw [norm_sub_emissionPoint, h₀, mul_div_cancel₀ r hd.ne']
  · rw [norm_emissionPoint_sub, h₁, mul_div_cancel₀ r hd.ne']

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

/-- For a non-degenerate dipole, every position in the transverse plane has exactly one relative
coordinate. -/
theorem emissionPoint_bijective (hxy : x ≠ y) : Function.Bijective (emissionPoint x y) := by
  have h0 : planeEquiv (y - x) ≠ 0 := by simpa [sub_eq_zero] using hxy.symm
  exact (AddGroup.addLeft_bijective x).comp <|
    planeEquiv.symm.bijective.comp (mulRight_bijective₀ _ h0)

/-- For a non-degenerate dipole, the emission point is a measurable embedding of the relative
coordinate. -/
theorem measurableEmbedding_emissionPoint (hxy : x ≠ y) :
    MeasurableEmbedding (emissionPoint x y) :=
  (continuous_emissionPoint x y).measurableEmbedding (emissionPoint_bijective hxy).injective

/-- In the relative coordinate of a non-degenerate dipole, the area element is measured in units of
the squared dipole size. -/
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
    rw [hnn, ENNReal.smul_def, ENNReal.ofNNReal_toNNReal]
  have hiso : MeasurePreserving fun u : ℂ ↦ x + planeEquiv.symm u :=
    (measurePreserving_add_left volume x).comp planeEquiv.symm.measurePreserving
  have hcomp : emissionPoint x y =
      (fun u : ℂ ↦ x + planeEquiv.symm u) ∘ (Units.mk0 _ h0 • ·) := by
    ext1 u
    simp [emissionPoint, Units.smul_def, mul_comm]
  rw [hcomp, ← Measure.map_map hiso.measurable (measurable_const_smul _), hsmul,
    Measure.map_smul _ hiso.aemeasurable, hiso.map_eq]

end SmallX
end QFT
end EpsilonEridani

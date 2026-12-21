/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling
public import EpsilonEridani.Relativity.LightConeBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Measure scaling of light-cone momentum regions

For a fixed light-cone basis, the region with plus and minus components bounded by
`Q lam ^ a` and `Q lam ^ b`, and transverse magnitude bounded by `Q lam ^ c`, has
volume proportional to `Q ^ d * lam ^ (a + b + (d - 2) * c)` in spacetime dimension
`d`. This is the measure contribution to the infrared degree of a loop integral.
We prove the exact change in volume for the region with these uniform component
bounds, using the determinant of the componentwise dilation. The volume is finite
if the transverse form is definite, as it is for a Minkowski light-cone basis.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011),
  §5.5 and §5.8.
-/

public section

open Filter Topology Asymptotics LinearMap.BilinForm MeasureTheory MeasureTheory.Measure Set Module
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

namespace Scaling

/-- The measure exponent in spacetime dimension `d`. The two longitudinal coordinates
contribute one power each, and the `d - 2` transverse coordinates contribute the remaining
powers. The exponent is defined for real `d` to allow dimensional regularization. -/
def measureExp (s : Scaling) (d : ℝ) : ℝ :=
  s.plus + s.minus + (d - 2) * s.transverse

theorem measureExp_def (s : Scaling) (d : ℝ) :
    s.measureExp d = s.plus + s.minus + (d - 2) * s.transverse := (rfl)

end Scaling

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- The region cut out by uniform bounds on the light-cone components of a momentum.
The bound on the absolute transverse square is the square of the transverse cutoff. -/
def momentumBox (L : LightConeBasis B) (a b c : ℝ) : Set V :=
  {k | |L.plus k| ≤ a ∧ |L.minus k| ≤ b ∧
    |B (L.transverseProj k) (L.transverseProj k)| ≤ c ^ 2}

@[simp]
theorem mem_momentumBox {L : LightConeBasis B} {a b c : ℝ} {k : V} :
    k ∈ momentumBox L a b c ↔ |L.plus k| ≤ a ∧ |L.minus k| ≤ b ∧
      |B (L.transverseProj k) (L.transverseProj k)| ≤ c ^ 2 := (Iff.rfl)

/-- The region corresponding to a scaling with uniform component bounds and scale `Q`. -/
noncomputable def scalingRegion (L : LightConeBasis B) (s : Scaling) (Q lam : ℝ) : Set V :=
  momentumBox L (Q * lam ^ s.plus) (Q * lam ^ s.minus) (Q * lam ^ s.transverse)

theorem scalingRegion_def (L : LightConeBasis B) (s : Scaling) (Q lam : ℝ) :
    scalingRegion L s Q lam =
      momentumBox L (Q * lam ^ s.plus) (Q * lam ^ s.minus) (Q * lam ^ s.transverse) := (rfl)

@[simp]
theorem mem_scalingRegion {L : LightConeBasis B} {s : Scaling} {Q lam : ℝ} {k : V} :
    k ∈ scalingRegion L s Q lam ↔ |L.plus k| ≤ Q * lam ^ s.plus ∧
      |L.minus k| ≤ Q * lam ^ s.minus ∧
      |B (L.transverseProj k) (L.transverseProj k)| ≤ (Q * lam ^ s.transverse) ^ 2 := by
  rw [scalingRegion_def, mem_momentumBox]

/-- A family with a uniform scaling bound eventually lies in the corresponding region
after enlarging the scale by a fixed positive factor. -/
theorem HasScalingLE.eventually_mem_scalingRegion {L : LightConeBasis B} {s : Scaling}
    {Q : ℝ} {k : ℝ → V} (h : HasScalingLE L s Q k) (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, k lam ∈ scalingRegion L s (C * Q) lam := by
  obtain ⟨A, hA, ha⟩ := h.plus.exists_pos
  obtain ⟨D, hD, hd⟩ := h.minus.exists_pos
  obtain ⟨T, hT, ht⟩ := h.transverse.exists_pos
  let C := max 1 (max A (max D T))
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_of_le_right (le_max_left _ _)
  have hDC : D ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hTC : T ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [ha.bound, hd.bound, ht.bound, self_mem_nhdsWithin] with lam ha hd ht
    (hlam : 0 < lam)
  rw [mem_scalingRegion]
  have hp := Real.rpow_pos_of_pos hlam s.plus
  have hm := Real.rpow_pos_of_pos hlam s.minus
  have hc := Real.rpow_pos_of_pos hlam s.transverse
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hQ hp.le),
    abs_of_nonneg (mul_nonneg hQ hm.le), abs_of_nonneg (mul_nonneg (sq_nonneg Q)
      (Real.rpow_nonneg hlam.le _))] at ha hd ht
  refine ⟨ha.trans ?_, hd.trans ?_, ht.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hAC (mul_nonneg hQ hp.le)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hDC (mul_nonneg hQ hm.le)
  · rw [two_mul s.transverse, Real.rpow_add hlam]
    have hTC' : T ≤ C ^ 2 := hTC.trans (by nlinarith)
    calc
      T * (Q ^ 2 * (lam ^ s.transverse * lam ^ s.transverse)) ≤
          C ^ 2 * (Q ^ 2 * (lam ^ s.transverse * lam ^ s.transverse)) :=
        mul_le_mul_of_nonneg_right hTC' (by positivity)
      _ = ((C * Q) * lam ^ s.transverse) ^ 2 := by ring

/-- The uniform cutoffs defining the scaling regions characterize the asymptotic upper
bound on a family of momenta. -/
theorem hasScalingLE_iff_eventually_mem_scalingRegion {L : LightConeBasis B} {s : Scaling}
    {Q : ℝ} {k : ℝ → V} (hQ : 0 ≤ Q) :
    HasScalingLE L s Q k ↔
      ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, k lam ∈ scalingRegion L s (C * Q) lam := by
  refine ⟨fun h => h.eventually_mem_scalingRegion hQ, ?_⟩
  rintro ⟨C, hC, h⟩
  refine ⟨IsBigO.of_bound C ?_, IsBigO.of_bound C ?_, IsBigO.of_bound (C ^ 2) ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hQ (Real.rpow_nonneg hlam.le _))]
    simpa only [mul_assoc] using (mem_scalingRegion.mp hl).1
  · filter_upwards [h, self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hQ (Real.rpow_nonneg hlam.le _))]
    simpa only [mul_assoc] using (mem_scalingRegion.mp hl).2.1
  · filter_upwards [h, self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg Q) (Real.rpow_nonneg hlam.le _))]
    refine (mem_scalingRegion.mp hl).2.2.trans_eq ?_
    rw [two_mul s.transverse, Real.rpow_add hlam]
    ring

/-- Light-cone dilation of the unit momentum box. The linear map acts by independent
scalar multiplications on the two longitudinal components and on the transverse space. -/
private theorem exists_linearMap_image_momentumBox (L : LightConeBasis B)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) [FiniteDimensional ℝ V] :
    ∃ f : V →ₗ[ℝ] V, f '' momentumBox L 1 1 1 = momentumBox L a b c ∧
      f.det = a * b * c ^ finrank ℝ L.transverse := by
  let e : V ≃ₗ[ℝ] ℝ × ℝ × L.transverse :=
    { toFun := fun v => (L.plus v, L.minus v,
        ⟨L.transverseProj v, L.isProj_transverseProj.map_mem v⟩)
      invFun := fun x => x.1 • L.nPlus + x.2.1 • L.nMinus + x.2.2
      left_inv := L.plus_smul_add_minus_smul_add_transverseProj_eq
      right_inv := by
        intro ⟨x, y, z⟩
        obtain ⟨hzp, hzm⟩ := L.mem_transverse_iff.mp z.property
        ext <;> simp [hzp, hzm, L.isProj_transverseProj.map_id _ z.property]
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  let g : (ℝ × ℝ × L.transverse) →ₗ[ℝ] ℝ × ℝ × L.transverse :=
    (a • LinearMap.id).prodMap ((b • LinearMap.id).prodMap (c • LinearMap.id))
  let f := e.symm.conj g
  have hf (v : V) :
      f v = (a * L.plus v) • L.nPlus + (b * L.minus v) • L.nMinus +
        c • L.transverseProj v := by
    simp only [f, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, g,
      LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, e,
      LinearEquiv.coe_mk, LinearEquiv.coe_symm_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_smul, smul_eq_mul]
  have hp (v : V) : L.plus (f v) = a * L.plus v := by simp [hf]
  have hm (v : V) : L.minus (f v) = b * L.minus v := by simp [hf]
  have ht (v : V) : L.transverseProj (f v) = c • L.transverseProj v := by simp [hf]
  have hsq (v : V) :
      |B (L.transverseProj (f v)) (L.transverseProj (f v))| =
        c ^ 2 * |B (L.transverseProj v) (L.transverseProj v)| := by
    simp [ht, map_smul, LinearMap.smul_apply, abs_mul, abs_of_pos hc, pow_two, mul_assoc]
  have hdet : f.det = a * b * c ^ finrank ℝ L.transverse := by
    simp only [f, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
    simp [g, LinearMap.det_prodMap, LinearMap.det_smul, mul_assoc]
  refine ⟨f, ?_, hdet⟩
  have hmem (v : V) : f v ∈ momentumBox L a b c ↔ v ∈ momentumBox L 1 1 1 := by
    simp only [mem_momentumBox, hp, hm, hsq, abs_mul, abs_of_pos ha, abs_of_pos hb, one_pow]
    have h₁ (x : ℝ) : a * x ≤ a ↔ x ≤ 1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ ha (b := x) (c := 1))
    have h₂ (x : ℝ) : b * x ≤ b ↔ x ≤ 1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ hb (b := x) (c := 1))
    have h₃ (x : ℝ) : c ^ 2 * x ≤ c ^ 2 ↔ x ≤ 1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ (sq_pos_of_pos hc) (b := x) (c := 1))
    rw [h₁, h₂, h₃]
  have hsurj : Function.Surjective f :=
    (f.equivOfDetNeZero (by rw [hdet]; positivity)).surjective
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hmem w).2 hw
  · intro hv
    obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨w, (hmem w).1 hv, rfl⟩

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : LinearMap.BilinForm ℝ E} (L : LightConeBasis B)

/-- Continuity of the transverse square in a finite-dimensional light-cone decomposition. -/
theorem continuous_bilinForm_transverseProj_self :
    Continuous (fun v => B (L.transverseProj v) (L.transverseProj v)) := by
  have ht := L.transverseProj.continuous_of_finiteDimensional
  simpa only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply] using
    (B.toContinuousBilinearMap.continuous.comp ht).clm_apply ht

/-- Momentum boxes are closed sets. -/
theorem isClosed_momentumBox (a b c : ℝ) : IsClosed (momentumBox L a b c) := by
  have hp := L.plus.continuous_of_finiteDimensional
  have hm := L.minus.continuous_of_finiteDimensional
  have hB := continuous_bilinForm_transverseProj_self L
  exact (isClosed_le hp.abs continuous_const).inter
    ((isClosed_le hm.abs continuous_const).inter (isClosed_le hB.abs continuous_const))

/-- Regions cut out by a scaling are closed. -/
theorem isClosed_scalingRegion (s : Scaling) (Q lam : ℝ) :
    IsClosed (scalingRegion L s Q lam) := by
  rw [scalingRegion_def]
  exact isClosed_momentumBox L _ _ _

/-- The unit momentum box is compact if the transverse square vanishes only at the
zero transverse vector. This applies in particular to light-cone bases of Minkowski space. -/
theorem isCompact_momentumBox_one
    (htr : ∀ w ∈ L.transverse, B w w = 0 → w = 0) :
    IsCompact (momentumBox L 1 1 1) := by
  let f (v : E) := (L.plus v) ^ 2 + (L.minus v) ^ 2 +
    |B (L.transverseProj v) (L.transverseProj v)|
  have hp := L.plus.continuous_of_finiteDimensional
  have hm := L.minus.continuous_of_finiteDimensional
  have hB := continuous_bilinForm_transverseProj_self L
  have hf : Continuous f := ((hp.pow 2).add (hm.pow 2)).add hB.abs
  have hfpos (v : E) (hv : v ≠ 0) : 0 < f v := by
    by_contra! h
    have h₁ : L.plus v = 0 := by
      dsimp [f] at h
      nlinarith [sq_nonneg (L.minus v), abs_nonneg (B (L.transverseProj v) (L.transverseProj v))]
    have h₂ : L.minus v = 0 := by
      dsimp [f] at h
      nlinarith [sq_nonneg (L.plus v), abs_nonneg (B (L.transverseProj v) (L.transverseProj v))]
    have h₃ : B (L.transverseProj v) (L.transverseProj v) = 0 := by
      simpa [f, h₁, h₂] using h
    apply hv
    simpa [h₁, h₂, htr _ (L.isProj_transverseProj.map_mem v) h₃] using
      (L.plus_smul_add_minus_smul_add_transverseProj_eq v).symm
  have hscale (r : ℝ) (v : E) : f (r • v) = r ^ 2 * f v := by
    simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul]
    rw [← mul_assoc, abs_mul_abs_self]
    ring
  -- The quadratic homogeneous function is strictly positive on the compact unit sphere.
  have hne : L.nPlus ≠ 0 := fun h => by simpa [h] using L.plus_nPlus_eq_one
  let : Nontrivial E := ⟨⟨L.nPlus, 0, hne⟩⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hfu := hfpos u hu0
  refine (isCompact_closedBall (0 : E) (Real.sqrt (3 / f u))).of_isClosed_subset
    (isClosed_momentumBox L 1 1 1) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa only [norm_zero] using Real.sqrt_nonneg (3 / f u)
  have hnorm := norm_pos_iff.mpr hv0
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have hl : f u ≤ f (‖v‖⁻¹ • v) := hmin hw
  rw [hscale, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hnorm)] at hl
  obtain ⟨hplus, hminus, htrans⟩ := mem_momentumBox.mp hv
  have hf_le : f v ≤ 3 := by
    dsimp [f]
    rw [abs_le] at hplus hminus
    norm_num at htrans
    have hp_nonneg : 0 ≤ 1 + L.plus v := by linarith only [hplus.1]
    have hm_nonneg : 0 ≤ 1 + L.minus v := by linarith only [hminus.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hplus.2) hp_nonneg,
      mul_nonneg (sub_nonneg.mpr hminus.2) hm_nonneg]
  apply (Real.le_sqrt (norm_nonneg v) (by positivity)).2
  exact (le_div_iff₀ hfu).2 (by nlinarith [hl.trans hf_le])

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]

/-- The measure of a momentum box with positive cutoffs is the measure of the unit box
times the product of the cutoffs, counting the transverse cutoff once per transverse
dimension. This identity holds for any normalization of additive Haar measure. -/
theorem measure_momentumBox {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    μ (momentumBox L a b c) =
      ENNReal.ofReal (a * b * c ^ finrank ℝ L.transverse) * μ (momentumBox L 1 1 1) := by
  obtain ⟨f, hf, hdet⟩ := exists_linearMap_image_momentumBox L ha hb hc
  rw [← hf, μ.addHaar_image_linearMap, hdet, abs_of_pos (by positivity)]

/-- The exact measure scaling of the region in spacetime dimension `finrank ℝ E`
for positive hard scale and expansion parameter. -/
theorem measure_scalingRegion (s : Scaling) {Q lam : ℝ} (hQ : 0 < Q) (hlam : 0 < lam) :
    μ (scalingRegion L s Q lam) =
      ENNReal.ofReal (Q ^ finrank ℝ E * lam ^ s.measureExp (finrank ℝ E : ℝ)) *
        μ (momentumBox L 1 1 1) := by
  rw [scalingRegion_def, measure_momentumBox L μ (by positivity) (by positivity) (by positivity)]
  have hd := L.finrank_transverse_add_two_eq
  have hdim : (finrank ℝ E : ℝ) - 2 = finrank ℝ L.transverse := by simp [← hd]
  congr 2
  rw [Scaling.measureExp_def, hdim, Real.rpow_add hlam, Real.rpow_add hlam,
    mul_comm (↑(finrank ℝ L.transverse)) s.transverse, Real.rpow_mul hlam.le,
    Real.rpow_natCast, mul_pow, ← hd, pow_add]
  ring

/-- Under definiteness of the transverse square the scaling region has finite volume. -/
theorem measure_scalingRegion_lt_top (s : Scaling) {Q lam : ℝ}
    (hQ : 0 < Q) (hlam : 0 < lam)
    (htr : ∀ w ∈ L.transverse, B w w = 0 → w = 0) :
    μ (scalingRegion L s Q lam) < ∞ := by
  rw [measure_scalingRegion L μ s hQ hlam]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_momentumBox_one L htr).measure_lt_top

omit [BorelSpace E] in
/-- The unit momentum box has positive measure because its interior contains the origin. -/
theorem measure_momentumBox_one_pos : 0 < μ (momentumBox L 1 1 1) := by
  let U := {v : E | |L.plus v| < 1 ∧ |L.minus v| < 1 ∧
    |B (L.transverseProj v) (L.transverseProj v)| < 1}
  have hp := L.plus.continuous_of_finiteDimensional
  have hm := L.minus.continuous_of_finiteDimensional
  have hB := continuous_bilinForm_transverseProj_self L
  have hU : IsOpen U := (isOpen_lt hp.abs continuous_const).inter
    ((isOpen_lt hm.abs continuous_const).inter (isOpen_lt hB.abs continuous_const))
  have h0 : (0 : E) ∈ U := by simp [U]
  refine (hU.measure_pos μ ⟨0, h0⟩).trans_le (measure_mono ?_)
  intro v hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  exact mem_momentumBox.mpr ⟨h₁.le, h₂.le, by simpa using h₃.le⟩

/-- The volume of a scaling region has exactly the order given by its measure exponent.
The transverse square must be definite to ensure finite transverse volume. -/
theorem isTheta_measureReal_scalingRegion (s : Scaling) {Q : ℝ} (hQ : 0 < Q)
    (htr : ∀ w ∈ L.transverse, B w w = 0 → w = 0) :
    (fun lam => μ.real (scalingRegion L s Q lam)) =Θ[𝓝[>] 0]
      fun lam => Q ^ finrank ℝ E * lam ^ s.measureExp (finrank ℝ E : ℝ) := by
  have hpos : 0 < (μ (momentumBox L 1 1 1)).toReal :=
    ENNReal.toReal_pos (measure_momentumBox_one_pos L μ).ne'
      (isCompact_momentumBox_one L htr).measure_ne_top
  refine EventuallyEq.trans_isTheta ?_ ((isTheta_refl
    (fun lam => Q ^ finrank ℝ E * lam ^ s.measureExp (finrank ℝ E : ℝ))
    (𝓝[>] 0)).const_mul_left hpos.ne')
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  simp only [measureReal_def, measure_scalingRegion L μ s hQ hlam, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by positivity), mul_comm]

end Measure

section Minkowski

open Lorentz.Vector

variable {d : ℕ} (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm)

/-- For any light-cone basis of Minkowski space the volume scaling applies without
a separate definiteness assumption. Here `d` counts spatial dimensions. -/
theorem isTheta_measureReal_scalingRegion_minkowski
    [MeasurableSpace (Lorentz.Vector d)] [BorelSpace (Lorentz.Vector d)]
    (μ : Measure (Lorentz.Vector d)) [IsAddHaarMeasure μ]
    (s : Scaling) {Q : ℝ} (hQ : 0 < Q) :
    (fun lam => μ.real (scalingRegion L s Q lam)) =Θ[𝓝[>] 0]
      fun lam => Q ^ (d + 1) * lam ^ s.measureExp ((d : ℝ) + 1) := by
  have htr : ∀ w ∈ L.transverse, minkowskiProduct.toBilinForm w w = 0 → w = 0 :=
    fun w hw he => by_contra fun hn =>
      (L.minkowskiProduct_self_neg_of_mem_transverse hw hn).ne he
  simpa only [Lorentz.Vector.finrank_eq, Nat.add_comm 1 d, Nat.cast_add, Nat.cast_one] using
    isTheta_measureReal_scalingRegion L μ s hQ htr

end Minkowski

end EpsilonEridani.QFT.PerturbationTheory.Infrared

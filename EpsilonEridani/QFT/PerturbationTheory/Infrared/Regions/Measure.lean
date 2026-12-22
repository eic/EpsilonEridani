/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling
public import EpsilonEridani.Relativity.LightConeBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Measure scaling of light-cone momentum regions

For a fixed light-cone basis, the region with plus and minus components bounded by
`Q lam ^ a` and `Q lam ^ b`, and transverse magnitude bounded by `Q lam ^ c`, has
volume proportional to `Q ^ d * lam ^ (a + b + (d - 2) * c)` in spacetime dimension
`d`. This is the measure contribution to the infrared degree of a loop integral.
We prove the exact change in volume for the region with these uniform component
bounds. The volume is finite if the transverse form is definite, as it is for a
Minkowski light-cone basis.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011),
  §5.5 and §5.8.
* `TauCeti.Analysis.Normed.Module.QuadraticMap`, whose theorem
  `QuadraticMap.Anisotropic.isCompact_setOf_norm_apply_le` supplies compactness
  of the transverse quadratic sublevel set. We also use TauCeti’s `QuadraticMap.continuous`.
-/

public section

open Filter Topology Asymptotics LinearMap.BilinForm MeasureTheory MeasureTheory.Measure Set Module
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- The region cut out by uniform bounds on the light-cone components of a momentum.
The bound on the absolute transverse square is the square of the transverse cutoff. -/
def momentumBox (L : LightConeBasis B) (a b c : ℝ) : Set V :=
  {k | |L.plus k| ≤ a ∧ |L.minus k| ≤ b ∧
    |B (L.transverseProj k) (L.transverseProj k)| ≤ c ^ 2}

theorem momentumBox_def (L : LightConeBasis B) (a b c : ℝ) :
    momentumBox L a b c = {k | |L.plus k| ≤ a ∧ |L.minus k| ≤ b ∧
      |B (L.transverseProj k) (L.transverseProj k)| ≤ c ^ 2} := (rfl)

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
theorem HasScalingLE.exists_pos_eventually_mem_scalingRegion {L : LightConeBasis B} {s : Scaling}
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
theorem hasScalingLE_iff_exists_pos_eventually_mem_scalingRegion
    {L : LightConeBasis B} {s : Scaling} {Q : ℝ} {k : ℝ → V} (hQ : 0 ≤ Q) :
    HasScalingLE L s Q k ↔
      ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, k lam ∈ scalingRegion L s (C * Q) lam := by
  refine ⟨fun h => h.exists_pos_eventually_mem_scalingRegion hQ, ?_⟩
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
  let e := L.lightConeCoordinates
  let g : (ℝ × ℝ × L.transverse) →ₗ[ℝ] ℝ × ℝ × L.transverse :=
    (a • LinearMap.id).prodMap ((b • LinearMap.id).prodMap (c • LinearMap.id))
  have hg (x : ℝ × ℝ × L.transverse) : g x = (a * x.1, b * x.2.1, c • x.2.2) := by
    simp only [g, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  let f := e.symm.conj g
  have hf (v : V) :
      f v = (a * L.plus v) • L.nPlus + (b * L.minus v) • L.nMinus +
        c • L.transverseProj v := by
    simp only [f, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, hg, e,
      LightConeBasis.lightConeCoordinates_apply, LightConeBasis.lightConeCoordinates_symm_apply,
      Submodule.coe_smul]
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

section Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsModuleTopology ℝ E] [Module.Finite ℝ E]
  {B : LinearMap.BilinForm ℝ E} (L : LightConeBasis B)

/-- Momentum boxes are closed sets. -/
theorem isClosed_momentumBox (a b c : ℝ) : IsClosed (momentumBox L a b c) := by
  have := IsModuleTopology.toContinuousAdd ℝ E
  have hp := IsModuleTopology.continuous_of_linearMap L.plus
  have hm := IsModuleTopology.continuous_of_linearMap L.minus
  have hB : Continuous (fun v => B (L.transverseProj v) (L.transverseProj v)) := by
    simpa only [Function.comp_def, LinearMap.BilinMap.toQuadraticMap_apply] using
      (QuadraticMap.continuous B.toQuadraticMap).comp
        (IsModuleTopology.continuous_of_linearMap L.transverseProj)
  exact (isClosed_le hp.abs continuous_const).inter
    ((isClosed_le hm.abs continuous_const).inter (isClosed_le hB.abs continuous_const))

/-- Regions cut out by a scaling are closed. -/
theorem isClosed_scalingRegion (s : Scaling) (Q lam : ℝ) :
    IsClosed (scalingRegion L s Q lam) := by
  rw [scalingRegion_def]
  exact isClosed_momentumBox L _ _ _

/-- Every momentum box is compact if the transverse square vanishes only at the
zero transverse vector. This applies in particular to light-cone bases of Minkowski space. -/
theorem isCompact_momentumBox (a b c : ℝ)
    (htr : ∀ w ∈ L.transverse, B w w = 0 → w = 0) :
    IsCompact (momentumBox L a b c) := by
  let q := (B.restrict L.transverse).toQuadraticMap
  have hq : q.Anisotropic := by
    intro w hw
    apply Subtype.ext
    exact htr w w.property (by simpa [q, LinearMap.BilinMap.toQuadraticMap_apply] using hw)
  have ht := hq.isCompact_setOf_norm_apply_le (c ^ 2)
  let e := L.lightConeCoordinates.toContinuousLinearEquivOfIsModuleTopology
  have hbox : momentumBox L a b c =
      e ⁻¹' (Icc (-a) a ×ˢ (Icc (-b) b ×ˢ {w | ‖q w‖ ≤ c ^ 2})) := by
    ext v
    simp [e, mem_Icc, ← abs_le, q,
      LinearMap.BilinMap.toQuadraticMap_apply, Real.norm_eq_abs]
  rw [hbox]
  exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod (isCompact_Icc.prod ht))

variable [MeasurableSpace E] (μ : Measure E)

/-- Under definiteness of the transverse square the scaling region has finite measure
for any measure finite on compact sets. -/
theorem measure_scalingRegion_lt_top [IsFiniteMeasureOnCompacts μ] (s : Scaling) {Q lam : ℝ}
    (htr : ∀ w ∈ L.transverse, B w w = 0 → w = 0) :
    μ (scalingRegion L s Q lam) < ∞ := by
  rw [scalingRegion_def]
  exact (isCompact_momentumBox L _ _ _ htr).measure_lt_top

/-- The unit momentum box has positive measure for any measure positive on nonempty open sets. -/
theorem measure_momentumBox_one_pos [IsOpenPosMeasure μ] : 0 < μ (momentumBox L 1 1 1) := by
  let U := {v : E | |L.plus v| < 1 ∧ |L.minus v| < 1 ∧
    |B (L.transverseProj v) (L.transverseProj v)| < 1}
  have := IsModuleTopology.toContinuousAdd ℝ E
  have hp := IsModuleTopology.continuous_of_linearMap L.plus
  have hm := IsModuleTopology.continuous_of_linearMap L.minus
  have hB : Continuous (fun v => B (L.transverseProj v) (L.transverseProj v)) := by
    simpa only [Function.comp_def, LinearMap.BilinMap.toQuadraticMap_apply] using
      (QuadraticMap.continuous B.toQuadraticMap).comp
        (IsModuleTopology.continuous_of_linearMap L.transverseProj)
  have hU : IsOpen U := (isOpen_lt hp.abs continuous_const).inter
    ((isOpen_lt hm.abs continuous_const).inter (isOpen_lt hB.abs continuous_const))
  have h0 : (0 : E) ∈ U := by simp [U]
  refine (hU.measure_pos μ ⟨0, h0⟩).trans_le (measure_mono ?_)
  intro v hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  exact mem_momentumBox.mpr ⟨h₁.le, h₂.le, by simpa using h₃.le⟩

end Topology

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : LinearMap.BilinForm ℝ E} (L : LightConeBasis B)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The measure of a momentum box with positive cutoffs is the measure of the unit box
times the product of the cutoffs, counting the transverse cutoff once per transverse
dimension. This identity holds for any normalization of additive Haar measure. -/
theorem measure_momentumBox [IsAddHaarMeasure μ] {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    μ (momentumBox L a b c) =
      ENNReal.ofReal (a * b * c ^ finrank ℝ L.transverse) * μ (momentumBox L 1 1 1) := by
  obtain ⟨f, hf, hdet⟩ := exists_linearMap_image_momentumBox L ha hb hc
  rw [← hf, μ.addHaar_image_linearMap, hdet, abs_of_pos (by positivity)]

/-- The exact measure scaling of the region in spacetime dimension `finrank ℝ E`
for positive hard scale and expansion parameter. -/
theorem measure_scalingRegion [IsAddHaarMeasure μ] (s : Scaling) {Q lam : ℝ}
    (hQ : 0 < Q) (hlam : 0 < lam) :
    μ (scalingRegion L s Q lam) =
      ENNReal.ofReal (Q ^ finrank ℝ E * lam ^ s.measureExp (finrank ℝ E : ℝ)) *
        μ (momentumBox L 1 1 1) := by
  rw [scalingRegion_def, measure_momentumBox L μ (by positivity) (by positivity) (by positivity)]
  rw [s.cutoff_product_eq L.finrank_transverse_add_two_eq hlam]

/-- The volume of a scaling region has exactly the order given by its measure exponent.
The transverse square must be definite to ensure finite transverse volume. -/
theorem isTheta_measureReal_scalingRegion [IsAddHaarMeasure μ] (s : Scaling) {Q : ℝ} (hQ : 0 < Q)
    (htr : ∀ w ∈ L.transverse, B w w = 0 → w = 0) :
    (fun lam => μ.real (scalingRegion L s Q lam)) =Θ[𝓝[>] 0]
      fun lam => Q ^ finrank ℝ E * lam ^ s.measureExp (finrank ℝ E : ℝ) := by
  have : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have hpos : 0 < (μ (momentumBox L 1 1 1)).toReal :=
    ENNReal.toReal_pos (measure_momentumBox_one_pos L μ).ne'
      (isCompact_momentumBox L 1 1 1 htr).measure_ne_top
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

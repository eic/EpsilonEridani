/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Reflection
public import EpsilonEridani.QFT.Jets.Frame.MassShell
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.MulEquivHaarCharExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.EqHaarExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.ZeroSet
import EpsilonEridani.Mathematics.Topology.Algebra.Module.ModuleTopologyExtensions

/-!
# Spatial reflections and isotropic measures on the momentum space

For a unit spatial direction `v`, one with `E(v) = 0` and `g v v = -1`, the reflection
`g.reflection v` changes neither energies nor spatial norms. A measure on the momentum space that is
invariant under all these reflections, and for which almost every momentum has a nonzero component
along any given spatial direction, is called isotropic here.

In a plane spanned by two orthonormal spatial directions, reflecting a momentum `y` in the direction
at angle `φ / 2` turns its component in the plane through a full circle as `φ` varies. The pairings
of the reflected momentum with fixed momenta are first-order trigonometric polynomials in `φ`, so
the opening angle between `y`, reflected and shifted by a fixed momentum, and another momentum takes
any given value only for a null set of `φ`.

## Main definitions

* `Frame.halfAngleDirection e₁ e₂ φ = cos (φ / 2) e₁ + sin (φ / 2) e₂`.
* `Frame.IsIsotropic`: the isotropic measures on the momentum space.

## Main statements

* `Frame.energy_reflection`: a reflection in a spatial direction preserves the energy.
* `Frame.apply_reflection_halfAngleDirection`: the pairing of the reflected momentum with a fixed
  one, as a trigonometric polynomial in `φ`.
* `Frame.ae_cosAngle_reflection_add_ne`: for almost every `φ` the cosine of the opening angle
  between the reflected and shifted momentum and a fixed one differs from a given number.
* `Frame.exists_orthonormal_pair`: two orthonormal spatial directions exist in at least two spatial
  dimensions.
* `Frame.isIsotropic_of_isAddHaarMeasure`: additive Haar measure on the momentum space is isotropic.
* `Frame.isIsotropic_map_onShell`: so is, for a fixed mass, the image of additive Haar measure on
  the spatial momenta under `Frame.onShell`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open MeasureTheory

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-! ### Reflections in spatial directions -/

/-- A reflection in a spatial direction preserves the energy. -/
theorem energy_reflection {v : V} (hv : F.energy v = 0) (p : V) :
    F.energy (g.reflection v p) = F.energy p := by
  simp [LinearMap.BilinForm.reflection_apply, hv]

/-- The direction at angle `φ / 2` from `e₁` in the plane of `e₁` and `e₂`. -/
def halfAngleDirection (e₁ e₂ : V) (φ : ℝ) : V :=
  Real.cos (φ / 2) • e₁ + Real.sin (φ / 2) • e₂

theorem halfAngleDirection_def (e₁ e₂ : V) (φ : ℝ) :
    halfAngleDirection e₁ e₂ φ = Real.cos (φ / 2) • e₁ + Real.sin (φ / 2) • e₂ :=
  (rfl)

/-- A direction in a spatial plane carries no energy. -/
theorem energy_halfAngleDirection {e₁ e₂ : V} (h₁ : F.energy e₁ = 0) (h₂ : F.energy e₂ = 0)
    (φ : ℝ) : F.energy (halfAngleDirection e₁ e₂ φ) = 0 := by
  simp [halfAngleDirection, h₁, h₂]

/-- A direction in the plane of two orthonormal spatial directions is a unit vector. -/
theorem apply_halfAngleDirection_self (hg : g.IsSymm) {e₁ e₂ : V} (h₁ : g e₁ e₁ = -1)
    (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) (φ : ℝ) :
    g (halfAngleDirection e₁ e₂ φ) (halfAngleDirection e₁ e₂ φ) = -1 := by
  have h₂₁ : g e₂ e₁ = 0 := by rw [hg.eq, h₁₂]
  simp only [halfAngleDirection, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h₁, h₂, h₁₂, h₂₁]
  linear_combination -Real.cos_sq_add_sin_sq (φ / 2)

/-- The pairing of a momentum `y`, reflected in the direction at angle `φ / 2`, with a momentum
`w` is a first-order trigonometric polynomial in `φ`. -/
theorem apply_reflection_halfAngleDirection (hg : g.IsSymm) {e₁ e₂ : V} (h₁ : g e₁ e₁ = -1)
    (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) (φ : ℝ) (y w : V) :
    g (g.reflection (halfAngleDirection e₁ e₂ φ) y) w =
      (g y w + g e₁ y * g e₁ w + g e₂ y * g e₂ w) +
        (g e₁ y * g e₁ w - g e₂ y * g e₂ w) * Real.cos φ +
        (g e₁ y * g e₂ w + g e₂ y * g e₁ w) * Real.sin φ := by
  rw [LinearMap.BilinForm.reflection_apply, apply_halfAngleDirection_self hg h₁ h₂ h₁₂]
  have hφ : φ = 2 * (φ / 2) := by ring
  have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    conv_lhs => rw [hφ, Real.cos_two_mul]
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    conv_lhs => rw [hφ, Real.sin_two_mul]
  rw [hc, hs]
  simp only [halfAngleDirection, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination 2 * g e₂ y * g e₂ w * Real.cos_sq_add_sin_sq (φ / 2)

/-- The two coefficients `a b - c d` and `a d + c b` have square sum `(a² + c²) (b² + d²)`, so they
do not both vanish for nonzero `a` and `b`. -/
private theorem coeff_ne {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b - c * d ≠ 0 ∨ a * d + c * b ≠ 0 := by
  by_contra! h
  have : a ^ 2 * b ^ 2 + (a * d) ^ 2 + (c * b) ^ 2 + (c * d) ^ 2 = 0 := by
    linear_combination (a * b - c * d) * h.1 + (a * d + c * b) * h.2
  have := mul_pos (pow_pos (abs_pos.2 ha) 2) (pow_pos (abs_pos.2 hb) 2)
  rw [sq_abs, sq_abs] at this
  nlinarith [sq_nonneg (a * d), sq_nonneg (c * b), sq_nonneg (c * d)]

/-- The pairing of a reflected momentum with a fixed one takes any given value only for a null set
of angles, if both have a nonzero component along `e₁`. -/
theorem ae_apply_reflection_ne (hg : g.IsSymm) {e₁ e₂ : V} (h₁ : g e₁ e₁ = -1)
    (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) {y w : V} (hy : g e₁ y ≠ 0) (hw : g e₁ w ≠ 0) (c : ℝ) :
    ∀ᵐ φ : ℝ, g (g.reflection (halfAngleDirection e₁ e₂ φ) y) w ≠ c := by
  filter_upwards [ae_sq_add_mul_cos_add_mul_sin_ne (coeff_ne (c := g e₂ y) (d := g e₂ w) hy hw)
    (g y w + g e₁ y * g e₁ w + g e₂ y * g e₂ w - c) 0 0 0] with φ hφ h
  rw [apply_reflection_halfAngleDirection hg h₁ h₂ h₁₂] at h
  apply hφ
  linear_combination (g y w + g e₁ y * g e₁ w + g e₂ y * g e₂ w - c +
        (g e₁ y * g e₁ w - g e₂ y * g e₂ w) * Real.cos φ +
        (g e₁ y * g e₂ w + g e₂ y * g e₁ w) * Real.sin φ) * h

/-- The opening angle between `y`, reflected in the direction at angle `φ / 2` and shifted by `u`,
and a momentum `b` has any given cosine only for a null set of `φ`, if `y` and `b` have a nonzero
component along `e₁`. -/
theorem ae_cosAngle_reflection_add_ne (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {e₁ e₂ : V}
    (hE₁ : F.energy e₁ = 0) (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1)
    (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) {y b : V} (hy : g e₁ y ≠ 0) (hb : g e₁ b ≠ 0)
    (u : V) (c : ℝ) :
    ∀ᵐ φ : ℝ, F.cosAngle (g.reflection (halfAngleDirection e₁ e₂ φ) y + u) b ≠ c := by
  set C := c ^ 2 * g (F.spatialPart b) (F.spatialPart b)
  filter_upwards [ae_sq_add_mul_cos_add_mul_sin_ne (coeff_ne (c := g e₂ y) (d := g e₂ b) hy hb)
    (g y b + g e₁ y * g e₁ b + g e₂ y * g e₂ b + g u b - F.energy (y + u) * F.energy b)
    (C * (g y y + g u u - F.energy (y + u) ^ 2 +
      2 * (g y u + g e₁ y * g e₁ u + g e₂ y * g e₂ u)))
    (C * (2 * (g e₁ y * g e₁ u - g e₂ y * g e₂ u)))
    (C * (2 * (g e₁ y * g e₂ u + g e₂ y * g e₁ u)))] with φ hφ h
  set a := g.reflection (halfAngleDirection e₁ e₂ φ) y + u with ha
  have hEa : F.energy a = F.energy (y + u) := by
    rw [ha, map_add, F.energy_reflection (F.energy_halfAngleDirection hE₁ hE₂ φ), map_add]
  have hab := F.spatialPart_pairing_spatialPart hg a b
  have haa := F.spatialPart_pairing_spatialPart hg a a
  have hyy := g.isOrthogonal_reflection hg (halfAngleDirection e₁ e₂ φ) y y
  have hyu := hg.eq (g.reflection (halfAngleDirection e₁ e₂ φ) y) u
  rw [hEa] at hab haa
  simp only [ha, map_add g, map_add (g _), LinearMap.add_apply] at hab haa
  rw [hyy] at haa
  rw [apply_reflection_halfAngleDirection hg h₁ h₂ h₁₂] at hab haa
  rw [← hyu] at haa
  rw [apply_reflection_halfAngleDirection hg h₁ h₂ h₁₂] at haa
  have key := F.cosAngle_mul_spatialNorm_mul_spatialNorm hg hs a b
  rw [h] at key
  have hna := F.spatialNorm_sq (hs a)
  have hnb := F.spatialNorm_sq (hs b)
  have key2 : g (F.spatialPart a) (F.spatialPart b) ^ 2 =
      C * g (F.spatialPart a) (F.spatialPart a) := by
    have : g (F.spatialPart a) (F.spatialPart b) ^ 2 =
      c ^ 2 * (F.spatialNorm a ^ 2 * F.spatialNorm b ^ 2) := by
        linear_combination (-c * (F.spatialNorm a * F.spatialNorm b) +
          g (F.spatialPart a) (F.spatialPart b)) * key
    rw [this, hna, hnb]; ring
  rw [hab, haa] at key2
  apply hφ
  linear_combination key2

/-- A form that is negative definite on the spatial parts is nonpositive on them. -/
theorem apply_spatialPart_self_nonpos
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0) (v : V) :
    g (F.spatialPart v) (F.spatialPart v) ≤ 0 := by
  by_cases h : F.spatialPart v = 0
  · simp [h]
  · exact (hneg v h).le

/-- Two orthonormal spatial directions exist when the space of spatial momenta has dimension at
least two and `g` is negative definite on it. -/
theorem exists_orthonormal_pair [Module.Finite ℝ V]
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) :
    ∃ e₁ e₂, F.energy e₁ = 0 ∧ F.energy e₂ = 0 ∧ g e₁ e₁ = -1 ∧ g e₂ e₂ = -1 ∧ g e₁ e₂ = 0 := by
  have hunit {x : V} (hx : F.energy x = 0) (hx0 : x ≠ 0) : ∃ c : ℝ, g (c • x) (c • x) = -1 := by
    have hxs : F.spatialPart x = x := F.spatialPart_eq_self_iff.2 (F.energy_eq_zero_iff.1 hx)
    have hlt := hneg x (by rwa [hxs])
    rw [hxs] at hlt
    refine ⟨(Real.sqrt (-g x x))⁻¹, ?_⟩
    have hsq := Real.mul_self_sqrt (neg_pos.2 hlt).le
    have h0 := (Real.sqrt_pos.2 (neg_pos.2 hlt)).ne'
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linarith
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (zero_lt_two.trans_le hdim)
  obtain ⟨c, hc⟩ := hunit x.property (by simpa using hx)
  let f := (g (c • (x : V))).domRestrict (LinearMap.ker F.energy)
  have hf : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have h := f.finrank_range_add_finrank_ker
    have h' := (Submodule.finrank_le (LinearMap.range f)).trans_eq (Module.finrank_self ℝ)
    omega
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hf
  obtain ⟨d, hd⟩ := hunit (y : LinearMap.ker F.energy).property (by simpa using hy)
  have hxy : g (c • (x : V)) ((y : LinearMap.ker F.energy) : V) = 0 := y.property
  exact ⟨_, _, by simp [LinearMap.mem_ker.1 x.property], by
    simp [LinearMap.mem_ker.1 (y : LinearMap.ker F.energy).property], hc, hd, by
    rw [map_smul, hxy, smul_zero]⟩

/-! ### Isotropic measures -/

/-- A measure on the momentum space is *isotropic* in the frame if it is invariant under the
reflection in every unit spatial direction and gives measure zero to the momenta with vanishing
component along any one of them. -/
structure IsIsotropic [MeasurableSpace V] (μ : Measure V) : Prop where
  /-- The measure is invariant under the reflection in every unit spatial direction. -/
  measurePreserving_reflection : ∀ v, F.energy v = 0 → g v v = -1 →
    MeasurePreserving (g.reflection v) μ μ
  /-- Almost every momentum has a nonzero component along any given unit spatial direction. -/
  ae_apply_ne_zero : ∀ v, F.energy v = 0 → g v v = -1 → ∀ᵐ p ∂μ, g v p ≠ 0

section Topology

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]

variable [MeasurableSpace V] [BorelSpace V]

/-- Every additive Haar measure on the momentum space is isotropic. -/
theorem isIsotropic_of_isAddHaarMeasure (μ : Measure V) [μ.IsAddHaarMeasure] :
    F.IsIsotropic μ := by
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.toContinuousSMul ℝ V
  have := IsModuleTopology.t2Space_of_finite_real V
  refine ⟨fun v _ _ => LinearMap.measurePreserving_of_involutive μ _
    (g.reflection_reflection_apply v), fun v _ hv => LinearMap.ae_apply_ne_zero μ fun h => ?_⟩
  simp [h] at hv

/-- For a fixed mass, the image of an additive Haar measure on the spatial momenta under
`Frame.onShell m` is isotropic. -/
theorem isIsotropic_map_onShell (hg : g.IsSymm) (m : ℝ) (μ : Measure (LinearMap.ker F.energy))
    [μ.IsAddHaarMeasure] :
    F.IsIsotropic (μ.map fun x : LinearMap.ker F.energy => F.onShell m x) := by
  have := IsModuleTopology.isTopologicalAddGroup ℝ V
  have := IsModuleTopology.toContinuousSMul ℝ V
  have := IsModuleTopology.t2Space_of_finite_real V
  have hP : Measurable fun x : LinearMap.ker F.energy => F.onShell m x := by
    fun_prop
  have hsymm {v : V} (hv : F.energy v = 0) (x : V) : g v (F.onShell m x) = g v x := by
    have hvn : g v F.n = 0 := F.energy_eq_zero_iff.1 hv
    simp [onShell_def, spatialPart_apply, hvn]
  refine ⟨fun v hv hvv => ?_, fun v hv hvv => ?_⟩
  · -- the reflection restricted to the spatial momenta
    have hmaps : ∀ x ∈ LinearMap.ker F.energy, g.reflection v x ∈ LinearMap.ker F.energy :=
      fun x hx => by rwa [LinearMap.mem_ker, F.energy_reflection hv]
    have hR := LinearMap.measurePreserving_of_involutive μ ((g.reflection v).restrict hmaps)
      fun x => Subtype.ext (g.reflection_reflection_apply v x)
    have hrefl : Measurable (g.reflection v) :=
      (IsModuleTopology.continuous_of_linearMap (R := ℝ) _).measurable
    refine ⟨hrefl, ?_⟩
    rw [Measure.map_map hrefl hP]
    conv_rhs => rw [← hR.map_eq, Measure.map_map hP hR.measurable]
    congr 1
    ext1 x
    have hx : F.spatialPart x = x := F.spatialPart_eq_self_iff.2 (F.energy_eq_zero_iff.1 x.property)
    have hx' : F.spatialPart (g.reflection v x) = g.reflection v x :=
      F.spatialPart_eq_self_iff.2 (F.energy_eq_zero_iff.1 (hmaps x x.property))
    have hn : g.reflection v F.n = F.n :=
      g.reflection_apply_of_orthogonal _ _ (F.energy_eq_zero_iff.1 hv)
    have hnorm : F.spatialNorm (g.reflection v x) = F.spatialNorm (x : V) := by
      rw [spatialNorm_def, spatialNorm_def, hx, hx', g.isOrthogonal_reflection hg]
    simp [onShell_def, hx, hx', hn, hnorm]
  · have hf : (g v).domRestrict (LinearMap.ker F.energy) ≠ 0 := fun h => by
      have := LinearMap.congr_fun h ⟨v, hv⟩
      simp [hvv] at this
    have hm : MeasurableSet {p | g v p ≠ 0} :=
      ((IsModuleTopology.continuous_of_linearMap (R := ℝ) (g v)).measurable
        (measurableSet_singleton 0)).compl
    rw [ae_map_iff hP.aemeasurable hm]
    filter_upwards [LinearMap.ae_apply_ne_zero μ hf] with x hx
    rwa [hsymm hv]

/-- The image of a σ-finite measure on the spatial momenta under `Frame.onShell m` is σ-finite. -/
theorem sigmaFinite_map_onShell (m : ℝ) (μ : Measure (LinearMap.ker F.energy)) [SigmaFinite μ] :
    SigmaFinite (μ.map fun x : LinearMap.ker F.energy => F.onShell m x) := by
  have := IsModuleTopology.t2Space_of_finite_real V
  have hP : Measurable fun x : LinearMap.ker F.energy => F.onShell m x := by
    fun_prop
  let Q : V → LinearMap.ker F.energy := fun p => ⟨F.spatialPart p, F.energy_spatialPart p⟩
  have hQ : Measurable Q := F.continuous_spatialPart.measurable.subtype_mk
  have hQP : Q ∘ (fun x : LinearMap.ker F.energy => F.onShell m x) = id := by
    ext x
    simpa [Q] using F.spatialPart_eq_self_iff.2 (F.energy_eq_zero_iff.1 x.property)
  have h : SigmaFinite ((μ.map fun x : LinearMap.ker F.energy => F.onShell m x).map Q) := by
    rw [Measure.map_map hQ hP, hQP, Measure.map_id]
    infer_instance
  exact h.of_map _ hQ.aemeasurable

end Topology

end EpsilonEridani.QFT.Jets.Frame

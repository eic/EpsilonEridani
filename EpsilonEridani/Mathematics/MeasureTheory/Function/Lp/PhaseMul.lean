/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Circle
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Multiplication of Lᵖ functions by continuous phases

The continuous functions from `X` to the unit circle act on `Lᵖ(X, E)` by pointwise multiplication.
This module bundles the operators `MeasureTheory.Lp.multiplicationOperator` of these phases as a
group homomorphism into the linear isometric equivalences and proves for `p < ∞` that almost
everywhere convergence of the phases gives strong convergence of the operators.

## Main definitions

* `EpsilonEridani.phaseMul`: the representation by multiplication.

## Main results

* `EpsilonEridani.phaseMul_apply`: the representation in terms of TauCeti's multiplication
  operators.
* `EpsilonEridani.phaseMul_compMeasurePreservingₗᵢ`: compatibility with changes of variables.
* `EpsilonEridani.tendsto_phaseMul`: phases that converge almost everywhere converge
  strongly.
* `EpsilonEridani.inner_phaseMul`: the matrix elements on `L²`.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup E]

section Lp

variable [NormedSpace ℂ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplication of an `Lᵖ` function by a continuous phase, as a linear isometry. -/
private def phaseMulₗᵢ (u : C(X, Circle)) : Lp E p μ →ₗᵢ[ℂ] Lp E p μ where
  toLinearMap := (Lp.multiplicationOperator
    (Lp.unitaryOfCircle (μ := μ) u.measurable.aemeasurable : Lp ℂ ∞ μ)).toLinearMap
  norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one <| by
    filter_upwards [Lp.coeFn_unitaryOfCircle (μ := μ) u.measurable.aemeasurable] with x hx
    rw [hx, Circle.norm_coe]

private theorem coeFn_phaseMulₗᵢ (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ u f =ᵐ[μ] fun x => (u x : ℂ) • f x := by
  filter_upwards [Lp.multiplicationOperator_ae
      (Lp.unitaryOfCircle (μ := μ) u.measurable.aemeasurable : Lp ℂ ∞ μ) f,
    Lp.coeFn_unitaryOfCircle (μ := μ) u.measurable.aemeasurable] with x h h₁
  rw [← h₁, ← h, phaseMulₗᵢ, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe]

private theorem phaseMulₗᵢ_mul (u v : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ (u * v) f = phaseMulₗᵢ u (phaseMulₗᵢ v f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseMulₗᵢ (u * v) f, coeFn_phaseMulₗᵢ u (phaseMulₗᵢ v f),
    coeFn_phaseMulₗᵢ v f] with x h h₁ h₂
  rw [h, h₁, h₂, smul_smul, mul_apply, Circle.coe_mul]

private theorem phaseMulₗᵢ_one (f : Lp E p μ) : phaseMulₗᵢ (1 : C(X, Circle)) f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseMulₗᵢ 1 f] with x h
  rw [h, one_apply, Circle.coe_one, one_smul]

private theorem phaseMulₗᵢ_surjective (u : C(X, Circle)) :
    Function.Surjective (phaseMulₗᵢ (E := E) (p := p) (μ := μ) u) := fun f =>
  ⟨phaseMulₗᵢ u⁻¹ f, by rw [← phaseMulₗᵢ_mul, mul_inv_cancel, phaseMulₗᵢ_one]⟩

/-- The isometric representation on `Lᵖ(X, E)` of the group of continuous functions from `X` to the
unit circle, by pointwise multiplication. -/
def phaseMul : C(X, Circle) →* (Lp E p μ ≃ₗᵢ[ℂ] Lp E p μ) where
  toFun u := .ofSurjective (phaseMulₗᵢ u) (phaseMulₗᵢ_surjective u)
  map_one' := by
    ext1 f
    rw [LinearIsometryEquiv.coe_ofSurjective, phaseMulₗᵢ_one, LinearIsometryEquiv.coe_one, id_eq]
  map_mul' u v := by
    ext1 f
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.coe_ofSurjective, phaseMulₗᵢ_mul]

/-- `phaseMul u` is TauCeti's multiplication operator with the symbol of `u` in `L∞`. -/
theorem phaseMul_apply (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMul u f = Lp.multiplicationOperator
      (Lp.unitaryOfCircle (μ := μ) u.measurable.aemeasurable : Lp ℂ ∞ μ) f := (rfl)

/-- `phaseMul u f` is almost everywhere the product of `u` and `f`. -/
theorem coeFn_phaseMul (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMul u f =ᵐ[μ] fun x => (u x : ℂ) • f x := by
  rw [phaseMul, MonoidHom.coe_mk, OneHom.coe_mk, LinearIsometryEquiv.coe_ofSurjective]
  exact coeFn_phaseMulₗᵢ u f

/-- Multiplication by a phase commutes with a measure-preserving change of variables `g`, which
also acts on the phase. -/
theorem phaseMul_compMeasurePreservingₗᵢ {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} (g : C(Y, X)) (hg : MeasurePreserving g ν μ) (u : C(X, Circle))
    (f : Lp E p μ) :
    phaseMul (u.comp g) (Lp.compMeasurePreservingₗᵢ ℂ g hg f) =
      Lp.compMeasurePreservingₗᵢ ℂ g hg (phaseMul u f) := by
  have hu : (Lp.unitaryOfCircle (μ := ν) (u.comp g).measurable.aemeasurable : Lp ℂ ∞ ν) =
      Lp.compMeasurePreserving g hg
        (Lp.unitaryOfCircle (μ := μ) u.measurable.aemeasurable : Lp ℂ ∞ μ) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_unitaryOfCircle (μ := ν) (u.comp g).measurable.aemeasurable,
      Lp.coeFn_compMeasurePreserving
        (Lp.unitaryOfCircle (μ := μ) u.measurable.aemeasurable : Lp ℂ ∞ μ) hg,
      hg.quasiMeasurePreserving.ae
        (Lp.coeFn_unitaryOfCircle (μ := μ) u.measurable.aemeasurable)] with y h₁ h₂ h₃
    rw [h₁, h₂, Function.comp_apply, h₃, ContinuousMap.comp_apply]
  rw [phaseMul_apply, phaseMul_apply, Lp.compMeasurePreservingₗᵢ_apply,
    Lp.compMeasurePreservingₗᵢ_apply, hu, Lp.compMeasurePreserving_multiplicationOperator_apply]

/-- Almost everywhere convergence of the phases implies strong convergence of the multiplication
operators on `Lᵖ` for `p < ∞`. -/
theorem tendsto_phaseMul (hp : p ≠ ∞) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → C(X, Circle)} {v : C(X, Circle)}
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (v x))) (f : Lp E p μ) :
    Tendsto (fun i => phaseMul (u i) f) l (𝓝 (phaseMul v f)) := by
  have hmem (i : ι) : MemLp (fun x => (u i x : ℂ) • f x) p μ :=
    (Lp.memLp (phaseMul (u i) f)).ae_eq (coeFn_phaseMul (u i) f)
  refine (TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hmem (coeFn_phaseMul v f)
    (fun i => ae_of_all _ fun x => by simp [norm_smul]) (h.mono fun x hx => ?_)).congr fun i =>
      Lp.ext ((hmem i).coeFn_toLp.trans (coeFn_phaseMul (u i) f).symm)
  exact (((by fun_prop : Continuous ((↑) : Circle → ℂ)).tendsto _).comp hx).smul_const _

end Lp

section L2

variable [InnerProductSpace ℂ E]

/-- The matrix elements of multiplication by a phase. -/
theorem inner_phaseMul (u : C(X, Circle)) (f g : Lp E 2 μ) :
    ⟪f, phaseMul u g⟫_ℂ = ∫ x, (u x : ℂ) * ⟪f x, g x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_phaseMul u g] with x hx
  rw [hx, inner_smul_right]

end L2

end EpsilonEridani

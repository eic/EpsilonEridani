/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Linfty.Circle
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic

/-!
# Multiplication of Lᵖ functions by continuous phases

The continuous functions from `X` to the unit circle act on `Lᵖ(X, E)` by pointwise multiplication.
This module bundles the operators `MeasureTheory.Lp.multiplicationOperator` of these phases as a
group homomorphism into the linear isometric equivalences and proves for `p < ∞` that almost
everywhere convergence of the phases gives strong convergence of the operators.

## Main definitions

* `EpsilonEridani.phaseMul`: the representation by multiplication.

## Main results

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

/-- The class in `L∞` of the continuous phase `u`, as a symbol of `Lp.multiplicationOperator`. -/
local notation "⟦" u "⟧[" ν "]" =>
  (@Lp.unitaryOfCircle _ _ ν _ (Measurable.aemeasurable (ContinuousMap.measurable u)) : Lp ℂ ∞ ν)

private theorem unitaryOfCircle_mul (u v : C(X, Circle)) : ⟦u * v⟧[μ] = ⟦u⟧[μ] * ⟦v⟧[μ] := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_unitaryOfCircle (μ := μ) (u * v).measurable.aemeasurable,
    Lp.coeFn_unitaryOfCircle (μ := μ) u.measurable.aemeasurable,
    Lp.coeFn_unitaryOfCircle (μ := μ) v.measurable.aemeasurable,
    Lp.coeFn_mul ⟦u⟧[μ] ⟦v⟧[μ]] with x h h₁ h₂ h₃
  rw [h, h₃, Pi.mul_apply, h₁, h₂, mul_apply, Circle.coe_mul]

private theorem unitaryOfCircle_one : ⟦(1 : C(X, Circle))⟧[μ] = 1 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_unitaryOfCircle (μ := μ) (1 : C(X, Circle)).measurable.aemeasurable,
    Lp.coeFn_one (E := ℂ) (μ := μ)] with x h h₁
  rw [h, h₁, one_apply, Circle.coe_one, Pi.one_apply]

/-- Multiplication of an `Lᵖ` function by a continuous phase, as a linear isometry. -/
private def phaseMulₗᵢ (u : C(X, Circle)) : Lp E p μ →ₗᵢ[ℂ] Lp E p μ where
  toLinearMap := (Lp.multiplicationOperator ⟦u⟧[μ]).toLinearMap
  norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one <| by
    filter_upwards [Lp.coeFn_unitaryOfCircle (μ := μ) u.measurable.aemeasurable] with x hx
    rw [hx, Circle.norm_coe]

private theorem phaseMulₗᵢ_apply (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ u f = Lp.multiplicationOperator ⟦u⟧[μ] f := rfl

private theorem phaseMulₗᵢ_mul (u v : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ (u * v) f = phaseMulₗᵢ u (phaseMulₗᵢ v f) := by
  simp only [phaseMulₗᵢ_apply, unitaryOfCircle_mul,
    ← Lp.multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.comp_apply]

private theorem phaseMulₗᵢ_one (f : Lp E p μ) : phaseMulₗᵢ (1 : C(X, Circle)) f = f := by
  rw [phaseMulₗᵢ_apply, unitaryOfCircle_one, Lp.multiplicationOperator_one,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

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

private theorem phaseMul_apply (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMul u f = Lp.multiplicationOperator ⟦u⟧[μ] f := rfl

/-- `phaseMul u f` is almost everywhere the product of `u` and `f`. -/
theorem coeFn_phaseMul (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMul u f =ᵐ[μ] fun x => (u x : ℂ) • f x := by
  rw [phaseMul_apply]
  filter_upwards [Lp.multiplicationOperator_ae ⟦u⟧[μ] f,
    Lp.coeFn_unitaryOfCircle (μ := μ) u.measurable.aemeasurable] with x h h₁
  rw [h, h₁]

/-- Multiplication by a phase commutes with a measure-preserving change of variables `g`, which
also acts on the phase. -/
theorem phaseMul_compMeasurePreservingₗᵢ {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} (g : C(Y, X)) (hg : MeasurePreserving g ν μ) (u : C(X, Circle))
    (f : Lp E p μ) :
    phaseMul (u.comp g) (Lp.compMeasurePreservingₗᵢ ℂ g hg f) =
      Lp.compMeasurePreservingₗᵢ ℂ g hg (phaseMul u f) := by
  have hu : ⟦u.comp g⟧[ν] = Lp.compMeasurePreserving g hg ⟦u⟧[μ] := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_unitaryOfCircle (μ := ν) (u.comp g).measurable.aemeasurable,
      Lp.coeFn_compMeasurePreserving ⟦u⟧[μ] hg, hg.quasiMeasurePreserving.ae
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

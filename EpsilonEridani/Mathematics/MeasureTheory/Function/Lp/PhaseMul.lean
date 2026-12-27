/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic

/-!
# Multiplication of Lᵖ functions by continuous phases

The continuous functions from `X` to the unit circle act on `Lᵖ(X, E)` by pointwise multiplication.
This module bundles the operators `MeasureTheory.Lp.multiplicationOperator` of these phases as a
group homomorphism into the linear isometric equivalences and proves for `p < ∞` that pointwise
convergence of the phases gives strong convergence of the operators.

## Main definitions

* `EpsilonEridani.phaseMul`: the representation by multiplication.

## Main results

* `EpsilonEridani.phaseMul_compMeasurePreservingₗᵢ`: compatibility with changes of variables.
* `EpsilonEridani.tendsto_phaseMul`: phases that converge pointwise converge strongly.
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

/-- The class in `L∞` of a continuous phase. -/
private def phaseClass (μ : Measure X) (u : C(X, Circle)) : Lp ℂ ∞ μ :=
  BoundedContinuousFunction.toLpTop μ ℂ
    (.ofNormedAddCommGroup (fun x => (u x : ℂ)) (by fun_prop) 1 fun x => by simp)

private theorem coeFn_phaseClass (u : C(X, Circle)) :
    phaseClass μ u =ᵐ[μ] fun x => (u x : ℂ) := BoundedContinuousFunction.coeFn_toLpTop μ _

private theorem phaseClass_mul (u v : C(X, Circle)) :
    phaseClass μ (u * v) = phaseClass μ u * phaseClass μ v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseClass (μ := μ) (u * v), coeFn_phaseClass (μ := μ) u,
    coeFn_phaseClass (μ := μ) v, Lp.coeFn_mul (phaseClass μ u) (phaseClass μ v)] with x h h₁ h₂ h₃
  rw [h, h₃, Pi.mul_apply, h₁, h₂, mul_apply, Circle.coe_mul]

private theorem phaseClass_one : phaseClass μ (1 : C(X, Circle)) = 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseClass (μ := μ) 1, Lp.coeFn_one (E := ℂ) (μ := μ)] with x h h₁
  rw [h, h₁, one_apply, Circle.coe_one, Pi.one_apply]

/-- Multiplication of an `Lᵖ` function by a continuous phase, as a linear isometry. -/
private def phaseMulₗᵢ (u : C(X, Circle)) : Lp E p μ →ₗᵢ[ℂ] Lp E p μ where
  toLinearMap := (Lp.multiplicationOperator (phaseClass μ u)).toLinearMap
  norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one <| by
    filter_upwards [coeFn_phaseClass (μ := μ) u] with x hx
    rw [hx, Circle.norm_coe]

private theorem phaseMulₗᵢ_apply (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ u f = Lp.multiplicationOperator (phaseClass μ u) f := rfl

private theorem phaseMulₗᵢ_mul (u v : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ (u * v) f = phaseMulₗᵢ u (phaseMulₗᵢ v f) := by
  simp only [phaseMulₗᵢ_apply, phaseClass_mul,
    ← Lp.multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.comp_apply]

private theorem phaseMulₗᵢ_one (f : Lp E p μ) : phaseMulₗᵢ (1 : C(X, Circle)) f = f := by
  rw [phaseMulₗᵢ_apply, phaseClass_one, Lp.multiplicationOperator_one]
  rfl

/-- The isometric representation on `Lᵖ(X, E)` of the group of continuous functions from `X` to the
unit circle, by pointwise multiplication. -/
def phaseMul : C(X, Circle) →* (Lp E p μ ≃ₗᵢ[ℂ] Lp E p μ) where
  toFun u := .ofSurjective (phaseMulₗᵢ u) fun f =>
    ⟨phaseMulₗᵢ u⁻¹ f, by rw [← phaseMulₗᵢ_mul, mul_inv_cancel, phaseMulₗᵢ_one]⟩
  map_one' := by ext1 f; exact phaseMulₗᵢ_one f
  map_mul' u v := by ext1 f; exact phaseMulₗᵢ_mul u v f

/-- `phaseMul u f` is almost everywhere the product of `u` and `f`. -/
theorem coeFn_phaseMul (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMul u f =ᵐ[μ] fun x => (u x : ℂ) • f x := by
  filter_upwards [Lp.multiplicationOperator_ae (phaseClass μ u) f, coeFn_phaseClass (μ := μ) u]
    with x h h₁
  rw [← h₁]
  exact h

/-- Multiplication by a phase commutes with a measure-preserving change of variables `g`, which
also acts on the phase. -/
theorem phaseMul_compMeasurePreservingₗᵢ {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} (g : C(Y, X)) (hg : MeasurePreserving g ν μ) (u : C(X, Circle))
    (f : Lp E p μ) :
    phaseMul (u.comp g) (Lp.compMeasurePreservingₗᵢ ℂ g hg f) =
      Lp.compMeasurePreservingₗᵢ ℂ g hg (phaseMul u f) := by
  have hu : phaseClass ν (u.comp g) = Lp.compMeasurePreserving g hg (phaseClass μ u) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_phaseClass (μ := ν) (u.comp g),
      Lp.coeFn_compMeasurePreserving (phaseClass μ u) hg,
      hg.quasiMeasurePreserving.ae (coeFn_phaseClass (μ := μ) u)] with y h₁ h₂ h₃
    rw [h₁, h₂, Function.comp_apply, h₃, ContinuousMap.comp_apply]
  refine .trans ?_ (Lp.compMeasurePreserving_multiplicationOperator_apply hg _ f).symm
  rw [← hu]
  rfl

/-- Pointwise convergence of the phases implies strong convergence of the multiplication operators
on `Lᵖ` for `p < ∞`. -/
theorem tendsto_phaseMul (hp : p ≠ ∞) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → C(X, Circle)} {v : C(X, Circle)} (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (f : Lp E p μ) : Tendsto (fun i => phaseMul (u i) f) l (𝓝 (phaseMul v f)) := by
  have hmem (i : ι) : MemLp (fun x => (u i x : ℂ) • f x) p μ :=
    (Lp.memLp (phaseMul (u i) f)).ae_eq (coeFn_phaseMul (u i) f)
  refine (TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hmem (coeFn_phaseMul v f)
    (fun i => ae_of_all _ fun x => by simp [norm_smul]) (ae_of_all _ fun x => ?_)).congr fun i =>
      Lp.ext ((hmem i).coeFn_toLp.trans (coeFn_phaseMul (u i) f).symm)
  exact (((by fun_prop : Continuous ((↑) : Circle → ℂ)).tendsto _).comp (h x)).smul_const _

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

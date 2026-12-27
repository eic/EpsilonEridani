/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multiplication of Lᵖ functions by continuous phases

The continuous functions from `X` to the unit circle act on `Lᵖ(X, E)` by pointwise multiplication.
This module bundles the action as a group homomorphism into the linear isometric equivalences and
proves for `p = 2` that pointwise convergence of the phases gives strong convergence of the
operators.

## Main definitions

* `EpsilonEridani.phaseMul`: the representation by multiplication.

## Main results

* `EpsilonEridani.inner_phaseMul`: its matrix elements.
* `EpsilonEridani.tendsto_inner_phaseMul`: phases that converge pointwise converge weakly.
* `EpsilonEridani.tendsto_phaseMul`: phases that converge pointwise converge strongly.
* `EpsilonEridani.phaseMul_compMeasurePreservingₗᵢ`: compatibility with changes of variables.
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

omit [Fact (1 ≤ p)] in
private theorem memLp_phase_smul (u : C(X, Circle)) (f : Lp E p μ) :
    MemLp (fun x => (u x : ℂ) • f x) p μ := by
  have hu : Continuous fun x => (u x : ℂ) := by fun_prop
  refine (Lp.memLp f).of_le (hu.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => ?_)
  simp [norm_smul]

/-- Multiplication of an `Lᵖ` function by a continuous phase, as a linear isometry. -/
private def phaseMulₗᵢ (u : C(X, Circle)) : Lp E p μ →ₗᵢ[ℂ] Lp E p μ where
  toFun f := (memLp_phase_smul u f).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phase_smul u (f + g)).coeFn_toLp, (memLp_phase_smul u f).coeFn_toLp,
      (memLp_phase_smul u g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_phase_smul u f).toLp _) ((memLp_phase_smul u g).toLp _)]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply]
    exact smul_add _ _ _
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phase_smul u (c • f)).coeFn_toLp, (memLp_phase_smul u f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_phase_smul u f).toLp _)] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_comm]
  norm_map' f := by
    refine le_antisymm ?_ ?_ <;> refine Lp.norm_le_norm_of_ae_le ?_ <;>
      filter_upwards [(memLp_phase_smul u f).coeFn_toLp] with x hx <;>
      simp [hx, norm_smul]

private theorem coeFn_phaseMulₗᵢ (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ u f =ᵐ[μ] fun x => (u x : ℂ) • f x := (memLp_phase_smul u f).coeFn_toLp

private theorem phaseMulₗᵢ_mul (u v : C(X, Circle)) (f : Lp E p μ) :
    phaseMulₗᵢ (u * v) f = phaseMulₗᵢ u (phaseMulₗᵢ v f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseMulₗᵢ (u * v) f, coeFn_phaseMulₗᵢ v f,
    coeFn_phaseMulₗᵢ u (phaseMulₗᵢ v f)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂, mul_apply, Circle.coe_mul, mul_smul]

private theorem phaseMulₗᵢ_one (f : Lp E p μ) : phaseMulₗᵢ (1 : C(X, Circle)) f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseMulₗᵢ (1 : C(X, Circle)) f] with x h
  rw [h, one_apply, Circle.coe_one, one_smul]

/-- The isometric representation on `Lᵖ(X, E)` of the group of continuous functions from `X` to the
unit circle, by pointwise multiplication. -/
def phaseMul : C(X, Circle) →* (Lp E p μ ≃ₗᵢ[ℂ] Lp E p μ) where
  toFun u := .ofSurjective (phaseMulₗᵢ u) fun f =>
    ⟨phaseMulₗᵢ u⁻¹ f, by rw [← phaseMulₗᵢ_mul, mul_inv_cancel, phaseMulₗᵢ_one]⟩
  map_one' := by ext1 f; exact phaseMulₗᵢ_one f
  map_mul' u v := by ext1 f; exact phaseMulₗᵢ_mul u v f

/-- `phaseMul u f` is almost everywhere the product of `u` and `f`. -/
theorem coeFn_phaseMul (u : C(X, Circle)) (f : Lp E p μ) :
    phaseMul u f =ᵐ[μ] fun x => (u x : ℂ) • f x := coeFn_phaseMulₗᵢ u f

/-- Multiplication by a phase commutes with a measure-preserving change of variables `g`, which
also acts on the phase. -/
theorem phaseMul_compMeasurePreservingₗᵢ {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} (g : C(Y, X)) (hg : MeasurePreserving g ν μ) (u : C(X, Circle))
    (f : Lp E p μ) :
    phaseMul (u.comp g) (Lp.compMeasurePreservingₗᵢ ℂ g hg f) =
      Lp.compMeasurePreservingₗᵢ ℂ g hg (phaseMul u f) := by
  have hcomp (f : Lp E p μ) : Lp.compMeasurePreservingₗᵢ ℂ g hg f =ᵐ[ν] f ∘ g :=
    Lp.coeFn_compMeasurePreserving f hg
  refine Lp.ext ?_
  filter_upwards [hcomp f, coeFn_phaseMul (u.comp g) (Lp.compMeasurePreservingₗᵢ ℂ g hg f),
    hcomp (phaseMul u f), hg.quasiMeasurePreserving.ae (coeFn_phaseMul u f)] with y h₁ h₂ h₃ h₄
  rw [h₂, h₁, h₃, Function.comp_apply, Function.comp_apply, h₄, ContinuousMap.comp_apply]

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

/-- Pointwise convergence of the phases implies weak convergence of the multiplication operators. -/
theorem tendsto_inner_phaseMul {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → C(X, Circle)} {v : C(X, Circle)} (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (f g : Lp E 2 μ) :
    Tendsto (fun i => ⟪f, phaseMul (u i) g⟫_ℂ) l (𝓝 ⟪f, phaseMul v g⟫_ℂ) := by
  simp only [inner_phaseMul]
  have hint (w : C(X, Circle)) : AEStronglyMeasurable (fun x => (w x : ℂ) * ⟪f x, g x⟫_ℂ) μ := by
    refine (L2.integrable_inner f (phaseMul w g)).aestronglyMeasurable.congr ?_
    filter_upwards [coeFn_phaseMul w g] with x hx
    rw [hx, inner_smul_right]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖⟪f x, g x⟫_ℂ‖)
    (Eventually.of_forall fun i => hint _) (Eventually.of_forall fun i => ae_of_all _ fun x => ?_)
    (L2.integrable_inner f g).norm (ae_of_all _ fun x => ?_)
  · simp
  · exact (((by fun_prop : Continuous ((↑) : Circle → ℂ)).tendsto _).comp (h x)).mul_const _

/-- Pointwise convergence of the phases implies strong convergence of the multiplication
operators. -/
theorem tendsto_phaseMul {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → C(X, Circle)} {v : C(X, Circle)} (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (f : Lp E 2 μ) : Tendsto (fun i => phaseMul (u i) f) l (𝓝 (phaseMul v f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- Both vectors have the norm of `f`, so weak convergence controls the norm of the difference.
  have h1 : Tendsto (fun i => ‖phaseMul (u i) f - phaseMul v f‖ ^ 2) l (𝓝 0) := by
    have h2 := (Complex.continuous_re.tendsto _).comp
      (tendsto_inner_phaseMul h (phaseMul v f) f)
    have h3 := (h2.const_mul 2).const_sub (2 * ‖f‖ ^ 2)
    rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map] at h3
    have h0 : 2 * ‖f‖ ^ 2 - 2 * ((‖f‖ : ℂ) ^ 2).re = 0 := by norm_cast; ring
    simp only [Complex.coe_algebraMap, h0] at h3
    refine h3.congr fun i => ?_
    rw [← norm_sub_rev, @norm_sub_sq ℂ, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    simp only [Function.comp_apply, RCLike.re_eq_complex_re]
    ring
  simpa using h1.sqrt

end L2

end EpsilonEridani

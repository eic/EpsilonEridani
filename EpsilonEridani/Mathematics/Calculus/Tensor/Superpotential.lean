/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Calculus.Tensor.PartialDeriv
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Divergence
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Conservation under a superpotential improvement

For a twice continuously differentiable tensor field antisymmetric in its first two indices,
the double divergence vanishes. The two derivatives commute by the symmetry of the second
Fréchet derivative. Consequently, adding the divergence of a superpotential to a tensor
preserves its divergence for any constant metric. The derivative formula is over a nontrivially
normed field, and the conservation identities use the symmetry of the second derivative over
real or complex scalars.
-/

public section

noncomputable section

namespace EpsilonEridani

open Matrix Filter
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of the divergence of a tensor field with twice continuously differentiable
components, expressed through their second Fréchet derivatives. -/
theorem hasLineDerivAt_tensorDivergence_tensorPartialDeriv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (g : Matrix n n 𝕜) {B : (n → 𝕜) → Matrix n n 𝕜} {x : n → 𝕜}
    (hB : ∀ κ μ, ContDiffAt 𝕜 2 (fun y => B y κ μ) x) (μ : n) (v : n → 𝕜) :
    HasLineDerivAt 𝕜 (fun y => tensorDivergence g (tensorPartialDeriv B y) μ)
      (∑ ρ, ∑ κ, g⁻¹ ρ κ *
        (fderiv 𝕜 (fderiv 𝕜 (fun y => B y κ μ)) x v (Pi.single ρ 1))) x v := by
  have hd (ρ κ : n) :
      HasLineDerivAt 𝕜 (fun y => lineDeriv 𝕜 (fun z => B z κ μ) y (Pi.single ρ 1))
        (fderiv 𝕜 (fderiv 𝕜 (fun z => B z κ μ)) x v (Pi.single ρ 1)) x v := by
    have h := (hB κ μ).fderiv_right (m := 1) (by norm_num)
    have h' := (h.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single ρ 1 : n → 𝕜) x)
    refine (by simpa using h'.hasLineDerivAt v : HasLineDerivAt 𝕜
      (fun y => fderiv 𝕜 (fun z => B z κ μ) y (Pi.single ρ 1)) _ x v).congr_of_eventuallyEq ?_
    filter_upwards [(hB κ μ).eventually (by simp)] with y hy
    exact (hy.differentiableAt two_ne_zero).lineDeriv_eq_fderiv
  simp only [HasLineDerivAt, tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply]
  exact HasDerivAt.fun_sum fun ρ _ => HasDerivAt.fun_sum fun κ _ => (hd ρ κ).const_mul _

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Two contracted derivatives of a superpotential vanish when its first two indices are
antisymmetric near the point and its components are twice continuously differentiable there.
The last index of the superpotential is arbitrary. -/
theorem tensorDivergence_tensorPartialDeriv_superpotential_eq_zero
    (g : Matrix n n 𝕜) {B : n → (n → 𝕜) → Matrix n n 𝕜} {x : n → 𝕜}
    (hB : ∀ᶠ y in 𝓝 x, ∀ ν, (B ν y)ᵀ = -B ν y)
    (hSmooth : ∀ ν κ μ, ContDiffAt 𝕜 2 (fun y => B ν y κ μ) x) :
    tensorDivergence g (tensorPartialDeriv
      (fun y => of fun μ ν => tensorDivergence g (tensorPartialDeriv (B ν) y) μ) x) = 0 := by
  funext ν
  -- Group each derivative index with its contracted tensor index, so swapping the two
  -- pairs preserves the metric factors and reverses the sign of the second derivative.
  let s (p q : n × n) : 𝕜 := g⁻¹ p.1 p.2 * (g⁻¹ q.1 q.2 *
    fderiv 𝕜 (fderiv 𝕜 (fun y => B ν y q.2 p.2)) x (Pi.single p.1 1) (Pi.single q.1 1))
  have hs (p q : n × n) : s q p = -s p q := by
    have hneg : (fun y => B ν y p.2 q.2) =ᶠ[𝓝 x] fun y => -B ν y q.2 p.2 := by
      filter_upwards [hB] with y hy
      simpa only [transpose_apply, Matrix.neg_apply] using congr_fun₂ (hy ν) q.2 p.2
    have hdneg : fderiv 𝕜 (fun y => B ν y p.2 q.2) =ᶠ[𝓝 x]
        fun y => -fderiv 𝕜 (fun z => B ν z q.2 p.2) y := by
      filter_upwards [hneg.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq, fderiv_fun_neg]
    simp only [s, hdneg.fderiv_eq, fderiv_fun_neg, neg_apply]
    rw [(hSmooth ν q.2 p.2).isSymmSndFDerivAt (by simp) |>.eq
      (Pi.single q.1 1) (Pi.single p.1 1)]
    ring
  have hsum : (∑ p, ∑ q, s p q) = 0 := by
    have h : (∑ p, ∑ q, s p q) = -(∑ p, ∑ q, s p q) := by
      calc
        _ = ∑ p, ∑ q, s q p := Finset.sum_comm
        _ = _ := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun q _ => hs p q
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h)
  rw [tensorDivergence_apply]
  simp only [Matrix.mul_apply, tensorPartialDeriv_apply, of_apply,
    (hasLineDerivAt_tensorDivergence_tensorPartialDeriv g (hSmooth ν) _ _).lineDeriv,
    Pi.zero_apply]
  simpa only [s, Fintype.sum_prod_type, Finset.mul_sum] using hsum

/-- Adding an antisymmetric superpotential divergence preserves the divergence of a tensor.
The improvement identity need only hold near the point. Line differentiability of the
improved tensor and twice continuous differentiability of the superpotential suffice. -/
theorem tensorDivergence_tensorPartialDeriv_eq_of_add_superpotential_divergence
    (g : Matrix n n 𝕜) {B : n → (n → 𝕜) → Matrix n n 𝕜}
    {X Y : (n → 𝕜) → Matrix n n 𝕜} {x : n → 𝕜}
    (hB : ∀ᶠ y in 𝓝 x, ∀ ν, (B ν y)ᵀ = -B ν y)
    (hSmooth : ∀ ν κ μ, ContDiffAt 𝕜 2 (fun y => B ν y κ μ) x)
    (hX : ∀ ρ μ ν, LineDifferentiableAt 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1))
    (hImprovement : ∀ᶠ y in 𝓝 x, X y = Y y +
      of (fun μ ν => tensorDivergence g (tensorPartialDeriv (B ν) y) μ)) :
    tensorDivergence g (tensorPartialDeriv X x) =
      tensorDivergence g (tensorPartialDeriv Y x) := by
  -- Differentiate the improvement relation solved for the original tensor Y.
  let D (y : n → 𝕜) : Matrix n n 𝕜 :=
    of fun μ ν => tensorDivergence g (tensorPartialDeriv (B ν) y) μ
  have hpartial : tensorPartialDeriv Y x =
      tensorPartialDeriv X x - tensorPartialDeriv D x := by
    funext ρ
    apply tensorPartialDeriv_eq_of_hasLineDerivAt
    intro μ ν
    have hd := hasLineDerivAt_tensorDivergence_tensorPartialDeriv g (hSmooth ν) μ (Pi.single ρ 1)
    have hd' : HasLineDerivAt 𝕜 (fun y => D y μ ν)
        (tensorPartialDeriv D x ρ μ ν) x (Pi.single ρ 1) := by
      rw [tensorPartialDeriv_apply]
      simpa only [D, of_apply] using hd.lineDifferentiableAt.hasLineDerivAt
    have heq : (fun y => Y y μ ν) =ᶠ[𝓝 x] fun y => X y μ ν - D y μ ν := by
      filter_upwards [hImprovement] with y hy
      have hh := congr_fun₂ hy μ ν
      simp only [Matrix.add_apply, of_apply] at hh
      simp only [D, of_apply]
      exact eq_sub_of_add_eq hh.symm
    have hh := (hX ρ μ ν).hasLineDerivAt
    simp only [Pi.sub_apply, Matrix.sub_apply, tensorPartialDeriv_apply]
    have hsub : HasLineDerivAt 𝕜 (fun y => X y μ ν - D y μ ν)
        (lineDeriv 𝕜 (fun y => X y μ ν) x (Pi.single ρ 1) -
          lineDeriv 𝕜 (fun y => D y μ ν) x (Pi.single ρ 1)) x (Pi.single ρ 1) := by
      simp only [HasLineDerivAt, tensorPartialDeriv_apply] at hh hd' ⊢
      exact hh.fun_sub hd'
    exact hsub.congr_of_eventuallyEq heq
  rw [hpartial, map_sub, tensorDivergence_tensorPartialDeriv_superpotential_eq_zero g hB hSmooth,
    sub_zero]

end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Stationary momentum routings

When the first Symanzik polynomial evaluates to a unit in the coefficient ring at the supplied
weights, the weighted fundamental-cycle equations select a unique routing of the external
momenta, if a routing exists. For a quadratic
form with separating polar form, these equations express stationarity in the loop momenta.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

section Routing

variable {R : Type*} [CommRing R] [Module R M]

/-- The weighted sum of a loop routing around a fundamental cycle is the corresponding
row of the loop matrix acting on the loop momenta. -/
theorem sum_smul_loopRouting_eq [Fintype (E(G) \ T : Set β)]
    (hT : G.IsSpanningForest T) (x : β → R)
    (ℓ : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
    ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • loopRouting R M o hT ℓ e =
      ∑ j, loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val) i j • ℓ j := by
  classical
  rw [loopMatrix_def, Matrix.sum_mul_apply_smul]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom,
    Function.comp_apply, loopRouting_apply, Int.cast_smul_eq_zsmul]

variable [Fintype L] {a : L → V(G)} {p : L → M} {x : β → R}

open scoped Matrix.Module in
/-- When the first Symanzik polynomial evaluates to a unit in the coefficient ring at the
supplied weights, there is exactly one routing satisfying the weighted cycle conditions.
The external momenta must admit a routing, equivalently they must sum to zero in each
connected component. -/
theorem existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero (hT : G.IsSpanningForest T)
    (hp : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty)
    (hU : IsUnit (eval x (symanzikU R G))) :
    ∃! q : E(G) → M, q ∈ momentumRoutings R o a p ∧
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q e = 0 := by
  classical
  let := Fintype.ofFinite (E(G) \ T : Set β)
  let A := loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)
  have hA : IsUnit A.det :=
    (det_loopMatrix_eq_eval_symanzikU o hT x).symm ▸ hU
  let q₀ := treeRouting R M T o a p
  let b (i : (E(G) \ T : Set β)) := ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q₀ e
  obtain ⟨ℓ, hℓ, huniq⟩ :=
    ((A.isUnit_iff_isUnit_det.mpr hA).smul_bijective).existsUnique (-b)
  have hb (v : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
      ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) •
        (loopRouting R M o hT v + q₀) e = (A • v) i + b i := by
    simp only [Pi.add_apply, smul_add, sum_add_distrib, sum_smul_loopRouting_eq,
      Matrix.Module.smul_apply, A, b]
  refine ⟨loopRouting R M o hT ℓ + q₀,
    ⟨loopRouting_add_treeRouting_mem_momentumRoutings hT hp ℓ, fun i => ?_⟩, ?_⟩
  · rw [hb]
    rw [hℓ, Pi.neg_apply, neg_add_cancel]
  · rintro q ⟨hq, hcycle⟩
    rw [eq_loopRouting_add_treeRouting hT hq] at hcycle ⊢
    let v : (E(G) \ T : Set β) → M := q ∘ Set.inclusion Set.sdiff_subset
    have hc : A • v = -b :=
      funext fun i => eq_neg_of_add_eq_zero_left ((hb v i).symm.trans (hcycle i))
    simpa only [v, q₀] using congrArg (fun w => loopRouting R M o hT w + q₀) (huniq v hc)

end Routing

section LineDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Module 𝕜 M] {x : β → 𝕜}

variable {Q : QuadraticForm 𝕜 M}

/-- The first variation of the weighted momentum quadratic in a fundamental-cycle direction
pairs the weighted cycle sum with the variation via the polar form. -/
theorem hasLineDerivAt_weightedMomentumQuadratic (hT : G.IsSpanningForest T)
    (q : E(G) → M) (i : (E(G) \ T : Set β)) (v : M) :
    HasLineDerivAt 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e))
      (Q.polarBilin (∑ e, (fundamentalCycleMatrix o hT i e * x e : 𝕜) • q e) v) q
      (fun e => fundamentalCycleMatrix o hT i e • v) := by
  have hquad : (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) =
      (QuadraticMap.pi fun e : E(G) => x e • Q) := by
    funext k
    simp only [QuadraticMap.pi_apply, smul_apply, smul_eq_mul]
  have hpolar : QuadraticMap.polar (QuadraticMap.pi fun e : E(G) => x e • Q) q
        (fun e => fundamentalCycleMatrix o hT i e • v) =
        Q.polarBilin (∑ e, (fundamentalCycleMatrix o hT i e * x e : 𝕜) • q e) v := by
    rw [QuadraticMap.Ring.polar_pi]
    simp only [FunLike.coe_smul, QuadraticMap.polar_smul]
    simp only [← QuadraticMap.polarBilin_apply_apply,
      ← Int.cast_smul_eq_zsmul 𝕜, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    exact sum_congr rfl fun e _ => by ring
  rw [hquad, ← hpolar]
  exact QuadraticMap.hasLineDerivAt _ _ _

/-- For a nondegenerate momentum square, the weighted cycle equations are equivalent to
stationarity of the weighted momentum quadratic under every independent loop variation. -/
theorem forall_lineDeriv_loop_eq_zero_iff_sum_smul_eq_zero (hT : G.IsSpanningForest T)
    (hQ : Q.polarBilin.SeparatingLeft) (q : E(G) → M) :
    (∀ i : (E(G) \ T : Set β), ∀ v : M,
      lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
        (fun e => fundamentalCycleMatrix o hT i e • v) = 0) ↔
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : 𝕜) • q e = 0 := by
  simp only [(hasLineDerivAt_weightedMomentumQuadratic hT q _ _).lineDeriv]
  exact ⟨fun h i => hQ _ (h i), fun h i v => by rw [h i, map_zero, LinearMap.zero_apply]⟩

variable [Fintype L] {a : L → V(G)} {p : L → M}

/-- For a nondegenerate momentum square and weights where the first Symanzik polynomial
evaluates to a nonzero value, there is a unique routing at which
the weighted momentum quadratic has zero derivative in every loop momentum, provided the
external momenta admit a routing, equivalently they sum to zero in each connected component. -/
theorem existsUnique_mem_momentumRoutings_and_lineDeriv_loop_eq_zero (hT : G.IsSpanningForest T)
    (hQ : Q.polarBilin.SeparatingLeft)
    (hp : (momentumRoutings 𝕜 o a p : Set (E(G) → M)).Nonempty)
    (hU : eval x (symanzikU 𝕜 G) ≠ 0) :
    ∃! q : E(G) → M, q ∈ momentumRoutings 𝕜 o a p ∧
      ∀ i : (E(G) \ T : Set β), ∀ v : M,
        lineDeriv 𝕜 (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
          (fun e => fundamentalCycleMatrix o hT i e • v) = 0 := by
  simpa only [forall_lineDeriv_loop_eq_zero_iff_sum_smul_eq_zero hT hQ] using
    (existsUnique_mem_momentumRoutings_and_sum_smul_eq_zero (o := o) hT hp hU.isUnit)

end LineDeriv

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Determinant
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Weighted fundamental-cycle equations

A unit value of the first Symanzik polynomial makes the loop matrix invertible.
The weighted cycle equations then select a unique routing whenever the external
momenta admit a routing. TauCeti's `Matrix.sum_mul_apply_smul` identifies the weighted
cycle sums of a loop routing with the loop-matrix action on its loop momenta.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype E(G)] [DecidableEq V(G)] {T : Set β}
  {o : G.Orientation} [AddCommGroup M]

variable {R : Type*} [CommRing R] [Module R M]

/-- The weighted sum of a loop routing around a fundamental cycle is the corresponding
row of the loop matrix acting on the loop momenta. -/
theorem sum_smul_loopRouting_eq [Fintype (E(G) \ T : Set β)]
    (hT : G.IsSpanningForest T) (y : E(G) → R)
    (ℓ : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
    ∑ e, (fundamentalCycleMatrix o hT i e * y e : R) • loopRouting R M o hT ℓ e =
      ∑ j, weightedGram (fundamentalCycleMatrix o hT) y i j • ℓ j := by
  classical
  rw [weightedGram_def, Matrix.sum_mul_apply_smul]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom,
    loopRouting_apply, Int.cast_smul_eq_zsmul]

variable [Fintype L] {a : L → V(G)} {p : L → M} {x : β → R}

open scoped Matrix.Module in
/-- When the first Symanzik polynomial evaluates to a unit in the coefficient ring at the
supplied weights, there is exactly one routing satisfying the weighted cycle conditions.
The external momenta must admit a routing, equivalently they must sum to zero in each
connected component. -/
theorem existsUnique_mem_momentumRoutings_and_forall_sum_smul_eq_zero (hT : G.IsSpanningForest T)
    (hp : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty)
    (hU : IsUnit (eval x (symanzikU R G))) :
    ∃! q : E(G) → M, q ∈ momentumRoutings R o a p ∧
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q e = 0 := by
  classical
  let := Fintype.ofFinite (E(G) \ T : Set β)
  let A := weightedGram (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)
  have hA : IsUnit A.det :=
    (det_weightedGram_eq_eval_symanzikU o hT x).symm ▸ hU
  let q₀ := treeRouting R M T o a p
  let b (i : (E(G) \ T : Set β)) := ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) • q₀ e
  obtain ⟨ℓ, hℓ, huniq⟩ :=
    ((A.isUnit_iff_isUnit_det.mpr hA).smul_bijective).existsUnique (-b)
  have hb (v : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
      ∑ e, (fundamentalCycleMatrix o hT i e * x e : R) •
        (loopRouting R M o hT v + q₀) e = (A • v) i + b i := by
    have hloop := sum_smul_loopRouting_eq (o := o) hT (x ∘ Subtype.val) v i
    simp only [Function.comp_apply] at hloop
    simp only [Pi.add_apply, smul_add, sum_add_distrib, hloop, Matrix.Module.smul_apply, A, b]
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

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

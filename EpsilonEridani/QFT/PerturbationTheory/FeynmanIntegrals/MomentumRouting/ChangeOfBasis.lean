/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import EpsilonEridani.Mathematics.LinearAlgebra.DeterminantExtensions
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv

/-!
# Change of loop momenta

Two spanning forests `T` and `T'` of a Feynman graph give two sets of loop momenta for the same
momentum routings. The change of variables from one to the other is an affine map. Its linear part
`loopMomentumChange` is given by a square submatrix of the integral matrix of fundamental cycles,
which is unimodular, so its determinant is `1` or `-1` and it preserves Lebesgue measure. When the
external momenta admit a routing, that is, when they sum to zero on each connected component, the
image of this measure in the space of edge momenta is therefore independent of the spanning forest,
and so are integrability and integrals over the loop momenta of functions of the edge momenta.

## Main definitions

* `loopMomentumChange`: the linear change of variables between two choices of loop momenta.

## Main results

* `det_loopMomentumChange_eq_one_or_eq_neg_one`: its determinant is `1` or `-1`, for every matching
  of the two sets of loop momenta.
* `measurePreserving_loopMomentumChange`: it preserves the product of copies of any one additive
  Haar measure on the space of momenta.
* `map_loopRouting_add_treeRouting_eq`: when a routing of the external momenta exists, the image of
  this measure under the map from loop momenta to edge momenta does not depend on the spanning
  forest.
* `lintegral_loopRouting_add_treeRouting_eq`, `integrable_loopRouting_add_treeRouting_iff` and
  `integral_loopRouting_add_treeRouting_eq`: hence neither do lower Lebesgue integrals,
  integrability and Bochner integrals over the loop momenta of functions of the edge momenta.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2.
-/

public section

open Finset Graph MeasureTheory
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L R M : Type*} {G : Graph α β} {T T' : Set β} [DecidableEq V(G)] [Fintype E(G)]
  [Fintype (E(G) \ T : Set β)] [Fintype (E(G) \ T' : Set β)] [AddCommGroup M]

/-- Rerouting: the loop momenta of a routing without external momenta, read off outside a second
spanning forest, give the same routing. -/
private theorem loopRouting_funLeft_loopRouting [Ring R] [Module R M] (o : G.Orientation)
    (hT : G.IsSpanningForest T) (hT' : G.IsSpanningForest T') (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT' (LinearMap.funLeft R M (Set.inclusion Set.sdiff_subset)
      (loopRouting R M o hT ℓ)) = loopRouting R M o hT ℓ := by
  have h := eq_loopRouting_add_treeRouting hT'
    (loopRouting_mem_momentumRoutings_zero (R := R) (o := o) (a := Empty.elim) hT ℓ)
  rw [map_zero, add_zero] at h
  exact (congrArg _ (funext fun i => LinearMap.funLeft_apply ..)).trans h.symm

section Algebra

variable [Ring R] [Module R M]

variable (R M) in
/-- The change of variables from the loop momenta outside the spanning forest `T` to those outside
the spanning forest `T'`, at vanishing external momenta. -/
noncomputable def loopMomentumChange (o : G.Orientation) (hT : G.IsSpanningForest T)
    (hT' : G.IsSpanningForest T') :
    ((E(G) \ T : Set β) → M) ≃ₗ[R] ((E(G) \ T' : Set β) → M) :=
  LinearEquiv.ofLinearMap
    (LinearMap.funLeft R M (Set.inclusion Set.sdiff_subset) ∘ₗ loopRouting R M o hT)
    (LinearMap.funLeft R M (Set.inclusion Set.sdiff_subset) ∘ₗ loopRouting R M o hT')
    (LinearMap.ext fun ℓ => loopRouting_injective (R := R) o hT' <| by
      simp only [LinearMap.comp_apply, loopRouting_funLeft_loopRouting, LinearMap.id_apply])
    (LinearMap.ext fun ℓ => loopRouting_injective (R := R) o hT <| by
      simp only [LinearMap.comp_apply, loopRouting_funLeft_loopRouting, LinearMap.id_apply])

variable (o : G.Orientation) (hT : G.IsSpanningForest T) (hT' : G.IsSpanningForest T')

/-- The new loop momenta are the momenta of the edges outside the second forest. -/
@[simp]
theorem loopMomentumChange_apply (ℓ : (E(G) \ T : Set β) → M) (i : (E(G) \ T' : Set β)) :
    loopMomentumChange R M o hT hT' ℓ i = loopRouting R M o hT ℓ ⟨i.val, i.property.1⟩ :=
  (rfl)

/-- The matrix of the change of loop momenta is the transpose of the submatrix of the fundamental
cycle matrix of `T` on the columns of the edges outside `T'`. -/
theorem toLinearMap_loopMomentumChange :
    (loopMomentumChange R M o hT hT').toLinearMap = LinearMap.pi fun i =>
      ∑ j, fundamentalCycleMatrix o hT j ⟨i.val, i.property.1⟩ • LinearMap.proj j := by
  refine LinearMap.ext fun ℓ => funext fun i => ?_
  rw [LinearEquiv.coe_toLinearMap, loopMomentumChange_apply, loopRouting_apply]
  simp

/-- The change of loop momenta does not change the momenta of the edges. -/
@[simp]
theorem loopRouting_loopMomentumChange (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT' (loopMomentumChange R M o hT hT' ℓ) = loopRouting R M o hT ℓ :=
  loopRouting_funLeft_loopRouting o hT hT' ℓ

/-- Exchanging the two forests inverts the change of loop momenta. -/
@[simp]
theorem loopMomentumChange_symm :
    (loopMomentumChange R M o hT hT').symm = loopMomentumChange R M o hT' hT :=
  LinearEquiv.ext fun ℓ => loopRouting_injective (R := R) o hT <| by
    rw [← loopRouting_loopMomentumChange o hT hT', LinearEquiv.apply_symm_apply,
      loopRouting_loopMomentumChange]

/-- The change of loop momenta from a forest to itself is the identity. -/
@[simp]
theorem loopMomentumChange_self :
    loopMomentumChange R M o hT hT = LinearEquiv.refl R ((E(G) \ T : Set β) → M) :=
  LinearEquiv.ext fun ℓ => loopRouting_injective (R := R) o hT <| by
    rw [loopRouting_loopMomentumChange, LinearEquiv.refl_apply]

/-- Changing the loop momenta from `T` to `T'` and then to `T''` is the change from `T` to `T''`. -/
@[simp]
theorem loopMomentumChange_trans {T'' : Set β} [Fintype (E(G) \ T'' : Set β)]
    (hT'' : G.IsSpanningForest T'') :
    (loopMomentumChange R M o hT hT').trans (loopMomentumChange R M o hT' hT'') =
      loopMomentumChange R M o hT hT'' :=
  LinearEquiv.ext fun ℓ => loopRouting_injective (R := R) o hT'' <| by
    simp only [LinearEquiv.trans_apply, loopRouting_loopMomentumChange]

/-- With external momenta present, the change of loop momenta is affine: the loop momenta of a
routing outside `T'` are obtained from those outside `T` by the linear change of variables and a
translation by the momenta that the external momenta send through `T`. -/
theorem comp_inclusion_eq_loopMomentumChange_add [Fintype L] {a : L → V(G)} {p : L → M}
    {k : E(G) → M} (hk : k ∈ momentumRoutings R o a p) :
    k ∘ Set.inclusion (Set.sdiff_subset (t := T')) =
      loopMomentumChange R M o hT hT' (k ∘ Set.inclusion Set.sdiff_subset) +
        treeRouting R M T o a p ∘ Set.inclusion Set.sdiff_subset := by
  ext i
  exact congrFun (eq_loopRouting_add_treeRouting hT hk) ⟨i.val, i.property.1⟩

end Algebra

/-- **The change of loop momenta is unimodular.** After any matching `r` of the loop momenta outside
two spanning forests, the determinant of the change of variables is `1` or `-1`. -/
theorem det_loopMomentumChange_eq_one_or_eq_neg_one [CommRing R] [Module R M] [Module.Free R M]
    [Module.Finite R M] (o : G.Orientation) (hT : G.IsSpanningForest T)
    (hT' : G.IsSpanningForest T') (r : (E(G) \ T : Set β) ≃ (E(G) \ T' : Set β)) :
    LinearMap.det ((LinearEquiv.funCongrLeft R M r).toLinearMap ∘ₗ
      (loopMomentumChange R M o hT hT').toLinearMap) = 1 ∨
    LinearMap.det ((LinearEquiv.funCongrLeft R M r).toLinearMap ∘ₗ
      (loopMomentumChange R M o hT hT').toLinearMap) = -1 := by
  classical
  let f : (E(G) \ T : Set β) ↪ E(G) :=
    r.toEmbedding.trans ⟨fun i => ⟨i.val, i.property.1⟩, Set.inclusion_injective Set.sdiff_subset⟩
  let A := ((fundamentalCycleMatrix o hT).submatrix (Equiv.refl _) f).transpose
  have hA : (LinearEquiv.funCongrLeft R M r).toLinearMap ∘ₗ
      (loopMomentumChange R M o hT hT').toLinearMap =
      LinearMap.pi fun i => ∑ j, A.map (Int.castRingHom R) i j • LinearMap.proj j := by
    rw [toLinearMap_loopMomentumChange]
    ext m j i
    simp [A, f, LinearEquiv.funCongrLeft_apply, Int.cast_smul_eq_zsmul]
  have hrange : E(G) \ Set.range (Subtype.val ∘ f) = T' := by
    have : Set.range (Subtype.val ∘ f) = E(G) \ T' := by
      ext e
      constructor
      · rintro ⟨i, rfl⟩
        exact (r i).property
      · intro he
        exact ⟨r.symm ⟨e, he⟩, by simp [f]⟩
    rw [this, Set.sdiff_sdiff_cancel_left hT'.subset_edgeSet]
  have hunit : IsUnit A.det := by
    rw [Matrix.det_transpose, isUnit_det_submatrix_fundamentalCycleMatrix_iff, hrange]
    exact hT'
  rw [hA, LinearMap.det_pi_sum_smul_proj, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rcases Int.isUnit_iff.mp hunit with h | h
  · simp [h]
  · simpa [h] using neg_one_pow_eq_or R _

section Measure

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsAddHaarMeasure]
  (o : G.Orientation) (hT : G.IsSpanningForest T) (hT' : G.IsSpanningForest T')

/-- **The change of loop momenta preserves Lebesgue measure**, or any other product of copies of one
Haar measure on the space of momenta. -/
theorem measurePreserving_loopMomentumChange :
    MeasurePreserving (loopMomentumChange ℝ M o hT hT') (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have hcard : Fintype.card (E(G) \ T : Set β) = Fintype.card (E(G) \ T' : Set β) := by
    simpa using (loopMomentumChange ℝ ℝ o hT hT').finrank_eq
  let r := Fintype.equivOfCardEq hcard
  let f := (loopMomentumChange ℝ M o hT hT').trans (LinearEquiv.funCongrLeft ℝ M r)
  have hf : MeasurePreserving f (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
    have : IsModuleTopology ℝ ((E(G) \ T : Set β) → M) := isModuleTopologyOfFiniteDimensional
    refine f.measurePreserving_addHaar_of_det_sq_eq_one _ (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, LinearEquiv.coe_det, Units.val_one, sq_eq_one_iff]
    exact det_loopMomentumChange_eq_one_or_eq_neg_one o hT hT' r
  convert (TauCeti.measurePreserving_pi_comp_equiv (fun _ => μ) r.symm).comp hf using 1
  ext ℓ i
  simp [f, LinearEquiv.funCongrLeft_apply]

/-- The edge momenta depend on the loop momenta through a measurable embedding, for any fixed
translation `k`, such as the momenta `treeRouting` that carry the external momenta. -/
theorem measurableEmbedding_loopRouting_add (k : E(G) → M) :
    MeasurableEmbedding fun ℓ => loopRouting ℝ M o hT ℓ + k :=
  (measurableEmbedding_addRight k).comp
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr (loopRouting_injective o hT))).measurableEmbedding

variable [Fintype L] {a : L → V(G)} {p : L → M}

/-- **The measure on momentum routings does not depend on the spanning forest.** When a routing of
the external momenta exists, the product of copies of one Haar measure on the loop momenta of any
two spanning forests has the same image under the map to the edge momenta. -/
theorem map_loopRouting_add_treeRouting_eq
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    (Measure.pi fun _ => μ).map (fun ℓ => loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) =
      (Measure.pi fun _ => μ).map
        (fun ℓ => loopRouting ℝ M o hT' ℓ + treeRouting ℝ M T' o a p) := by
  let c : (E(G) \ T' : Set β) → M := treeRouting ℝ M T o a p ∘ Set.inclusion Set.sdiff_subset
  have hc : MeasurePreserving (fun ℓ => loopMomentumChange ℝ M o hT hT' ℓ + c)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_add_right _ c).comp (measurePreserving_loopMomentumChange μ o hT hT')
  rw [← hc.map_eq, Measure.map_map (measurableEmbedding_loopRouting_add o hT' _).measurable
    hc.measurable]
  refine congrArg (Measure.map · _) (funext fun ℓ => ?_)
  -- Both sides are the same routing, written in the loop momenta of `T` and of `T'`.
  have hk := loopRouting_add_treeRouting_mem_momentumRoutings hT h ℓ
  have hℓ : (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) ∘ Set.inclusion Set.sdiff_subset =
      ℓ := by
    rw [Pi.add_comp, loopRouting_comp_inclusion, treeRouting_comp_inclusion, add_zero]
  have h' := eq_loopRouting_add_treeRouting hT' hk
  rwa [comp_inclusion_eq_loopMomentumChange_add o hT hT' hk, hℓ] at h'

/-- **Lower Lebesgue integrals over the loop momenta do not depend on the spanning forest.** When a
routing of the external momenta exists, every nonnegative extended-real function of the edge momenta
has the same lower Lebesgue integral over the loop momenta of any two spanning forests. -/
theorem lintegral_loopRouting_add_treeRouting_eq
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) (F : (E(G) → M) → ℝ≥0∞) :
    ∫⁻ ℓ, F (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) ∂Measure.pi (fun _ => μ) =
      ∫⁻ ℓ, F (loopRouting ℝ M o hT' ℓ + treeRouting ℝ M T' o a p) ∂Measure.pi (fun _ => μ) := by
  rw [← (measurableEmbedding_loopRouting_add o hT _).lintegral_map,
    map_loopRouting_add_treeRouting_eq μ o hT hT' h,
    (measurableEmbedding_loopRouting_add o hT' _).lintegral_map]

variable {E : Type*} [NormedAddCommGroup E]

/-- **Integrability over the loop momenta does not depend on the spanning forest.** When a routing
of the external momenta exists, a function of the edge momenta is integrable over the loop momenta
of one spanning forest if and only if it is integrable over those of any other. -/
theorem integrable_loopRouting_add_treeRouting_iff
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) (F : (E(G) → M) → E) :
    Integrable (fun ℓ => F (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p))
        (Measure.pi fun _ => μ) ↔
      Integrable (fun ℓ => F (loopRouting ℝ M o hT' ℓ + treeRouting ℝ M T' o a p))
        (Measure.pi fun _ => μ) := by
  have h₁ := (measurableEmbedding_loopRouting_add o hT (treeRouting ℝ M T o a p)).integrable_map_iff
    (μ := Measure.pi fun _ => μ) (g := F)
  rw [map_loopRouting_add_treeRouting_eq μ o hT hT' h,
    (measurableEmbedding_loopRouting_add o hT' _).integrable_map_iff] at h₁
  exact h₁.symm

/-- **Integrals over the loop momenta do not depend on the spanning forest.** When a routing of the
external momenta exists, every function of the edge momenta with values in a real normed space has
the same Bochner integral over the loop momenta of any two spanning forests. -/
theorem integral_loopRouting_add_treeRouting_eq [NormedSpace ℝ E]
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) (F : (E(G) → M) → E) :
    ∫ ℓ, F (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) ∂Measure.pi (fun _ => μ) =
      ∫ ℓ, F (loopRouting ℝ M o hT' ℓ + treeRouting ℝ M T' o a p) ∂Measure.pi (fun _ => μ) := by
  rw [← (measurableEmbedding_loopRouting_add o hT _).integral_map,
    map_loopRouting_add_treeRouting_eq μ o hT hT' h,
    (measurableEmbedding_loopRouting_add o hT' _).integral_map]

end Measure

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

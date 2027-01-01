/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.ChangeOfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The measure on the momentum routings of a Feynman graph

A Haar measure `μ` on the space of momenta `M` gives a measure `routingMeasure μ o a p` on the edge
momenta `E(G) → M`, concentrated on the momentum routings with external momenta `p`: parametrise
the routings by the loop momenta outside a spanning forest and transport the product of copies of
`μ`. The result does not depend on the spanning forest. If the external momenta admit no routing,
that is, if they do not sum to zero on some connected component, the space of routings is empty and
the measure is zero.

Integration against this measure is integration over the loop momenta, with no choice of loop
momenta left in the notation. In the physics literature it is the product of the measures of all
edge momenta with one momentum-conserving delta function for each vertex, after the overall delta
function of each connected component has been removed.

## Main definitions

* `routingMeasure`: the measure on edge momenta concentrated on the momentum routings.

## Main results

* `routingMeasure_eq_map`: its expression in the loop momenta of any spanning forest.
* `routingMeasure_eq_map_of_mem` and `lintegral_routingMeasure_eq_of_mem`: the same with any given
  routing of the external momenta as the base point.
* `lintegral_routingMeasure_eq`, `integrable_routingMeasure_iff` and `integral_routingMeasure_eq`:
  lower Lebesgue integrals, integrability and Bochner integrals against it, in the loop momenta of
  any spanning forest.
* `ae_mem_momentumRoutings`: almost every edge momentum is a momentum routing.
* `measurePreserving_piSignChange_routingMeasure`: reversing edges negates their momenta.
* `measurePreserving_comp_routingMeasure`: a linear automorphism of `M` that preserves `μ`
  transports the measure for `p` to the measure for the transformed external momenta.
* `ae_apply_ne_of_not_isBridge` and `ae_apply_eq_of_isBridge`: in positive dimension, the momentum
  of an edge that is not a bridge almost never takes a given value. In any dimension, the momentum
  of a bridge is constant.
* `ae_apply_ne_or_ae_apply_eq`: hence the momentum of any edge takes a given value almost never or
  almost always.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2.
-/

public section

open Finset Graph MeasureTheory
open scoped ENNReal

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)] [Fintype L]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M]

open Classical in
/-- The measure on edge momenta that is concentrated on the momentum routings with external momenta
`p` and is the product of copies of `μ` in the loop momenta. It is defined with a chosen spanning
forest, and `routingMeasure_eq_map` shows that every spanning forest gives the same measure. It is
zero when no routing exists. -/
noncomputable def routingMeasure (μ : Measure M) (o : G.Orientation) (a : L → V(G)) (p : L → M) :
    Measure (E(G) → M) :=
  have : Fintype (E(G) \ G.exists_isSpanningForest.choose : Set β) := Fintype.ofFinite _
  if (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty then
    (Measure.pi fun _ => μ).map fun ℓ =>
      loopRouting ℝ M o G.exists_isSpanningForest.choose_spec ℓ +
        treeRouting ℝ M G.exists_isSpanningForest.choose o a p
  else 0

variable {μ : Measure M} {o : G.Orientation} {a : L → V(G)} {p : L → M}

/-- When the external momenta admit no routing, the measure on routings is zero. -/
theorem routingMeasure_eq_zero (h : ¬ (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    routingMeasure μ o a p = 0 := by
  rw [routingMeasure, ite_eq_right h]

/-- The definition of `routingMeasure` when a routing exists, in the loop momenta of the chosen
spanning forest and for any `Fintype` instance on them. -/
private theorem routingMeasure_of_nonempty
    [inst : Fintype (E(G) \ G.exists_isSpanningForest.choose : Set β)]
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    routingMeasure μ o a p = (Measure.pi fun _ => μ).map fun ℓ =>
      loopRouting ℝ M o G.exists_isSpanningForest.choose_spec ℓ +
        treeRouting ℝ M G.exists_isSpanningForest.choose o a p := by
  rw [routingMeasure, ite_eq_left h, Subsingleton.elim (Fintype.ofFinite _) inst]

variable [FiniteDimensional ℝ M] [BorelSpace M]

/-- The measure on routings is σ-finite, so Tonelli's theorem applies to it. -/
instance [SigmaFinite μ] : SigmaFinite (routingMeasure μ o a p) := by
  by_cases h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty
  · have : Fintype (E(G) \ G.exists_isSpanningForest.choose : Set β) := Fintype.ofFinite _
    rw [routingMeasure_of_nonempty h]
    exact (measurableEmbedding_loopRouting_add o _ _).sigmaFinite_map
  · rw [routingMeasure_eq_zero h]
    infer_instance

variable [μ.IsAddHaarMeasure]

section Forest

variable {T : Set β} [Fintype (E(G) \ T : Set β)]

/-- **The measure on routings in terms of loop momenta.** For every spanning forest, the measure on
routings is the image of the product measure on the loop momenta outside the forest. -/
theorem routingMeasure_eq_map (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) :
    routingMeasure μ o a p = (Measure.pi fun _ => μ).map
      fun ℓ => loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p := by
  have : Fintype (E(G) \ G.exists_isSpanningForest.choose : Set β) := Fintype.ofFinite _
  rw [routingMeasure_of_nonempty h]
  exact map_loopRouting_add_treeRouting_eq μ o G.exists_isSpanningForest.choose_spec hT h

/-- A property of edge momenta holds almost everywhere for the measure on routings if and only if it
holds for almost all loop momenta. -/
theorem ae_routingMeasure_iff (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) {P : (E(G) → M) → Prop} :
    (∀ᵐ k ∂routingMeasure μ o a p, P k) ↔
      ∀ᵐ ℓ ∂Measure.pi (fun _ => μ), P (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) := by
  rw [routingMeasure_eq_map hT h, (measurableEmbedding_loopRouting_add o hT _).ae_map_iff]

/-- The lower Lebesgue integral against the measure on routings is an integral over the loop momenta
of any spanning forest. -/
theorem lintegral_routingMeasure_eq (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) (F : (E(G) → M) → ℝ≥0∞) :
    ∫⁻ k, F k ∂routingMeasure μ o a p =
      ∫⁻ ℓ, F (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) ∂Measure.pi (fun _ => μ) := by
  rw [routingMeasure_eq_map hT h, (measurableEmbedding_loopRouting_add o hT _).lintegral_map]

/-- **Any routing can serve as the base point.** For every spanning forest and every routing `q` of
the external momenta, the measure on routings is the image of the product measure on the loop
momenta under `ℓ ↦ loopRouting ℓ + q`. -/
theorem routingMeasure_eq_map_of_mem (hT : G.IsSpanningForest T) {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) :
    routingMeasure μ o a p = (Measure.pi fun _ => μ).map fun ℓ => loopRouting ℝ M o hT ℓ + q := by
  -- Translating the loop momenta by those of `q` replaces the tree routing by `q`.
  let ℓ₀ : (E(G) \ T : Set β) → M := q ∘ Set.inclusion Set.sdiff_subset
  have hshift : (fun ℓ => loopRouting ℝ M o hT ℓ + q) =
      (fun ℓ => loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) ∘ (· + ℓ₀) := by
    ext1 ℓ
    rw [Function.comp_apply, map_add, add_assoc, ← eq_loopRouting_add_treeRouting hT hq]
  rw [routingMeasure_eq_map hT ⟨q, hq⟩, hshift, ← Measure.map_map
    (measurableEmbedding_loopRouting_add o hT _).measurable (measurable_add_const ℓ₀),
    (measurePreserving_add_right _ ℓ₀).map_eq]

/-- The lower Lebesgue integral against the measure on routings is an integral over the loop momenta
of any spanning forest, with any routing `q` of the external momenta as the base point. -/
theorem lintegral_routingMeasure_eq_of_mem (hT : G.IsSpanningForest T) {q : E(G) → M}
    (hq : q ∈ momentumRoutings ℝ o a p) (F : (E(G) → M) → ℝ≥0∞) :
    ∫⁻ k, F k ∂routingMeasure μ o a p =
      ∫⁻ ℓ, F (loopRouting ℝ M o hT ℓ + q) ∂Measure.pi (fun _ => μ) := by
  rw [routingMeasure_eq_map_of_mem hT hq,
    (measurableEmbedding_loopRouting_add o hT q).lintegral_map]

variable {E : Type*} [NormedAddCommGroup E]

/-- A function of the edge momenta is integrable for the measure on routings if and only if it is
integrable over the loop momenta of any given spanning forest. -/
theorem integrable_routingMeasure_iff (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) (F : (E(G) → M) → E) :
    Integrable F (routingMeasure μ o a p) ↔
      Integrable (fun ℓ => F (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p))
        (Measure.pi fun _ => μ) := by
  rw [routingMeasure_eq_map hT h, (measurableEmbedding_loopRouting_add o hT _).integrable_map_iff,
    Function.comp_def]

/-- The Bochner integral against the measure on routings is an integral over the loop momenta of any
spanning forest. -/
theorem integral_routingMeasure_eq [NormedSpace ℝ E] (hT : G.IsSpanningForest T)
    (h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty) (F : (E(G) → M) → E) :
    ∫ k, F k ∂routingMeasure μ o a p =
      ∫ ℓ, F (loopRouting ℝ M o hT ℓ + treeRouting ℝ M T o a p) ∂Measure.pi (fun _ => μ) := by
  rw [routingMeasure_eq_map hT h, (measurableEmbedding_loopRouting_add o hT _).integral_map]

end Forest

/-- Almost every edge momentum is a momentum routing. -/
theorem ae_mem_momentumRoutings :
    ∀ᵐ k ∂routingMeasure μ o a p, k ∈ momentumRoutings ℝ o a p := by
  by_cases h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty
  · obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
    rw [ae_routingMeasure_iff hT h]
    exact .of_forall (loopRouting_add_treeRouting_mem_momentumRoutings hT h)
  · simp [routingMeasure_eq_zero h]

/-- A map of edge momenta that sends routings to routings, and acts on the loop momenta of each
spanning forest by a measure-preserving map, preserves the measures on routings. -/
private theorem measurePreserving_routingMeasure {o' : G.Orientation} {p' : L → M}
    {Φ : (E(G) → M) → E(G) → M} (hΦ : Measurable Φ)
    (hmem : ∀ k ∈ momentumRoutings ℝ o a p, Φ k ∈ momentumRoutings ℝ o' a p')
    (hne : (momentumRoutings ℝ o' a p' : Set (E(G) → M)).Nonempty →
      (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty)
    (hloop : ∀ (T : Set β) [Fintype (E(G) \ T : Set β)],
      ∃ S : ((E(G) \ T : Set β) → M) → (E(G) \ T : Set β) → M,
        MeasurePreserving S (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) ∧
        ∀ k, Φ k ∘ Set.inclusion Set.sdiff_subset = S (k ∘ Set.inclusion Set.sdiff_subset)) :
    MeasurePreserving Φ (routingMeasure μ o a p) (routingMeasure μ o' a p') := by
  refine ⟨hΦ, ?_⟩
  by_cases h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty
  · have h' : (momentumRoutings ℝ o' a p' : Set (E(G) → M)).Nonempty :=
      h.elim fun k hk => ⟨Φ k, hmem k hk⟩
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
    obtain ⟨S, hS, hΦS⟩ := hloop T
    rw [routingMeasure_eq_map hT h, routingMeasure_eq_map hT h', ← hS.map_eq,
      Measure.map_map hΦ (measurableEmbedding_loopRouting_add o hT _).measurable,
      Measure.map_map (measurableEmbedding_loopRouting_add o' hT _).measurable hS.measurable,
      hS.map_eq]
    refine congrArg (Measure.map · _) (funext fun ℓ => ?_)
    have hk := loopRouting_add_treeRouting_mem_momentumRoutings hT h ℓ
    simpa [hΦS, Pi.add_comp] using eq_loopRouting_add_treeRouting hT (hmem _ hk)
  · rw [routingMeasure_eq_zero h, routingMeasure_eq_zero (mt hne h), Measure.map_zero]

/-- **Reversing edges negates their momenta.** Negating the momenta on a set of edges transports the
measure on routings to the one for the orientation in which these edges are reversed. -/
theorem measurePreserving_piSignChange_routingMeasure (q : E(G) → Prop) [DecidablePred q] :
    MeasurePreserving (TauCeti.piSignChange ℝ q) (routingMeasure μ o a p)
      (routingMeasure μ (o.reverseOn q) a p) := by
  refine measurePreserving_routingMeasure ?_ (fun k hk => ?_) (fun ⟨k, hk⟩ => ?_) fun T _ => ?_
  · refine .of_eval fun e => ?_
    simp only [TauCeti.piSignChange_apply]
    split_ifs <;> fun_prop
  · rwa [mem_momentumRoutings_reverseOn_iff, TauCeti.piSignChange_piSignChange]
  · exact ⟨_, (mem_momentumRoutings_reverseOn_iff q).mp hk⟩
  · let f (i : (E(G) \ T : Set β)) (x : M) : M :=
      if q (Set.inclusion Set.sdiff_subset i) then -x else x
    refine ⟨fun ℓ i => f i (ℓ i), measurePreserving_pi _ _ fun i => ?_, fun k => ?_⟩
    · by_cases hi : q (Set.inclusion Set.sdiff_subset i)
      · simpa [f, hi] using Measure.measurePreserving_neg μ
      · simpa [f, hi, Function.id_def] using MeasurePreserving.id μ
    · ext i
      simp [f]

/-- A linear automorphism `φ` of the space of momenta that preserves `μ`, applied to all edge
momenta, transports the measure on routings with external momenta `p` to the one with external
momenta `φ ∘ p`. -/
theorem measurePreserving_comp_routingMeasure {φ : M ≃ₗ[ℝ] M} (hφ : MeasurePreserving φ μ μ) :
    MeasurePreserving (φ ∘ ·) (routingMeasure μ o a p) (routingMeasure μ o a (φ ∘ p)) := by
  refine measurePreserving_routingMeasure ?_
    (fun k hk => comp_mem_momentumRoutings hk φ.toLinearMap) (fun ⟨k, hk⟩ => ⟨φ.symm ∘ k, ?_⟩)
    fun T _ => ⟨(φ ∘ ·), measurePreserving_pi _ _ fun _ => hφ,
      fun k => Function.comp_assoc φ k _⟩
  · exact .of_eval fun e => hφ.measurable.comp (measurable_pi_apply e)
  · simpa [← Function.comp_assoc] using comp_mem_momentumRoutings hk φ.symm.toLinearMap

/-- **The momentum of an edge that is not a bridge varies freely.** In positive dimension, it
almost never takes a given value. -/
theorem ae_apply_ne_of_not_isBridge [Nontrivial M] {e : E(G)} (he : ¬ G.IsBridge e.val) (v : M) :
    ∀ᵐ k ∂routingMeasure μ o a p, k e ≠ v := by
  by_cases h : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty
  · -- In a spanning forest that avoids `e`, the momentum of `e` is one of the loop momenta.
    obtain ⟨T, hT⟩ := (G.deleteEdges {e.val}).exists_isSpanningForest
    have heT : e.val ∉ T := hT.notMem_of_deleteEdges_singleton
    have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
    rw [ae_routingMeasure_iff (hT.of_deleteEdges_of_not_isBridge he) h]
    filter_upwards [Measure.ae_eval_ne (μ := fun _ => μ)
      (⟨e.val, e.property, heT⟩ : (E(G) \ T : Set β)) v] with ℓ hℓ
    simpa [heT] using hℓ
  · simp [routingMeasure_eq_zero h]

open Classical in
/-- The momentum of a bridge is constant: it is minus the sum of the external momenta attached on
the side of its tail. -/
theorem ae_apply_eq_of_isBridge {e : E(G)} (he : G.IsBridge e.val) :
    ∀ᵐ k ∂routingMeasure μ o a p,
      k e = -∑ l with (G.deleteEdges {e.val}).Reachable (o.tail e) (a l), p l :=
  ae_mem_momentumRoutings.mono fun _ hk =>
    apply_eq_neg_sum_of_isBridge_of_mem_momentumRoutings he hk

/-- The momentum of an edge takes a given value either almost never or almost always. -/
theorem ae_apply_ne_or_ae_apply_eq (e : E(G)) (v : M) :
    (∀ᵐ k ∂routingMeasure μ o a p, k e ≠ v) ∨ ∀ᵐ k ∂routingMeasure μ o a p, k e = v := by
  classical
  rcases subsingleton_or_nontrivial M with _ | _
  · exact .inr (.of_forall fun k => Subsingleton.elim _ _)
  by_cases he : G.IsBridge e.val
  · have h := ae_apply_eq_of_isBridge (μ := μ) (o := o) (a := a) (p := p) he
    by_cases hv : -∑ l with (G.deleteEdges {e.val}).Reachable (o.tail e) (a l), p l = v
    · exact .inr (h.mono fun k hk => hk.trans hv)
    · exact .inl (h.mono fun k hk => hk.trans_ne hv)
  · exact .inl (ae_apply_ne_of_not_isBridge he v)

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

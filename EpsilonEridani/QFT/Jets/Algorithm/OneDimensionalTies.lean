/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering
public import EpsilonEridani.QFT.Jets.Frame.MassShell
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Ties of pair distances in one spatial dimension

The theorems of `EpsilonEridani.QFT.Jets.Algorithm.Genericity` need at least two spatial
dimensions. In one spatial dimension every opening angle between momenta of nonzero spatial norm is
`0` or `π` (`Frame.angle_eq_zero_or_eq_pi_of_finrank_eq_one`). For a measure whose pair distance
vanishes at angle zero, three momenta in the same direction then have three vanishing pair
distances. Such triples form a set of positive measure, in all momenta and at fixed masses, and pair
distances are then tied already at the start of the clustering, below any positive cut. As in the
genericity theorems, `g` is negative definite on spatial parts.

## Main statements

* `Frame.not_isPairTieFree_of_angle_eq_zero`: a triple of momenta in which the first is at angle
  zero to two different others is not free of ties below any positive cut, for a measure whose pair
  distance vanishes at angle zero.
* `Frame.not_ae_isPairTieFree_of_finrank_eq_one` and
  `Frame.not_ae_isPairTieFree_onShellMomentum_of_finrank_eq_one`: for such a measure and any
  positive cut, in one spatial dimension it is false that almost every triple of momenta, or of
  spatial momenta at fixed masses, is free of ties.

The hypothesis that the pair distance vanishes at angle zero holds for the generalised-`k_T`
measure (`Frame.genKtDist_eq_zero_of_angle_eq_zero`) and for the Durham measure
(`Frame.durhamDist_eq_zero_of_angle_eq_zero`).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open MeasureTheory

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-- If the pair distance vanishes at angle zero, then a triple of momenta in which the first is at
angle zero to two different others has two vanishing pair distances, and is not free of ties below
any positive cut. -/
theorem not_isPairTieFree_of_angle_eq_zero {m : ClusteringMeasure V}
    (hm : ∀ a b, F.angle a b = 0 → m.pairDist a b = 0) {yCut : WithTop ℝ} (hy : 0 < yCut)
    {p : Fin 3 → V} (h₁ : F.angle (p 0) (p 1) = 0) (h₂ : F.angle (p 0) (p 2) = 0)
    (hne : p 1 ≠ p 2) : ¬ IsPairTieFree m yCut (Finset.univ.val.map p) := by
  intro h
  have hp : Finset.univ.val.map p = p 0 ::ₘ p 1 ::ₘ p 2 ::ₘ 0 := by
    simp [Fin.univ_val_map, List.ofFn_succ, ← Multiset.coe_singleton]
  have h' := h.eq_of_pairDist_eq (p 0) (p 1) (p 0) (p 2) (p 2 ::ₘ 0) (p 1 ::ₘ 0) hp.symm
    (by rw [hp, Multiset.cons_swap (p 1)]) (by rw [hm _ _ h₁]; exact_mod_cast hy)
    ((hm _ _ h₁).trans (hm _ _ h₂).symm)
  exact hne (Sym2.congr_right.1 h')

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]

/-! The canonical topology is that of a finite power of `ℝ`. -/

private local instance : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup ℝ V

private local instance : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V

private local instance : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ V)

private local instance : SigmaCompactSpace V :=
  TauCeti.ModuleTopology.sigmaCompactSpace (Module.finBasis ℝ V)

private local instance : SigmaCompactSpace (LinearMap.ker F.energy) :=
  TauCeti.ModuleTopology.sigmaCompactSpace (Module.finBasis ℝ (LinearMap.ker F.energy))

/-- A continuous family of triples of momenta that contains one triple in the same direction, with
its last two momenta different, is tied on a set of positive measure. -/
private theorem not_ae_isPairTieFree_comp (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {m : ClusteringMeasure V}
    (hm : ∀ a b, F.angle a b = 0 → m.pairDist a b = 0) {yCut : WithTop ℝ} (hy : 0 < yCut)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (ν : Measure X) [ν.IsOpenPosMeasure]
    {f : X → Fin 3 → V} (hf : Continuous f) {x₀ : X}
    (h₁ : g (F.spatialPart (f x₀ 0)) (F.spatialPart (f x₀ 1)) < 0)
    (h₂ : g (F.spatialPart (f x₀ 0)) (F.spatialPart (f x₀ 2)) < 0) (hne : f x₀ 1 ≠ f x₀ 2) :
    ¬ ∀ᵐ x ∂ν, IsPairTieFree m yCut (Finset.univ.val.map (f x)) := by
  intro h
  have hc (i : Fin 3) : Continuous fun x => f x i := (continuous_apply i).comp hf
  have hg (i : Fin 3) :
      Continuous fun x => g (F.spatialPart (f x 0)) (F.spatialPart (f x i)) := by
    simp only [spatialPart_def]
    exact (g.continuous_orthogonalProjectionCompl_pairing F.n
      (IsModuleTopology.continuous_bilinear_of_finite_left g)).comp' ((hc 0).prodMk (hc i))
  obtain ⟨x, ⟨hx₁, hx₂, hx⟩, hfree⟩ := (Measure.dense_of_ae h).inter_open_nonempty _
    ((isOpen_lt (hg 1) continuous_const).inter
      ((isOpen_lt (hg 2) continuous_const).inter (isOpen_ne_fun (hc 1) (hc 2)))) ⟨x₀, h₁, h₂, hne⟩
  exact F.not_isPairTieFree_of_angle_eq_zero hm hy
    (F.angle_eq_zero_of_finrank_eq_one_of_apply_spatialPart_neg (hs _) hdim hx₁)
    (F.angle_eq_zero_of_finrank_eq_one_of_apply_spatialPart_neg (hs _) hdim hx₂) hx hfree

variable [MeasurableSpace V]

/-- For a clustering measure whose pair distance vanishes at angle zero, any positive cut and `g`
negative definite on spatial parts, in one spatial dimension it is false that almost every triple of
momenta is free of ties: the triples in one direction have positive measure and vanishing pair
distances. -/
theorem not_ae_isPairTieFree_of_finrank_eq_one
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {m : ClusteringMeasure V}
    (hm : ∀ a b, F.angle a b = 0 → m.pairDist a b = 0) {yCut : WithTop ℝ} (hy : 0 < yCut)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ¬ ∀ᵐ p ∂Measure.pi fun _ : Fin 3 => μ, IsPairTieFree m yCut (Finset.univ.val.map p) := by
  obtain ⟨w, hwE, hw⟩ := F.exists_energy_eq_zero_apply_self_neg hneg (hdim ▸ one_pos)
  have hws : F.spatialPart w = w := F.spatialPart_eq_self_of_energy_eq_zero hwE
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  refine F.not_ae_isPairTieFree_comp (F.apply_spatialPart_self_nonpos hneg) hdim hm hy _
    continuous_id (x₀ := ![w, w, (2 : ℝ) • w]) ?_ ?_ ?_
  · simpa [hws] using hw
  · suffices 2 * g w w < 0 by simpa [hws] using this
    linarith
  · simpa [two_smul] using hw0

/-- For a clustering measure whose pair distance vanishes at angle zero, any positive cut and `g`
negative definite on spatial parts, in one spatial dimension and for any fixed masses it is false
that almost every triple of spatial momenta is free of ties. -/
theorem not_ae_isPairTieFree_onShellMomentum_of_finrank_eq_one
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {m : ClusteringMeasure V}
    (hm : ∀ a b, F.angle a b = 0 → m.pairDist a b = 0) {yCut : WithTop ℝ} (hy : 0 < yCut)
    (mass : Fin 3 → ℝ) (μ : Measure (LinearMap.ker F.energy)) [μ.IsAddHaarMeasure] :
    ¬ ∀ᵐ x ∂Measure.pi fun _ : Fin 3 => μ,
      IsPairTieFree m yCut (Finset.univ.val.map fun i => F.onShellMomentum (mass i) (x i)) := by
  obtain ⟨w, hwE, hw⟩ := F.exists_energy_eq_zero_apply_self_neg hneg (hdim ▸ one_pos)
  have hws : F.spatialPart w = w := F.spatialPart_eq_self_of_energy_eq_zero hwE
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  let x : LinearMap.ker F.energy := ⟨w, hwE⟩
  refine F.not_ae_isPairTieFree_comp (F.apply_spatialPart_self_nonpos hneg) hdim hm hy _
    (f := fun x i => F.onShellMomentum (mass i) (x i)) (by fun_prop)
    (x₀ := ![x, x, (2 : ℝ) • x]) ?_ ?_ ?_
  · simpa [x, hws] using hw
  · suffices 2 * g w w < 0 by simpa [x, hws] using this
    linarith
  · intro h
    have := congrArg F.spatialPart h
    simp [x, hws, two_smul, hw0] at this

end EpsilonEridani.QFT.Jets.Frame

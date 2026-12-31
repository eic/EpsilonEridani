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
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Ties of pair distances in one spatial dimension

The theorems of `EpsilonEridani.QFT.Jets.Algorithm.Genericity` need at least two spatial
dimensions. In one spatial dimension every opening angle between momenta of nonzero spatial norm is
`0` or `π`, so three momenta in the same direction have three vanishing pair distances. Such triples
form a set of positive measure, in all momenta and at fixed masses, and pair distances are then tied
already at the start of the clustering.

## Main statements

* `Frame.angle_eq_zero_or_eq_pi_of_finrank_eq_one`: in one spatial dimension the opening angle of
  two momenta of nonzero spatial norm is `0` or `π`; `Frame.angle_eq_zero_of_finrank_eq_one`: it is
  `0` for two momenta in the same direction.
* `Frame.not_isPairTieFree_of_angle_eq_zero`: a triple of momenta in which the first is at angle
  zero to two different others is not free of ties, for a measure whose pair distance vanishes at
  angle zero.
* `Frame.not_ae_isPairTieFree_of_finrank_eq_one` and
  `Frame.not_ae_isPairTieFree_onShellMomentum_of_finrank_eq_one`: in one spatial dimension it is
  false that almost every triple of momenta, or of spatial momenta at fixed masses, is free of ties.

The hypothesis that the pair distance vanishes at angle zero holds for the generalised-`k_T`
measure (`Frame.genKtDist_eq_zero_of_angle_eq_zero`) and for the Durham measure
(`Frame.durhamDist_eq_zero_of_cosAngle_eq_one` with `Frame.angle_eq_zero_iff_cosAngle_eq_one`).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open MeasureTheory

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-- In one spatial dimension the Cauchy–Schwarz inequality for spatial parts is an equality. -/
private theorem spatialNorm_mul_spatialNorm_of_finrank_eq_one
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) (a b : V) :
    F.spatialNorm a * F.spatialNorm b = |g (F.spatialPart a) (F.spatialPart b)| := by
  obtain ⟨w, -, hw⟩ := finrank_eq_one_iff'.1 hdim
  obtain ⟨c, hc⟩ := hw ⟨F.spatialPart a, F.energy_spatialPart a⟩
  obtain ⟨d, hd⟩ := hw ⟨F.spatialPart b, F.energy_spatialPart b⟩
  replace hc : c • (w : V) = F.spatialPart a := congrArg Subtype.val hc
  replace hd : d • (w : V) = F.spatialPart b := congrArg Subtype.val hd
  rw [spatialNorm_def, spatialNorm_def, ← Real.sqrt_mul (neg_nonneg.2 (hs a)),
    ← Real.sqrt_sq_eq_abs, ← hc, ← hd]
  congr 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- In one spatial dimension two momenta in the same direction, `g a_s b_s < 0`, are at angle
zero. -/
theorem angle_eq_zero_of_finrank_eq_one (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {a b : V}
    (hab : g (F.spatialPart a) (F.spatialPart b) < 0) : F.angle a b = 0 := by
  rw [angle_eq_zero_iff, cosAngle_def, F.spatialNorm_mul_spatialNorm_of_finrank_eq_one hs hdim,
    abs_of_neg hab, div_self (neg_pos.2 hab).ne']

/-- In one spatial dimension the opening angle between two momenta of nonzero spatial norm is `0`
or `π`. -/
theorem angle_eq_zero_or_eq_pi_of_finrank_eq_one
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {a b : V}
    (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) :
    F.angle a b = 0 ∨ F.angle a b = Real.pi := by
  have h := F.spatialNorm_mul_spatialNorm_of_finrank_eq_one hs hdim a b
  have h0 : g (F.spatialPart a) (F.spatialPart b) ≠ 0 := abs_ne_zero.1 (h ▸ mul_ne_zero ha hb)
  rcases h0.lt_or_gt with hab | hab
  · exact .inl (F.angle_eq_zero_of_finrank_eq_one hs hdim hab)
  · right
    rw [angle_def, cosAngle_def, h, abs_of_pos hab, neg_div, div_self h0, Real.arccos_neg_one]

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
    (by rw [hp, Multiset.cons_swap (p 1)]) (by rw [hm _ _ h₁]; exact hy)
    ((hm _ _ h₁).trans (hm _ _ h₂).symm)
  exact hne (Sym2.congr_right.1 h')

/-- In one spatial dimension there is a spatial momentum of negative square. -/
private theorem exists_apply_self_neg_of_finrank_eq_one
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) :
    ∃ w : LinearMap.ker F.energy, F.spatialPart w = w ∧ g (w : V) w < 0 := by
  obtain ⟨w, hw, -⟩ := finrank_eq_one_iff'.1 hdim
  have hws : F.spatialPart w = w := F.spatialPart_eq_self_of_energy_eq_zero w.property
  exact ⟨w, hws, by simpa [hws, hw] using hneg w⟩

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]

/-! The canonical topology is that of a finite power of `ℝ`. -/

private local instance : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup ℝ V

private local instance : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V

private local instance : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ V)

private local instance : SigmaCompactSpace V :=
  TauCeti.ModuleTopology.sigmaCompactSpace (Module.finBasis ℝ V)

private local instance : IsModuleTopology ℝ (LinearMap.ker F.energy) :=
  isModuleTopologyOfFiniteDimensional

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
      Continuous fun x => g (F.spatialPart (f x 0)) (F.spatialPart (f x i)) :=
    F.continuous_apply_spatialPart.comp' ((hc 0).prodMk (hc i))
  obtain ⟨x, ⟨hx₁, hx₂, hx⟩, hfree⟩ := (Measure.dense_of_ae h).inter_open_nonempty _
    ((isOpen_lt (hg 1) continuous_const).inter
      ((isOpen_lt (hg 2) continuous_const).inter (isOpen_ne_fun (hc 1) (hc 2)))) ⟨x₀, h₁, h₂, hne⟩
  exact F.not_isPairTieFree_of_angle_eq_zero hm hy (F.angle_eq_zero_of_finrank_eq_one hs hdim hx₁)
    (F.angle_eq_zero_of_finrank_eq_one hs hdim hx₂) hx hfree

variable [MeasurableSpace V]

/-- In one spatial dimension it is false that almost every triple of momenta is free of ties: the
triples in one direction have positive measure and vanishing pair distances. -/
theorem not_ae_isPairTieFree_of_finrank_eq_one
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {m : ClusteringMeasure V}
    (hm : ∀ a b, F.angle a b = 0 → m.pairDist a b = 0) {yCut : WithTop ℝ} (hy : 0 < yCut)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ¬ ∀ᵐ p ∂Measure.pi fun _ : Fin 3 => μ, IsPairTieFree m yCut (Finset.univ.val.map p) := by
  obtain ⟨w, hws, hw⟩ := F.exists_apply_self_neg_of_finrank_eq_one hneg hdim
  have hw0 : (w : V) ≠ 0 := fun h => by simp [h] at hw
  refine F.not_ae_isPairTieFree_comp (F.apply_spatialPart_self_nonpos hneg) hdim hm hy _
    continuous_id (x₀ := ![(w : V), w, (2 : ℝ) • (w : V)]) ?_ ?_ ?_
  · simpa [hws] using hw
  · suffices 2 * g (w : V) w < 0 by simpa [hws] using this
    linarith
  · simpa [two_smul] using hw0

/-- In one spatial dimension and for any fixed masses it is false that almost every triple of
spatial momenta is free of ties. -/
theorem not_ae_isPairTieFree_onShellMomentum_of_finrank_eq_one
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {m : ClusteringMeasure V}
    (hm : ∀ a b, F.angle a b = 0 → m.pairDist a b = 0) {yCut : WithTop ℝ} (hy : 0 < yCut)
    (mass : Fin 3 → ℝ) (μ : Measure (LinearMap.ker F.energy)) [μ.IsAddHaarMeasure] :
    ¬ ∀ᵐ x ∂Measure.pi fun _ : Fin 3 => μ,
      IsPairTieFree m yCut (Finset.univ.val.map fun i => F.onShellMomentum (mass i) (x i)) := by
  obtain ⟨w, hws, hw⟩ := F.exists_apply_self_neg_of_finrank_eq_one hneg hdim
  have hw0 : (w : V) ≠ 0 := fun h => by simp [h] at hw
  refine F.not_ae_isPairTieFree_comp (F.apply_spatialPart_self_nonpos hneg) hdim hm hy _
    (f := fun x i => F.onShellMomentum (mass i) (x i)) (by fun_prop)
    (x₀ := ![w, w, (2 : ℝ) • w]) ?_ ?_ ?_
  · simpa [hws] using hw
  · suffices 2 * g (w : V) w < 0 by simpa [hws] using this
    linarith
  · intro h
    have := congrArg F.spatialPart h
    simp [hws, two_smul, hw0] at this

end EpsilonEridani.QFT.Jets.Frame

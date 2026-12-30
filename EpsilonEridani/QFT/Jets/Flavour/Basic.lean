/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.Species
public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.Basic

/-!
# Flavoured final states and their net flavour

A flavoured final state is a finite multiset of partons, each a species (a quark or antiquark of
some flavour, or a gluon) with a momentum, `s : Multiset (Species Flavor × V)`. Its net flavour
`netFlavor s : Flavor → ℤ` counts the quarks minus the antiquarks of each flavour.

The soft and collinear operations on final states must say what happens to the flavour.

* A collinear splitting is one of the splittings of quantum chromodynamics, `q → q g`,
  `qbar → qbar g`, `g → g g` and `g → q qbar`, in either order of the products
  (`Species.IsCollinearSplitting`). These are exactly the splittings of one species into two that
  conserve the net flavour (`Species.isCollinearSplitting_iff`). Both products carry a nonzero
  fraction of the momentum, `z ∈ (0, 1)`. At `z = 0` the splitting `q → q g` would identify a hard
  quark with a hard gluon and a quark of zero momentum, which no longer has a direction. An
  observable invariant under this could not see which of several hard partons carries the flavour.
* A soft emission is a soft gluon, or a quark and an antiquark of the same flavour that are both
  soft, as produced by the splitting of a soft gluon. A single soft quark is not an infrared
  singular configuration, and it changes the net flavour.

`IsFlavorCollinearSafe` and `IsFlavorInfraredSafe` are the safety conditions for these operations.
The momenta `t • u` and `t • v` of a soft pair tend to zero together along independent fixed
directions `u` and `v`, so the pair need not be collinear. Neither direction is that of a parton of
the final state: the opening angles, in the frame `F` in which directions are compared, are nonzero.
A soft quark exactly along a hard gluon is a simultaneous soft and collinear limit rather than a
soft one, and every distance proportional to the opening angle vanishes on the two however soft the
quark is. This includes the flavour-`k_T` distance, so without the restriction flavour-`k_T` jets
would not be safe either. Away from the directions of the hard partons the flavour-`k_T` distance of
a soft quark from a hard gluon does not vanish in the soft limit, while for a positive exponent its
distance from the soft antiquark does. The net flavour of the whole final state is safe in both
senses (`isFlavorCollinearSafe_netFlavor`, `isFlavorInfraredSafe_netFlavor`).

As for unflavoured observables, constants are safe, and safety is preserved by pairing
(`IsFlavorCollinearSafe.prodMk`, `IsFlavorInfraredSafe.prodMk`) and by composition with a map
(`IsFlavorCollinearSafe.map`, and `IsFlavorInfraredSafe.map` for a continuous one). A collinear safe
observable of the momenta alone is collinear safe as a flavoured observable
(`IsCollinearSafe.isFlavorCollinearSafe_comp_map_snd`). An infrared safe one is infrared safe as a
flavoured observable if it is also insensitive to a pair of momenta that become soft jointly
(`IsInfraredSafe.isFlavorInfraredSafe_comp_map_snd`).

## References

* A. Banfi, G. P. Salam and G. Zanderighi, *Infrared safe definition of jet flavor*, Eur. Phys. J.
  C 47 (2006) 113; arXiv:hep-ph/0601139, §2.
-/

public section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.Particles.Parton Filter Topology
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {Flavor : Type} {V X Y : Type*}

/-! ### Net flavour -/

section NetFlavor

variable [DecidableEq Flavor]

/-- The net flavour of a flavoured final state: the number of quarks minus the number of
antiquarks of each flavour. -/
def netFlavor (s : Multiset (Species Flavor × V)) : Flavor → ℤ :=
  (s.map fun x => x.1.netFlavor).sum

theorem netFlavor_def (s : Multiset (Species Flavor × V)) :
    netFlavor s = (s.map fun x => x.1.netFlavor).sum :=
  (rfl)

@[simp]
theorem netFlavor_zero : netFlavor (0 : Multiset (Species Flavor × V)) = 0 := by
  simp [netFlavor_def]

@[simp]
theorem netFlavor_cons (x : Species Flavor × V) (s : Multiset (Species Flavor × V)) :
    netFlavor (x ::ₘ s) = x.1.netFlavor + netFlavor s := by
  simp [netFlavor_def]

@[simp]
theorem netFlavor_singleton (x : Species Flavor × V) :
    netFlavor ({x} : Multiset (Species Flavor × V)) = x.1.netFlavor := by
  simp [netFlavor_def]

@[simp]
theorem netFlavor_add (s t : Multiset (Species Flavor × V)) :
    netFlavor (s + t) = netFlavor s + netFlavor t := by
  simp [netFlavor_def]

/-- The net flavour of a union of final states `f T`, one for each member `T` of `J`, is the sum of
their net flavours. -/
@[simp]
theorem netFlavor_bind {ι : Type*} (J : Multiset ι) (f : ι → Multiset (Species Flavor × V)) :
    netFlavor (J.bind f) = (J.map fun T => netFlavor (f T)).sum := by
  simp [netFlavor_def, Multiset.map_bind, Multiset.sum_bind]

end NetFlavor

/-! ### Safety -/

/-- A flavoured observable is *collinear safe* if it is invariant under replacing a parton of
species `a` and momentum `p` by the products `b`, `c` of a collinear splitting of `a`, with momenta
`z • p` and `(1 - z) • p` for `z ∈ (0, 1)`. The endpoints are excluded: there one product has zero
momentum, and if it carries the flavour the other, hard product has lost it. -/
def IsFlavorCollinearSafe [AddCommGroup V] [Module ℝ V]
    (O : Multiset (Species Flavor × V) → X) : Prop :=
  ∀ ⦃a b c : Species Flavor⦄, Species.IsCollinearSplitting a b c →
    ∀ (s : Multiset (Species Flavor × V)) (p : V), ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      O ((b, z • p) ::ₘ (c, (1 - z) • p) ::ₘ s) = O ((a, p) ::ₘ s)

theorem isFlavorCollinearSafe_def [AddCommGroup V] [Module ℝ V]
    {O : Multiset (Species Flavor × V) → X} :
    IsFlavorCollinearSafe O ↔ ∀ ⦃a b c : Species Flavor⦄, Species.IsCollinearSplitting a b c →
      ∀ (s : Multiset (Species Flavor × V)) (p : V), ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        O ((b, z • p) ::ₘ (c, (1 - z) • p) ::ₘ s) = O ((a, p) ::ₘ s) :=
  Iff.rfl

section Collinear

variable [AddCommGroup V] [Module ℝ V]

theorem isFlavorCollinearSafe_const (x : X) :
    IsFlavorCollinearSafe fun _ : Multiset (Species Flavor × V) => x :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Any function of a collinear safe flavoured observable is collinear safe. -/
theorem IsFlavorCollinearSafe.map {O : Multiset (Species Flavor × V) → X} (f : X → Y)
    (hO : IsFlavorCollinearSafe O) : IsFlavorCollinearSafe (f ∘ O) :=
  fun _ _ _ h s p z hz => congrArg f (hO h s p z hz)

theorem IsFlavorCollinearSafe.prodMk {O₁ : Multiset (Species Flavor × V) → X}
    {O₂ : Multiset (Species Flavor × V) → Y} (h₁ : IsFlavorCollinearSafe O₁)
    (h₂ : IsFlavorCollinearSafe O₂) : IsFlavorCollinearSafe fun s => (O₁ s, O₂ s) :=
  fun _ _ _ h s p z hz => Prod.ext (h₁ h s p z hz) (h₂ h s p z hz)

/-- A collinear safe observable of the momenta, evaluated on a flavoured final state by forgetting
the species, is collinear safe. -/
theorem IsCollinearSafe.isFlavorCollinearSafe_comp_map_snd {O : Multiset V → X}
    (hO : IsCollinearSafe O) :
    IsFlavorCollinearSafe fun s : Multiset (Species Flavor × V) => O (s.map Prod.snd) :=
  fun _ _ _ _ s p z hz => by
    simpa using isCollinearSafe_def.1 hO (s.map Prod.snd) p z (Set.Ioo_subset_Icc_self hz)

end Collinear

section Infrared

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} {F : Frame g} [TopologicalSpace V]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A flavoured observable is *infrared safe* if adding a soft gluon, or a soft quark–antiquark pair
of one flavour, to any final state recovers the value on that state in the soft limit. The momenta
of the pair are `t • u` and `t • v` with `t → 0⁺`, where `u` and `v` are at nonzero angles, in the
frame `F`, from every parton of the final state. A soft quark exactly along a hard parton is
excluded: the distances of a jet algorithm that vanish with the angle, flavour-`k_T` included,
cluster it with that parton however soft it is. -/
structure IsFlavorInfraredSafe (F : Frame g) (O : Multiset (Species Flavor × V) → X) : Prop where
  /-- A soft gluon does not change the observable in the limit. -/
  tendsto_gluon : ∀ s, Tendsto (fun p : V => O ((.gluon, p) ::ₘ s)) (𝓝 0) (𝓝 (O s))
  /-- A soft quark–antiquark pair away from the directions of the partons does not change the
  observable in the limit. -/
  tendsto_quarkPair : ∀ (i : Flavor) (s : Multiset (Species Flavor × V)) (u v : V),
    (∀ x ∈ s, F.angle x.2 u ≠ 0) → (∀ x ∈ s, F.angle x.2 v ≠ 0) →
      Tendsto (fun t : ℝ => O ((.quark i, t • u) ::ₘ (.antiquark i, t • v) ::ₘ s))
        (𝓝[>] 0) (𝓝 (O s))

theorem isFlavorInfraredSafe_const (x : X) :
    IsFlavorInfraredSafe F fun _ : Multiset (Species Flavor × V) => x :=
  ⟨fun _ => tendsto_const_nhds, fun _ _ _ _ _ _ => tendsto_const_nhds⟩

/-- A continuous function of an infrared safe flavoured observable is infrared safe. -/
theorem IsFlavorInfraredSafe.map {O : Multiset (Species Flavor × V) → X} {f : X → Y}
    (hf : Continuous f) (hO : IsFlavorInfraredSafe F O) : IsFlavorInfraredSafe F (f ∘ O) :=
  ⟨fun s => (hf.tendsto _).comp (hO.tendsto_gluon s),
    fun i s u v hu hv => (hf.tendsto _).comp (hO.tendsto_quarkPair i s u v hu hv)⟩

theorem IsFlavorInfraredSafe.prodMk {O₁ : Multiset (Species Flavor × V) → X}
    {O₂ : Multiset (Species Flavor × V) → Y} (h₁ : IsFlavorInfraredSafe F O₁)
    (h₂ : IsFlavorInfraredSafe F O₂) : IsFlavorInfraredSafe F fun s => (O₁ s, O₂ s) :=
  ⟨fun s => (h₁.tendsto_gluon s).prodMk_nhds (h₂.tendsto_gluon s),
    fun i s u v hu hv =>
      (h₁.tendsto_quarkPair i s u v hu hv).prodMk_nhds (h₂.tendsto_quarkPair i s u v hu hv)⟩

/-- An infrared safe observable of the momenta that also has the soft limit for two added momenta
tending to zero jointly, evaluated on a flavoured final state by forgetting the species, is infrared
safe. The hypothesis `hpair` is needed: `IsInfraredSafe O` controls one soft momentum at a time, at
a fixed final state, which gives the iterated limits for a pair but not the joint one. -/
theorem IsInfraredSafe.isFlavorInfraredSafe_comp_map_snd [ContinuousSMul ℝ V] {O : Multiset V → X}
    (hO : IsInfraredSafe O)
    (hpair : ∀ s, Tendsto (fun k : V × V => O (k.1 ::ₘ k.2 ::ₘ s)) (𝓝 0) (𝓝 (O s))) :
    IsFlavorInfraredSafe F fun s : Multiset (Species Flavor × V) => O (s.map Prod.snd) where
  tendsto_gluon s := by simpa using isInfraredSafe_def.1 hO (s.map Prod.snd)
  tendsto_quarkPair _ s u v _ _ := by
    have h : Tendsto (fun t : ℝ => (t • u, t • v)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    simpa [Function.comp_def] using (hpair (s.map Prod.snd)).comp h

end Infrared

variable [DecidableEq Flavor]

/-- **The net flavour of the whole final state is collinear safe.** -/
theorem isFlavorCollinearSafe_netFlavor [AddCommGroup V] [Module ℝ V] :
    IsFlavorCollinearSafe (netFlavor : Multiset (Species Flavor × V) → Flavor → ℤ) :=
  isFlavorCollinearSafe_def.2 fun a b c h s p z _ => by
    simp [← h.netFlavor_add, add_assoc]

/-- **The net flavour of the whole final state is infrared safe.** -/
theorem isFlavorInfraredSafe_netFlavor {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}
    (F : Frame g) [TopologicalSpace V] :
    IsFlavorInfraredSafe F (netFlavor : Multiset (Species Flavor × V) → Flavor → ℤ) where
  tendsto_gluon s := by simp
  tendsto_quarkPair i s u v _ _ := by simp

end EpsilonEridani.QFT.Jets

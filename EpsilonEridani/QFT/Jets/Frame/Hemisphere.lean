/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Breit
public import EpsilonEridani.QFT.Jets.Observable.Counterexamples
public import EpsilonEridani.QFT.Jets.Observable.Restriction

/-!
# The current and target hemispheres of a deep-inelastic final state

In the Breit frame of a deep-inelastic configuration `K` the momentum transfer points along `-z`
and the incoming parton along `+z`, so the struck quark recoils into `-z`. The **current
hemisphere** of a final state `s` is the submultiset of its momenta with negative longitudinal
momentum `k_z = g k q / √Q²` (`breitLongitudinal`), and the **target hemisphere**, which contains
the beam remnant, is the rest. Both are defined by `Multiset.filter`, as maps on final states.

The longitudinal momentum depends only on `g` and `q`, not on a choice of frame. In every Breit
frame it is the spatial momentum along the Breit axis
(`Frame.IsBreit.breitLongitudinal_spatialPart`), and all Breit frames agree on it, so the
hemispheres need no frame argument. The frame vector of a Breit frame lies in the plane `k_z = 0`
separating them (`Frame.IsBreit.breitLongitudinal_n`).

Membership of a hemisphere is decided by the sign of a linear functional, so it is unchanged by
positive rescaling (`isPosScaleClosed_breitLongitudinal_neg`,
`isPosScaleClosed_breitLongitudinal_nonneg`). That makes the hemispheres safe selections in the
sense of `EpsilonEridani.QFT.Jets.Observable.Restriction`:

* a collinear splitting with `0 < z < 1` keeps both fragments in the hemisphere of the split
  momentum, and the zero fragment of a splitting with `z = 0` or `z = 1` carries no momentum, so
  each hemisphere's total momentum is unchanged; and a momentum tending to zero contributes to
  neither hemisphere's total momentum in the limit (`isIRCSafe_multisetSum_currentHemisphere`,
  `isIRCSafe_multisetSum_targetHemisphere`), nor to its energy
  (`Frame.isIRCSafe_multisetSum_map_energy_currentHemisphere`,
  `Frame.isIRCSafe_multisetSum_map_energy_targetHemisphere`);
* more generally, the restriction of an infrared and collinear safe observable to the current
  hemisphere, and of one with `O {0} = O 0` (for instance one with values in a T1 space) to the
  target hemisphere, is safe (`IsIRCSafe.comp_currentHemisphere`,
  `IsIRCSafe.comp_targetHemisphere`), and so is the
  restriction of a collinear safe observable (`IsCollinearSafe.comp_currentHemisphere`, and
  `IsCollinearSafe.comp_targetHemisphere` for one with `O {0} = O 0`) or of
  an infrared safe one (`IsInfraredSafe.comp_currentHemisphere`,
  `IsInfraredSafe.comp_targetHemisphere`).

The hemisphere split is nevertheless not a continuous function of the final state: a momentum `k`
in the plane `k_z = 0` belongs to the target hemisphere, while for `Q² > 0` the momentum `k + t q`
belongs to the current hemisphere for every `t > 0`, so the current-hemisphere momentum jumps by
`k` as the momentum crosses the plane (`not_continuousAt_sum_currentHemisphere`). Safety of the
hemisphere energy therefore does not come from continuity, and it does not extend to every
hemisphere observable: the number of particles in the target hemisphere, and for `Q² > 0` in the
current hemisphere, is neither collinear nor infrared safe
(`not_isCollinearSafe_particleMultiplicity_currentHemisphere`,
`not_isInfraredSafe_particleMultiplicity_currentHemisphere` and their target counterparts).

## Main definitions

* `currentHemisphere g K s`: the momenta of `s` with `k_z < 0`.
* `targetHemisphere g K s`: the momenta of `s` with `0 ≤ k_z`.

## References

* K. H. Streng, T. F. Walsh and P. M. Zerwas, *Quark and gluon jets in the Breit frame of
  lepton-nucleon scattering*, Z. Phys. C **2** (1979) 237.
* M. Dasgupta and G. P. Salam, *Event shapes in e⁺e⁻ annihilation and deep inelastic
  scattering*, J. Phys. G **30** (2004) R143, §4; arXiv:hep-ph/0312283.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open Filter Topology
open Scattering.DIS.Kinematics (Bilin DisKinematics)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} {K : DisKinematics V}
  {X : Type*}

/-! ### The hemispheres -/

variable (g K) in
/-- The **current hemisphere** of a final state: its momenta with negative longitudinal momentum
`k_z` along the Breit axis, the hemisphere into which the struck quark recoils. -/
def currentHemisphere (s : Multiset V) : Multiset V :=
  s.filter (breitLongitudinal g K · < 0)

variable (g K) in
/-- The **target hemisphere** of a final state: its momenta with nonnegative longitudinal momentum
`k_z` along the Breit axis, including those in the plane `k_z = 0`. It contains the beam
remnant. -/
def targetHemisphere (s : Multiset V) : Multiset V :=
  s.filter (0 ≤ breitLongitudinal g K ·)

theorem currentHemisphere_def (s : Multiset V) :
    currentHemisphere g K s = s.filter (breitLongitudinal g K · < 0) :=
  (rfl)

theorem targetHemisphere_def (s : Multiset V) :
    targetHemisphere g K s = s.filter (0 ≤ breitLongitudinal g K ·) :=
  (rfl)

@[simp]
theorem mem_currentHemisphere {k : V} {s : Multiset V} :
    k ∈ currentHemisphere g K s ↔ k ∈ s ∧ breitLongitudinal g K k < 0 :=
  Multiset.mem_filter

@[simp]
theorem mem_targetHemisphere {k : V} {s : Multiset V} :
    k ∈ targetHemisphere g K s ↔ k ∈ s ∧ 0 ≤ breitLongitudinal g K k :=
  Multiset.mem_filter

@[simp]
theorem currentHemisphere_zero : currentHemisphere g K 0 = 0 :=
  Multiset.filter_zero _

@[simp]
theorem targetHemisphere_zero : targetHemisphere g K 0 = 0 :=
  Multiset.filter_zero _

/-- A momentum with `k_z < 0` joins the current hemisphere. -/
@[simp]
theorem currentHemisphere_cons_of_neg {k : V} (hk : breitLongitudinal g K k < 0)
    (s : Multiset V) : currentHemisphere g K (k ::ₘ s) = k ::ₘ currentHemisphere g K s :=
  Multiset.filter_cons_of_pos _ hk

/-- A momentum with `0 ≤ k_z` does not join the current hemisphere. -/
@[simp]
theorem currentHemisphere_cons_of_nonneg {k : V} (hk : 0 ≤ breitLongitudinal g K k)
    (s : Multiset V) : currentHemisphere g K (k ::ₘ s) = currentHemisphere g K s :=
  Multiset.filter_cons_of_neg _ hk.not_gt

/-- A momentum with `0 ≤ k_z` joins the target hemisphere. -/
@[simp]
theorem targetHemisphere_cons_of_nonneg {k : V} (hk : 0 ≤ breitLongitudinal g K k)
    (s : Multiset V) : targetHemisphere g K (k ::ₘ s) = k ::ₘ targetHemisphere g K s :=
  Multiset.filter_cons_of_pos _ hk

/-- A momentum with `k_z < 0` does not join the target hemisphere. -/
@[simp]
theorem targetHemisphere_cons_of_neg {k : V} (hk : breitLongitudinal g K k < 0)
    (s : Multiset V) : targetHemisphere g K (k ::ₘ s) = targetHemisphere g K s :=
  Multiset.filter_cons_of_neg _ hk.not_ge

@[simp]
theorem currentHemisphere_singleton_of_neg {k : V} (hk : breitLongitudinal g K k < 0) :
    currentHemisphere g K {k} = {k} := by
  simpa using currentHemisphere_cons_of_neg hk 0

@[simp]
theorem currentHemisphere_singleton_of_nonneg {k : V} (hk : 0 ≤ breitLongitudinal g K k) :
    currentHemisphere g K {k} = 0 := by
  simpa using currentHemisphere_cons_of_nonneg hk 0

@[simp]
theorem targetHemisphere_singleton_of_nonneg {k : V} (hk : 0 ≤ breitLongitudinal g K k) :
    targetHemisphere g K {k} = {k} := by
  simpa using targetHemisphere_cons_of_nonneg hk 0

@[simp]
theorem targetHemisphere_singleton_of_neg {k : V} (hk : breitLongitudinal g K k < 0) :
    targetHemisphere g K {k} = 0 := by
  simpa using targetHemisphere_cons_of_neg hk 0

/-- The current hemisphere of the current hemisphere is the current hemisphere. -/
@[simp]
theorem currentHemisphere_currentHemisphere (s : Multiset V) :
    currentHemisphere g K (currentHemisphere g K s) = currentHemisphere g K s :=
  Multiset.filter_eq_self.2 fun _ hk => (mem_currentHemisphere.1 hk).2

/-- The target hemisphere of the target hemisphere is the target hemisphere. -/
@[simp]
theorem targetHemisphere_targetHemisphere (s : Multiset V) :
    targetHemisphere g K (targetHemisphere g K s) = targetHemisphere g K s :=
  Multiset.filter_eq_self.2 fun _ hk => (mem_targetHemisphere.1 hk).2

/-- The target hemisphere has no momenta in the current hemisphere. -/
@[simp]
theorem currentHemisphere_targetHemisphere (s : Multiset V) :
    currentHemisphere g K (targetHemisphere g K s) = 0 :=
  Multiset.filter_eq_nil.2 fun _ hk => (mem_targetHemisphere.1 hk).2.not_gt

/-- The current hemisphere has no momenta in the target hemisphere. -/
@[simp]
theorem targetHemisphere_currentHemisphere (s : Multiset V) :
    targetHemisphere g K (currentHemisphere g K s) = 0 :=
  Multiset.filter_eq_nil.2 fun _ hk => (mem_currentHemisphere.1 hk).2.not_ge

@[simp]
theorem currentHemisphere_add (s t : Multiset V) :
    currentHemisphere g K (s + t) = currentHemisphere g K s + currentHemisphere g K t :=
  Multiset.filter_add _ _ _

@[simp]
theorem targetHemisphere_add (s t : Multiset V) :
    targetHemisphere g K (s + t) = targetHemisphere g K s + targetHemisphere g K t :=
  Multiset.filter_add _ _ _

@[simp]
theorem currentHemisphere_le (s : Multiset V) : currentHemisphere g K s ≤ s :=
  Multiset.filter_le _ _

@[simp]
theorem targetHemisphere_le (s : Multiset V) : targetHemisphere g K s ≤ s :=
  Multiset.filter_le _ _

/-- Every momentum of a final state lies in exactly one hemisphere. -/
@[simp]
theorem currentHemisphere_add_targetHemisphere (s : Multiset V) :
    currentHemisphere g K s + targetHemisphere g K s = s := by
  have h : targetHemisphere g K s = s.filter fun k => ¬ breitLongitudinal g K k < 0 :=
    Multiset.filter_congr fun _ _ => not_lt.symm
  rw [h, currentHemisphere_def]
  exact Multiset.filter_add_not _ _

/-- The total momenta of the two hemispheres add up to the total momentum of the final state. -/
theorem sum_currentHemisphere_add_sum_targetHemisphere (s : Multiset V) :
    (currentHemisphere g K s).sum + (targetHemisphere g K s).sum = s.sum := by
  rw [← Multiset.sum_add, currentHemisphere_add_targetHemisphere]

/-! ### Safety -/

/-- Membership of the current hemisphere is unchanged by positive rescaling. -/
theorem isPosScaleClosed_breitLongitudinal_neg :
    IsPosScaleClosed (breitLongitudinal g K · < 0) :=
  isPosScaleClosed_apply_neg _

/-- Membership of the target hemisphere is unchanged by positive rescaling. -/
theorem isPosScaleClosed_breitLongitudinal_nonneg :
    IsPosScaleClosed (0 ≤ breitLongitudinal g K ·) :=
  isPosScaleClosed_apply_nonneg _

/-- The restriction of a collinear safe observable to the current hemisphere is collinear safe.
The current hemisphere never contains a zero momentum, so no condition on zero momenta is
needed. -/
theorem IsCollinearSafe.comp_currentHemisphere {O : Multiset V → X} (hO : IsCollinearSafe O) :
    IsCollinearSafe fun s => O (currentHemisphere g K s) :=
  hO.comp_filter (fun h => absurd h (by simp)) isPosScaleClosed_breitLongitudinal_neg

/-- The restriction to the target hemisphere of a collinear safe observable is collinear safe,
provided the observable takes the same value on the final state `{0}` as on the empty one: the
target hemisphere contains the zero momentum. -/
theorem IsCollinearSafe.comp_targetHemisphere {O : Multiset V → X} (hO : IsCollinearSafe O)
    (hO0 : O {0} = O 0) : IsCollinearSafe fun s => O (targetHemisphere g K s) :=
  hO.comp_filter (fun _ => hO0) isPosScaleClosed_breitLongitudinal_nonneg

section Topology

variable [TopologicalSpace V] [TopologicalSpace X]

/-- The restriction of an infrared safe observable to the current hemisphere is infrared safe. -/
theorem IsInfraredSafe.comp_currentHemisphere {O : Multiset V → X} (hO : IsInfraredSafe O) :
    IsInfraredSafe fun s => O (currentHemisphere g K s) :=
  hO.comp_filter _

/-- The restriction of an infrared safe observable to the target hemisphere is infrared safe. -/
theorem IsInfraredSafe.comp_targetHemisphere {O : Multiset V → X} (hO : IsInfraredSafe O) :
    IsInfraredSafe fun s => O (targetHemisphere g K s) :=
  hO.comp_filter _

/-- The restriction of an infrared and collinear safe observable to the current hemisphere is
infrared and collinear safe. -/
theorem IsIRCSafe.comp_currentHemisphere {O : Multiset V → X} (hO : IsIRCSafe O) :
    IsIRCSafe fun s => O (currentHemisphere g K s) :=
  hO.comp_filter (fun h => absurd h (by simp)) isPosScaleClosed_breitLongitudinal_neg

/-- The restriction to the target hemisphere of an infrared and collinear safe observable is
infrared and collinear safe, provided the observable takes the same value on the final state `{0}`
as on the empty one, as every one with values in a T1 space does
(`IsInfraredSafe.apply_singleton_zero`). -/
theorem IsIRCSafe.comp_targetHemisphere {O : Multiset V → X} (hO : IsIRCSafe O)
    (hO0 : O {0} = O 0) : IsIRCSafe fun s => O (targetHemisphere g K s) :=
  hO.comp_filter (fun _ => hO0) isPosScaleClosed_breitLongitudinal_nonneg

end Topology

section IRC

variable [TopologicalSpace V] [ContinuousAdd V]

/-- **The total momentum of the current hemisphere is infrared and collinear safe.** A collinear
splitting keeps the momentum of the split particle in its hemisphere, and a momentum tending to
zero contributes nothing in the limit. -/
theorem isIRCSafe_multisetSum_currentHemisphere :
    IsIRCSafe fun s => (currentHemisphere g K s).sum :=
  isIRCSafe_multisetSum.comp_currentHemisphere

/-- **The total momentum of the target hemisphere is infrared and collinear safe.** -/
theorem isIRCSafe_multisetSum_targetHemisphere :
    IsIRCSafe fun s => (targetHemisphere g K s).sum :=
  isIRCSafe_multisetSum.comp_targetHemisphere (by simp)

end IRC

/-- **The energy in the current hemisphere is infrared and collinear safe**, in any frame. -/
theorem Frame.isIRCSafe_multisetSum_map_energy_currentHemisphere [TopologicalSpace V]
    [IsModuleTopology ℝ V] (F : Frame g) :
    IsIRCSafe fun s => ((currentHemisphere g K s).map F.energy).sum := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  exact (isIRCSafe_multisetSum_map F.energy F.continuous_energy).comp_currentHemisphere

/-- **The energy in the target hemisphere is infrared and collinear safe**, in any frame. -/
theorem Frame.isIRCSafe_multisetSum_map_energy_targetHemisphere [TopologicalSpace V]
    [IsModuleTopology ℝ V] (F : Frame g) :
    IsIRCSafe fun s => ((targetHemisphere g K s).map F.energy).sum := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  exact (isIRCSafe_multisetSum_map F.energy F.continuous_energy).comp_targetHemisphere (by simp)

/-! ### What the hemisphere split does not give -/

/-- **The hemisphere split is discontinuous.** A nonzero momentum `k` in the plane `k_z = 0`
belongs to the target hemisphere, but for any direction `v` with `v_z < 0`, such as the momentum
transfer `q` (`breitLongitudinal_q_neg`), `k + t v` belongs to the current hemisphere for every
`t > 0`, so the total momentum of the current hemisphere of `{k + t v}` jumps from `0` to `k` at
`t = 0`. -/
theorem not_continuousAt_sum_currentHemisphere [TopologicalSpace V] [T2Space V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {v : V} (hv : breitLongitudinal g K v < 0) {k : V}
    (hk : breitLongitudinal g K k = 0) (hk0 : k ≠ 0) :
    ¬ ContinuousAt (fun t : ℝ => (currentHemisphere g K {k + t • v}).sum) 0 := by
  intro h
  have hlin : Tendsto (fun t : ℝ => k + t • v) (𝓝[>] 0) (𝓝 k) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 k
      (by simp)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => (currentHemisphere g K {k + t • v}).sum) (𝓝[>] 0)
      (𝓝 k) := by
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hneg : breitLongitudinal g K (k + t • v) < 0 := by
      rw [map_add, hk, zero_add]
      exact isPosScaleClosed_breitLongitudinal_neg.smul ht hv
    rw [currentHemisphere_singleton_of_neg hneg, Multiset.sum_singleton]
  have h0 : (currentHemisphere g K {k}).sum = 0 := by
    rw [currentHemisphere_singleton_of_nonneg hk.ge, Multiset.sum_zero]
  refine hk0 (tendsto_nhds_unique hlim ?_)
  simpa [h0] using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

/-- The number of particles in the current hemisphere is not collinear safe: splitting the
momentum transfer `q`, which lies in the current hemisphere, adds a particle there. -/
theorem not_isCollinearSafe_particleMultiplicity_currentHemisphere (hQ : 0 < K.Q2 g) :
    ¬ IsCollinearSafe fun s => particleMultiplicity (currentHemisphere g K s) := fun h =>
  isCollinearSafe_particleMultiplicity_filter_iff.1 h K.q (breitLongitudinal_q_neg K hQ)

/-- The number of particles in the target hemisphere is not collinear safe: splitting a zero
momentum, which lies in the target hemisphere, adds a particle there. -/
theorem not_isCollinearSafe_particleMultiplicity_targetHemisphere :
    ¬ IsCollinearSafe fun s => particleMultiplicity (targetHemisphere g K s) := fun h =>
  isCollinearSafe_particleMultiplicity_filter_iff.1 h 0 (by simp)

/-- The number of particles in the current hemisphere is not infrared safe: the momenta `t q` with
`t > 0` lie in the current hemisphere and tend to zero. -/
theorem not_isInfraredSafe_particleMultiplicity_currentHemisphere [TopologicalSpace V]
    [ContinuousSMul ℝ V] (hQ : 0 < K.Q2 g) :
    ¬ IsInfraredSafe fun s => particleMultiplicity (currentHemisphere g K s) := by
  simp only [currentHemisphere_def]
  rw [isInfraredSafe_particleMultiplicity_filter_iff, not_eventually]
  simp only [not_not]
  exact isPosScaleClosed_breitLongitudinal_neg.frequently_nhds_zero (breitLongitudinal_q_neg K hQ)

/-- The number of particles in the target hemisphere is not infrared safe: a zero momentum lies
in the target hemisphere. -/
theorem not_isInfraredSafe_particleMultiplicity_targetHemisphere [TopologicalSpace V] :
    ¬ IsInfraredSafe fun s => particleMultiplicity (targetHemisphere g K s) := by
  simp only [targetHemisphere_def]
  rw [isInfraredSafe_particleMultiplicity_filter_iff]
  exact fun h => h.self_of_nhds (by simp)

end Jets
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.Restriction

/-!
# Cones, stable cones, and the collinear unsafety of a seed threshold

A cone algorithm finds jets as the contents of **stable cones**. In a frame `F`, the cone of
radius `R` about an axis `n` is the submultiset of the momenta of a final state `s` whose opening
angle with `n` is at most `R` (`Frame.cone`). The cone is stable when the total momentum of its
contents, the `E`-scheme recombination of the cone, points along `n` itself, that is, makes angle
zero with `n` (`Frame.IsStableCone`). Only the direction of the axis matters: the cone and its
stability are unchanged when `n` is rescaled by a positive factor (`Frame.cone_smul_of_pos`,
`Frame.isStableCone_smul_iff_of_pos`). A stable cone is never empty, and its axis and its total
momentum have nonzero spatial norm (`Frame.IsStableCone.cone_ne_zero`,
`Frame.IsStableCone.spatialNorm_ne_zero`, `Frame.IsStableCone.spatialNorm_sum_ne_zero`).

## The set of stable axes is collinear safe

Membership of a cone is unchanged by positive rescaling of a momentum, so by the restriction
theorem `IsIRCSafe.comp_filter` the restriction of an infrared and collinear safe observable to a
cone with a fixed axis is infrared and collinear safe (`IsIRCSafe.comp_cone`, and
`IsCollinearSafe.comp_cone`, `IsInfraredSafe.comp_cone`), provided the observable takes the same
value on the final state `{0}` as on the empty one whenever the cone contains the zero momentum,
that is, when `π / 2 ≤ R` (`Frame.angle_zero_left`). That holds automatically for an infrared
safe observable with values in a T1 space (`IsInfraredSafe.apply_singleton_zero`), and is not
needed for infrared safety alone. In particular the total momentum of the cone is infrared and
collinear safe (`Frame.isIRCSafe_sum_cone`). Stability of the cone about `n` is a property
of that total momentum, so the set of axes of the stable cones (`Frame.stableAxes`) is

* collinear safe: splitting a momentum collinearly does not change it
  (`Frame.isCollinearSafe_stableAxes`), and
* unchanged by an added zero momentum (`Frame.stableAxes_zero_cons`).

The infrared statement is the exact one, for a zero momentum. A soft but nonzero momentum inside a
stable cone and off its axis tilts the cone's total momentum, so the set of axes can change; the
limit form of infrared safety is stated for the total momentum of each cone, not for the set.
The set of axes, not the set of cone contents, is the collinear safe object: splitting a momentum
replaces it by its two fragments in the contents of every cone containing it.

## A seed threshold breaks collinear safety

A **seeded** cone algorithm does not search all axes. It starts from the **seeds**, the input
momenta whose energy is at least a threshold `E₀` (`Frame.seeds`), and iterates the map sending an
axis `n` to the total momentum of the cone about `n`; the axes it visits are
`Frame.IsSeededIterate`. It finds the stable cones among the visited axes, so a seed whose
iteration never reaches a stable cone contributes nothing (`Frame.seededStableAxes`, a subset of
`Frame.stableAxes`), and its jets are their contents (`Frame.seededJets`, a finite set of
submultisets of the input by `Frame.finite_seededJets`). These are the jets before any split–merge
step, the protojets; this module does not model split–merge, and the counterexample below, one
stable cone against none, is unchanged by it.

The seeds are not a collinear safe selection: a momentum just above the threshold is split into
two fragments below it. With no seeds the algorithm finds nothing
(`Frame.seededJets_eq_empty_of_seeds_eq_zero`). A single momentum `p` of nonzero spatial norm
with `E₀ ≤ E(p)` is found as the one jet `{p}` for every `R ≥ 0` (`Frame.seededJets_singleton`),
while after a splitting in which both fragments fall below `E₀` no jet is found
(`Frame.seededJets_smul_cons_one_sub_smul_cons_eq_empty`). So for every `R ≥ 0` and `E₀ > 0`, in
any frame with a momentum of nonzero spatial norm, the number of protojets a seeded cone algorithm
finds is
not collinear safe (`Frame.not_isCollinearSafe_ncard_seededJets`), and neither is the set of
protojets (`Frame.not_isCollinearSafe_seededJets`), although the set of stable axes is.

## References

* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §§2.1.2 and 3.1.
* G. P. Salam and G. Soyez, *A practical seedless infrared-safe cone jet algorithm*, JHEP 05
  (2007) 086; arXiv:0704.0292.
* G. C. Blazey et al., *Run II jet physics*, in *Proceedings of the Run II QCD and Weak Boson
  Physics Workshop* (2000); arXiv:hep-ex/0005012.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

namespace Frame

variable (F : Frame g) {R E₀ : ℝ} {n p : V} {s : Multiset V}

/-! ### Cones -/

/-- The **cone** of radius `R` about the axis `n`: the momenta of `s` whose opening angle with `n`
in the frame is at most `R`. -/
def cone (R : ℝ) (n : V) (s : Multiset V) : Multiset V :=
  s.filter (F.angle · n ≤ R)

theorem cone_def (R : ℝ) (n : V) (s : Multiset V) :
    F.cone R n s = s.filter (F.angle · n ≤ R) :=
  (rfl)

@[simp]
theorem mem_cone : p ∈ F.cone R n s ↔ p ∈ s ∧ F.angle p n ≤ R :=
  Multiset.mem_filter

@[simp]
theorem cone_zero (R : ℝ) (n : V) : F.cone R n 0 = 0 :=
  Multiset.filter_zero _

/-- A momentum within angle `R` of the axis joins the cone. -/
@[simp]
theorem cone_cons_of_angle_le (h : F.angle p n ≤ R) (s : Multiset V) :
    F.cone R n (p ::ₘ s) = p ::ₘ F.cone R n s :=
  Multiset.filter_cons_of_pos _ h

/-- A momentum farther than `R` from the axis does not join the cone. -/
@[simp]
theorem cone_cons_of_lt_angle (h : R < F.angle p n) (s : Multiset V) :
    F.cone R n (p ::ₘ s) = F.cone R n s :=
  Multiset.filter_cons_of_neg _ h.not_ge

/-- A one-momentum final state within angle `R` of the axis is its own cone. -/
@[simp]
theorem cone_singleton_of_angle_le (h : F.angle p n ≤ R) : F.cone R n {p} = {p} := by
  simp [cone_def, h]

/-- A one-momentum final state farther than `R` from the axis has an empty cone. -/
@[simp]
theorem cone_singleton_of_lt_angle (h : R < F.angle p n) : F.cone R n {p} = 0 := by
  simp [cone_def, h]

@[simp]
theorem cone_add (R : ℝ) (n : V) (s t : Multiset V) :
    F.cone R n (s + t) = F.cone R n s + F.cone R n t :=
  Multiset.filter_add _ _ _

@[simp]
theorem cone_le (R : ℝ) (n : V) (s : Multiset V) : F.cone R n s ≤ s :=
  Multiset.filter_le _ _

/-- At a radius of at least `π`, the cone contains the entire event for every axis. -/
@[simp]
theorem cone_eq_self_of_pi_le (hR : Real.pi ≤ R) (n : V) (s : Multiset V) :
    F.cone R n s = s := by
  rw [cone_def, Multiset.filter_eq_self]
  exact fun p _ => (F.angle_le_pi p n).trans hR

/-- The cone depends only on the direction of its axis. -/
@[simp]
theorem cone_smul_of_pos {c : ℝ} (hc : 0 < c) (R : ℝ) (n : V) (s : Multiset V) :
    F.cone R (c • n) s = F.cone R n s := by
  simp only [cone_def, F.angle_smul_right_of_pos hc]

/-- A momentum of nonzero spatial norm is alone in the cone of radius `R ≥ 0` about its own
direction in the final state `{p}`. -/
theorem cone_singleton_self (hR : 0 ≤ R) (hp : F.spatialNorm p ≠ 0) : F.cone R p {p} = {p} :=
  F.cone_singleton_of_angle_le (by rwa [F.angle_self hp])

/-- Membership of a cone is unchanged by positive rescaling of the momentum. -/
theorem isPosScaleClosed_angle_le (R : ℝ) (n : V) : IsPosScaleClosed (F.angle · n ≤ R) :=
  isPosScaleClosed_def.2 fun c hc p hp => by rwa [F.angle_smul_left_of_pos hc]

/-- An added zero momentum does not change the total momentum of a cone, whether or not it lies
in the cone. -/
@[simp]
theorem sum_cone_zero_cons (R : ℝ) (n : V) (s : Multiset V) :
    (F.cone R n (0 ::ₘ s)).sum = (F.cone R n s).sum := by
  rw [cone_def, cone_def, Multiset.filter_cons]
  split_ifs <;> simp

end Frame

section Restriction

variable {X : Type*} {O : Multiset V → X}

/-- The restriction of a collinear safe observable to the cone of radius `R` about a fixed axis
`n` is collinear safe, provided the observable takes the same value on the final state `{0}` as on
the empty one whenever the cone contains the zero momentum. -/
theorem IsCollinearSafe.comp_cone (hO : IsCollinearSafe O) (F : Frame g) (R : ℝ) (n : V)
    (hO0 : F.angle 0 n ≤ R → O {0} = O 0) : IsCollinearSafe fun s => O (F.cone R n s) :=
  hO.comp_filter hO0 (F.isPosScaleClosed_angle_le R n)

variable [TopologicalSpace V] [TopologicalSpace X]

/-- The restriction of an infrared safe observable to a cone about a fixed axis is infrared
safe. -/
theorem IsInfraredSafe.comp_cone (hO : IsInfraredSafe O) (F : Frame g) (R : ℝ) (n : V) :
    IsInfraredSafe fun s => O (F.cone R n s) :=
  hO.comp_filter _

/-- The restriction of an infrared and collinear safe observable to the cone of radius `R` about a
fixed axis `n` is infrared and collinear safe, provided the observable takes the same value on the
final state `{0}` as on the empty one whenever the cone contains the zero momentum, as every one
with values in a T1 space does (`IsInfraredSafe.apply_singleton_zero`). -/
theorem IsIRCSafe.comp_cone (hO : IsIRCSafe O) (F : Frame g) (R : ℝ) (n : V)
    (hO0 : F.angle 0 n ≤ R → O {0} = O 0) : IsIRCSafe fun s => O (F.cone R n s) :=
  hO.comp_filter hO0 (F.isPosScaleClosed_angle_le R n)

end Restriction

namespace Frame

variable (F : Frame g) {R E₀ : ℝ} {n p : V} {s : Multiset V}

/-- **The total momentum of a cone about a fixed axis is collinear safe.** -/
theorem isCollinearSafe_sum_cone (R : ℝ) (n : V) :
    IsCollinearSafe fun s => (F.cone R n s).sum :=
  isCollinearSafe_multisetSum.comp_cone F R n fun _ => by simp

/-- **The total momentum of a cone about a fixed axis is infrared and collinear safe.** -/
theorem isIRCSafe_sum_cone [TopologicalSpace V] [ContinuousAdd V] (R : ℝ) (n : V) :
    IsIRCSafe fun s => (F.cone R n s).sum :=
  isIRCSafe_multisetSum.comp_cone F R n fun _ => by simp

/-! ### Stable cones -/

/-- The cone of radius `R` about `n` is **stable** in the final state `s` if the total momentum of
its contents points along its axis: it makes opening angle zero with `n`. -/
def IsStableCone (R : ℝ) (n : V) (s : Multiset V) : Prop :=
  F.angle (F.cone R n s).sum n = 0

theorem isStableCone_def : F.IsStableCone R n s ↔ F.angle (F.cone R n s).sum n = 0 :=
  Iff.rfl

variable {F} in
/-- The axis of a stable cone has nonzero spatial norm. -/
theorem IsStableCone.spatialNorm_ne_zero (h : F.IsStableCone R n s) : F.spatialNorm n ≠ 0 :=
  F.spatialNorm_ne_zero_right_of_angle_eq_zero h

variable {F} in
/-- The total momentum of a stable cone has nonzero spatial norm. -/
theorem IsStableCone.spatialNorm_sum_ne_zero (h : F.IsStableCone R n s) :
    F.spatialNorm (F.cone R n s).sum ≠ 0 :=
  F.spatialNorm_ne_zero_left_of_angle_eq_zero h

variable {F} in
/-- A stable cone is not empty. -/
theorem IsStableCone.cone_ne_zero (h : F.IsStableCone R n s) : F.cone R n s ≠ 0 := by
  intro h0
  exact h.spatialNorm_sum_ne_zero (by rw [h0, Multiset.sum_zero, spatialNorm_zero])

/-- Stability depends only on the direction of the axis. -/
@[simp]
theorem isStableCone_smul_iff_of_pos {c : ℝ} (hc : 0 < c) :
    F.IsStableCone R (c • n) s ↔ F.IsStableCone R n s := by
  simp only [isStableCone_def, F.cone_smul_of_pos hc, F.angle_smul_right_of_pos hc]

/-- A momentum of nonzero spatial norm that is alone in the cone about its own direction is the
axis of a stable cone. -/
theorem isStableCone_of_cone_eq_singleton (hp : F.spatialNorm p ≠ 0) (h : F.cone R p s = {p}) :
    F.IsStableCone R p s := by
  rw [isStableCone_def, h, Multiset.sum_singleton, F.angle_self hp]

/-- An added zero momentum does not change which cones are stable. -/
@[simp]
theorem isStableCone_zero_cons : F.IsStableCone R n (0 ::ₘ s) ↔ F.IsStableCone R n s := by
  simp only [isStableCone_def, sum_cone_zero_cons]

/-- A collinear splitting does not change which cones are stable. -/
theorem isStableCone_smul_cons_one_sub_smul_cons {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    F.IsStableCone R n (z • p ::ₘ (1 - z) • p ::ₘ s) ↔ F.IsStableCone R n (p ::ₘ s) := by
  rw [isStableCone_def, isStableCone_def,
    isCollinearSafe_def.1 (F.isCollinearSafe_sum_cone R n) s p z hz]

/-- The **stable axes** of radius `R` of a final state: the axes of its stable cones. With every
axis `n` it contains every positive multiple of `n` (`Frame.isStableCone_smul_iff_of_pos`). -/
def stableAxes (R : ℝ) (s : Multiset V) : Set V :=
  {n | F.IsStableCone R n s}

@[simp]
theorem mem_stableAxes : n ∈ F.stableAxes R s ↔ F.IsStableCone R n s :=
  Iff.rfl

/-- **An added zero momentum does not change the set of stable axes.** -/
@[simp]
theorem stableAxes_zero_cons : F.stableAxes R (0 ::ₘ s) = F.stableAxes R s :=
  Set.ext fun _ => F.isStableCone_zero_cons

/-- **The set of stable axes is collinear safe.** -/
theorem isCollinearSafe_stableAxes (R : ℝ) : IsCollinearSafe (F.stableAxes R) :=
  isCollinearSafe_def.2 fun _ _ _ hz =>
    Set.ext fun _ => F.isStableCone_smul_cons_one_sub_smul_cons hz

/-! ### Seeded cone algorithms -/

/-- The **seeds** of a final state at threshold `E₀`: its momenta with energy at least `E₀`. -/
def seeds (E₀ : ℝ) (s : Multiset V) : Multiset V :=
  s.filter (E₀ ≤ F.energy ·)

theorem seeds_def (E₀ : ℝ) (s : Multiset V) : F.seeds E₀ s = s.filter (E₀ ≤ F.energy ·) :=
  (rfl)

@[simp]
theorem mem_seeds : p ∈ F.seeds E₀ s ↔ p ∈ s ∧ E₀ ≤ F.energy p :=
  Multiset.mem_filter

@[simp]
theorem seeds_zero (E₀ : ℝ) : F.seeds E₀ 0 = 0 :=
  Multiset.filter_zero _

/-- A momentum with energy at least the threshold is a seed. -/
@[simp]
theorem seeds_cons_of_le_energy (h : E₀ ≤ F.energy p) (s : Multiset V) :
    F.seeds E₀ (p ::ₘ s) = p ::ₘ F.seeds E₀ s :=
  Multiset.filter_cons_of_pos _ h

/-- A momentum with energy below the threshold is not a seed. -/
@[simp]
theorem seeds_cons_of_energy_lt (h : F.energy p < E₀) (s : Multiset V) :
    F.seeds E₀ (p ::ₘ s) = F.seeds E₀ s :=
  Multiset.filter_cons_of_neg _ h.not_ge

/-- A one-momentum final state with energy at least the threshold is its own set of seeds. -/
@[simp]
theorem seeds_singleton_of_le_energy (h : E₀ ≤ F.energy p) : F.seeds E₀ {p} = {p} := by
  simp [seeds_def, h]

/-- A one-momentum final state with energy below the threshold has no seeds. -/
@[simp]
theorem seeds_singleton_of_energy_lt (h : F.energy p < E₀) : F.seeds E₀ {p} = 0 := by
  simp [seeds_def, h]

@[simp]
theorem seeds_add (E₀ : ℝ) (s t : Multiset V) :
    F.seeds E₀ (s + t) = F.seeds E₀ s + F.seeds E₀ t :=
  Multiset.filter_add _ _ _

@[simp]
theorem seeds_le (E₀ : ℝ) (s : Multiset V) : F.seeds E₀ s ≤ s :=
  Multiset.filter_le _ _

/-- A final state has no seeds exactly when every momentum has energy below the threshold. -/
@[simp]
theorem seeds_eq_zero_iff : F.seeds E₀ s = 0 ↔ ∀ p ∈ s, F.energy p < E₀ := by
  simp only [seeds_def, Multiset.filter_eq_nil, not_le]

variable (R E₀ s) in
/-- The axes visited by a **seeded cone search** at threshold `E₀` in the final state `s`: every
seed is visited, and from a visited axis `n` the search moves to the total momentum of the cone of
radius `R` about `n`. -/
inductive IsSeededIterate : V → Prop
  /-- Every seed is visited. -/
  | seed {p : V} : p ∈ F.seeds E₀ s → IsSeededIterate p
  /-- From a visited axis the search moves to the total momentum of its cone. -/
  | step {n : V} : IsSeededIterate n → IsSeededIterate (F.cone R n s).sum

variable {F} in
/-- A seeded cone search visits no axis unless the final state has a seed. -/
theorem IsSeededIterate.seeds_ne_zero (h : F.IsSeededIterate R E₀ s n) : F.seeds E₀ s ≠ 0 := by
  induction h with
  | seed hp => exact fun h0 => Multiset.notMem_zero _ (h0 ▸ hp)
  | step _ ih => exact ih

variable (R E₀ s) in
/-- The axes of the stable cones that a seeded cone search at threshold `E₀` finds: the stable
axes it visits. -/
def seededStableAxes : Set V :=
  {n | F.IsSeededIterate R E₀ s n ∧ F.IsStableCone R n s}

@[simp]
theorem mem_seededStableAxes :
    n ∈ F.seededStableAxes R E₀ s ↔ F.IsSeededIterate R E₀ s n ∧ F.IsStableCone R n s :=
  Iff.rfl

theorem seededStableAxes_subset_stableAxes : F.seededStableAxes R E₀ s ⊆ F.stableAxes R s :=
  fun _ hn => hn.2

variable (R E₀ s) in
/-- The **jets of a seeded cone search** at threshold `E₀`: the contents of the stable cones of
radius `R` it finds. These are protojets, taken before any split–merge step, so two of them may
overlap. -/
def seededJets : Set (Multiset V) :=
  (F.cone R · s) '' F.seededStableAxes R E₀ s

@[simp]
theorem mem_seededJets {t : Multiset V} :
    t ∈ F.seededJets R E₀ s ↔ ∃ n, F.IsSeededIterate R E₀ s n ∧ F.IsStableCone R n s ∧
      F.cone R n s = t := by
  simp only [seededJets, Set.mem_image, mem_seededStableAxes, and_assoc]

/-- A seeded cone search finds finitely many jets: each is a submultiset of the input. -/
theorem finite_seededJets : (F.seededJets R E₀ s).Finite :=
  (Multiset.finite_toSet s.powerset).subset fun _ ⟨n, _, hn⟩ => by
    simp [← hn]

/-- A seeded cone search finds no jet in a final state without seeds. -/
theorem seededJets_eq_empty_of_seeds_eq_zero (h : F.seeds E₀ s = 0) :
    F.seededJets R E₀ s = ∅ :=
  Set.image_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun _ hn => hn.1.seeds_ne_zero h

/-- A momentum `p` of nonzero spatial norm with energy at least the threshold is found by a seeded
cone search of radius `R ≥ 0` as the single jet `{p}` of the final state `{p}`. -/
theorem seededJets_singleton (hR : 0 ≤ R) (hp : F.spatialNorm p ≠ 0) (hE₀ : E₀ ≤ F.energy p) :
    F.seededJets R E₀ {p} = {{p}} := by
  ext t
  rw [mem_seededJets, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, -, hn, rfl⟩
    exact (Multiset.le_singleton.1 (F.cone_le R n {p})).resolve_left hn.cone_ne_zero
  · rintro rfl
    have hc := F.cone_singleton_self hR hp
    exact ⟨p, .seed (by simp [hE₀]), F.isStableCone_of_cone_eq_singleton hp hc, hc⟩

/-- Splitting a momentum `p` into two fragments that both have energy below the threshold leaves
the final state `{z • p, (1 - z) • p}` with no jet found by a seeded cone search. -/
theorem seededJets_smul_cons_one_sub_smul_cons_eq_empty {z : ℝ} (hz : z * F.energy p < E₀)
    (hz' : (1 - z) * F.energy p < E₀) :
    F.seededJets R E₀ (z • p ::ₘ (1 - z) • p ::ₘ 0) = ∅ :=
  F.seededJets_eq_empty_of_seeds_eq_zero <| by simp [hz, hz']

/-- **The number of protojets of a seeded cone algorithm is not collinear safe.** For a positive
seed threshold `E₀` and a radius `R ≥ 0`, in a frame with a momentum `v` of nonzero spatial norm,
a momentum with the spatial part of `v` and energy `E₀` is found as one jet, and its two halves,
both below the threshold, give none. -/
theorem not_isCollinearSafe_ncard_seededJets (hR : 0 ≤ R) (hE₀ : 0 < E₀) {v : V}
    (hv : F.spatialNorm v ≠ 0) : ¬IsCollinearSafe fun s => (F.seededJets R E₀ s).ncard := by
  intro h
  obtain ⟨p, hpE, hpv⟩ := F.exists_energy_eq_spatialPart_eq E₀ v
  have hps : F.spatialNorm p ≠ 0 := by
    rwa [← F.spatialNorm_spatialPart, hpv, spatialNorm_spatialPart]
  have hsplit := isCollinearSafe_def.1 h 0 p (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [F.seededJets_smul_cons_one_sub_smul_cons_eq_empty (by rw [hpE]; linarith)
    (by rw [hpE]; linarith), Multiset.cons_zero, F.seededJets_singleton hR hps hpE.ge,
    Set.ncard_empty, Set.ncard_singleton] at hsplit
  exact zero_ne_one hsplit

/-- **The protojets of a seeded cone algorithm are not collinear safe**, in contrast to the set of
stable axes (`Frame.isCollinearSafe_stableAxes`): the seed threshold changes which stable cones
are found. -/
theorem not_isCollinearSafe_seededJets (hR : 0 ≤ R) (hE₀ : 0 < E₀) {v : V}
    (hv : F.spatialNorm v ≠ 0) : ¬IsCollinearSafe (F.seededJets R E₀) :=
  fun h => F.not_isCollinearSafe_ncard_seededJets hR hE₀ hv (h.map Set.ncard)

end Frame

end Jets
end QFT
end EpsilonEridani

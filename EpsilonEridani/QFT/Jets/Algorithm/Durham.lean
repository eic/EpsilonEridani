/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale

import EpsilonEridani.QFT.Jets.Frame.Recombination

/-!
# Complete Durham clustering and the three-to-two resolution scale

The Durham algorithm merges the closest pair until its distance reaches the cut or fewer than
two pseudojets remain. A constant beam distance equal to the cut implements this rule in
`ClusterHistory`. In the `E` scheme, the sum of absolute energies of the active pseudojets cannot
increase, which gives a finite cut above every pair distance encountered in a complete run.

`Frame.durhamMergeScales` records a complete history down to one pseudojet on nonempty input.
`Frame.durhamResolution` for a target of `k` jets is the maximum of the first `n - k` merge scales
for an input of `n` particles, with value zero for an empty prefix. With a positive cut and no
ties below it, clustering returns at most `k` jets exactly when the cut exceeds this maximum and
the target allows at least one jet for nonempty input.

`Frame.durhamY23` is the resolution for two jets. On a three-particle event it is the minimum pair
distance. For events with at most two particles, adding a soft momentum sends the scale to zero,
and exact collinear splitting preserves it if the split momentum has zero energy or nonzero
spatial norm.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432–438.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

/-- The Durham pair distance with constant beam distance `b`. When the cut is at most `b`,
all merges below the cut take place before any jet is completed. -/
def durhamMeasure (b : ℝ) : ClusteringMeasure V where
  pairDist := F.durhamDist Q2
  beamDist _ := b
  pairDist_comm := F.durhamDist_comm hg Q2
  pairDist_nonneg := F.durhamDist_nonneg hg hs hQ2

@[simp]
theorem durhamMeasure_pairDist (b : ℝ) :
    (F.durhamMeasure hg hs Q2 hQ2 b).pairDist = F.durhamDist Q2 :=
  (rfl)

@[simp]
theorem durhamMeasure_beamDist (b : ℝ) (a : V) :
    (F.durhamMeasure hg hs Q2 hQ2 b).beamDist a = b :=
  (rfl)

/-- A cut strictly above all pair distances that can occur during complete `E`-scheme clustering
of the event. The absolute energies allow the estimate to hold on arbitrary input momenta. -/
private def durhamFullCut (s : Multiset V) : ℝ :=
  4 * (s.map fun a => |F.energy a|).sum ^ 2 / Q2 + 1

include hg hs hQ2 in
private theorem durhamDist_lt_fullCut_of_le {a b : V} {s : Multiset V}
    (ha : |F.energy a| ≤ (s.map fun p => |F.energy p|).sum) :
    F.durhamDist Q2 a b < F.durhamFullCut Q2 s := by
  refine (F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans_lt ?_
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hQ2) (lt_add_one _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hsq
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hsq) (by norm_num)

private theorem durhamFullCut_beam {s : Multiset V} {a : V} {r J : Multiset V}
    (hc : ((a ::ₘ r).map fun p => |F.energy p|).sum ≤ (s.map fun p => |F.energy p|).sum)
    (hstep : ClusterStep (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
      (eScheme V) (↑(F.durhamFullCut Q2 s)) ⟨a ::ₘ r, J⟩ ⟨r, a ::ₘ J⟩) :
    r = 0 ∧ (r.map fun p => |F.energy p|).sum ≤ (s.map fun p => |F.energy p|).sum := by
  have hr : r = 0 := by
    by_contra hn
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hn
    obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hb
    have ha : |F.energy a| ≤ ((a ::ₘ b ::ₘ r').map fun p => |F.energy p|).sum :=
      Multiset.single_le_sum (fun x hx => by
        obtain ⟨p, _, rfl⟩ := Multiset.mem_map.1 hx
        exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _))
    have hlt := F.durhamDist_lt_fullCut_of_le hg hs Q2 hQ2 (a := a) (b := b) (ha.trans hc)
    generalize hu : (⟨a ::ₘ b ::ₘ r', J⟩ : ClusterState V) = u at hstep
    generalize hv : (⟨b ::ₘ r', a ::ₘ J⟩ : ClusterState V) = v at hstep
    cases hstep with
    | merge _ _ _ _ _ _ _ =>
      have hJ := (congrArg ClusterState.jets hu).trans (congrArg ClusterState.jets hv).symm
      have hcard := congrArg Multiset.card hJ
      simp at hcard
    | beam c r'' J' _ hpair =>
      have hP := congrArg ClusterState.pseudojets hu
      exact (not_le_of_gt hlt) (by simpa using hpair a b r' hP)
  refine ⟨hr, ?_⟩
  simp only [hr, Multiset.map_zero, Multiset.sum_zero, Multiset.map_cons, Multiset.sum_cons,
    add_zero] at hc ⊢
  exact (abs_nonneg _).trans hc

private theorem length_durham_fullHistory {s : Multiset V} {u t : ClusterState V} {l : List ℝ}
    (hc : (u.pseudojets.map fun a => |F.energy a|).sum ≤ (s.map fun a => |F.energy a|).sum)
    (h : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
      (eScheme V) (↑(F.durhamFullCut Q2 s)) u l t) (ht : t.IsTerminal) :
    l.length = u.pseudojets.card - 1 := by
  induction h with
  | refl => simp [ClusterState.isTerminal_def.1 ht]
  | merge a c r J _ _ _ _ ih =>
    have hlen := ih ((F.sum_abs_energy_eScheme_merge_cons_le a c r).trans hc) ht
    simp only [List.length_cons, Multiset.card_cons] at hlen ⊢
    omega
  | beam a r J hstep _ ih =>
    obtain ⟨rfl, hr⟩ := F.durhamFullCut_beam hg hs Q2 hQ2 hc hstep
    simpa using ih hr ht

private theorem exists_durham_fullHistory (s : Multiset V) :
    ∃ (l : List ℝ) (t : ClusterState V),
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
        (eScheme V) (↑(F.durhamFullCut Q2 s)) (.init s) l t ∧ t.IsTerminal := by
  obtain ⟨t, h, ht⟩ := exists_reflTransGen_clusterStep_isTerminal
    (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s)) (eScheme V)
    (↑(F.durhamFullCut Q2 s)) (.init s)
  obtain ⟨l, hl⟩ := exists_clusterHistory_of_reflTransGen h
  exact ⟨l, t, hl, ht⟩

/-- The merge scales of a complete Durham clustering in the `E` scheme, in chronological order.
One history is chosen in configurations where the closest pair is tied. -/
def durhamMergeScales (s : Multiset V) : List ℝ :=
  (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose

private theorem exists_clusterHistory_durhamMergeScales (s : Multiset V) :
    ∃ t, ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
      (eScheme V) (↑(F.durhamFullCut Q2 s)) (.init s) (F.durhamMergeScales hg hs Q2 hQ2 s) t ∧
      t.IsTerminal :=
  (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose_spec

/-- An input of `n` particles undergoes exactly `n - 1` merges in a complete Durham history. -/
@[simp]
theorem length_durhamMergeScales (s : Multiset V) :
    (F.durhamMergeScales hg hs Q2 hQ2 s).length = s.card - 1 := by
  obtain ⟨t, h, ht⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
  simpa only [ClusterState.init_pseudojets] using
    F.length_durham_fullHistory hg hs Q2 hQ2 (s := s) (by simp) h ht

/-- Every scale recorded in a complete Durham history is nonnegative. -/
theorem nonneg_of_mem_durhamMergeScales {s : Multiset V} {y : ℝ}
    (hy : y ∈ F.durhamMergeScales hg hs Q2 hQ2 s) : 0 ≤ y := by
  obtain ⟨t, h, _⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
  exact h.nonneg_of_mem hy

/-- If all active pair distances are at least the cut, every remaining pseudojet can be
completed by a beam step. -/
private theorem exists_durham_beam_history (b : ℝ) (P J : Multiset V)
    (hp : ∀ a c r, a ::ₘ c ::ₘ r = P → b ≤ F.durhamDist Q2 a c) :
    ∃ t, ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) ⟨P, J⟩ [] t ∧
      t.IsTerminal := by
  induction P using Multiset.induction_on generalizing J with
  | empty => exact ⟨_, .refl _, ClusterState.isTerminal_def.2 rfl⟩
  | cons a r ih =>
    obtain ⟨t, h, ht⟩ := ih (a ::ₘ J) fun c d r' hr => hp c d (a ::ₘ r') (by
      rw [← hr, Multiset.cons_swap a c, Multiset.cons_swap a d])
    exact ⟨t, .beam a r J (.beam a r J (fun _ _ => le_rfl) fun c d r' hr =>
      Or.inl (hp c d r' hr)) h, ht⟩

private theorem exists_durham_history_at_cut (b : ℝ) {u t : ClusterState V} {l : List ℝ}
    {s : Multiset V}
    (hc : (u.pseudojets.map fun a => |F.energy a|).sum ≤ (s.map fun a => |F.energy a|).sum)
    (h : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
      (eScheme V) (↑(F.durhamFullCut Q2 s)) u l t) (ht : t.IsTerminal) :
    ∃ t', ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u
      (l.takeWhile fun y => decide (y < b)) t' ∧ t'.IsTerminal := by
  induction h with
  | refl => exact ⟨_, .refl _, ht⟩
  | merge a c r J hpair _ _ _ ih =>
    by_cases hlt : F.durhamDist Q2 a c < b
    · obtain ⟨t', h', ht'⟩ := ih ((F.sum_abs_energy_eScheme_merge_cons_le a c r).trans hc) ht
      refine ⟨t', ?_, ht'⟩
      simp only [durhamMeasure_pairDist, List.takeWhile_cons, hlt, decide_true, ite_true]
      exact .merge a c r J hpair (fun _ _ => hlt.le) (WithTop.coe_lt_coe.2 hlt) h'
    · rw [durhamMeasure_pairDist, List.takeWhile_cons_of_neg (by simpa using hlt)]
      exact F.exists_durham_beam_history hg hs Q2 hQ2 b _ _
        (fun d e r' hr => (le_of_not_gt hlt).trans (hpair d e r' hr))
  | beam a r J hstep _ ih =>
    obtain ⟨rfl, hr⟩ := F.durhamFullCut_beam hg hs Q2 hQ2 hc hstep
    obtain ⟨t', h', ht'⟩ := ih hr ht
    exact ⟨t', .beam a 0 J (.beam_singleton a J) h', ht'⟩

/-- At every sufficiently large cut, with beam distance equal to the cut, the recorded scales
come from a terminal history with exactly one jet for nonempty input. -/
theorem eventually_exists_clusterHistory_durhamMergeScales (s : Multiset V) :
    ∀ᶠ b : ℝ in atTop, ∃ t : ClusterState V,
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (.init s)
        (F.durhamMergeScales hg hs Q2 hQ2 s) t ∧ t.IsTerminal ∧
      t.jets.card = min s.card 1 := by
  filter_upwards [eventually_ge_atTop (F.durhamFullCut Q2 s)] with b hb
  obtain ⟨t, h, ht⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
  obtain ⟨t', h', ht'⟩ := F.exists_durham_history_at_cut hg hs Q2 hQ2 b (by simp) h ht
  rw [List.takeWhile_eq_self_iff.2 (fun y hy =>
    decide_eq_true ((WithTop.coe_lt_coe.1 (h.lt_of_mem hy)).trans_le hb))] at h'
  have hcount := h'.length_add_card_jets ht'
  rw [F.length_durhamMergeScales hg hs Q2 hQ2] at hcount
  exact ⟨t', h', ht', by omega⟩

/-- The maximum of the first `s.card - k` scales in the chosen full Durham history,
with value zero for an empty prefix. -/
def durhamResolution (k : ℕ) (s : Multiset V) : ℝ :=
  ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).max?.getD 0

theorem durhamResolution_def (k : ℕ) (s : Multiset V) :
    F.durhamResolution hg hs Q2 hQ2 k s =
      ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).max?.getD 0 :=
  (rfl)

/-- The Durham three-to-two resolution `y₂₃`, with value zero on events of at most two
particles. -/
def durhamY23 (s : Multiset V) : ℝ :=
  F.durhamResolution hg hs Q2 hQ2 2 s

theorem durhamY23_def (s : Multiset V) :
    F.durhamY23 hg hs Q2 hQ2 s = F.durhamResolution hg hs Q2 hQ2 2 s :=
  (rfl)

/-- The first merge on an event with at least two particles occurs at the least pair distance.
The pair ranges over distinct positions, which can carry equal momenta. -/
theorem isLeast_getElem_zero_durhamMergeScales {s : Multiset V} (hs₂ : 2 ≤ s.card) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      ((F.durhamMergeScales hg hs Q2 hQ2 s)[0]'(by
        rw [F.length_durhamMergeScales hg hs Q2 hQ2]; omega)) := by
  have hfirst (y : ℝ) (hy : (F.durhamMergeScales hg hs Q2 hQ2 s)[0]? = some y) :
      IsLeast {z | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ z = F.durhamDist Q2 a b}
        y := by
    obtain ⟨t, h, _⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
    generalize F.durhamMergeScales hg hs Q2 hQ2 s = l at h hy
    generalize hu : ClusterState.init s = u at h
    have hP : u.pseudojets = s := by rw [← hu, ClusterState.init_pseudojets]
    cases h with
    | refl => simp at hy
    | merge a b r J hpair _ _ _ =>
      simp only at hP
      simp only [List.getElem?_cons_zero, Option.some.injEq, durhamMeasure_pairDist] at hy
      subst y
      refine ⟨⟨a, b, r, hP, rfl⟩, ?_⟩
      rintro y ⟨c, d, r', hcd, rfl⟩
      exact hpair c d r' (hcd.trans hP.symm)
    | beam a r J hstep _ =>
      simp only at hP
      have hr := (F.durhamFullCut_beam hg hs Q2 hQ2 (s := s)
        (by simp only [hP, le_refl]) hstep).1
      rw [← hP, hr, Multiset.card_cons, Multiset.card_zero] at hs₂
      omega
  exact hfirst _ (List.getElem?_eq_getElem _)

/-- On a three-particle event `y₂₃` is the minimum pair distance, including when several pairs
tie. -/
theorem isLeast_durhamY23_of_card_eq_three {s : Multiset V} (hs₃ : s.card = 3) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      (F.durhamY23 hg hs Q2 hQ2 s) := by
  have hi : 0 < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by simp [hs₃]
  have hy : F.durhamY23 hg hs Q2 hQ2 s = (F.durhamMergeScales hg hs Q2 hQ2 s)[0] := by
    simp [durhamY23_def, durhamResolution_def, hs₃, List.take_one, List.head?_eq_getElem?]
  rw [hy]
  exact F.isLeast_getElem_zero_durhamMergeScales hg hs Q2 hQ2 (by omega)

/-- If the event already has at most `k` particles, its resolution for `k` jets is zero. -/
@[simp]
theorem durhamResolution_eq_zero_of_card_le {s : Multiset V} {k : ℕ} (h : s.card ≤ k) :
    F.durhamResolution hg hs Q2 hQ2 k s = 0 := by
  simp [durhamResolution_def, Nat.sub_eq_zero_of_le h]

/-- Every Durham resolution is nonnegative. -/
theorem durhamResolution_nonneg (k : ℕ) (s : Multiset V) :
    0 ≤ F.durhamResolution hg hs Q2 hQ2 k s := by
  rw [durhamResolution_def]
  cases hm : ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).max? with
  | none => simp
  | some y =>
    simpa only [Option.getD_some] using F.nonneg_of_mem_durhamMergeScales hg hs Q2 hQ2
      (List.mem_of_mem_take (List.max?_mem hm))

/-- Each merge scale in the prefix for `k` jets is bounded by the resolution for `k` jets. -/
theorem le_durhamResolution_of_mem_take {s : Multiset V} {k : ℕ} {y : ℝ}
    (hy : y ∈ (F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)) :
    y ≤ F.durhamResolution hg hs Q2 hQ2 k s := by
  rw [durhamResolution_def, List.max?_eq_some_max (List.ne_nil_of_mem hy), Option.getD_some]
  exact List.le_max_of_mem hy

/-- A positive cut exceeds the resolution for `k` jets exactly when all merge scales
in the corresponding prefix lie below it. -/
theorem durhamResolution_lt_iff {s : Multiset V} {k : ℕ} {b : ℝ} (hb : 0 < b) :
    F.durhamResolution hg hs Q2 hQ2 k s < b ↔
      ∀ y ∈ (F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k), y < b := by
  refine ⟨fun h y hy => (F.le_durhamResolution_of_mem_take hg hs Q2 hQ2 hy).trans_lt h, ?_⟩
  intro hall
  rw [durhamResolution_def]
  cases hm : ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).max? with
  | none => simpa only [Option.getD_none] using hb
  | some y => simpa only [Option.getD_some] using hall y (List.max?_mem hm)

/-- On an event with fewer than three particles, `durhamY23` is zero since there is no
three-to-two merge. -/
@[simp]
theorem durhamY23_eq_zero_of_card_lt {s : Multiset V} (h : s.card < 3) :
    F.durhamY23 hg hs Q2 hQ2 s = 0 := by
  rw [durhamY23_def, F.durhamResolution_eq_zero_of_card_le hg hs Q2 hQ2 (by omega)]

/-- The Durham three-to-two scale is nonnegative. -/
theorem durhamY23_nonneg (s : Multiset V) : 0 ≤ F.durhamY23 hg hs Q2 hQ2 s := by
  rw [durhamY23_def]
  exact F.durhamResolution_nonneg hg hs Q2 hQ2 2 s

/-- Every scale in the prefix for two jets is at most `durhamY23`. -/
theorem le_durhamY23_of_mem_take {s : Multiset V} {y : ℝ}
    (hy : y ∈ (F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - 2)) :
    y ≤ F.durhamY23 hg hs Q2 hQ2 s := by
  rw [durhamY23_def]
  exact F.le_durhamResolution_of_mem_take hg hs Q2 hQ2 hy

/-- A positive cut exceeds `durhamY23` exactly when it exceeds every merge scale in
the prefix for two jets. -/
theorem durhamY23_lt_iff {s : Multiset V} {b : ℝ} (hb : 0 < b) :
    F.durhamY23 hg hs Q2 hQ2 s < b ↔
      ∀ y ∈ (F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - 2), y < b := by
  rw [durhamY23_def, F.durhamResolution_lt_iff hg hs Q2 hQ2 hb]

/-- At a positive cut without pair ties below it, a Durham run returns at most `k` jets
exactly when the cut exceeds the resolution for `k` jets and nonempty input is allowed
at least one jet. -/
theorem jetMultiplicity_durhamMeasure_le_iff {s : Multiset V} {k : ℕ} {b : ℝ} (hb : 0 < b)
    (hsep : ∀ u, Relation.ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s ≤ k ↔
      min s.card 1 ≤ k ∧ F.durhamResolution hg hs Q2 hQ2 k s < b := by
  let l := F.durhamMergeScales hg hs Q2 hQ2 s
  let p : ℝ → Bool := fun y => decide (y < b)
  obtain ⟨t, h, ht⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
  obtain ⟨t', h', ht'⟩ := F.exists_durham_history_at_cut hg hs Q2 hQ2 b (by simp) h ht
  have hcount : (l.takeWhile p).length + t'.jets.card = s.card := h'.length_add_card_jets ht'
  rw [jetMultiplicity_def, jets_eq_of_isPairTieFree hsep h'.reflTransGen ht']
  have hprefix : l.take (s.card - k) <+: l.takeWhile p ↔
      ∀ y ∈ l.take (s.card - k), y < b := by
    constructor
    · intro hpre y hy
      simpa [p] using List.mem_takeWhile_imp (hpre.subset hy)
    · intro hall
      have heq : (l.take (s.card - k)).takeWhile p = l.take (s.card - k) :=
        List.takeWhile_eq_self_iff.2 (by simpa [p] using hall)
      rw [← List.take_takeWhile] at heq
      rw [← heq]
      exact List.take_prefix _ _
  have hpre := List.takeWhile_prefix (l := l) p
  have hlen : l.length = s.card - 1 := F.length_durhamMergeScales hg hs Q2 hQ2 s
  have hle := hpre.length_le
  have heq := List.prefix_iff_eq_take.1 hpre
  rw [F.durhamResolution_lt_iff hg hs Q2 hQ2 hb, ← hprefix, heq, List.prefix_take_iff,
    and_iff_right (List.take_prefix _ _), List.length_take]
  omega

/-- At a positive cut without pair ties below it, a Durham run returns at most two jets
exactly when the cut exceeds the three-to-two resolution. -/
theorem jetMultiplicity_durhamMeasure_le_two_iff {s : Multiset V} {b : ℝ} (hb : 0 < b)
    (hsep : ∀ u, Relation.ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s ≤ 2 ↔
      F.durhamY23 hg hs Q2 hQ2 s < b := by
  have hk : min s.card 1 ≤ 2 := (min_le_right _ _).trans (by decide)
  simpa only [hk, true_and, durhamY23_def] using
    F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 (k := 2) hb hsep

/-- On adding a particle to an event with at most two particles, the resulting three-to-two
scale is bounded by the added particle's energy squared times `4 / Q²`. -/
theorem durhamY23_cons_le_four_mul_energy_sq_div {s : Multiset V} (h : s.card ≤ 2) (a : V) :
    F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s) ≤ 4 * F.energy a ^ 2 / Q2 := by
  by_cases h₂ : s.card = 2
  · have h₃ : (a ::ₘ s).card = 3 := by simp [h₂]
    have hne : s ≠ 0 := by intro hz; simp [hz] at h₂
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb
    refine ((F.isLeast_durhamY23_of_card_eq_three hg hs Q2 hQ2 h₃).2
      ⟨a, b, r, rfl, rfl⟩).trans ((F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans ?_)
    gcongr
    exact min_le_left _ _
  · rw [F.durhamY23_eq_zero_of_card_lt hg hs Q2 hQ2 (s := a ::ₘ s) (by simp; omega)]
    positivity

/-- Adding a soft momentum to a state of at most two particles sends `y₂₃` to its value
on the original state. -/
theorem tendsto_durhamY23_cons [TopologicalSpace V] [IsModuleTopology ℝ V]
    {s : Multiset V} (h : s.card ≤ 2) :
    Tendsto (fun a => F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) := by
  rw [F.durhamY23_eq_zero_of_card_lt hg hs Q2 hQ2 (by omega)]
  have he := F.continuous_energy.tendsto' 0 0 (map_zero _)
  refine squeeze_zero (fun a => F.durhamY23_nonneg hg hs Q2 hQ2 _)
    (F.durhamY23_cons_le_four_mul_energy_sq_div hg hs Q2 hQ2 h) ?_
  simpa using ((he.pow 2).const_mul 4).div_const Q2

/-- An exact collinear splitting in an event with at most two particles leaves the Durham
three-to-two scale unchanged if the split momentum has zero energy or nonzero spatial norm. -/
theorem durhamY23_smul_cons_one_sub_smul_cons {r : Multiset V} (h : r.card ≤ 1) {p : V}
    (hp : F.energy p = 0 ∨ F.spatialNorm p ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    F.durhamY23 hg hs Q2 hQ2 (z • p ::ₘ (1 - z) • p ::ₘ r) =
      F.durhamY23 hg hs Q2 hQ2 (p ::ₘ r) := by
  rw [F.durhamY23_eq_zero_of_card_lt hg hs Q2 hQ2 (s := p ::ₘ r) (by simp; omega)]
  by_cases h₁ : r.card = 1
  · have h₃ : (z • p ::ₘ (1 - z) • p ::ₘ r).card = 3 := by simp [h₁]
    have hd : F.durhamDist Q2 (z • p) ((1 - z) • p) = 0 := by
      rcases hz.1.eq_or_lt with hzero | hpos
      · simp [← hzero]
      rcases hz.2.eq_or_lt with hone | hlt
      · simp [hone]
      rcases hp with he | hsp
      · exact F.durhamDist_eq_zero_of_energy_eq_zero_left Q2 (by simp [he]) _
      · exact F.durhamDist_smul_smul_self Q2 hsp hpos (sub_pos.2 hlt)
    exact le_antisymm ((F.isLeast_durhamY23_of_card_eq_three hg hs Q2 hQ2 h₃).2
      ⟨_, _, r, rfl, hd.symm⟩) (F.durhamY23_nonneg hg hs Q2 hQ2 _)
  · exact F.durhamY23_eq_zero_of_card_lt hg hs Q2 hQ2 (by simp; omega)

end Frame

end EpsilonEridani.QFT.Jets

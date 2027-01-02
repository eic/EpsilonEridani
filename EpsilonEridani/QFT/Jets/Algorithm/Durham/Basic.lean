/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale

import EpsilonEridani.Mathematics.Data.List.TakeWhile
import EpsilonEridani.QFT.Jets.Frame.Recombination

/-!
# Complete Durham clustering and the three-to-two merge scale

The Durham algorithm merges the closest pair until its distance reaches the cut or fewer than
two pseudojets remain. A constant beam distance equal to the cut implements this rule in
`ClusterHistory`. In the `E` scheme, the sum of absolute energies of the active pseudojets cannot
increase, which gives a finite cut above every pair distance encountered in a complete run.

`Frame.durhamMergeScales` records a complete history down to one pseudojet on nonempty input.
`Frame.durhamResolution` for a target of `k` jets is the maximum of the first `n - k` merge scales
for an input of `n` particles, with value zero for an empty prefix. At a positive cut, if all
minimizing pairs below the cut recombine identically at every reachable state with more than
`k + 1` pseudojets, the run returns at most `k` jets exactly when the cut exceeds this maximum and
the target allows at least one jet for nonempty input. The resolution does not increase with the
target number of jets (`Frame.antitone_durhamResolution`).

`Frame.durhamMergeScale` records the scale of the merge from `k + 1` to `k` jets.
`Frame.durhamY23` is its specialization to the three-to-two merge. When that merge occurs, its
scale equals `Frame.durhamResolution` for two jets exactly when all earlier merge scales are at
most `y₂₃` (`Frame.durhamMergeScale_eq_durhamResolution_iff`). An earlier merge can exceed `y₂₃`
in the `E` scheme. On a three-particle event `y₂₃` equals the two-jet resolution and the minimum
pair distance. For events with at most two particles, adding a soft momentum sends the scale to
zero. Collinear invariance is treated in `Durham.CollinearSafety`.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432–438.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Relation Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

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
    have hle := hstep.le_pairDist_of_beam (by simp) le_rfl (c := a) (d := b) (r := r') rfl
    exact hlt.not_ge (WithTop.coe_le_coe.1 (by simpa only [durhamMeasure_pairDist] using hle))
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
    simp only [durhamMeasure_pairDist] at hpair ⊢
    by_cases hlt : F.durhamDist Q2 a c < b
    · obtain ⟨t', h', ht'⟩ := ih ((F.sum_abs_energy_eScheme_merge_cons_le a c r).trans hc) ht
      rw [List.takeWhile_cons_of_pos (by simpa using hlt)]
      refine ⟨t', ?_, ht'⟩
      have hmerge := ClusterHistory.merge a c r J
        (by simpa only [durhamMeasure_pairDist] using hpair)
        (fun _ _ => by simpa only [durhamMeasure_pairDist, durhamMeasure_beamDist] using hlt.le)
        (by simpa only [durhamMeasure_pairDist, WithTop.coe_lt_coe] using hlt) h'
      simpa only [durhamMeasure_pairDist] using hmerge
    · rw [List.takeWhile_cons_of_neg (by simpa using hlt)]
      apply exists_clusterHistory_nil_isTerminal_of_le_pairDist
      intro d e r' hr
      simpa only [durhamMeasure_pairDist, WithTop.coe_le_coe] using
        (le_of_not_gt hlt).trans (hpair d e r' hr)
  | beam a r J hstep _ ih =>
    obtain ⟨rfl, hr⟩ := F.durhamFullCut_beam hg hs Q2 hQ2 hc hstep
    obtain ⟨t', h', ht'⟩ := ih hr ht
    exact ⟨t', .beam a 0 J (.beam_singleton a J) h', ht'⟩

/-- At cut `b`, a terminal Durham history records the longest initial segment of the
chosen complete history with every scale strictly below `b`. -/
theorem exists_clusterHistory_takeWhile_durhamMergeScales (s : Multiset V) (b : ℝ) :
    ∃ t, ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (.init s)
      ((F.durhamMergeScales hg hs Q2 hQ2 s).takeWhile (· < b)) t ∧ t.IsTerminal := by
  obtain ⟨t, h, ht⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
  exact F.exists_durham_history_at_cut hg hs Q2 hQ2 b (by simp) h ht

/-- At every sufficiently large cut, with beam distance equal to the cut, the recorded scales
come from a terminal history with exactly one jet for nonempty input. -/
theorem eventually_exists_clusterHistory_durhamMergeScales (s : Multiset V) :
    ∀ᶠ b : ℝ in atTop, ∃ t : ClusterState V,
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (.init s)
        (F.durhamMergeScales hg hs Q2 hQ2 s) t ∧ t.IsTerminal ∧
      t.jets.card = min s.card 1 := by
  filter_upwards [eventually_ge_atTop (F.durhamFullCut Q2 s)] with b hb
  obtain ⟨_, h, _⟩ := F.exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s
  obtain ⟨t', h', ht'⟩ := F.exists_clusterHistory_takeWhile_durhamMergeScales hg hs Q2 hQ2 s b
  rw [List.takeWhile_eq_self_iff.2 (fun y hy =>
    decide_eq_true ((WithTop.coe_lt_coe.1 (h.lt_of_mem hy)).trans_le hb))] at h'
  have hcount := h'.length_add_card_jets ht'
  rw [F.length_durhamMergeScales hg hs Q2 hQ2] at hcount
  exact ⟨t', h', ht', by omega⟩

/-- A fixed scale list realized by terminal histories at arbitrarily large cuts agrees with
the chosen complete Durham scale list, provided all minimizing pairs below each such cut
give the same recombined state at every state reachable at that cut. -/
theorem durhamMergeScales_eq_of_clusterHistory {s : Multiset V} {l : List ℝ}
    (h : ∃ᶠ b : ℝ in atTop,
      (∀ u, ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
        IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) ∧
      ∃ t, ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (.init s) l t ∧
        t.IsTerminal) :
    F.durhamMergeScales hg hs Q2 hQ2 s = l := by
  obtain ⟨b, ⟨huniq, t, hl, ht⟩, ⟨u, hu, hut, _⟩⟩ :=
    (h.and_eventually (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s)).exists
  exact hu.scales_eq_of_isMinPairMergeUnique (by simp) huniq hut hl ht

/-- At sufficiently large cuts, the complete Durham history after the first merge
realizes the tail of the chosen scale list, starting from the designated pair's recombination.
The pair must be minimizing, and all tied minimizing pairs must give that same recombination. -/
theorem eventually_exists_clusterHistory_tail_durhamMergeScales_of_durhamDist_le_of_add_cons_eq
    {a b : V} {s : Multiset V}
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      F.durhamDist Q2 c d = F.durhamDist Q2 a b → (c + d) ::ₘ r = (a + b) ::ₘ s) :
    ∀ᶠ cut : ℝ in atTop,
      let l := F.durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s)
      l = F.durhamDist Q2 a b :: l.tail ∧
        ∃ t, ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut)
          (.init ((a + b) ::ₘ s)) l.tail t ∧ t.IsTerminal := by
  let l := F.durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s)
  filter_upwards [eventually_gt_atTop (F.durhamDist Q2 a b),
    F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s)]
    with cut hcut ⟨t, h, ht, _⟩
  rw [ClusterState.init_def] at h
  obtain ⟨tail, hscales, htail⟩ := h.exists_cons_of_pairDist_le_of_merge_cons_eq ht
    (by simpa only [durhamMeasure_pairDist] using hmin)
    (by simpa only [durhamMeasure_pairDist, eScheme_merge] using hmerge)
    (fun _ _ => by simpa only [durhamMeasure_pairDist, durhamMeasure_beamDist] using hcut)
    (by simpa only [durhamMeasure_pairDist, WithTop.coe_lt_coe] using hcut)
  rw [durhamMeasure_pairDist] at hscales
  have htailEq : l.tail = tail := by
    simpa only [l, List.tail_cons] using congrArg List.tail hscales
  have htail' : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut)
      (.init ((a + b) ::ₘ s)) l.tail t := by
    rw [htailEq]
    simpa only [ClusterState.init_def, eScheme_merge] using htail
  exact ⟨by rw [htailEq]; simpa only [l] using hscales, t, htail', ht⟩

/-- A minimizing pair contributes the first scale of a complete Durham history if all pairs
tied with it give the same recombined event. The remaining scales are those of that event if,
at arbitrarily large cuts, all minimizing pairs below the cut give the same recombined state
at every state reachable from that event at that cut. -/
theorem
    durhamMergeScales_cons_cons_of_durhamDist_le_of_add_cons_eq_of_frequently_isMinPairMergeUnique
    {a b : V} {s : Multiset V}
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      F.durhamDist Q2 c d = F.durhamDist Q2 a b → (c + d) ::ₘ r = (a + b) ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init ((a + b) ::ₘ s)) u →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s) =
      F.durhamDist Q2 a b :: F.durhamMergeScales hg hs Q2 hQ2 ((a + b) ::ₘ s) := by
  let l := F.durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s)
  have hevents := huniq.and_eventually
    (F.eventually_exists_clusterHistory_tail_durhamMergeScales_of_durhamDist_le_of_add_cons_eq
      hg hs Q2 hQ2 hmin hmerge)
  obtain ⟨_, _, hscales, _⟩ := hevents.exists
  have htail : F.durhamMergeScales hg hs Q2 hQ2 ((a + b) ::ₘ s) = l.tail :=
    F.durhamMergeScales_eq_of_clusterHistory hg hs Q2 hQ2
      (hevents.mono fun _ ⟨hu, _, hhist⟩ => ⟨hu, hhist⟩)
  rw [htail]
  simpa only [l] using hscales

/-- The maximum of the first `s.card - k` scales in the chosen full Durham history,
with value zero for an empty prefix. -/
def durhamResolution (k : ℕ) (s : Multiset V) : ℝ :=
  ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).max?.getD 0

theorem durhamResolution_def (k : ℕ) (s : Multiset V) :
    F.durhamResolution hg hs Q2 hQ2 k s =
      ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).max?.getD 0 :=
  (rfl)

/-- The Durham scale at the merge from `k + 1` to `k` jets, with value zero when that
merge does not occur. -/
def durhamMergeScale (k : ℕ) (s : Multiset V) : ℝ :=
  if 0 < k ∧ k < s.card then
    ((F.durhamMergeScales hg hs Q2 hQ2 s)[s.card - (k + 1)]?).getD 0
  else 0

/-- The scale is read from the complete history when the merge to `k` jets occurs. -/
theorem durhamMergeScale_def (k : ℕ) (s : Multiset V) :
    F.durhamMergeScale hg hs Q2 hQ2 k s =
      if 0 < k ∧ k < s.card then
        ((F.durhamMergeScales hg hs Q2 hQ2 s)[s.card - (k + 1)]?).getD 0
      else 0 :=
  (rfl)

/-- The complete Durham history has no merge to zero jets. -/
@[simp]
theorem durhamMergeScale_zero (s : Multiset V) :
    F.durhamMergeScale hg hs Q2 hQ2 0 s = 0 := by
  simp [durhamMergeScale_def]

/-- Recombining a minimizing pair first preserves the Durham scale for `k` jets when the
recombined event still has more than `k` pseudojets. Ties at the first merge must give that
same event. At arbitrarily large cuts, minimizing pairs below the cut must recombine identically
at reachable states of that event with more than `k + 1` pseudojets. -/
theorem
    durhamMergeScale_cons_cons_of_durhamDist_le_of_add_cons_eq_of_frequently_isMinPairMergeUnique
    {a b : V} {s : Multiset V} {k : ℕ} (hk : k ≤ s.card)
    (hmin : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d)
    (hmerge : ∀ (c d : V) (r : Multiset V), c ::ₘ d ::ₘ r = a ::ₘ b ::ₘ s →
      F.durhamDist Q2 c d = F.durhamDist Q2 a b → (c + d) ::ₘ r = (a + b) ::ₘ s)
    (huniq : ∃ᶠ cut : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut))
        (.init ((a + b) ::ₘ s)) u → k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut) u.pseudojets) :
    F.durhamMergeScale hg hs Q2 hQ2 k (a ::ₘ b ::ₘ s) =
      F.durhamMergeScale hg hs Q2 hQ2 k ((a + b) ::ₘ s) := by
  rcases k.eq_zero_or_pos with rfl | hkpos
  · simp
  have hsplit :=
    F.eventually_exists_clusterHistory_tail_durhamMergeScales_of_durhamDist_le_of_add_cons_eq
      hg hs Q2 hQ2 hmin hmerge
  have hmerged := F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 ((a + b) ::ₘ s)
  obtain ⟨cut, huniq', ⟨hscales, t, ht, hterm⟩, u, hu, hut, _⟩ :=
    (huniq.and_eventually (hsplit.and hmerged)).exists
  have hpre :
      (F.durhamMergeScales hg hs Q2 hQ2 (a ::ₘ b ::ₘ s)).tail.take (((a + b) ::ₘ s).card - k) =
      (F.durhamMergeScales hg hs Q2 hQ2 ((a + b) ::ₘ s)).take (((a + b) ::ₘ s).card - k) := by
    simpa only [ClusterState.init_pseudojets] using
      ClusterHistory.take_scales_eq_of_isMinPairMergeUnique k (by simp) huniq' ht hterm hu hut
  have hcard : k < ((a + b) ::ₘ s).card := by simp only [Multiset.card_cons]; omega
  have hcardSplit : (a ::ₘ b ::ₘ s).card = ((a + b) ::ₘ s).card + 1 := by simp
  have hindex : ((a + b) ::ₘ s).card - (k + 1) < ((a + b) ::ₘ s).card - k := by omega
  have hentry := congrArg (fun l : List ℝ => l[((a + b) ::ₘ s).card - (k + 1)]?) hpre
  simp only [List.getElem?_take_of_lt hindex] at hentry
  have hshift : ((a + b) ::ₘ s).card + 1 - (k + 1) = ((a + b) ::ₘ s).card - (k + 1) + 1 := by
    omega
  rw [durhamMergeScale_def, durhamMergeScale_def, hcardSplit,
    ite_eq_left ⟨hkpos, hcard.trans (Nat.lt_succ_self _)⟩, ite_eq_left ⟨hkpos, hcard⟩, hshift]
  rw [hscales, List.getElem?_cons_succ, hentry]

/-- If the complete history contains the merge to `k` jets, its scale is recorded at index
`s.card - (k + 1)`. -/
theorem durhamMergeScale_eq_getElem {s : Multiset V} {k : ℕ} (hk : 0 < k) (h : k < s.card) :
    F.durhamMergeScale hg hs Q2 hQ2 k s =
      (F.durhamMergeScales hg hs Q2 hQ2 s)[s.card - (k + 1)]'(by
        rw [F.length_durhamMergeScales hg hs Q2 hQ2]; omega) := by
  have hi : s.card - (k + 1) < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by
    rw [F.length_durhamMergeScales hg hs Q2 hQ2]
    omega
  simp [durhamMergeScale_def, hk, h, List.getElem?_eq_getElem hi]

/-- The Durham three-to-two merge scale `y₂₃`, with value zero on events of at most two
particles. -/
abbrev durhamY23 (s : Multiset V) : ℝ :=
  F.durhamMergeScale hg hs Q2 hQ2 2 s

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
      have hP' : a ::ₘ b ::ₘ r = s := by simpa only using hP
      simp only [List.getElem?_cons_zero, Option.some.injEq, durhamMeasure_pairDist] at hy
      subst y
      refine ⟨⟨a, b, r, hP', rfl⟩, ?_⟩
      rintro y ⟨c, d, r', hcd, rfl⟩
      simpa only [durhamMeasure_pairDist] using hpair c d r' (hcd.trans hP'.symm)
    | beam a r J hstep _ =>
      have hP' : a ::ₘ r = s := by simpa only using hP
      have hr := (F.durhamFullCut_beam hg hs Q2 hQ2 (s := s)
        (by simp only [hP', le_refl]) hstep).1
      rw [← hP', hr, Multiset.card_cons, Multiset.card_zero] at hs₂
      omega
  exact hfirst _ (List.getElem?_eq_getElem _)

/-- On an event with `k + 1` particles, the merge scale for positive `k` is the minimum pair
distance, including when several pairs tie. -/
theorem isLeast_durhamMergeScale_of_card_eq_add_one {s : Multiset V} {k : ℕ} (hk : 0 < k)
    (h : s.card = k + 1) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      (F.durhamMergeScale hg hs Q2 hQ2 k s) := by
  rw [F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk (by omega)]
  simpa only [h, Nat.sub_self] using
    F.isLeast_getElem_zero_durhamMergeScales hg hs Q2 hQ2 (by omega)

/-- On a three-particle event `y₂₃` is the minimum pair distance, including when several pairs
tie. -/
theorem isLeast_durhamY23_of_card_eq_three {s : Multiset V} (hs₃ : s.card = 3) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      (F.durhamY23 hg hs Q2 hQ2 s) :=
  F.isLeast_durhamMergeScale_of_card_eq_add_one hg hs Q2 hQ2 (by decide) hs₃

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

/-- The resolution does not increase with the target number of jets: fewer merges are needed to
reach more jets. -/
theorem antitone_durhamResolution (s : Multiset V) :
    Antitone fun k => F.durhamResolution hg hs Q2 hQ2 k s := by
  intro k k' hk
  dsimp only
  rw [F.durhamResolution_def hg hs Q2 hQ2 k']
  cases hm : ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k')).max? with
  | none => exact F.durhamResolution_nonneg hg hs Q2 hQ2 k s
  | some y =>
    exact F.le_durhamResolution_of_mem_take hg hs Q2 hQ2
      (List.take_subset_take_left _ (Nat.sub_le_sub_left hk _) (List.max?_mem hm))

/-- An event with at most `k` particles has no merge to `k` jets. -/
@[simp]
theorem durhamMergeScale_eq_zero_of_card_le {s : Multiset V} {k : ℕ} (h : s.card ≤ k) :
    F.durhamMergeScale hg hs Q2 hQ2 k s = 0 := by
  simp [durhamMergeScale_def, not_lt.2 h]

/-- Every Durham merge scale is nonnegative. -/
theorem durhamMergeScale_nonneg (k : ℕ) (s : Multiset V) :
    0 ≤ F.durhamMergeScale hg hs Q2 hQ2 k s := by
  by_cases hk : 0 < k ∧ k < s.card
  · rw [F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk.1 hk.2]
    exact F.nonneg_of_mem_durhamMergeScales hg hs Q2 hQ2 (List.getElem_mem _)
  · simp [durhamMergeScale_def, hk]

/-- The recorded scale of the merge to `k` jets is bounded by the resolution for `k` jets. -/
theorem durhamMergeScale_le_durhamResolution (k : ℕ) (s : Multiset V) :
    F.durhamMergeScale hg hs Q2 hQ2 k s ≤ F.durhamResolution hg hs Q2 hQ2 k s := by
  by_cases hk : 0 < k ∧ k < s.card
  · have hi : s.card - (k + 1) <
        ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - k)).length := by
      rw [List.length_take, F.length_durhamMergeScales hg hs Q2 hQ2]
      omega
    rw [F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk.1 hk.2, ← List.getElem_take (h := hi)]
    exact F.le_durhamResolution_of_mem_take hg hs Q2 hQ2 (List.getElem_mem hi)
  · simpa [durhamMergeScale_def, hk] using F.durhamResolution_nonneg hg hs Q2 hQ2 k s

/-- The scale of a merge to `k` jets equals the resolution for `k` jets exactly when every
earlier merge scale is at most that scale. -/
theorem durhamMergeScale_eq_durhamResolution_iff {s : Multiset V} {k : ℕ}
    (hk : 0 < k) (h : k < s.card) :
    F.durhamMergeScale hg hs Q2 hQ2 k s = F.durhamResolution hg hs Q2 hQ2 k s ↔
      ∀ y ∈ (F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - (k + 1)),
        y ≤ F.durhamMergeScale hg hs Q2 hQ2 k s := by
  let l := F.durhamMergeScales hg hs Q2 hQ2 s
  have hi : s.card - (k + 1) < l.length := by
    dsimp [l]
    rw [F.length_durhamMergeScales hg hs Q2 hQ2]
    omega
  have htake : l.take (s.card - k) =
      l.take (s.card - (k + 1)) ++ [F.durhamMergeScale hg hs Q2 hQ2 k s] := by
    rw [show s.card - k = s.card - (k + 1) + 1 by omega, List.take_succ_eq_append_getElem hi,
      F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk h]
  constructor
  · intro heq y hy
    rw [heq]
    apply F.le_durhamResolution_of_mem_take hg hs Q2 hQ2
    rw [htake]
    exact List.mem_append_left _ hy
  · intro hall
    refine le_antisymm (F.durhamMergeScale_le_durhamResolution hg hs Q2 hQ2 k s) ?_
    have hne : l.take (s.card - k) ≠ [] := by simp [htake]
    rw [durhamResolution_def, List.max?_eq_some_max hne, Option.getD_some, List.max_le_iff]
    intro y hy
    rw [htake, List.mem_append, List.mem_singleton] at hy
    exact hy.elim (hall y) Eq.le

/-- When the merge scales of an event are non-decreasing, the resolution for a positive number `k`
of jets is the scale of the merge to `k` jets. -/
theorem durhamMergeScale_eq_durhamResolution_of_sortedLE {s : Multiset V} {k : ℕ} (hk : 0 < k)
    (h : (F.durhamMergeScales hg hs Q2 hQ2 s).SortedLE) :
    F.durhamMergeScale hg hs Q2 hQ2 k s = F.durhamResolution hg hs Q2 hQ2 k s := by
  rcases le_or_gt s.card k with hcard | hcard
  · rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 hcard,
      F.durhamResolution_eq_zero_of_card_le hg hs Q2 hQ2 hcard]
  rw [F.durhamMergeScale_eq_durhamResolution_iff hg hs Q2 hQ2 hk hcard,
    F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hcard]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hy
  exact h.getElem_le_getElem_of_le (by omega)

/-- On an event with `k + 1` particles the scale and resolution for `k` jets agree. For
positive `k` they are the scale of the first merge. -/
theorem durhamMergeScale_eq_durhamResolution_of_card_eq_add_one {s : Multiset V} {k : ℕ}
    (h : s.card = k + 1) :
    F.durhamMergeScale hg hs Q2 hQ2 k s = F.durhamResolution hg hs Q2 hQ2 k s := by
  rcases k.eq_zero_or_pos with rfl | hk
  · have hl : F.durhamMergeScales hg hs Q2 hQ2 s = [] := by
      apply List.eq_nil_iff_length_eq_zero.2
      rw [F.length_durhamMergeScales hg hs Q2 hQ2]
      omega
    simp [durhamMergeScale_zero, durhamResolution_def, hl]
  · exact (F.durhamMergeScale_eq_durhamResolution_iff hg hs Q2 hQ2 hk (by omega)).2 (by simp [h])

/-- At a positive cut, if all minimizing pairs below the cut recombine identically at every state
with more than `k + 1` pseudojets reachable from the input, a Durham run returns at most `k` jets
exactly when the cut exceeds the resolution for `k` jets and nonempty input is allowed at least
one jet. Ties at larger pair distances, and ties in the last merge needed to reach `k` jets, do not
affect this. -/
theorem jetMultiplicity_durhamMeasure_le_iff {s : Multiset V} {k : ℕ} {b : ℝ} (hb : 0 < b)
    (huniq : ∀ u, Relation.ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      k + 1 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) :
    jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s ≤ k ↔
      min s.card 1 ≤ k ∧ F.durhamResolution hg hs Q2 hQ2 k s < b := by
  let l := F.durhamMergeScales hg hs Q2 hQ2 s
  let p : ℝ → Bool := fun y => decide (y < b)
  obtain ⟨t, h, ht⟩ := F.exists_clusterHistory_takeWhile_durhamMergeScales hg hs Q2 hQ2 s b
  have hcount : (l.takeWhile p).length + t.jets.card = s.card := h.length_add_card_jets ht
  rw [jetMultiplicity_le_iff_of_isMinPairMergeUnique (by simp) huniq h.reflTransGen ht]
  have hprefix : (l.take (s.card - k)).length ≤ (l.takeWhile p).length ↔
      ∀ y ∈ l.take (s.card - k), y < b := by
    simpa only [p, decide_eq_true_eq] using
      length_take_le_length_takeWhile_iff (l := l) (p := p) (n := s.card - k)
  have hlen : l.length = s.card - 1 := F.length_durhamMergeScales hg hs Q2 hQ2 s
  have hle := (List.takeWhile_prefix (l := l) p).length_le
  rw [F.durhamResolution_lt_iff hg hs Q2 hQ2 hb, ← hprefix]
  simp only [List.length_take]
  omega

/-- At a positive cut, if all minimizing pairs below the cut recombine identically at every state
with more than three pseudojets reachable from the input, a Durham run returns at most two jets
exactly when the cut exceeds the maximum of the merge scales needed to reach two jets. -/
theorem jetMultiplicity_durhamMeasure_le_two_iff {s : Multiset V} {b : ℝ} (hb : 0 < b)
    (huniq : ∀ u, Relation.ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      3 < u.pseudojets.card →
      IsMinPairMergeUnique (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u.pseudojets) :
    jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s ≤ 2 ↔
      F.durhamResolution hg hs Q2 hQ2 2 s < b := by
  have hk : min s.card 1 ≤ 2 := (min_le_right _ _).trans (by decide)
  simpa only [hk, true_and] using
    F.jetMultiplicity_durhamMeasure_le_iff hg hs Q2 hQ2 (k := 2) hb huniq

/-- On adding a particle to an event with at most `k` particles, the merge scale for `k` jets
is bounded by the added particle's energy squared times `4 / Q²`. -/
theorem durhamMergeScale_cons_le_four_mul_energy_sq_div {s : Multiset V} {k : ℕ}
    (h : s.card ≤ k) (a : V) :
    F.durhamMergeScale hg hs Q2 hQ2 k (a ::ₘ s) ≤ 4 * F.energy a ^ 2 / Q2 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [durhamMergeScale_zero]
    positivity
  by_cases hcard : s.card = k
  · have hcons : (a ::ₘ s).card = k + 1 := by simp [hcard]
    have hne : s ≠ 0 := by
      intro hz
      simp [hz] at hcard
      omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb
    refine ((F.isLeast_durhamMergeScale_of_card_eq_add_one hg hs Q2 hQ2 hk hcons).2
      ⟨a, b, r, rfl, rfl⟩).trans ((F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans ?_)
    gcongr
    exact min_le_left _ _
  · rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 (by simp; omega)]
    positivity

/-- On adding a particle to an event with at most two particles, the resulting three-to-two
scale is bounded by the added particle's energy squared times `4 / Q²`. -/
theorem durhamY23_cons_le_four_mul_energy_sq_div {s : Multiset V} (h : s.card ≤ 2) (a : V) :
    F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s) ≤ 4 * F.energy a ^ 2 / Q2 :=
  F.durhamMergeScale_cons_le_four_mul_energy_sq_div hg hs Q2 hQ2 h a

/-- Adding a soft momentum to a state of at most `k` particles sends the merge scale for `k`
jets to its value on the original state. -/
theorem tendsto_durhamMergeScale_cons [TopologicalSpace V] [IsModuleTopology ℝ V]
    {s : Multiset V} {k : ℕ} (h : s.card ≤ k) :
    Tendsto (fun a => F.durhamMergeScale hg hs Q2 hQ2 k (a ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  rw [F.durhamMergeScale_eq_zero_of_card_le hg hs Q2 hQ2 h]
  have he := F.continuous_energy.tendsto' 0 0 (map_zero _)
  refine squeeze_zero (fun a => F.durhamMergeScale_nonneg hg hs Q2 hQ2 k _)
    (F.durhamMergeScale_cons_le_four_mul_energy_sq_div hg hs Q2 hQ2 h) ?_
  simpa using ((he.pow 2).const_mul 4).div_const Q2

/-- Adding a soft momentum to a state of at most two particles sends `y₂₃` to its value
on the original state. -/
theorem tendsto_durhamY23_cons [TopologicalSpace V] [IsModuleTopology ℝ V]
    {s : Multiset V} (h : s.card ≤ 2) :
    Tendsto (fun a => F.durhamY23 hg hs Q2 hQ2 (a ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons hg hs Q2 hQ2 h

end Frame

end EpsilonEridani.QFT.Jets

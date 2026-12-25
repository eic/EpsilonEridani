/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale

/-!
# Complete Durham clustering and the three-to-two resolution scale

The Durham algorithm merges the closest pair until its distance reaches the cut or fewer than
two pseudojets remain. A constant beam distance equal to the cut implements this rule in
`ClusterHistory`. In the `E` scheme, the sum of absolute energies of the active pseudojets cannot
increase, which gives a finite cut above every pair distance encountered in a complete run.

`Frame.durhamMergeScales` records a complete history down to one pseudojet on nonempty input.
`Frame.durhamY23` is the maximum of the first `n - 2` merge scales for an input of `n` particles,
with value zero if the input has fewer than three particles. At a positive cut with no ties
below the cut, clustering gives at most two jets exactly when the cut exceeds this maximum.
On a three-particle event the scale is the minimum pair distance. For events with at most two
particles, adding a soft momentum sends the scale to zero. Exact collinear splitting preserves
the scale when the split momentum has zero energy or nonzero spatial norm.

The Durham distance follows *New clustering algorithm for multijet cross sections in
e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991), 432–438.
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

private theorem eq_zero_of_durham_beam {s : Multiset V} {a : V} {r J : Multiset V}
    (hc : ((a ::ₘ r).map fun p => |F.energy p|).sum ≤ (s.map fun p => |F.energy p|).sum)
    (hstep : ClusterStep (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
      (eScheme V) (↑(F.durhamFullCut Q2 s)) ⟨a ::ₘ r, J⟩ ⟨r, a ::ₘ J⟩) :
    r = 0 := by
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

private theorem sum_abs_energy_merge_le (a c : V) (r : Multiset V) :
    (((eScheme V).merge a c ::ₘ r).map fun p => |F.energy p|).sum ≤
      ((a ::ₘ c ::ₘ r).map fun p => |F.energy p|).sum := by
  simp only [eScheme_merge, map_add, Multiset.map_cons, Multiset.sum_cons]
  linarith [abs_add_le (F.energy a) (F.energy c)]

private theorem durham_fullHistory_spec {s : Multiset V} {u t : ClusterState V} {l : List ℝ}
    {b : ℝ} (hb : F.durhamFullCut Q2 s ≤ b) (hc : (u.pseudojets.map fun a => |F.energy a|).sum ≤
      (s.map fun a => |F.energy a|).sum)
    (h : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 (F.durhamFullCut Q2 s))
      (eScheme V) (↑(F.durhamFullCut Q2 s)) u l t) (ht : t.IsTerminal) :
    l.length = u.pseudojets.card - 1 ∧
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) u l t := by
  induction h with
  | refl => exact ⟨by simp [ClusterState.isTerminal_def.1 ht], .refl _⟩
  | merge a c r J hpair hbeam hcut _ ih =>
    obtain ⟨hlen, hh⟩ := ih ((F.sum_abs_energy_merge_le a c r).trans hc) ht
    refine ⟨?_, .merge a c r J hpair (fun d hd => (hbeam d hd).trans hb) ?_ hh⟩
    · simp only [List.length_cons, Multiset.card_cons] at hlen ⊢
      omega
    · exact hcut.trans_le (WithTop.coe_le_coe.2 hb)
  | beam a r J hstep _ ih =>
    have hr := F.eq_zero_of_durham_beam hg hs Q2 hQ2 hc hstep
    subst r
    obtain ⟨hlen, hh⟩ := ih (by
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.map_cons, Multiset.sum_cons,
        add_zero] at hc ⊢
      exact (abs_nonneg _).trans hc) ht
    exact ⟨by simpa using hlen, .beam a 0 J (.beam_singleton a J) hh⟩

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

/-- An input of `n` particles undergoes exactly `n - 1` merges in a complete Durham history. -/
@[simp]
theorem length_durhamMergeScales (s : Multiset V) :
    (F.durhamMergeScales hg hs Q2 hQ2 s).length = s.card - 1 := by
  obtain ⟨t, h, ht⟩ := (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose_spec
  simpa only [durhamMergeScales, ClusterState.init_pseudojets] using
    (F.durham_fullHistory_spec hg hs Q2 hQ2 (s := s) le_rfl (by simp) h ht).1

/-- At every sufficiently large cut, with beam distance equal to the cut, the recorded scales
come from a terminal history with exactly one jet for nonempty input. -/
theorem eventually_exists_clusterHistory_durhamMergeScales (s : Multiset V) :
    ∀ᶠ b : ℝ in atTop, ∃ t : ClusterState V,
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) (.init s)
        (F.durhamMergeScales hg hs Q2 hQ2 s) t ∧ t.IsTerminal ∧
      t.jets.card = min s.card 1 := by
  filter_upwards [eventually_ge_atTop (F.durhamFullCut Q2 s)] with b hb
  obtain ⟨t, h, ht⟩ := (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose_spec
  obtain ⟨hlen, hh⟩ := F.durham_fullHistory_spec hg hs Q2 hQ2 hb (by simp) h ht
  have hcount := hh.length_add_card_jets ht
  rw [ClusterState.init_pseudojets] at hlen
  exact ⟨t, hh, ht, by omega⟩

/-- Every scale recorded in a complete Durham history is nonnegative. -/
theorem nonneg_of_mem_durhamMergeScales {s : Multiset V} {y : ℝ}
    (hy : y ∈ F.durhamMergeScales hg hs Q2 hQ2 s) : 0 ≤ y := by
  obtain ⟨t, h, _⟩ := (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose_spec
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
    · obtain ⟨t', h', ht'⟩ := ih ((F.sum_abs_energy_merge_le a c r).trans hc) ht
      refine ⟨t', ?_, ht'⟩
      simp only [durhamMeasure_pairDist, List.takeWhile_cons, hlt, decide_true, ite_true]
      exact .merge a c r J hpair (fun _ _ => hlt.le) (WithTop.coe_lt_coe.2 hlt) h'
    · rw [durhamMeasure_pairDist, List.takeWhile_cons_of_neg (by simpa using hlt)]
      exact F.exists_durham_beam_history hg hs Q2 hQ2 b _ _
        (fun d e r' hr => (le_of_not_gt hlt).trans (hpair d e r' hr))
  | beam a r J hstep _ ih =>
    have hr := F.eq_zero_of_durham_beam hg hs Q2 hQ2 hc hstep
    subst r
    obtain ⟨t', h', ht'⟩ := ih (by
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.map_cons, Multiset.sum_cons,
        add_zero] at hc ⊢
      exact (abs_nonneg _).trans hc) ht
    exact ⟨t', .beam a 0 J (.beam_singleton a J) h', ht'⟩

/-- The cut threshold for at most two jets along the chosen complete Durham history.
It is the largest of the first `s.card - 2` merge scales, with value zero for an empty prefix. -/
def durhamY23 (s : Multiset V) : ℝ :=
  ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - 2)).max?.getD 0

/-- The first merge on an event with at least two particles occurs at the least pair distance.
The pair ranges over distinct positions, which can carry equal momenta. -/
theorem isLeast_head_durhamMergeScales {s : Multiset V} (hs₂ : 2 ≤ s.card) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      ((F.durhamMergeScales hg hs Q2 hQ2 s)[0]'(by
        rw [F.length_durhamMergeScales hg hs Q2 hQ2]; omega)) := by
  have hlen := F.length_durhamMergeScales hg hs Q2 hQ2 s
  have hi : 0 < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by omega
  rw [← Option.getD_some (a := (F.durhamMergeScales hg hs Q2 hQ2 s)[0]'hi) (b := 0),
    ← List.getElem?_eq_getElem hi]
  obtain ⟨t, h, _⟩ := (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose_spec
  change ClusterHistory _ _ _ (.init s) (F.durhamMergeScales hg hs Q2 hQ2 s) t at h
  generalize F.durhamMergeScales hg hs Q2 hQ2 s = l at h hlen ⊢
  generalize hu : ClusterState.init s = u at h
  have hP : u.pseudojets = s := by rw [← hu, ClusterState.init_pseudojets]
  cases h with
  | refl => simp only [List.length_nil] at hlen; omega
  | merge a b r J hpair _ _ _ =>
    change a ::ₘ b ::ₘ r = s at hP
    simp only [List.getElem?_cons_zero, Option.getD_some, durhamMeasure_pairDist]
    refine ⟨⟨a, b, r, hP, rfl⟩, ?_⟩
    rintro y ⟨c, d, r', hcd, rfl⟩
    exact hpair c d r' (hcd.trans hP.symm)
  | beam a r J hstep _ =>
    change a ::ₘ r = s at hP
    have hr := F.eq_zero_of_durham_beam hg hs Q2 hQ2 (s := s)
      (by simp only [hP, le_refl]) hstep
    rw [← hP, hr, Multiset.card_cons, Multiset.card_zero] at hs₂
    omega

/-- On a three-particle event `y₂₃` is the minimum pair distance, including when several pairs
tie. -/
theorem isLeast_durhamY23_of_card_eq_three {s : Multiset V} (hs₃ : s.card = 3) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      (F.durhamY23 hg hs Q2 hQ2 s) := by
  have hi : 0 < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by simp [hs₃]
  have hy : F.durhamY23 hg hs Q2 hQ2 s = (F.durhamMergeScales hg hs Q2 hQ2 s)[0] := by
    simp [durhamY23, hs₃, List.take_one, List.head?_eq_getElem?]
  rw [hy]
  exact F.isLeast_head_durhamMergeScales hg hs Q2 hQ2 (by omega)

/-- An event with fewer than three particles has no three-to-two merge. -/
@[simp]
theorem durhamY23_eq_zero_of_card_lt {s : Multiset V} (h : s.card < 3) :
    F.durhamY23 hg hs Q2 hQ2 s = 0 := by
  rw [durhamY23, show s.card - 2 = 0 by omega]
  rfl

/-- The Durham three-to-two scale is nonnegative. -/
theorem durhamY23_nonneg (s : Multiset V) : 0 ≤ F.durhamY23 hg hs Q2 hQ2 s := by
  unfold durhamY23
  cases hm : ((F.durhamMergeScales hg hs Q2 hQ2 s).take (s.card - 2)).max? with
  | none => exact le_rfl
  | some y =>
    exact F.nonneg_of_mem_durhamMergeScales hg hs Q2 hQ2
      (List.mem_of_mem_take (List.max?_mem hm))

/-- At a positive cut, a Durham run without ties below the cut returns at most two jets
exactly when the cut exceeds the three-to-two resolution scale. -/
theorem jetMultiplicity_durhamMeasure_le_two_iff {s : Multiset V} {b : ℝ} (hb : 0 < b)
    (hsep : ∀ u, Relation.ReflTransGen
        (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)) (.init s) u →
      IsPairTieFree (F.durhamMeasure hg hs Q2 hQ2 b) (↑b) u.pseudojets) :
    jetMultiplicity (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b) s ≤ 2 ↔
      F.durhamY23 hg hs Q2 hQ2 s < b := by
  let l := F.durhamMergeScales hg hs Q2 hQ2 s
  let p : ℝ → Bool := fun y => decide (y < b)
  obtain ⟨t, h, ht⟩ := (F.exists_durham_fullHistory hg hs Q2 hQ2 s).choose_spec
  change ClusterHistory _ _ _ (.init s) l t at h
  obtain ⟨t', h', ht'⟩ := F.exists_durham_history_at_cut hg hs Q2 hQ2 b (by simp) h ht
  have hcount := h'.length_add_card_jets ht'
  change (l.takeWhile p).length + t'.jets.card = s.card at hcount
  rw [jetMultiplicity_def, jets_eq_of_isPairTieFree hsep h'.reflTransGen ht']
  have hprefix : l.take (s.card - 2) <+: l.takeWhile p ↔
      ∀ y ∈ l.take (s.card - 2), y < b := by
    constructor
    · intro hpre y hy
      simpa [p] using List.mem_takeWhile_imp (hpre.subset hy)
    · intro hall
      have heq : (l.take (s.card - 2)).takeWhile p = l.take (s.card - 2) :=
        List.takeWhile_eq_self_iff.2 (by simpa [p] using hall)
      rw [← List.take_takeWhile] at heq
      rw [← heq]
      exact List.take_prefix _ _
  have hlength : (l.take (s.card - 2)).length = s.card - 2 := by
    simp only [l, List.length_take, F.length_durhamMergeScales hg hs Q2 hQ2]
    omega
  have hmax : F.durhamY23 hg hs Q2 hQ2 s < b ↔
      ∀ y ∈ l.take (s.card - 2), y < b := by
    change ((l.take (s.card - 2)).max?).getD 0 < b ↔ _
    cases hm : (l.take (s.card - 2)).max? with
    | none => simp [List.max?_eq_none_iff.1 hm, hb]
    | some y =>
      obtain ⟨hy, hle⟩ := List.max?_eq_some_iff.1 hm
      exact ⟨fun h z hz => (hle z hz).trans_lt h, fun h => h y hy⟩
  have heq := List.prefix_iff_eq_take.1 (List.takeWhile_prefix (l := l) p)
  rw [hmax, ← hprefix, heq, List.prefix_take_iff, and_iff_right (List.take_prefix _ _), hlength]
  omega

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

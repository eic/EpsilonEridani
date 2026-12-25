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
`Frame.durhamY23` reads the three-to-two merge from that history, with value zero if the input
has fewer than three particles. The scale is indexed by the order of clustering, since the
sequence of Durham distances need not be increasing. On a three-particle event the scale is
the minimum pair distance. For events with at most two particles, adding a soft momentum
sends the scale to zero. Exact collinear splitting preserves the scale when the split
momentum has zero energy or nonzero spatial norm.

The Durham distance and resolution-scale convention follow *New clustering algorithm for
multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991), 432–438.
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
    have hab : |F.energy ((eScheme V).merge a c)| ≤ |F.energy a| + |F.energy c| := by
      rw [eScheme_merge, map_add]
      exact abs_add_le _ _
    have hbudget : (((eScheme V).merge a c ::ₘ r).map fun p => |F.energy p|).sum ≤
        (s.map fun p => |F.energy p|).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons] at hc ⊢
      linarith
    obtain ⟨hlen, hh⟩ := ih hbudget ht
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

/-- The Durham resolution scale of the three-to-two merge, set to zero on events for which
that merge does not occur. -/
def durhamY23 (s : Multiset V) : ℝ :=
  if 3 ≤ s.card then ((F.durhamMergeScales hg hs Q2 hQ2 s)[s.card - 3]?).getD 0 else 0

/-- On events with at least three particles, `y₂₃` is the recorded scale at index `n - 3`. -/
theorem durhamY23_eq_getElem {s : Multiset V} (h : 3 ≤ s.card) :
    F.durhamY23 hg hs Q2 hQ2 s =
      (F.durhamMergeScales hg hs Q2 hQ2 s)[s.card - 3]'(by
        rw [F.length_durhamMergeScales hg hs Q2 hQ2]; omega) := by
  have hi : s.card - 3 < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by
    rw [F.length_durhamMergeScales hg hs Q2 hQ2]
    omega
  simp [durhamY23, h, List.getElem?_eq_getElem hi]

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
  rw [F.durhamY23_eq_getElem hg hs Q2 hQ2 (by omega)]
  simpa only [hs₃, Nat.sub_self] using F.isLeast_head_durhamMergeScales hg hs Q2 hQ2 (by omega)

/-- An event with fewer than three particles has no three-to-two merge. -/
@[simp]
theorem durhamY23_eq_zero_of_card_lt {s : Multiset V} (h : s.card < 3) :
    F.durhamY23 hg hs Q2 hQ2 s = 0 := by
  simp [durhamY23, not_le.2 h]

/-- The Durham three-to-two scale is nonnegative. -/
theorem durhamY23_nonneg (s : Multiset V) : 0 ≤ F.durhamY23 hg hs Q2 hQ2 s := by
  by_cases h : 3 ≤ s.card
  · rw [F.durhamY23_eq_getElem hg hs Q2 hQ2 h]
    exact F.nonneg_of_mem_durhamMergeScales hg hs Q2 hQ2 (List.getElem_mem _)
  · simp [F.durhamY23_eq_zero_of_card_lt hg hs Q2 hQ2 (not_le.1 h)]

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

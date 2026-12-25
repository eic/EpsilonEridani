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
the minimum pair distance. This yields the soft and collinear limits from the two-particle
final state used at leading order.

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
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {Q2 : ℝ} (hQ2 : 0 ≤ Q2)

/-- The Durham pair distance with constant beam distance `b`. When the cut is at most `b`,
all merges below the cut take place before any jet is completed. -/
def durhamMeasure (b : ℝ) : ClusteringMeasure V where
  pairDist := F.durhamDist Q2
  beamDist _ := b
  pairDist_comm := F.durhamDist_comm hg Q2
  pairDist_nonneg := F.durhamDist_nonneg hg hs hQ2

@[simp]
theorem durhamMeasure_pairDist (b : ℝ) :
    (F.durhamMeasure hg hs hQ2 b).pairDist = F.durhamDist Q2 :=
  (rfl)

@[simp]
theorem durhamMeasure_beamDist (b : ℝ) (a : V) :
    (F.durhamMeasure hg hs hQ2 b).beamDist a = b :=
  (rfl)

/-- A cut strictly above all pair distances that can occur during complete `E`-scheme clustering
of the event. The absolute energies allow the estimate to hold on arbitrary input momenta. -/
private def durhamFullCut (s : Multiset V) : ℝ :=
  4 * (s.map fun a => |F.energy a|).sum ^ 2 / Q2 + 1

include hg hs hQ2 in
private theorem durhamDist_lt_fullCut_of_le {a b : V} {s : Multiset V}
    (ha : |F.energy a| ≤ (s.map fun p => |F.energy p|).sum) :
    F.durhamDist Q2 a b < F.durhamFullCut (Q2 := Q2) s := by
  refine (F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans_lt ?_
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hQ2) (lt_add_one _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hsq
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hsq) (by norm_num)

private theorem abs_energy_le_sum (s : Multiset V) {a : V} (ha : a ∈ s) :
    |F.energy a| ≤ (s.map fun p => |F.energy p|).sum := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hr : 0 ≤ (r.map fun p => |F.energy p|).sum :=
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.1 hx
      exact abs_nonneg _
  simpa using le_add_of_nonneg_right (a := |F.energy a|) hr

private theorem eq_zero_of_durham_beam {s : Multiset V} {a : V} {r J : Multiset V}
    (hc : ((a ::ₘ r).map fun p => |F.energy p|).sum ≤ (s.map fun p => |F.energy p|).sum)
    (hstep : ClusterStep (F.durhamMeasure hg hs hQ2 (F.durhamFullCut (Q2 := Q2) s))
      (eScheme V) (↑(F.durhamFullCut (Q2 := Q2) s)) ⟨a ::ₘ r, J⟩ ⟨r, a ::ₘ J⟩) :
    r = 0 := by
  by_contra hn
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hn
  obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hb
  have hlt := F.durhamDist_lt_fullCut_of_le hg hs hQ2 (a := a) (b := b)
    ((F.abs_energy_le_sum _ (Multiset.mem_cons_self _ _)).trans hc)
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

private theorem length_eq_card_sub_one_of_durham {s : Multiset V} {u t : ClusterState V}
    {l : List ℝ} (hc : (u.pseudojets.map fun a => |F.energy a|).sum ≤
      (s.map fun a => |F.energy a|).sum)
    (h : ClusterHistory (F.durhamMeasure hg hs hQ2 (F.durhamFullCut (Q2 := Q2) s))
      (eScheme V) (↑(F.durhamFullCut (Q2 := Q2) s)) u l t) (ht : t.IsTerminal) :
    l.length = u.pseudojets.card - 1 := by
  induction h with
  | refl => simp [ClusterState.isTerminal_def.1 ht]
  | merge a b r J _ _ _ _ ih =>
    have hab : |F.energy ((eScheme V).merge a b)| ≤ |F.energy a| + |F.energy b| := by
      rw [eScheme_merge, map_add]
      exact abs_add_le _ _
    have hbudget : (((eScheme V).merge a b ::ₘ r).map fun p => |F.energy p|).sum ≤
        (s.map fun p => |F.energy p|).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons] at hc ⊢
      linarith
    have hlen := ih hbudget ht
    simp only [List.length_cons, Multiset.card_cons] at hlen ⊢
    omega
  | beam a r J hstep _ ih =>
    have hr := F.eq_zero_of_durham_beam hg hs hQ2 hc hstep
    subst r
    have hlen := ih (by
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.map_cons, Multiset.sum_cons,
        add_zero] at hc ⊢
      exact (abs_nonneg _).trans hc) ht
    simpa using hlen

private theorem exists_durham_fullHistory (s : Multiset V) :
    ∃ (l : List ℝ) (t : ClusterState V),
      ClusterHistory (F.durhamMeasure hg hs hQ2 (F.durhamFullCut (Q2 := Q2) s))
        (eScheme V) (↑(F.durhamFullCut (Q2 := Q2) s)) (.init s) l t ∧ t.IsTerminal := by
  obtain ⟨t, h, ht⟩ := exists_reflTransGen_clusterStep_isTerminal
    (F.durhamMeasure hg hs hQ2 (F.durhamFullCut (Q2 := Q2) s)) (eScheme V)
    (↑(F.durhamFullCut (Q2 := Q2) s)) (.init s)
  obtain ⟨l, hl⟩ := exists_clusterHistory_of_reflTransGen h
  exact ⟨l, t, hl, ht⟩

/-- The merge scales of a complete Durham clustering in the `E` scheme, in chronological order.
One history is chosen in configurations where the closest pair is tied. -/
def durhamMergeScales (s : Multiset V) : List ℝ :=
  (F.exists_durham_fullHistory hg hs hQ2 s).choose

/-- An input of `n` particles undergoes exactly `n - 1` merges in a complete Durham history. -/
@[simp]
theorem length_durhamMergeScales (s : Multiset V) :
    (F.durhamMergeScales hg hs hQ2 s).length = s.card - 1 := by
  obtain ⟨t, h, ht⟩ := (F.exists_durham_fullHistory hg hs hQ2 s).choose_spec
  simpa only [durhamMergeScales, ClusterState.init_pseudojets] using
    F.length_eq_card_sub_one_of_durham hg hs hQ2 (s := s) (by simp) h ht

/-- The recorded scales come from a terminal history with the beam distance equal to the cut
and with exactly one jet for nonempty input. -/
theorem exists_clusterHistory_durhamMergeScales (s : Multiset V) :
    ∃ (b : ℝ) (t : ClusterState V), ClusterHistory (F.durhamMeasure hg hs hQ2 b)
        (eScheme V) (↑b) (.init s) (F.durhamMergeScales hg hs hQ2 s) t ∧ t.IsTerminal ∧
      t.jets.card = min s.card 1 := by
  obtain ⟨t, h, ht⟩ := (F.exists_durham_fullHistory hg hs hQ2 s).choose_spec
  refine ⟨F.durhamFullCut (Q2 := Q2) s, t, ?_, ht, ?_⟩
  · simpa only [durhamMergeScales] using h
  · have hcount := h.length_add_card_jets ht
    have hlen := F.length_durhamMergeScales hg hs hQ2 s
    rw [durhamMergeScales] at hlen
    omega

/-- Every scale recorded in a complete Durham history is nonnegative. -/
theorem nonneg_of_mem_durhamMergeScales {s : Multiset V} {y : ℝ}
    (hy : y ∈ F.durhamMergeScales hg hs hQ2 s) : 0 ≤ y := by
  obtain ⟨_, _, h, _, _⟩ := F.exists_clusterHistory_durhamMergeScales hg hs hQ2 s
  exact h.nonneg_of_mem hy

/-- The Durham resolution scale of the three-to-two merge, set to zero on events for which
that merge does not occur. -/
def durhamY23 (s : Multiset V) : ℝ :=
  if 3 ≤ s.card then ((F.durhamMergeScales hg hs hQ2 s)[s.card - 3]?).getD 0 else 0

/-- On events with at least three particles, `y₂₃` is the recorded scale at index `n - 3`. -/
theorem durhamY23_eq_getElem {s : Multiset V} (h : 3 ≤ s.card) :
    F.durhamY23 hg hs hQ2 s =
      (F.durhamMergeScales hg hs hQ2 s)[s.card - 3]'(by
        rw [F.length_durhamMergeScales hg hs hQ2]; omega) := by
  have hi : s.card - 3 < (F.durhamMergeScales hg hs hQ2 s).length := by
    rw [F.length_durhamMergeScales hg hs hQ2]
    omega
  simp [durhamY23, h, List.getElem?_eq_getElem hi]

/-- On a three-particle event `y₂₃` is the minimum pair distance, including when several pairs
tie. The pair ranges over distinct positions, which can carry equal momenta. -/
theorem isLeast_durhamY23_of_card_eq_three {s : Multiset V} (hs₃ : s.card = 3) :
    IsLeast {y | ∃ (a b : V) (r : Multiset V), a ::ₘ b ::ₘ r = s ∧ y = F.durhamDist Q2 a b}
      (F.durhamY23 hg hs hQ2 s) := by
  have hy : F.durhamY23 hg hs hQ2 s = ((F.durhamMergeScales hg hs hQ2 s)[0]?).getD 0 := by
    simp [durhamY23, hs₃]
  obtain ⟨t, h, _⟩ := (F.exists_durham_fullHistory hg hs hQ2 s).choose_spec
  rw [durhamMergeScales] at hy
  generalize hl : (F.exists_durham_fullHistory hg hs hQ2 s).choose = l at h hy
  generalize hu : ClusterState.init s = u at h
  have hP : u.pseudojets = s := by rw [← hu, ClusterState.init_pseudojets]
  cases h with
  | refl =>
    have hlen := F.length_durhamMergeScales hg hs hQ2 s
    rw [durhamMergeScales, hl, hs₃] at hlen
    simp at hlen
  | merge a b r J hpair _ _ _ =>
    rw [List.getElem?_cons_zero, Option.getD_some, durhamMeasure_pairDist] at hy
    refine ⟨⟨a, b, r, hP, hy⟩, ?_⟩
    rintro y ⟨c, d, r', hcd, rfl⟩
    rw [hy]
    simpa using hpair c d r' (hcd.trans hP.symm)
  | beam a r J hstep _ =>
    have hr := F.eq_zero_of_durham_beam hg hs hQ2 (s := s)
      (by rw [← hP]) hstep
    rw [← hP, hr] at hs₃
    simp at hs₃

/-- An event with fewer than three particles has no three-to-two merge. -/
@[simp]
theorem durhamY23_eq_zero_of_card_lt {s : Multiset V} (h : s.card < 3) :
    F.durhamY23 hg hs hQ2 s = 0 := by
  simp [durhamY23, not_le.2 h]

/-- The Durham three-to-two scale is nonnegative. -/
theorem durhamY23_nonneg (s : Multiset V) : 0 ≤ F.durhamY23 hg hs hQ2 s := by
  by_cases h : 3 ≤ s.card
  · rw [F.durhamY23_eq_getElem hg hs hQ2 h]
    exact F.nonneg_of_mem_durhamMergeScales hg hs hQ2 (List.getElem_mem _)
  · simp [F.durhamY23_eq_zero_of_card_lt hg hs hQ2 (not_le.1 h)]

/-- On adding a particle to an event with at most two particles, the resulting three-to-two
scale is bounded by the added particle's energy squared times `4 / Q²`. -/
theorem durhamY23_cons_le {s : Multiset V} (h : s.card ≤ 2) (a : V) :
    F.durhamY23 hg hs hQ2 (a ::ₘ s) ≤ 4 * F.energy a ^ 2 / Q2 := by
  by_cases h₂ : s.card = 2
  · have h₃ : (a ::ₘ s).card = 3 := by simp [h₂]
    have hne : s ≠ 0 := by intro hz; simp [hz] at h₂
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb
    refine ((F.isLeast_durhamY23_of_card_eq_three hg hs hQ2 h₃).2
      ⟨a, b, r, rfl, rfl⟩).trans ((F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans ?_)
    gcongr
    exact min_le_left _ _
  · rw [F.durhamY23_eq_zero_of_card_lt hg hs hQ2 (s := a ::ₘ s) (by simp; omega)]
    positivity

/-- Adding a soft momentum to a state of at most two particles sends `y₂₃` to its value
on the original state. -/
theorem tendsto_durhamY23_cons [TopologicalSpace V] [IsModuleTopology ℝ V]
    {s : Multiset V} (h : s.card ≤ 2) :
    Tendsto (fun a => F.durhamY23 hg hs hQ2 (a ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs hQ2 s)) := by
  rw [F.durhamY23_eq_zero_of_card_lt hg hs hQ2 (by omega)]
  have he := F.continuous_energy.tendsto' 0 0 (map_zero _)
  refine squeeze_zero (fun a => F.durhamY23_nonneg hg hs hQ2 _) (F.durhamY23_cons_le hg hs hQ2 h) ?_
  simpa using ((he.pow 2).const_mul 4).div_const Q2

/-- A collinear splitting of a massless particle in an event with at most two particles
leaves the Durham three-to-two scale unchanged. -/
theorem durhamY23_smul_cons_one_sub_smul_cons {r : Multiset V} (h : r.card ≤ 1) {p : V}
    (hp : g p p = 0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    F.durhamY23 hg hs hQ2 (z • p ::ₘ (1 - z) • p ::ₘ r) =
      F.durhamY23 hg hs hQ2 (p ::ₘ r) := by
  rw [F.durhamY23_eq_zero_of_card_lt hg hs hQ2 (s := p ::ₘ r) (by simp; omega)]
  by_cases h₁ : r.card = 1
  · have h₃ : (z • p ::ₘ (1 - z) • p ::ₘ r).card = 3 := by simp [h₁]
    have hd : F.durhamDist Q2 (z • p) ((1 - z) • p) = 0 := by
      rcases hz.1.eq_or_lt with hzero | hpos
      · simp [← hzero]
      rcases hz.2.eq_or_lt with hone | hlt
      · simp [hone]
      by_cases he : F.energy p = 0
      · exact F.durhamDist_eq_zero_of_energy_eq_zero_left Q2 (by simp [he]) _
      · exact F.durhamDist_smul_smul_self Q2
          (by rw [F.spatialNorm_eq_abs_energy_of_massless hg hp]; exact abs_ne_zero.2 he)
          hpos (sub_pos.2 hlt)
    exact le_antisymm ((F.isLeast_durhamY23_of_card_eq_three hg hs hQ2 h₃).2
      ⟨_, _, r, rfl, hd.symm⟩) (F.durhamY23_nonneg hg hs hQ2 _)
  · exact F.durhamY23_eq_zero_of_card_lt hg hs hQ2 (by simp; omega)

end Frame

end EpsilonEridani.QFT.Jets

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Clustering

/-!
# The jet multiplicity is not a continuous function of the input

Infrared and collinear safety are limit conditions, not continuity, so they do not make an
observable continuous in the input momenta. The jet multiplicity of a sequential-recombination
algorithm is not continuous: it can jump where two pair distances are tied, because the tie decides
which pair is merged first.

The witness is the tie `reflTransGen_clusterStep_absSub_tie`, the final state `{0, 1, 2}` under the
measure `ClusteringMeasure.absSub 10` with pair distance `|a - b|`, the `E` scheme and the cut
`3 / 2`, moved off the tie: the input `{0, 1 + ε, 2}` has the pair distances `1 + ε`, `1 - ε`
and `2`. For `0 < |ε| < 1 / 2` no pair distance below the cut is tied at any state a clustering
passes through, and `jets_eq_of_isPairTieFree` computes the jets from any one history.

* For `0 < ε < 1 / 2` the pair `1 + ε`, `2` is the closest and is merged into `3 + ε`, which is
  farther than the cut from `0`; the jets are `0` and `3 + ε` (`jets_absSub_tie_of_pos`).
* For `-1 / 2 < ε < 0` the pair `0`, `1 + ε` is the closest and is merged into `1 + ε`, which is
  then merged with `2`; the single jet is `3 + ε` (`jets_absSub_tie_of_neg`).

The jet multiplicity therefore tends to `2` from the right of `ε = 0` and to `1` from the left
(`tendsto_jetMultiplicity_absSub_tie_nhdsGT`, `tendsto_jetMultiplicity_absSub_tie_nhdsLT`), and is
not continuous at the tie (`not_continuousAt_jetMultiplicity_absSub_tie`), whichever terminal state
the choice in `jets` makes there. The jet momenta jump with it: the momentum `3 + ε` of the hardest
jet is continuous, but a jet of momentum `0` appears on one side only.

## References

* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.1 and §3.1.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Filter Relation Topology

variable {ε : ℝ}

/-- The pair distances `|0 - (1 + ε)| = 1 + ε` and `|1 + ε - 2| = 1 - ε` of `{0, 1 + ε, 2}` for
`|ε| < 1 / 2`. -/
private theorem abs_sub_absSub_tie (hε : |ε| < 1 / 2) :
    |0 - (1 + ε)| = 1 + ε ∧ |1 + ε - 2| = 1 - ε := by
  rw [abs_lt] at hε
  exact ⟨by rw [abs_of_neg (by linarith)]; ring, by rw [abs_of_neg (by linarith)]; ring⟩

/-- The final state `{0, 1 + ε, 2}`, the tie `{0, 1, 2}` moved by `ε`, has no repeated momentum
for `|ε| < 1 / 2`. -/
private theorem nodup_absSub_tie (hε : |ε| < 1 / 2) :
    (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0 : Multiset ℝ).Nodup := by
  rw [abs_lt] at hε
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.cons_zero,
    Multiset.nodup_singleton, and_true]
  exact ⟨by rintro (h | h) <;> linarith, fun h => by linarith⟩

/-- The pairs at distinct positions of `{0, 1 + ε, 2}` for `|ε| < 1 / 2`: `0` with `1 + ε` at pair
distance `1 + ε`, `1 + ε` with `2` at pair distance `1 - ε`, and `0` with `2` at pair distance
`2`. -/
private theorem pair_of_cons_cons_eq_absSub_tie (hε : |ε| < 1 / 2) {c d : ℝ} {r : Multiset ℝ}
    (h : c ::ₘ d ::ₘ r = 0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) :
    (s(c, d) = s(0, 1 + ε) ∧ |c - d| = 1 + ε) ∨ (s(c, d) = s(1 + ε, 2) ∧ |c - d| = 1 - ε) ∨
      (s(c, d) = s(0, 2) ∧ |c - d| = 2) := by
  have hX := nodup_absSub_tie hε
  have hc : c ∈ (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0 : Multiset ℝ) := h ▸ by simp
  have hd : d ∈ (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0 : Multiset ℝ) := h ▸ by simp
  rw [← h] at hX
  have hne := Multiset.ne_of_nodup_cons_cons hX
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc hd
  obtain ⟨h₁, h₃⟩ := abs_sub_absSub_tie hε
  have h₂ : |1 + ε - 0| = 1 + ε := by rw [abs_sub_comm, h₁]
  have h₄ : |2 - (1 + ε)| = 1 - ε := by rw [abs_sub_comm, h₃]
  have h₅ : |(0 : ℝ) - 2| = 2 := by norm_num
  have h₆ : |(2 : ℝ) - 0| = 2 := by norm_num
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact .inl ⟨rfl, h₁⟩
    | exact .inl ⟨Sym2.eq_swap, h₂⟩
    | exact .inr (.inl ⟨rfl, h₃⟩)
    | exact .inr (.inl ⟨Sym2.eq_swap, h₄⟩)
    | exact .inr (.inr ⟨rfl, h₅⟩)
    | exact .inr (.inr ⟨Sym2.eq_swap, h₆⟩)

/-- A pair distance below the cut `3 / 2` is not tied with the beam distance `10`. -/
private theorem absSub_pairDist_ne_beamDist {a b : ℝ}
    (h : ((ClusteringMeasure.absSub 10).pairDist a b : WithTop ℝ) < ((3 / 2 : ℝ) : WithTop ℝ))
    (c : ℝ) :
    (ClusteringMeasure.absSub 10).pairDist a b ≠ (ClusteringMeasure.absSub 10).beamDist c := by
  have := WithTop.coe_lt_coe.1 h
  rw [ClusteringMeasure.absSub_beamDist]
  exact ne_of_lt (by linarith)

/-- A pair `a`, `b` at the smallest pair distance `|a - b| < 3 / 2` is merged into `c = a + b`. -/
private theorem clusterStep_absSub_tie_merge {a b c : ℝ} {rest : Multiset ℝ}
    (hpair : ∀ (c d : ℝ) (rest' : Multiset ℝ), c ::ₘ d ::ₘ rest' = a ::ₘ b ::ₘ rest →
      |a - b| ≤ |c - d|)
    (hcut : |a - b| < 3 / 2) (hc : a + b = c) :
    ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨a ::ₘ b ::ₘ rest, 0⟩ ⟨c ::ₘ rest, 0⟩ := by
  rw [← hc, ← eScheme_merge]
  refine .merge a b rest 0 (fun c d r h => ?_) (fun _ _ => ?_) ?_ <;>
    simp only [ClusteringMeasure.absSub_pairDist, ClusteringMeasure.absSub_beamDist]
  · exact hpair c d r h
  · linarith
  · exact WithTop.coe_lt_coe.2 hcut

/-- For `0 < |ε| < 1 / 2` the pair distances `1 + ε`, `1 - ε` of `{0, 1 + ε, 2}` below the cut
`3 / 2` are not tied, with each other or with the beam distance `10`. -/
private theorem isPairTieFree_absSub_tie (hε₀ : ε ≠ 0) (hε : |ε| < 1 / 2) :
    IsPairTieFree (.absSub 10) ((3 / 2 : ℝ) : WithTop ℝ) (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) := by
  have hε' := abs_lt.1 hε
  refine ⟨fun a b c d r r' hr hr' _ heq => ?_,
    fun _ _ _ _ hlt c _ => absSub_pairDist_ne_beamDist hlt c⟩
  simp only [ClusteringMeasure.absSub_pairDist] at heq
  rcases pair_of_cons_cons_eq_absSub_tie hε hr with ha | ha | ha <;>
    rcases pair_of_cons_cons_eq_absSub_tie hε hr' with hc | hc | hc <;>
    first
    | exact ha.1.trans hc.1.symm
    | (rw [ha.2, hc.2] at heq; exact absurd (by linarith) hε₀)

/-- For `0 < |ε| < 1 / 2` no pair distance below the cut is tied at any state a clustering of
`{0, 1 + ε, 2}` passes through: after the first step at most two pseudojets are left. -/
private theorem isPairTieFree_of_reflTransGen_absSub_tie (hε₀ : ε ≠ 0) (hε : |ε| < 1 / 2)
    (u : ClusterState ℝ)
    (hu : ReflTransGen (ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ))
      (.init (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0)) u) :
    IsPairTieFree (.absSub 10) ((3 / 2 : ℝ) : WithTop ℝ) u.pseudojets := by
  rcases hu.cases_head with rfl | ⟨t, ht, htu⟩
  · rw [ClusterState.init_pseudojets]
    exact isPairTieFree_absSub_tie hε₀ hε
  refine isPairTieFree_of_card_le_two ?_ fun _ _ _ _ hlt c _ => absSub_pairDist_ne_beamDist hlt c
  have h₁ := ht.card_pseudojets_add_one
  have h₂ := card_pseudojets_le_of_reflTransGen_clusterStep htu
  simp only [ClusterState.init_pseudojets, Multiset.card_cons, Multiset.card_zero] at h₁
  omega

/-- Off the tie on the right, `0 < ε < 1 / 2`, the pair `1 + ε`, `2` at the smallest pair
distance `1 - ε` is merged first, and the merged pseudojet `3 + ε` is farther than the cut from
`0`: the jets of `{0, 1 + ε, 2}` are `0` and `3 + ε`. No pair distance below the cut is tied at any
state a clustering of `{0, 1 + ε, 2}` passes through, so this is the outcome of the clustering and
not only of the choice made in `jets`. -/
theorem jets_absSub_tie_of_pos (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    jets (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ) (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) =
      0 ::ₘ (3 + ε) ::ₘ 0 := by
  have hε : |ε| < 1 / 2 := abs_lt.2 ⟨by linarith, h₁⟩
  have hA : (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0 : Multiset ℝ) = (1 + ε) ::ₘ 2 ::ₘ 0 ::ₘ 0 := by
    rw [Multiset.cons_swap 2 0, Multiset.cons_swap (1 + ε) 0]
  have h₃ := (abs_sub_absSub_tie hε).2
  -- merge `1 + ε` with `2`
  have hs₁ : ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      (.init (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0)) ⟨(3 + ε) ::ₘ 0 ::ₘ 0, 0⟩ := by
    rw [ClusterState.init_def, hA]
    refine clusterStep_absSub_tie_merge (fun c d r hr => ?_) (by rw [h₃]; linarith) (by ring)
    rw [← hA] at hr
    rcases pair_of_cons_cons_eq_absSub_tie hε hr with h | h | h <;> rw [h.2, h₃] <;> linarith
  -- complete the jet `3 + ε`, then the jet `0`
  have hs₂ : ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨(3 + ε) ::ₘ 0 ::ₘ 0, 0⟩ ⟨0 ::ₘ 0, (3 + ε) ::ₘ 0⟩ := by
    refine .beam _ _ _ (fun _ _ => by simp) fun c d r hr => .inr ?_
    rw [ClusteringMeasure.pairDist_eq_of_cons_cons_eq_cons_singleton _ hr,
      ClusteringMeasure.absSub_pairDist, sub_zero, abs_of_pos (by linarith)]
    exact WithTop.coe_le_coe.2 (by linarith)
  exact jets_eq_of_isPairTieFree (isPairTieFree_of_reflTransGen_absSub_tie h₀.ne' hε)
    (.head hs₁ (.head hs₂ (.single (.beam_singleton 0 _)))) (ClusterState.isTerminal_def.2 rfl)

/-- Off the tie on the left, `-1 / 2 < ε < 0`, the pair `0`, `1 + ε` at the smallest pair
distance `1 + ε` is merged first, and the merged pseudojet `1 + ε` is then merged with `2`: the
jets of `{0, 1 + ε, 2}` are the single jet `3 + ε`. No pair distance below the cut is tied at any
state a clustering of `{0, 1 + ε, 2}` passes through, so this is the outcome of the clustering and
not only of the choice made in `jets`. -/
theorem jets_absSub_tie_of_neg (h₀ : -(1 / 2) < ε) (h₁ : ε < 0) :
    jets (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ) (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) =
      (3 + ε) ::ₘ 0 := by
  have hε : |ε| < 1 / 2 := abs_lt.2 ⟨h₀, by linarith⟩
  obtain ⟨h₁', h₃⟩ := abs_sub_absSub_tie hε
  -- merge `0` with `1 + ε`
  have hs₁ : ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      (.init (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0)) ⟨(1 + ε) ::ₘ 2 ::ₘ 0, 0⟩ := by
    rw [ClusterState.init_def]
    refine clusterStep_absSub_tie_merge (fun c d r hr => ?_) (by rw [h₁']; linarith) (zero_add _)
    rcases pair_of_cons_cons_eq_absSub_tie hε hr with h | h | h <;> rw [h.2, h₁'] <;> linarith
  -- merge `1 + ε` with `2`
  have hs₂ : ClusterStep (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      ⟨(1 + ε) ::ₘ 2 ::ₘ 0, 0⟩ ⟨(3 + ε) ::ₘ 0, 0⟩ := by
    refine clusterStep_absSub_tie_merge (fun c d r hr => ?_) (by rw [h₃]; linarith) (by ring)
    have := (ClusteringMeasure.absSub 10).pairDist_eq_of_cons_cons_eq_cons_singleton hr
    rw [ClusteringMeasure.absSub_pairDist, ClusteringMeasure.absSub_pairDist] at this
    exact this.ge
  exact jets_eq_of_isPairTieFree (isPairTieFree_of_reflTransGen_absSub_tie h₁.ne hε)
    (.head hs₁ (.head hs₂ (.single (.beam_singleton _ _)))) (ClusterState.isTerminal_def.2 rfl)

/-- Off the tie on the right, `0 < ε < 1 / 2`, the clustering of `{0, 1 + ε, 2}` has two jets. -/
theorem jetMultiplicity_absSub_tie_of_pos (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    jetMultiplicity (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) = 2 := by
  rw [jetMultiplicity_def, jets_absSub_tie_of_pos h₀ h₁]
  simp

/-- Off the tie on the left, `-1 / 2 < ε < 0`, the clustering of `{0, 1 + ε, 2}` has one jet. -/
theorem jetMultiplicity_absSub_tie_of_neg (h₀ : -(1 / 2) < ε) (h₁ : ε < 0) :
    jetMultiplicity (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) = 1 := by
  rw [jetMultiplicity_def, jets_absSub_tie_of_neg h₀ h₁]
  simp

/-- As the input `{0, 1 + ε, 2}` approaches the tie `{0, 1, 2}` from `ε > 0`, its jet multiplicity
tends to `2`. -/
theorem tendsto_jetMultiplicity_absSub_tie_nhdsGT :
    Tendsto (fun ε : ℝ => (jetMultiplicity (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) : ℝ)) (𝓝[>] 0) (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  rw [jetMultiplicity_absSub_tie_of_pos hε.1 hε.2, Nat.cast_ofNat]

/-- As the input `{0, 1 + ε, 2}` approaches the tie `{0, 1, 2}` from `ε < 0`, its jet multiplicity
tends to `1`. -/
theorem tendsto_jetMultiplicity_absSub_tie_nhdsLT :
    Tendsto (fun ε : ℝ => (jetMultiplicity (.absSub 10) (eScheme ℝ) ((3 / 2 : ℝ) : WithTop ℝ)
      (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) : ℝ)) (𝓝[<] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : -(1 / 2 : ℝ) < 0)] with ε hε
  rw [jetMultiplicity_absSub_tie_of_neg hε.1 hε.2, Nat.cast_one]

/-- The jet multiplicity is not a continuous function of the input momenta: along the inputs
`{0, 1 + ε, 2}` it jumps from `1` to `2` at the tie `ε = 0`, whatever value it takes there. -/
theorem not_continuousAt_jetMultiplicity_absSub_tie :
    ¬ ContinuousAt (fun ε : ℝ => (jetMultiplicity (.absSub 10) (eScheme ℝ)
      ((3 / 2 : ℝ) : WithTop ℝ) (0 ::ₘ (1 + ε) ::ₘ 2 ::ₘ 0) : ℝ)) 0 := by
  intro h
  have h₁ := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_jetMultiplicity_absSub_tie_nhdsGT
  have h₂ := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_jetMultiplicity_absSub_tie_nhdsLT
  have := h₁.symm.trans h₂
  norm_num at this

end EpsilonEridani.QFT.Jets

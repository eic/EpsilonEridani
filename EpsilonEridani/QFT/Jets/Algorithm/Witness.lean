/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.MergeScale
public import EpsilonEridani.QFT.Jets.Algorithm.MomentumDefect
public import EpsilonEridani.QFT.Jets.Frame.Witness
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos

/-!
# Examples of sequential-recombination clustering

Two back-to-back massless momenta in the rest-frame example of `Frame.Witness` are clustered
with the Cambridge–Aachen measure at radius `2π`. Their `p`-scheme jet has zero momentum,
so the clustering loses the entire input energy, while retaining the vanishing spatial sum.

In the `E` scheme the merge scales of a clustering can decrease. In the rest frame
`Frame.Witness.restFrameFour` of the `+---` Minkowski form, the three momenta `(2, 1, 1, 0)`,
`(2, 1, 0, 1)` and `(2, 0, 1, 1)` have spatial parts at pairwise opening angle `π / 3`, so they are
at equal pairwise distances, while the sum `(4, 2, 1, 1)` of the first two is at the smaller angle
`arccos (1 / √3)` from the third. Neither the Durham distance
(`not_isMergeMonotone_durhamDist_eScheme_restFrameFour`) nor the generalised-`k_T` distance of any
exponent (`not_isMergeMonotone_genKtDist_eScheme_restFrameFour`) is therefore merge-monotone in
the `E` scheme, and, for a radius with `π / 3 ≤ |R|`, the inclusive generalised-`k_T` clustering of
the three momenta merges at a decreasing pair of scales
(`exists_clusterHistory_genKtMeasure_eScheme_not_sortedLE`).
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame.Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gFour_isSymm gWit_isSymm)
open Relation

/-- The inclusive Cambridge–Aachen clustering at radius `2π` of two back-to-back photons of
unit energy has a terminal `p`-scheme output consisting of the zero momentum. The momentum defect
is twice the rest frame vector. -/
theorem exists_reflTransGen_clusterStep_pScheme_sum_sub_jets_sum_eq_two_smul_n :
    ∃ t, ReflTransGen
        (ClusterStep (restFrameWit.genKtMeasure (gWit_isSymm.restrict _) 0 (2 * Real.pi))
          restFrameWit.pScheme ⊤)
        (.init (((1, 1, 0) : ℝ × ℝ × ℝ) ::ₘ (1, -1, 0) ::ₘ 0)) t ∧
      t.IsTerminal ∧ t.jets = {0} ∧
      (((1, 1, 0) : ℝ × ℝ × ℝ) ::ₘ (1, -1, 0) ::ₘ 0).sum -
        t.jets.sum = (2 : ℝ) • restFrameWit.n := by
  let a : ℝ × ℝ × ℝ := (1, 1, 0)
  let b : ℝ × ℝ × ℝ := (1, -1, 0)
  let m := restFrameWit.genKtMeasure (gWit_isSymm.restrict _) 0 (2 * Real.pi)
  have hmerge : restFrameWit.pScheme.merge a b = 0 := pScheme_merge_backToBack_restFrameWit
  have hbeam (c : ℝ × ℝ × ℝ) : m.beamDist c = 1 := by simp [m]
  have hdist : m.pairDist a b ≤ 1 := by
    have hR : Real.pi ≤ |2 * Real.pi| := by
      rw [abs_of_pos Real.two_pi_pos]
      linarith [Real.pi_pos]
    have h := restFrameWit.genKtDist_le_min_of_pi_le_abs 0 hR a b
    rw [genKtBeamDist_zero, genKtBeamDist_zero, min_self] at h
    simpa only [m, genKtMeasure_pairDist] using h
  have hstep : ClusterStep m restFrameWit.pScheme ⊤ (.init (a ::ₘ b ::ₘ 0)) ⟨{0}, 0⟩ := by
    rw [ClusterState.init_def, ← hmerge]
    exact .merge a b 0 0 (fun c d r hr => (m.pairDist_eq_of_cons_cons_eq_cons_singleton hr).ge)
      (fun c _ => by rw [hbeam]; exact hdist) (by simp)
  have hhist : ReflTransGen (ClusterStep m restFrameWit.pScheme ⊤) (.init (a ::ₘ b ::ₘ 0))
      ⟨0, {0}⟩ :=
    .head hstep (.single (.beam_singleton 0 0))
  have ht : (⟨0, {0}⟩ : ClusterState (ℝ × ℝ × ℝ)).IsTerminal := by simp
  refine ⟨⟨0, {0}⟩, hhist, ht, rfl, ?_⟩
  rw [sum_sub_jets_sum_eq_smul_n_of_reflTransGen_clusterStep_pScheme hhist ht]
  norm_num [Prod.mk_add_mk]

/-! ### Decreasing merge scales in the `E` scheme -/

/-- The first of three momenta of energy `2` whose spatial parts `(1, 1, 0)`, `(1, 0, 1)` and
`(0, 1, 1)` are at pairwise opening angle `π / 3` in the rest frame of `gFour`. -/
private def triA : Fin 4 → ℝ := ![2, 1, 1, 0]

/-- The second momentum of the triple, with spatial part `(1, 0, 1)`. -/
private def triB : Fin 4 → ℝ := ![2, 1, 0, 1]

/-- The third momentum of the triple, with spatial part `(0, 1, 1)`. -/
private def triC : Fin 4 → ℝ := ![2, 0, 1, 1]

private theorem triA_ne_triB : triA ≠ triB := by simp [triA, triB]

private theorem triA_ne_triC : triA ≠ triC := by simp [triA, triC]

private theorem triB_ne_triC : triB ≠ triC := by simp [triB, triC]

private theorem energy_tri {x : Fin 4 → ℝ} (hx : x = triA ∨ x = triB ∨ x = triC) :
    restFrameFour.energy x = 2 := by
  rcases hx with rfl | rfl | rfl <;> simp [triA, triB, triC]

/-- Two distinct momenta of the triple have `cos θ = 1 / 2`. -/
private theorem cosAngle_tri {x y : Fin 4 → ℝ} (hx : x = triA ∨ x = triB ∨ x = triC)
    (hy : y = triA ∨ y = triB ∨ y = triC) (hxy : x ≠ y) : restFrameFour.cosAngle x y = 1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | rw [cosAngle_restFrameFour_apply]; norm_num [triA, triB, triC, h2]

/-- The merged momentum `triA + triB` is closer in angle to `triC` than `triA` is to `triB`:
`cos θ = 1 / √3 > 1 / 2`. -/
private theorem one_half_lt_cosAngle_add_triC :
    1 / 2 < restFrameFour.cosAngle (triA + triB) triC := by
  have h : Real.sqrt 6 * Real.sqrt 2 < 4 := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpos : 0 < Real.sqrt 6 * Real.sqrt 2 := by positivity
  have hcos : restFrameFour.cosAngle (triA + triB) triC = 2 / (Real.sqrt 6 * Real.sqrt 2) := by
    rw [cosAngle_restFrameFour_apply]
    norm_num [triA, triB, triC]
  rw [hcos, lt_div_iff₀ hpos]
  linarith

/-- Two distinct momenta of the triple are at opening angle `π / 3`. -/
private theorem angle_tri {x y : Fin 4 → ℝ} (hx : x = triA ∨ x = triB ∨ x = triC)
    (hy : y = triA ∨ y = triB ∨ y = triC) (hxy : x ≠ y) :
    restFrameFour.angle x y = Real.pi / 3 := by
  rw [angle_def, cosAngle_tri hx hy hxy, Real.arccos_one_half]

private theorem angle_add_triC_lt : restFrameFour.angle (triA + triB) triC <
    restFrameFour.angle triA triB := by
  rw [angle_def, angle_def, cosAngle_tri (.inl rfl) (.inr (.inl rfl)) triA_ne_triB]
  exact Real.arccos_lt_arccos (by norm_num) one_half_lt_cosAngle_add_triC
    (restFrameFour.cosAngle_le_one (gFour_isSymm.restrict _)
      apply_spatialPart_self_restFrameFour_nonpos _ _)

/-- The members of the triple have the same generalised-`k_T` beam distance. -/
private theorem genKtBeamDist_tri (p : ℝ) {x : Fin 4 → ℝ} (hx : x = triA ∨ x = triB ∨ x = triC) :
    restFrameFour.genKtBeamDist p x = restFrameFour.genKtBeamDist p triC := by
  rw [genKtBeamDist_def, genKtBeamDist_def, energy_tri hx, energy_tri (.inr (.inr rfl))]

/-- Two distinct members of the triple are at the same generalised-`k_T` distance. -/
private theorem genKtDist_tri (p R : ℝ) {x y : Fin 4 → ℝ} (hx : x = triA ∨ x = triB ∨ x = triC)
    (hy : y = triA ∨ y = triB ∨ y = triC) (hxy : x ≠ y) :
    restFrameFour.genKtDist p R x y =
      restFrameFour.genKtBeamDist p triC * (Real.pi / 3) ^ 2 / R ^ 2 := by
  rw [genKtDist_def, angle_tri hx hy hxy, genKtBeamDist_tri p hx, genKtBeamDist_tri p hy,
    min_self]

/-- After merging `triA` with `triB` in the `E` scheme, the generalised-`k_T` distance of the
merged pseudojet to `triC` is below the distance of `triA` to `triB`, for every exponent. -/
private theorem genKtDist_add_triC_lt (p : ℝ) {R : ℝ} (hR : R ≠ 0) :
    restFrameFour.genKtDist p R (triA + triB) triC < restFrameFour.genKtDist p R triA triB := by
  have hC : 0 < restFrameFour.genKtBeamDist p triC := by
    rw [genKtBeamDist_def, energy_tri (.inr (.inr rfl))]
    positivity
  have h0 := restFrameFour.angle_nonneg (triA + triB) triC
  calc restFrameFour.genKtDist p R (triA + triB) triC
      ≤ restFrameFour.genKtBeamDist p triC * restFrameFour.angle (triA + triB) triC ^ 2 /
          R ^ 2 := by
        rw [genKtDist_def]
        gcongr
        exact min_le_right _ _
    _ < restFrameFour.genKtBeamDist p triC * restFrameFour.angle triA triB ^ 2 / R ^ 2 := by
        gcongr
        exact angle_add_triC_lt
    _ = restFrameFour.genKtDist p R triA triB := by
        rw [genKtDist_tri p R (.inl rfl) (.inr (.inl rfl)) triA_ne_triB,
          angle_tri (.inl rfl) (.inr (.inl rfl)) triA_ne_triB]

/-- In the `E` scheme the generalised-`k_T` distance is not merge-monotone in the rest frame of
`gFour`, for any exponent `p` and nonzero radius `R`: the momenta `(2, 1, 1, 0)`, `(2, 1, 0, 1)`
and `(2, 0, 1, 1)` are at equal pairwise distances, and the sum `(4, 2, 1, 1)` of the first two is
closer to the third. -/
theorem not_isMergeMonotone_genKtDist_eScheme_restFrameFour (p : ℝ) {R : ℝ} (hR : R ≠ 0) :
    ¬ (eScheme (Fin 4 → ℝ)).IsMergeMonotone (restFrameFour.genKtDist p R) := by
  have hd := genKtDist_tri p R (.inl rfl) (.inr (.inl rfl)) triA_ne_triB
  have hAC := genKtDist_tri p R (.inl rfl) (.inr (.inr rfl)) triA_ne_triC
  have hBC := genKtDist_tri p R (.inr (.inl rfl)) (.inr (.inr rfl)) triB_ne_triC
  exact RecombinationScheme.not_isMergeMonotone_of_lt (c := triC) (by rw [hd, hAC])
    (by rw [hd, hBC]) (by rw [eScheme_merge]; exact genKtDist_add_triC_lt p hR)

/-- With the `E` scheme the merge scales of a generalised-`k_T` clustering need not be
non-decreasing, so the merge-monotonicity hypothesis of
`ClusterHistory.sortedLE_of_isMergeMonotone` cannot be dropped. For every exponent `p` and every
radius with `π / 3 ≤ |R|`, the inclusive clustering of the three momenta `(2, 1, 1, 0)`,
`(2, 1, 0, 1)` and `(2, 0, 1, 1)`, at equal pairwise distances and pairwise opening angle `π / 3`,
merges the first two and then merges their sum `(4, 2, 1, 1)` with the third at a smaller scale. -/
theorem exists_clusterHistory_genKtMeasure_eScheme_not_sortedLE (p : ℝ) {R : ℝ}
    (hR : Real.pi / 3 ≤ |R|) :
    ∃ (s : Multiset (Fin 4 → ℝ)) (l : List ℝ) (t : ClusterState (Fin 4 → ℝ)),
      ClusterHistory (restFrameFour.genKtMeasure (gFour_isSymm.restrict _) p R) (eScheme _) ⊤
        (.init s) l t ∧
      t.IsTerminal ∧ ¬ l.SortedLE := by
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hR
    linarith [Real.pi_pos]
  set m := restFrameFour.genKtMeasure (gFour_isSymm.restrict _) p R with hm
  -- the pairs merged are at opening angle at most `π / 3 ≤ |R|`, so below their beam distances
  have hAB : restFrameFour.angle triA triB ≤ |R| := by
    rwa [angle_tri (.inl rfl) (.inr (.inl rfl)) triA_ne_triB]
  have hABC : restFrameFour.angle ((eScheme _).merge triA triB) triC ≤ |R| := by
    rw [eScheme_merge]
    exact angle_add_triC_lt.le.trans hAB
  have hmem : ∀ x ∈ triA ::ₘ triB ::ₘ triC ::ₘ 0, x = triA ∨ x = triB ∨ x = triC := by simp
  have hnd : (triA ::ₘ triB ::ₘ triC ::ₘ 0).Nodup := by
    simp [triA_ne_triB, triA_ne_triC, triB_ne_triC]
  -- the first merge: all three pair distances are equal and below every beam distance
  have h1pair (c d : Fin 4 → ℝ) (r : Multiset (Fin 4 → ℝ))
      (h : c ::ₘ d ::ₘ r = triA ::ₘ triB ::ₘ triC ::ₘ 0) :
      m.pairDist triA triB ≤ m.pairDist c d := by
    have hne : c ≠ d := Multiset.ne_of_nodup_cons_cons (h ▸ hnd)
    rw [hm, genKtMeasure_pairDist, genKtDist_tri p R (.inl rfl) (.inr (.inl rfl)) triA_ne_triB,
      genKtDist_tri p R (hmem c (h ▸ by simp)) (hmem d (h ▸ by simp)) hne]
  have h1beam (c : Fin 4 → ℝ) (hc : c ∈ triA ::ₘ triB ::ₘ triC ::ₘ 0) :
      m.pairDist triA triB ≤ m.beamDist c := by
    rw [hm, genKtMeasure_pairDist, genKtMeasure_beamDist, genKtBeamDist_tri p (hmem c hc),
      ← genKtBeamDist_tri p (x := triA) (.inl rfl)]
    exact (restFrameFour.genKtDist_le_min_of_angle_le_abs p hAB).trans (min_le_left _ _)
  -- the second merge, of the only pair left
  have h2beam (c : Fin 4 → ℝ) (hc : c ∈ (eScheme _).merge triA triB ::ₘ triC ::ₘ 0) :
      m.pairDist ((eScheme _).merge triA triB) triC ≤ m.beamDist c := by
    have h := restFrameFour.genKtDist_le_min_of_angle_le_abs p hABC
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc
    rw [hm, genKtMeasure_pairDist, genKtMeasure_beamDist]
    rcases hc with rfl | rfl
    exacts [h.trans (min_le_left _ _), h.trans (min_le_right _ _)]
  have hist : ClusterHistory m (eScheme _) ⊤ (.init (triA ::ₘ triB ::ₘ triC ::ₘ 0))
      [m.pairDist triA triB, m.pairDist ((eScheme _).merge triA triB) triC]
      ⟨0, (eScheme _).merge ((eScheme _).merge triA triB) triC ::ₘ 0⟩ := by
    rw [ClusterState.init_def]
    exact .merge triA triB (triC ::ₘ 0) 0 h1pair h1beam (WithTop.coe_lt_top _)
      (.merge _ triC 0 0 (fun _ _ _ h => (m.pairDist_eq_of_cons_cons_eq_cons_singleton h).ge) h2beam
        (WithTop.coe_lt_top _) (.beam _ 0 0 (.beam_singleton _ 0) (.refl _)))
  refine ⟨_, _, _, hist, ClusterState.isTerminal_def.2 rfl, ?_⟩
  -- the second merge scale is below the first
  rw [List.sortedLE_iff_pairwise, List.pairwise_pair, not_le, hm, genKtMeasure_pairDist,
    eScheme_merge]
  exact genKtDist_add_triC_lt p hR0

/-- The members of the triple are at Durham distance `4 / Q²` from each other. -/
private theorem durhamDist_tri (Q2 : ℝ) {x y : Fin 4 → ℝ} (hx : x = triA ∨ x = triB ∨ x = triC)
    (hy : y = triA ∨ y = triB ∨ y = triC) (hxy : x ≠ y) :
    restFrameFour.durhamDist Q2 x y = 4 / Q2 := by
  rw [durhamDist_def, energy_tri hx, energy_tri hy, cosAngle_tri hx hy hxy]
  norm_num

/-- After merging `triA` with `triB` in the `E` scheme, the Durham distance `8 (1 - 1 / √3) / Q²`
of the merged pseudojet to `triC` is below the distance `4 / Q²` of `triA` to `triB`. -/
private theorem durhamDist_add_triC_lt {Q2 : ℝ} (hQ2 : 0 < Q2) :
    restFrameFour.durhamDist Q2 (triA + triB) triC < restFrameFour.durhamDist Q2 triA triB := by
  have hmin : min (restFrameFour.energy (triA + triB) ^ 2) (restFrameFour.energy triC ^ 2) = 4 := by
    rw [map_add, energy_tri (.inl rfl), energy_tri (.inr (.inl rfl)), energy_tri (.inr (.inr rfl)),
      min_eq_right (by norm_num)]
    norm_num
  rw [durhamDist_tri Q2 (.inl rfl) (.inr (.inl rfl)) triA_ne_triB, durhamDist_def, hmin,
    div_lt_div_iff_of_pos_right hQ2]
  linarith [one_half_lt_cosAngle_add_triC]

/-- In the `E` scheme the Durham distance is not merge-monotone in the rest frame of `gFour`, for
any `Q² > 0`: the momenta `(2, 1, 1, 0)`, `(2, 1, 0, 1)` and `(2, 0, 1, 1)` are at the same Durham
distance `4 / Q²` from each other, and the sum `(4, 2, 1, 1)` of the first two is at the smaller
distance `8 (1 - 1 / √3) / Q²` from the third. -/
theorem not_isMergeMonotone_durhamDist_eScheme_restFrameFour {Q2 : ℝ} (hQ2 : 0 < Q2) :
    ¬ (eScheme (Fin 4 → ℝ)).IsMergeMonotone (restFrameFour.durhamDist Q2) := by
  have hd := durhamDist_tri Q2 (.inl rfl) (.inr (.inl rfl)) triA_ne_triB
  have hAC := durhamDist_tri Q2 (.inl rfl) (.inr (.inr rfl)) triA_ne_triC
  have hBC := durhamDist_tri Q2 (.inr (.inl rfl)) (.inr (.inr rfl)) triB_ne_triC
  exact RecombinationScheme.not_isMergeMonotone_of_lt (c := triC) (by rw [hd, hAC])
    (by rw [hd, hBC]) (by rw [eScheme_merge]; exact durhamDist_add_triC_lt hQ2)

end EpsilonEridani.QFT.Jets.Frame.Witness

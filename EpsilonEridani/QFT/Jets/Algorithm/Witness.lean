/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.MomentumDefect
public import EpsilonEridani.QFT.Jets.Frame.Witness

/-!
# Examples of sequential-recombination clustering

Two back-to-back massless momenta in the rest-frame example of `Frame.Witness` are clustered
with the Cambridge–Aachen measure at radius `2π`. Their `p`-scheme jet has zero momentum,
so the clustering loses the entire input energy, while retaining the vanishing spatial sum.
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame.Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gWit_isSymm)
open Relation

/-- The inclusive Cambridge–Aachen clustering at radius `2π` of two back-to-back photons of
unit energy has a terminal `p`-scheme output consisting of the zero momentum. The momentum defect
is twice the rest frame vector. -/
theorem exists_reflTransGen_clusterStep_pScheme_sum_sub_jets_sum_eq_two_smul_n :
    ∃ t, ReflTransGen (ClusterStep (restFrameWit.genKtMeasure gWit_isSymm 0 (2 * Real.pi))
        restFrameWit.pScheme ⊤)
        (.init (((1, 1, 0) : ℝ × ℝ × ℝ) ::ₘ (1, -1, 0) ::ₘ 0)) t ∧
      t.IsTerminal ∧ t.jets = {0} ∧
      (((1, 1, 0) : ℝ × ℝ × ℝ) ::ₘ (1, -1, 0) ::ₘ 0).sum -
        t.jets.sum = (2 : ℝ) • restFrameWit.n := by
  let a : ℝ × ℝ × ℝ := (1, 1, 0)
  let b : ℝ × ℝ × ℝ := (1, -1, 0)
  let m := restFrameWit.genKtMeasure gWit_isSymm 0 (2 * Real.pi)
  have hmerge : restFrameWit.pScheme.merge a b = 0 := pScheme_merge_backToBack_restFrameWit
  have hbeam (c : ℝ × ℝ × ℝ) : m.beamDist c = 1 := by simp [m]
  have hdist : m.pairDist a b ≤ 1 := by
    simp only [m, genKtMeasure_pairDist, genKtDist_def, genKtBeamDist_zero, min_self, one_mul]
    rw [div_le_one (by positivity)]
    have h := restFrameWit.angle_le_pi a b
    have h' := restFrameWit.angle_nonneg a b
    nlinarith [Real.pi_pos]
  have hstep : ClusterStep m restFrameWit.pScheme ⊤ (.init (a ::ₘ b ::ₘ 0)) ⟨{0}, 0⟩ := by
    rw [ClusterState.init_def, ← hmerge]
    refine .merge a b 0 0 ?_ (fun c _ => by rw [hbeam]; exact hdist) (by simp)
    intro c d r hr
    have hc := congrArg Multiset.card hr
    simp only [Multiset.card_cons, Multiset.card_zero] at hc
    have hr0 : r = 0 := Multiset.card_eq_zero.1 (by omega)
    subst r
    simp only [Multiset.cons_zero, Multiset.cons_eq_cons, Multiset.singleton_inj,
      Multiset.singleton_eq_cons_iff, exists_eq_right_right, and_true] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · rfl
    · rw [m.pairDist_comm]
  have hfinish : ClusterStep m restFrameWit.pScheme ⊤ ⟨{0}, 0⟩ ⟨0, {0}⟩ := by
    refine .beam 0 0 0 (fun c _ => by simp [hbeam]) ?_
    intro c d r hr
    have hc := congrArg Multiset.card hr
    simp at hc
  have hhist := ReflTransGen.head hstep (.single hfinish)
  have ht : (⟨0, {0}⟩ : ClusterState (ℝ × ℝ × ℝ)).IsTerminal := by simp
  refine ⟨⟨0, {0}⟩, hhist, ht, rfl, ?_⟩
  rw [sum_sub_jets_sum_eq_smul_n_of_reflTransGen_clusterStep_pScheme hhist ht]
  norm_num [Prod.mk_add_mk]

end EpsilonEridani.QFT.Jets.Frame.Witness

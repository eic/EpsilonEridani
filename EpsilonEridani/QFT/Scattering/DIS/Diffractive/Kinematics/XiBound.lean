/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.PhysicalRegion

/-!
# The upper bound on the invariant diffractive fraction

The invariant fraction `ξ = (P - P') · q / (P · q)` is at most one precisely when the
outgoing target system has nonnegative product with the virtual photon. In invariant masses
the cut is `M_X² - t ≤ W² - M²`. A massive target recoiling into the hemisphere opposite
the photon in the target rest frame satisfies the bound strictly.

The cut matters when using the invariant fraction as a support variable. An exact elastic
example with massless leptons and `ξ = 41/40` shows that membership in the kinematic region
alone does not imply it.

The invariant convention is the one in G. Wolf, *Review of high energy diffraction in real
and virtual photon proton scattering at HERA*, Rept. Prog. Phys. **73** (2010) 116202, §2.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {g : Bilin V} {K : DisKinematics V} {M MY : ℝ}

/-- When `P · q > 0`, the invariant fraction is at most one exactly when `P' · q ≥ 0`. -/
theorem xi_le_one_iff (hpq : 0 < g K.p K.q) : xi g K ≤ 1 ↔ 0 ≤ g K.pPrime K.q := by
  rw [xi_def, div_le_one hpq, apply_deltaLost_left]
  constructor <;> intro h <;> linarith

/-- The cut `ξ ≤ 1` is the invariant mass cut `M_X² - t ≤ W² - P²`. -/
theorem xi_le_one_iff_MX2_sub_tMom_le (hg : g.IsSymm) (hpq : 0 < g K.p K.q) :
    xi g K ≤ 1 ↔ MX2 g K - tMom g K ≤ K.W2 g - g K.p K.p := by
  have hden : 0 < K.Q2 g + K.W2 g - g K.p K.p := by
    rw [DisKinematics.W2_eq_with_Q2 g K hg]
    linarith
  rw [xi_eq_Q2_add_MX2_sub_tMom_div g hg K, div_le_one hden]
  constructor <;> intro h <;> linarith

/-- A massive incoming target and an outgoing target system whose spatial momentum is
orthogonal to or points against the photon in the target rest frame give `ξ < 1`.
The spatial condition is expressed covariantly by pairing `P'` with the projection of
`q` orthogonal to `P`. -/
theorem xi_lt_one_of_targetRest_projection_nonneg (hg : g.IsSymm)
    (hK : K ∈ physicalRegion g M MY) (hM : 0 < g K.p K.p)
    (hproj : 0 ≤ g K.pPrime (K.q - (g K.p K.q / g K.p K.p) • K.p)) :
    xi g K < 1 := by
  have hpq := apply_p_q_pos_of_mem_physicalRegion hK
  have hpp' : 0 < g K.pPrime K.p := by
    rw [hg.eq K.pPrime K.p]
    have ht := tMom_nonpos_of_mem_physicalRegion hg hK
    rw [tMom_eq_p_sq_sub_two_mul_apply_p_pPrime_add_MY2 g hg K, MY2_of_mem_physicalRegion hK] at ht
    linarith [sq_nonneg MY]
  have hP'q : 0 < g K.pPrime K.q := by
    simp only [map_sub, map_smul, smul_eq_mul] at hproj
    linarith [mul_pos (div_pos hpq hM) hpp']
  rw [xi_eq_one_sub_div g K hpq.ne']
  exact sub_lt_self _ (div_pos hP'q hpq)

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness in
/-- The kinematic region proper admits a target-elastic event with positive-energy massless
leptons and `ξ = 41/40 > 1`. Here `P = (16, 0, 0, 0)`, `P' = (20, 0, 0, 12)` and
`q = (10, 0, 0, 17)`, giving `p_X = (6, 0, 0, 5)`. -/
theorem exists_elastic_mem_physicalRegionProper_xi_eq :
    ∃ K : DisKinematics (Fin 4 → ℝ), K ∈ physicalRegionProper gFour 16 16 ∧
      gFour K.k K.k = 0 ∧ gFour K.kPrime K.kPrime = 0 ∧ 0 < K.k 0 ∧ 0 < K.kPrime 0 ∧
      xi gFour K = 41 / 40 := by
  let K : DisKinematics (Fin 4 → ℝ) :=
    { p := ![16, 0, 0, 0]
      pPrime := ![20, 0, 0, 12]
      k := ![27 / 2, 0, 0, 27 / 2]
      kPrime := ![7 / 2, 0, 0, -7 / 2]
      q := ![10, 0, 0, 17]
      hq := by ext i; fin_cases i <;> norm_num }
  have hX : pX K = ![6, 0, 0, 5] := by
    ext i
    fin_cases i <;> norm_num [pX_def, deltaLost_def, K]
  refine ⟨K, mem_physicalRegionProper_iff.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_physicalRegion_iff.mpr ⟨?_, ?_, ?_, ?_, le_rfl, ?_, lightConeBasisFour,
      fun _ => gFour_self_nonpos_of_mem_transverse_lightConeBasisFour, ?_, ?_, ?_, ?_⟩
    all_goals
      try rw [MX2_def]
      try rw [hX]
      norm_num [DisKinematics.Q2_def, MY2_def, K]
  · rw [tMom_def, MX2_def, hX]
    norm_num [deltaLost_def, K]
  all_goals norm_num [xi_def, apply_deltaLost_left, K]

end EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics

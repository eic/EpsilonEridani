/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Bounds
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness

/-!
# The kinematic support of nuclear parton densities

Nuclear parton densities (`NuclearPdf`) are written per nucleon, in the momentum fraction
`x = Q² / (2 p_N·q)` relative to the per-nucleon momentum `p_N = P_A / A`, and they are supported
on `(0, A]` rather than on `(0, 1]`. This file shows that this support is deep-inelastic
kinematics with the target mass set to the mass of the nucleus, and nothing more.

The deep-inelastic kinematics seen by one nucleon of the nucleus `nuc` are
`perNucleonKinematics nuc K`: the hadron momentum `P_A` of `K` is replaced by `p_N = P_A / A`,
everything else is unchanged. Its Bjorken variable is the per-nucleon momentum fraction, and it is
`A` times the Bjorken variable `x_A = Q² / (2 P_A·q)` of the nucleus
(`xBj_perNucleonKinematics`).

* **The support theorem** (`xBj_perNucleonKinematics_mem_Ioc`): for a symmetric form, a
  spacelike probe and a hadronic final state at or above the nuclear mass, `W² ≥ M_A²`, the
  per-nucleon momentum fraction lies in `(0, A]`. Conversely, for a spacelike probe the
  per-nucleon momentum fraction lies in `(0, A]` exactly when `P_A·q > 0` and `W² ≥ M_A²`
  (`xBj_perNucleonKinematics_mem_Ioc_iff`), and every configuration satisfying
  `DisKinematics.BasicAssumptions` has it there
  (`xBj_perNucleonKinematics_mem_Ioc_of_basicAssumptions`). The proof is the
  threshold `W² ≥ M² ↔ x ≤ 1` of `DisKinematics.M2_le_W2_iff_xBj_le_one` at the nuclear mass.
* The upper end `x = A` is attained exactly in elastic scattering off the whole nucleus,
  `W² = M_A²` (`xBj_perNucleonKinematics_eq_massNumber_iff`).
* The region `1 < x` is exactly where the final state of a free nucleon of momentum `p_N` would lie
  below that nucleon's mass, `(p_N + q)² < p_N²` (`one_lt_xBj_perNucleonKinematics_iff`): it is
  forbidden for scattering off a free nucleon and allowed for a nucleus. For a free nucleon,
  `A = 1`, the per-nucleon kinematics are the kinematics themselves
  (`perNucleonKinematics_of_massNumber_eq_one`), so the support theorem reduces to the bound
  `x ≤ 1`.
* For the deuteron the bound is `x ≤ 2` (`xBj_perNucleonKinematics_deuteron_le_two`), and the
  region `1 < x ≤ 2` is not empty: a configuration with massless leptons, a massive target and
  the bounds of `DisKinematics.BasicAssumptions` has `x = 3 / 2`
  (`exists_one_lt_xBj_perNucleonKinematics_deuteron`).
* In the per-nucleon variable the deep-inelastic identity reads `W² = M_A² + Q² (A / x - 1)`
  (`W2_eq_M2_add_Q2_mul_massNumber_div_xBj_perNucleonKinematics_sub_one`), which makes the
  threshold `W² ≥ M_A² ↔ x ≤ A` visible.

Where the free-nucleon reference density vanishes, as a physical free-nucleon density does above
`x = 1`, a modification ratio against it is the junk value `0`
(`NuclearPdf.modificationRatio_eq_zero_of_eq_zero`); the content of a nuclear density above `x = 1`
is then described by the density itself.

## Main definitions

* `perNucleonKinematics nuc K`: the kinematics `K` with hadron momentum `P_A / A`.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* L. L. Frankfurt and M. I. Strikman, *Hard nuclear processes and microscopic nuclear structure*,
  Phys. Rept. **160** (1988) 235, §2, for the per-nucleon momentum fraction and its range `(0, A]`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open Nuclei Set QFT.Scattering.DIS.Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The deep-inelastic kinematics seen by one nucleon of the nucleus `nuc`: the hadron momentum
`P_A` of `K` is replaced by the per-nucleon momentum `p_N = P_A / A`, and the lepton momenta, the
momentum transfer and the background outgoing-hadron momentum are unchanged. Its Bjorken variable
`Q² / (2 p_N·q)` is the per-nucleon momentum fraction of `NuclearPdf`. -/
def perNucleonKinematics (nuc : Nucleus) (K : DisKinematics V) : DisKinematics V :=
  { K with p := (nuc.massNumber : ℝ)⁻¹ • K.p }

variable (nuc : Nucleus) (K : DisKinematics V)

@[simp]
lemma perNucleonKinematics_p : (perNucleonKinematics nuc K).p = (nuc.massNumber : ℝ)⁻¹ • K.p :=
  (rfl)

@[simp]
lemma perNucleonKinematics_pPrime : (perNucleonKinematics nuc K).pPrime = K.pPrime := (rfl)

@[simp]
lemma perNucleonKinematics_k : (perNucleonKinematics nuc K).k = K.k := (rfl)

@[simp]
lemma perNucleonKinematics_kPrime : (perNucleonKinematics nuc K).kPrime = K.kPrime := (rfl)

@[simp]
lemma perNucleonKinematics_q : (perNucleonKinematics nuc K).q = K.q := (rfl)

/-- The nuclear momentum is `A` times the per-nucleon momentum, `P_A = A p_N`. -/
lemma massNumber_smul_perNucleonKinematics_p :
    (nuc.massNumber : ℝ) • (perNucleonKinematics nuc K).p = K.p := by
  rw [perNucleonKinematics_p, smul_inv_smul₀ (by simp)]

/-- For a free nucleon, `A = 1`, the per-nucleon kinematics are the kinematics themselves. -/
theorem perNucleonKinematics_of_massNumber_eq_one (h : nuc.massNumber = 1) :
    perNucleonKinematics nuc K = K := by
  ext <;> simp [h]

variable (g : Bilin V)

/-- The hard scale is the same per nucleon and per nucleus. -/
@[simp]
lemma Q2_perNucleonKinematics : (perNucleonKinematics nuc K).Q2 g = K.Q2 g := (rfl)

/-- The per-nucleon target mass squared is `M_A² / A²`. -/
@[simp]
theorem M2_perNucleonKinematics :
    (perNucleonKinematics nuc K).M2 g = K.M2 g / nuc.massNumber ^ 2 := by
  simp only [DisKinematics.M2_def, perNucleonKinematics_p, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- The per-nucleon `p_N·q` is `P_A·q / A`. -/
lemma p_dot_q_perNucleonKinematics :
    g (perNucleonKinematics nuc K).p (perNucleonKinematics nuc K).q =
      (nuc.massNumber : ℝ)⁻¹ * g K.p K.q := by
  simp only [perNucleonKinematics_p, perNucleonKinematics_q, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

/-- For a symmetric form, the per-nucleon hadronic invariant mass is
`(p_N + q)² = M_A² / A² + 2 P_A·q / A - Q²`. -/
theorem W2_perNucleonKinematics (hg : g.IsSymm) :
    (perNucleonKinematics nuc K).W2 g =
      K.M2 g / nuc.massNumber ^ 2 + 2 * g K.p K.q / nuc.massNumber - K.Q2 g := by
  rw [DisKinematics.W2_eq_with_Q2 g _ hg, ← DisKinematics.M2_def, M2_perNucleonKinematics,
    p_dot_q_perNucleonKinematics, Q2_perNucleonKinematics]
  ring

/-- The inelasticity is the same per nucleon and per nucleus: the factor `A⁻¹` cancels in
`y = p·q / p·k`. -/
@[simp]
lemma yInel_perNucleonKinematics : (perNucleonKinematics nuc K).yInel g = K.yInel g := by
  simp only [DisKinematics.yInel_def, perNucleonKinematics_p, perNucleonKinematics_q,
    perNucleonKinematics_k, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (by simp))

/-- **The per-nucleon momentum fraction is `A` times that of the nucleus**: `x = A x_A`, with
`x = Q² / (2 p_N·q)` and `x_A = Q² / (2 P_A·q)`. -/
@[simp]
theorem xBj_perNucleonKinematics :
    (perNucleonKinematics nuc K).xBj g = nuc.massNumber * K.xBj g := by
  rw [DisKinematics.xBj_def, DisKinematics.xBj_def, Q2_perNucleonKinematics,
    p_dot_q_perNucleonKinematics]
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rcases eq_or_ne (g K.p K.q) 0 with hpq | hpq
  · simp [hpq]
  field_simp

/-- **The hadronic invariant mass in the per-nucleon momentum fraction**: for a symmetric form and
a probe with `Q² ≠ 0`, `W² = M_A² + Q² (A / x - 1)`, where `W²` and `M_A²` are the invariant mass
of the final state and the mass of the nucleus. -/
theorem W2_eq_M2_add_Q2_mul_massNumber_div_xBj_perNucleonKinematics_sub_one (hg : g.IsSymm)
    (hQ : K.Q2 g ≠ 0) :
    K.W2 g = K.M2 g + K.Q2 g * (nuc.massNumber / (perNucleonKinematics nuc K).xBj g - 1) := by
  rw [xBj_perNucleonKinematics, DisKinematics.W2_eq_M2_add_Q2_mul_inv_xBj_sub_one g hg K hQ,
    div_mul_cancel_left₀ (by simp : (nuc.massNumber : ℝ) ≠ 0)]

/-- The per-nucleon momentum fraction is at most the mass number `A` exactly when the
Bjorken variable `x_A` of the nucleus is at most one. -/
lemma xBj_perNucleonKinematics_le_massNumber_iff :
    (perNucleonKinematics nuc K).xBj g ≤ nuc.massNumber ↔ K.xBj g ≤ 1 := by
  rw [xBj_perNucleonKinematics, mul_le_iff_le_one_right nuc.cast_massNumber_pos]

/-- The per-nucleon momentum fraction is positive exactly when the Bjorken variable `x_A` of the
nucleus is. -/
lemma xBj_perNucleonKinematics_pos_iff : 0 < (perNucleonKinematics nuc K).xBj g ↔ 0 < K.xBj g := by
  rw [xBj_perNucleonKinematics, mul_pos_iff_of_pos_left nuc.cast_massNumber_pos]

/-- **The support theorem, as an equivalence.** For a symmetric form and a spacelike probe, the
per-nucleon momentum fraction lies in `(0, A]` exactly when `P_A·q > 0` and the hadronic final
state is at or above the nuclear mass, `W² ≥ M_A²`. -/
theorem xBj_perNucleonKinematics_mem_Ioc_iff (hg : g.IsSymm) (hQ : 0 < K.Q2 g) :
    (perNucleonKinematics nuc K).xBj g ∈ Ioc (0 : ℝ) nuc.massNumber ↔
      0 < g K.p K.q ∧ K.M2 g ≤ K.W2 g := by
  rw [mem_Ioc, xBj_perNucleonKinematics_pos_iff, xBj_perNucleonKinematics_le_massNumber_iff,
    DisKinematics.xBj_pos_iff g K hQ]
  exact and_congr_right fun hpq => (DisKinematics.M2_le_W2_iff_xBj_le_one g hg K hpq).symm

/-- **The support theorem.** For a symmetric form, a spacelike probe and a hadronic final state at
or above the nuclear mass, `W² ≥ M_A²`, the per-nucleon momentum fraction `x = Q² / (2 p_N·q)`
lies in `(0, A]`, the support of a `NuclearPdf`. -/
theorem xBj_perNucleonKinematics_mem_Ioc (hg : g.IsSymm) (hQ : 0 < K.Q2 g)
    (hW : K.M2 g ≤ K.W2 g) :
    (perNucleonKinematics nuc K).xBj g ∈ Ioc (0 : ℝ) nuc.massNumber :=
  (xBj_perNucleonKinematics_mem_Ioc_iff nuc K g hg hQ).2
    ⟨DisKinematics.pq_pos_of_M2_le_W2 g hg K hQ hW, hW⟩

/-- **The support theorem without a symmetry assumption.** Every configuration satisfying the
bounds of `DisKinematics.BasicAssumptions` has its per-nucleon momentum fraction in `(0, A]`. -/
theorem xBj_perNucleonKinematics_mem_Ioc_of_basicAssumptions {g : Bilin V}
    {K : DisKinematics V} (h : K.BasicAssumptions g) (nuc : Nucleus) :
    (perNucleonKinematics nuc K).xBj g ∈ Ioc (0 : ℝ) nuc.massNumber := by
  rw [mem_Ioc, xBj_perNucleonKinematics_pos_iff, xBj_perNucleonKinematics_le_massNumber_iff]
  exact ⟨h.xBj_pos, h.xBj_le_one⟩

/-- **The upper end of the support is elastic scattering off the nucleus.** For a symmetric form
and `P_A·q ≠ 0`, the per-nucleon momentum fraction equals `A` exactly when `W² = M_A²`. -/
theorem xBj_perNucleonKinematics_eq_massNumber_iff (hg : g.IsSymm) (hpq : g K.p K.q ≠ 0) :
    (perNucleonKinematics nuc K).xBj g = nuc.massNumber ↔ K.W2 g = K.M2 g := by
  rw [xBj_perNucleonKinematics, mul_eq_left₀ (by simp),
    DisKinematics.W2_eq_M2_iff_xBj_eq_one g hg K hpq]

/-- **Support beyond unit momentum fraction is forbidden for a free nucleon.** For a symmetric
form and `P_A·q > 0`, the per-nucleon momentum fraction exceeds one exactly when the final state
of a free nucleon of momentum `p_N = P_A / A` absorbing `q` would lie below that nucleon's mass,
`(p_N + q)² < p_N²`, where `p_N² = M_A² / A²` (`M2_perNucleonKinematics`). -/
theorem one_lt_xBj_perNucleonKinematics_iff (hg : g.IsSymm) (hpq : 0 < g K.p K.q) :
    1 < (perNucleonKinematics nuc K).xBj g ↔
      (perNucleonKinematics nuc K).W2 g < (perNucleonKinematics nuc K).M2 g := by
  have hpq' : 0 < g (perNucleonKinematics nuc K).p (perNucleonKinematics nuc K).q := by
    rw [p_dot_q_perNucleonKinematics]
    exact mul_pos (inv_pos.2 nuc.cast_massNumber_pos) hpq
  rw [← not_le, ← not_le, DisKinematics.M2_le_W2_iff_xBj_le_one g hg _ hpq']

/-- For the deuteron, the per-nucleon momentum fraction of a configuration satisfying the bounds
of `DisKinematics.BasicAssumptions` is at most `2`. -/
theorem xBj_perNucleonKinematics_deuteron_le_two {g : Bilin V} {K : DisKinematics V}
    (h : K.BasicAssumptions g) : (perNucleonKinematics Nucleus.deuteron K).xBj g ≤ 2 := by
  simpa using (xBj_perNucleonKinematics_mem_Ioc_of_basicAssumptions h Nucleus.deuteron).2

/-- **The deuteron reaches beyond unit momentum fraction.** On `ℝ⁴` with the `+---` Minkowski form,
there is a configuration with massless leptons, a massive target and the bounds of
`DisKinematics.BasicAssumptions` whose per-nucleon momentum fraction for the deuteron exceeds one
(it is `3 / 2`), in the region `1 < x ≤ 2` that a free nucleon cannot reach. -/
theorem exists_one_lt_xBj_perNucleonKinematics_deuteron :
    ∃ K : DisKinematics (Fin 4 → ℝ), Witness.gFour K.k K.k = 0 ∧
      Witness.gFour K.kPrime K.kPrime = 0 ∧ 0 < K.M2 Witness.gFour ∧
      K.BasicAssumptions Witness.gFour ∧
      1 < (perNucleonKinematics Nucleus.deuteron K).xBj Witness.gFour := by
  -- `P_A = (2, 0, 0, 0)`, `k = (5/2, 3/2, 0, 2)`, `k' = (3/2, 3/2, 0, 0)`, `q = (1, 0, 0, 2)`:
  -- `Q² = 3`, `P_A·q = 2`, `P_A·k = 5`, so `x_A = 3/4`.
  refine ⟨⟨![2, 0, 0, 0], 0, ![5 / 2, 3 / 2, 0, 2], ![3 / 2, 3 / 2, 0, 0], ![1, 0, 0, 2],
    by ext i; fin_cases i <;> norm_num⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    norm_num [DisKinematics.M2_def, DisKinematics.Q2_def, xBj_perNucleonKinematics,
      DisKinematics.xBj_def]

end PDF
end Parton
end Particles
end EpsilonEridani

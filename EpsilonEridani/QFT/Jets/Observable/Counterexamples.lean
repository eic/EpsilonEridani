/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Observable.Basic
public import EpsilonEridani.QFT.Jets.Observable.Leading
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Unsafe observables

The safety conditions of `EpsilonEridani.QFT.Jets.Observable.Basic` are only meaningful together
with observables that fail them. This file records the standard ones.

* The particle multiplicity `particleMultiplicity s = (Multiset.card s : ℝ)` is neither collinear
  safe (`not_isCollinearSafe_particleMultiplicity`) nor infrared safe
  (`not_isInfraredSafe_particleMultiplicity`): a collinear splitting and a soft addition each add
  exactly one particle. Counting only the particles selected by a predicate `P` does not help: the
  count is collinear safe only when `P` selects nothing
  (`isCollinearSafe_particleMultiplicity_comp_filter_iff`), and infrared safe exactly when `P`
  selects no momentum near zero (`isInfraredSafe_particleMultiplicity_comp_filter_iff`).
* The leading-particle energy `leadingEnergy E`, the least upper bound of `0` and the values of an
  energy function `E` on the particles of a final state, is infrared safe whenever `E p → 0` as
  `p → 0` (`isInfraredSafe_leadingEnergy`), but for a nonzero linear energy functional it is not
  collinear safe (`not_isCollinearSafe_leadingEnergy`): splitting a particle of energy `E p ≥ 0`
  with fraction `z` replaces its contribution `E p` by `max z (1 - z) * E p`
  (`leadingEnergy_splitCollinear`), which for `z ∈ [0, 1]` is at most `E p`, so already
  `z = 1 / 2` on a single particle of positive energy witnesses the failure. The leading-particle
  energy is the energy of a leading particle `leadingParticles E 1 s`, or `0` if that energy is
  negative (`leadingEnergy_eq_of_mem_leadingParticles_one`).
* The number `thresholdCount E E₀ s` of particles whose energy exceeds a threshold `E₀` is, for a
  nonzero linear energy functional `E`, not collinear safe for any threshold
  (`not_isCollinearSafe_thresholdCount`): a particle of energy `2 (|E₀| + 1)` splits into two
  halves that are both above the threshold. For a nonzero linear energy functional continuous at
  `0` it is infrared safe exactly when the threshold is positive
  (`isInfraredSafe_thresholdCount_iff`):
  at a threshold `E₀ ≤ 0` arbitrarily soft particles of positive energy are counted
  (`not_isInfraredSafe_thresholdCount`). Weighting each particle by its energy instead of counting
  the particles above a threshold gives the energy sum `∑ E p`, which for an additive `E`, such as
  a linear one, is collinear safe (`isCollinearSafe_multisetSum_map`), and for a continuous
  additive `E` infrared and collinear safe (`isIRCSafe_multisetSum_map`).
* The invariant mass squared `leadingPairMassSq g E s` of the two most energetic particles
  `leadingParticles E 2 s` of a final state (`EpsilonEridani.QFT.Jets.Observable.Leading`;
  between particles of equal energy the choice of pair is unspecified) is, for a nonzero linear
  energy functional `E`, collinear safe if and only if the bilinear form `g` is alternating,
  `g q q = 0` for every `q`, so that every invariant mass vanishes
  (`isCollinearSafe_leadingPairMassSq_iff`). For the Minkowski metric it is therefore not
  collinear safe. The explicit witness (`not_isCollinearSafe_leadingPairMassSq_of_ne`) is a
  two-particle state `{p, q}` with `2 E q < E p` and `g (p + q) (p + q) ≠ g p p`: splitting `p`
  with `z = 1 / 2` makes the two halves of `p` the leading pair
  (`leadingPairMassSq_cons_cons_of_lt`), and changes the invariant mass squared of the leading
  pair from `g (p + q) (p + q)` to `g p p`.

## References

* G. Sterman and S. Weinberg, *Jets from Quantum Chromodynamics*,
  Phys. Rev. Lett. 39 (1977) 1436.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.
-/

public section

namespace EpsilonEridani.QFT.Jets

open Filter Topology

variable {V : Type*}

/-! ### Particle multiplicity -/

/-- The particle multiplicity of a final state: its number of particles, as a real number. -/
def particleMultiplicity : Observable V :=
  fun s => (Multiset.card s : ℝ)

theorem particleMultiplicity_def (s : Multiset V) :
    particleMultiplicity s = (Multiset.card s : ℝ) :=
  (rfl)

@[simp]
theorem particleMultiplicity_zero : particleMultiplicity (0 : Multiset V) = 0 := by
  simp [particleMultiplicity_def]

@[simp]
theorem particleMultiplicity_cons (p : V) (s : Multiset V) :
    particleMultiplicity (p ::ₘ s) = particleMultiplicity s + 1 := by
  simp [particleMultiplicity_def]

/-- The particle multiplicity of the union of two final states is the sum of their
multiplicities. -/
@[simp]
theorem particleMultiplicity_add (s t : Multiset V) :
    particleMultiplicity (s + t) = particleMultiplicity s + particleMultiplicity t := by
  simp [particleMultiplicity_def]

/-- The number of particles selected by a predicate is collinear safe exactly when the predicate
selects no momentum: splitting a selected momentum `p` in halves gives two equal fragments, both
selected or both dropped, so the count changes from `1` to `2` or `0`. -/
theorem isCollinearSafe_particleMultiplicity_comp_filter_iff [AddCommGroup V] [Module ℝ V]
    {P : V → Prop} [DecidablePred P] :
    IsCollinearSafe (fun s => particleMultiplicity (s.filter P)) ↔ ∀ p, ¬ P p := by
  refine ⟨fun h p hp => ?_, fun h => ?_⟩
  · have e := isCollinearSafe_def.1 h 0 p (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Multiset.filter_cons_of_pos _ hp] at e
    by_cases hhalf : P ((1 / 2 : ℝ) • p)
    · -- Both halves are selected: two particles against one.
      simp only [Multiset.filter_cons_of_pos _ hhalf, particleMultiplicity_cons] at e
      linarith
    · -- Neither half is selected: no particle against one.
      simp only [Multiset.filter_cons_of_neg _ hhalf, Multiset.filter_zero,
        particleMultiplicity_cons, particleMultiplicity_zero] at e
      linarith
  · have hO : (fun s : Multiset V => particleMultiplicity (s.filter P)) = fun _ => 0 := by
      ext s
      rw [Multiset.filter_eq_nil.2 fun p _ => h p, particleMultiplicity_zero]
    rw [hO]
    exact isCollinearSafe_const 0

/-- The number of particles selected by a predicate is infrared safe exactly when the predicate
selects no momentum in some neighbourhood of zero. -/
theorem isInfraredSafe_particleMultiplicity_comp_filter_iff [Zero V] [TopologicalSpace V]
    {P : V → Prop} [DecidablePred P] :
    IsInfraredSafe (fun s => particleMultiplicity (s.filter P)) ↔ ∀ᶠ p in 𝓝 (0 : V), ¬ P p := by
  refine ⟨fun h => ?_, fun h => isInfraredSafe_def.2 fun s => ?_⟩
  · have hev : ∀ᶠ p in 𝓝 (0 : V), particleMultiplicity ((p ::ₘ 0).filter P) < 1 / 2 :=
      (isInfraredSafe_def.1 h 0).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hev] with p hp hPp
    norm_num [Multiset.filter_singleton, hPp, particleMultiplicity_def] at hp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with p hp
    rw [Multiset.filter_cons_of_neg _ hp]

/-- The particle multiplicity is not collinear safe: splitting a particle adds one. -/
theorem not_isCollinearSafe_particleMultiplicity [AddCommGroup V] [Module ℝ V] :
    ¬ IsCollinearSafe (particleMultiplicity : Observable V) := fun h =>
  (isCollinearSafe_particleMultiplicity_comp_filter_iff (V := V) (P := fun _ => True)).1
    (by simpa using h) 0 trivial

/-- The particle multiplicity is not infrared safe: adding a momentum, however soft, adds one
particle. -/
theorem not_isInfraredSafe_particleMultiplicity [Zero V] [TopologicalSpace V] :
    ¬ IsInfraredSafe (particleMultiplicity : Observable V) := fun h =>
  (isInfraredSafe_particleMultiplicity_comp_filter_iff (V := V) (P := fun _ => True).1
    (by simpa using h)).self_of_nhds trivial

/-! ### The leading-particle energy -/

/-- The leading-particle energy of a final state: the least upper bound of `0` and the values of
the energy function `E` on its particles. For a nonnegative `E` on a nonempty final state this is
the energy of the most energetic particle; on the empty final state it is `0`. -/
noncomputable def leadingEnergy (E : V → ℝ) : Observable V :=
  fun s => (s.map E).fold max 0

@[simp]
theorem leadingEnergy_zero (E : V → ℝ) : leadingEnergy E 0 = 0 := by
  simp [leadingEnergy]

@[simp]
theorem leadingEnergy_cons (E : V → ℝ) (p : V) (s : Multiset V) :
    leadingEnergy E (p ::ₘ s) = max (E p) (leadingEnergy E s) := by
  simp [leadingEnergy, Multiset.fold_cons_left]

@[simp]
theorem leadingEnergy_singleton (E : V → ℝ) (p : V) : leadingEnergy E {p} = max (E p) 0 := by
  rw [← Multiset.cons_zero, leadingEnergy_cons, leadingEnergy_zero]

/-- The leading-particle energy is the least upper bound of `0` and the particle energies. -/
@[simp]
theorem leadingEnergy_le_iff {E : V → ℝ} {s : Multiset V} {c : ℝ} :
    leadingEnergy E s ≤ c ↔ 0 ≤ c ∧ ∀ p ∈ s, E p ≤ c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih => simp [ih, and_left_comm]

theorem leadingEnergy_nonneg (E : V → ℝ) (s : Multiset V) : 0 ≤ leadingEnergy E s :=
  (leadingEnergy_le_iff.1 le_rfl).1

theorem le_leadingEnergy {E : V → ℝ} {s : Multiset V} {p : V} (hp : p ∈ s) :
    E p ≤ leadingEnergy E s :=
  (leadingEnergy_le_iff.1 le_rfl).2 p hp

/-- The leading-particle energy is the energy of the leading particle, or `0` if that energy is
negative. -/
theorem leadingEnergy_eq_of_mem_leadingParticles_one {E : V → ℝ} {s : Multiset V} {a : V}
    (ha : a ∈ leadingParticles E 1 s) : leadingEnergy E s = max (E a) 0 :=
  le_antisymm (leadingEnergy_le_iff.2 ⟨le_max_right _ _, fun _ hp =>
      (le_of_mem_leadingParticles_one_of_mem ha hp).trans (le_max_left _ _)⟩)
    (max_le (le_leadingEnergy (Multiset.mem_of_le (leadingParticles_le E 1 s) ha))
      (leadingEnergy_nonneg E s))

/-- The leading-particle energy of the union of two final states is the larger of the two. -/
@[simp]
theorem leadingEnergy_add (E : V → ℝ) (s t : Multiset V) :
    leadingEnergy E (s + t) = max (leadingEnergy E s) (leadingEnergy E t) := by
  have := Multiset.fold_add max (0 : ℝ) 0 (s.map E) (t.map E)
  rwa [max_self, ← Multiset.map_add] at this

/-- The leading-particle energy is infrared safe for an energy function that vanishes in the
limit of vanishing momentum. -/
theorem isInfraredSafe_leadingEnergy [Zero V] [TopologicalSpace V] {E : V → ℝ}
    (hE : Tendsto E (𝓝 0) (𝓝 0)) : IsInfraredSafe (leadingEnergy E) := by
  refine isInfraredSafe_def.2 fun s => ?_
  simp only [leadingEnergy_cons]
  simpa [max_eq_right (leadingEnergy_nonneg E s)] using
    hE.max (tendsto_const_nhds (x := leadingEnergy E s))

section Linear

variable [AddCommGroup V] [Module ℝ V]

/-- The leading-particle energy after a collinear splitting of `p` in any final state `s`, for a
nonnegative energy `E p`: the pair `z • p`, `(1 - z) • p` contributes `max z (1 - z) * E p`, and
`s.erase p` is the rest of the state. When `p ∈ s` this replaces the contribution `E p` of `p`;
for `z ∈ [0, 1]` the new contribution is at most `E p`. -/
theorem leadingEnergy_splitCollinear [DecidableEq V] (E : V →ₗ[ℝ] ℝ) {p : V} (hp : 0 ≤ E p) {z : ℝ}
    (s : Multiset V) :
    leadingEnergy E (splitCollinear p z s) =
      max (max z (1 - z) * E p) (leadingEnergy E (s.erase p)) := by
  rw [splitCollinear_def, leadingEnergy_cons, leadingEnergy_cons, ← max_assoc, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← max_mul_of_nonneg _ _ hp]

/-- The leading-particle energy of a nonzero linear energy functional is not collinear safe:
splitting a single particle of positive energy into two halves halves the leading energy. -/
theorem not_isCollinearSafe_leadingEnergy {E : V →ₗ[ℝ] ℝ} (hE : E ≠ 0) :
    ¬ IsCollinearSafe (leadingEnergy E) := by
  intro h
  -- A particle of positive energy exists, since `E ≠ 0` and `E (-p) = -E p`.
  obtain ⟨p, hp⟩ : ∃ p, 0 < E p := by
    obtain ⟨q, hq⟩ := DFunLike.ne_iff.1 hE
    rcases (Ne.lt_or_gt hq : E q < 0 ∨ 0 < E q) with hq | hq
    · exact ⟨-q, by simpa using hq⟩
    · exact ⟨q, hq⟩
  classical
  have hz : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := isCollinearSafe_iff_splitCollinear.1 h {p} p (Multiset.mem_singleton_self p) _ hz
  rw [leadingEnergy_splitCollinear E hp.le, Multiset.erase_singleton, leadingEnergy_zero,
    leadingEnergy_singleton, max_eq_left hp.le] at this
  norm_num [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / 2 * E p)] at this
  linarith

end Linear

/-! ### The number of particles above an energy threshold -/

/-- The number of particles of a final state whose energy `E p` exceeds the threshold `E₀`, as a
real number. -/
noncomputable def thresholdCount (E : V → ℝ) (E₀ : ℝ) : Observable V :=
  fun s => (s.countP fun p => E₀ < E p : ℕ)

theorem thresholdCount_def (E : V → ℝ) (E₀ : ℝ) (s : Multiset V) :
    thresholdCount E E₀ s = (s.countP fun p => E₀ < E p : ℕ) :=
  (rfl)

@[simp]
theorem thresholdCount_zero (E : V → ℝ) (E₀ : ℝ) : thresholdCount E E₀ 0 = 0 := by
  simp [thresholdCount_def]

@[simp]
theorem thresholdCount_cons (E : V → ℝ) (E₀ : ℝ) (p : V) (s : Multiset V) :
    thresholdCount E E₀ (p ::ₘ s) = thresholdCount E E₀ s + if E₀ < E p then 1 else 0 := by
  by_cases h : E₀ < E p <;> simp [thresholdCount_def, h]

@[simp]
theorem thresholdCount_singleton (E : V → ℝ) (E₀ : ℝ) (p : V) :
    thresholdCount E E₀ {p} = if E₀ < E p then 1 else 0 := by
  rw [← Multiset.cons_zero, thresholdCount_cons, thresholdCount_zero, zero_add]

/-- The number of particles above a threshold in the union of two final states is the sum of the
two numbers. -/
@[simp]
theorem thresholdCount_add (E : V → ℝ) (E₀ : ℝ) (s t : Multiset V) :
    thresholdCount E E₀ (s + t) = thresholdCount E E₀ s + thresholdCount E E₀ t := by
  simp [thresholdCount_def]

/-- Above a positive threshold, the number of particles above it is infrared safe for an energy
function that vanishes in the limit of vanishing momentum: a soft enough added particle stays
below the threshold. -/
theorem isInfraredSafe_thresholdCount [Zero V] [TopologicalSpace V] {E : V → ℝ}
    (hE : Tendsto E (𝓝 0) (𝓝 0)) {E₀ : ℝ} (hE₀ : 0 < E₀) :
    IsInfraredSafe (thresholdCount E E₀) := by
  have h : thresholdCount E E₀ = fun s => particleMultiplicity (s.filter (E₀ < E ·)) :=
    funext fun s => by rw [thresholdCount_def, particleMultiplicity_def,
      Multiset.countP_eq_card_filter]
  rw [h]
  exact isInfraredSafe_particleMultiplicity_comp_filter_iff.2
    ((hE.eventually (eventually_lt_nhds hE₀)).mono fun _ h => not_lt.2 h.le)

section Linear

variable [AddCommGroup V] [Module ℝ V]

/-- The number of particles above an energy threshold is not collinear safe, whatever the
threshold, for a nonzero linear energy functional: a single particle of energy `2 (|E₀| + 1)`
splits into two halves of energy `|E₀| + 1`, both above the threshold. -/
theorem not_isCollinearSafe_thresholdCount {E : V →ₗ[ℝ] ℝ} (hE : E ≠ 0) (E₀ : ℝ) :
    ¬ IsCollinearSafe (thresholdCount E E₀) := by
  intro h
  obtain ⟨p, hp⟩ := LinearMap.surjective hE (2 * (|E₀| + 1))
  have := isCollinearSafe_def.1 h 0 p (1 / 2) ⟨by norm_num, by norm_num⟩
  have h₁ : E₀ < 1 / 2 * (2 * (|E₀| + 1)) := by linarith [le_abs_self E₀]
  have h₂ : E₀ < (1 - 1 / 2) * (2 * (|E₀| + 1)) := by linarith [le_abs_self E₀]
  have h₃ : E₀ < 2 * (|E₀| + 1) := by linarith [le_abs_self E₀, abs_nonneg E₀]
  simp only [thresholdCount_cons, thresholdCount_zero, map_smul, smul_eq_mul, hp, h₁, h₂, h₃,
    ↓reduceIte] at this
  norm_num at this

/-- At a threshold `E₀ ≤ 0`, the number of particles above it is not infrared safe for a nonzero
linear energy functional: the particles `t • p` with `E p = 1` and `t > 0` are arbitrarily soft and
are all counted. -/
theorem not_isInfraredSafe_thresholdCount [TopologicalSpace V] [ContinuousSMul ℝ V]
    {E : V →ₗ[ℝ] ℝ} (hE : E ≠ 0) {E₀ : ℝ} (hE₀ : E₀ ≤ 0) :
    ¬ IsInfraredSafe (thresholdCount E E₀) := by
  intro h
  obtain ⟨p, hp⟩ := LinearMap.surjective hE 1
  have hsoft : Tendsto (fun t : ℝ => t • p) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hcount : Tendsto (fun t : ℝ => thresholdCount E E₀ (t • p ::ₘ 0)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [hp, hE₀.trans_lt ht]
  have := tendsto_nhds_unique ((isInfraredSafe_def.1 h 0).comp hsoft) hcount
  simp at this

/-- For a nonzero linear energy functional that is continuous at `0`, the number of particles above
a threshold `E₀` is infrared safe if and only if the threshold is positive. -/
theorem isInfraredSafe_thresholdCount_iff [TopologicalSpace V] [ContinuousSMul ℝ V]
    {E : V →ₗ[ℝ] ℝ} (hE : E ≠ 0) (hc : Tendsto E (𝓝 0) (𝓝 0)) {E₀ : ℝ} :
    IsInfraredSafe (thresholdCount E E₀) ↔ 0 < E₀ :=
  ⟨fun h => not_le.1 fun hE₀ => not_isInfraredSafe_thresholdCount hE hE₀ h,
    isInfraredSafe_thresholdCount hc⟩

end Linear

/-! ### The invariant mass of the two most energetic particles -/

section Linear

variable [AddCommGroup V] [Module ℝ V] {β : Type*} [LinearOrder β]

/-- The invariant mass squared `g P P` of the total momentum `P` of the two most energetic
particles of a final state, as measured by an energy function `E`. A final state of at most two
particles is its own leading pair (`leadingParticles_of_card_le`); between particles of equal
energy the choice of pair is unspecified (`leadingParticles`), and it is determined when two
particles are strictly more energetic than the rest (`leadingPairMassSq_cons_cons_of_lt`). -/
noncomputable def leadingPairMassSq (g : LinearMap.BilinForm ℝ V) (E : V → β) : Observable V :=
  fun s => invariantMassSq g (leadingParticles E 2 s)

theorem leadingPairMassSq_def (g : LinearMap.BilinForm ℝ V) (E : V → β) (s : Multiset V) :
    leadingPairMassSq g E s = invariantMassSq g (leadingParticles E 2 s) :=
  (rfl)

@[simp]
theorem leadingPairMassSq_zero (g : LinearMap.BilinForm ℝ V) (E : V → β) :
    leadingPairMassSq g E 0 = 0 := by
  simp [leadingPairMassSq_def, invariantMassSq_def]

/-- A single particle is its own leading pair, so its leading-pair mass squared is `g p p`. -/
@[simp]
theorem leadingPairMassSq_singleton (g : LinearMap.BilinForm ℝ V) (E : V → β) (p : V) :
    leadingPairMassSq g E {p} = g p p := by
  rw [leadingPairMassSq_def, leadingParticles_of_card_le (by simp), invariantMassSq_def,
    Multiset.sum_singleton]

/-- A two-particle state is its own leading pair, so its leading-pair mass squared is the invariant
mass squared `g (p + q) (p + q)` of the pair. -/
@[simp]
theorem leadingPairMassSq_pair (g : LinearMap.BilinForm ℝ V) (E : V → β) (p q : V) :
    leadingPairMassSq g E (p ::ₘ {q}) = g (p + q) (p + q) := by
  rw [leadingPairMassSq_def, leadingParticles_of_card_le (by simp), invariantMassSq_def]
  simp

/-- When two particles `p` and `q` are each strictly more energetic than every particle of `s`,
they are the leading pair of `p ::ₘ q ::ₘ s`, whose invariant mass squared is
`g (p + q) (p + q)`. -/
theorem leadingPairMassSq_cons_cons_of_lt (g : LinearMap.BilinForm ℝ V) {E : V → β} {p q : V}
    {s : Multiset V} (hp : ∀ b ∈ s, E b < E p) (hq : ∀ b ∈ s, E b < E q) :
    leadingPairMassSq g E (p ::ₘ q ::ₘ s) = g (p + q) (p + q) := by
  have hs : p ::ₘ q ::ₘ s = (p ::ₘ {q}) + s := by simp
  have hlt : ∀ a ∈ p ::ₘ {q}, ∀ b ∈ s, E b < E a := by
    intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact hp
    · rw [Multiset.mem_singleton.1 ha]
      exact hq
  rw [leadingPairMassSq_def, hs, leadingParticles_add_of_lt (by simp) hlt, invariantMassSq_def]
  simp

/-- The invariant mass squared of the two most energetic particles is not collinear safe whenever
a two-particle state `{p, q}` with `2 E q < E p` has an invariant mass squared different from
`g p p`: splitting `p` with `z = 1 / 2` makes the two halves of `p` the leading pair, whose total
momentum is `p`. -/
theorem not_isCollinearSafe_leadingPairMassSq_of_ne {g : LinearMap.BilinForm ℝ V}
    {E : V →ₗ[ℝ] ℝ} {p q : V} (hpq : 2 * E q < E p) (hg : g (p + q) (p + q) ≠ g p p) :
    ¬ IsCollinearSafe (leadingPairMassSq g E) := by
  intro h
  have key := isCollinearSafe_def.1 h {q} p (1 / 2) ⟨by norm_num, by norm_num⟩
  -- Before the splitting, the state `{p, q}` is its own leading pair; after it, the two halves of
  -- `p` are strictly more energetic than `q`, and they are the leading pair.
  have h₁ : ∀ b ∈ ({q} : Multiset V), E b < E ((1 / 2 : ℝ) • p) := fun b hb => by
    rw [Multiset.mem_singleton.1 hb, map_smul, smul_eq_mul]
    linarith
  have h₂ : ∀ b ∈ ({q} : Multiset V), E b < E ((1 - 1 / 2 : ℝ) • p) := fun b hb => by
    rw [Multiset.mem_singleton.1 hb, map_smul, smul_eq_mul]
    linarith
  rw [leadingPairMassSq_pair, leadingPairMassSq_cons_cons_of_lt g h₁ h₂,
    smul_add_one_sub_smul] at key
  exact hg key.symm

/-- For a nonzero linear energy functional, the invariant mass squared of the two most energetic
particles is collinear safe if and only if the bilinear form `g` is alternating, that is, every
invariant mass squared `g q q` vanishes. In particular it is not collinear safe for the Minkowski
metric. -/
theorem isCollinearSafe_leadingPairMassSq_iff {g : LinearMap.BilinForm ℝ V}
    {E : V →ₗ[ℝ] ℝ} (hE : E ≠ 0) : IsCollinearSafe (leadingPairMassSq g E) ↔ g.IsAlt := by
  refine ⟨fun h => ?_, fun hg => isCollinearSafe_def.2 fun s p z _ => by
    simp [leadingPairMassSq_def, invariantMassSq_def, hg.self_eq_zero]⟩
  by_contra hg
  obtain ⟨q, hq⟩ : ∃ q, g q q ≠ 0 := by
    by_contra! H
    exact hg H
  -- A particle `p` more energetic than twice `q` and twice `2 • q`.
  obtain ⟨p₀, hp₀⟩ := LinearMap.surjective hE (4 * |E q| + 1)
  have hE₁ : 2 * E q < E p₀ := by rw [hp₀]; linarith [le_abs_self (E q), abs_nonneg (E q)]
  have hE₂ : 2 * E ((2 : ℝ) • q) < E p₀ := by
    rw [hp₀, map_smul, smul_eq_mul]; linarith [le_abs_self (E q), abs_nonneg (E q)]
  -- One of the two witnesses `{p₀, q}` and `{p₀, 2 • q}` changes the leading-pair mass.
  by_cases h₁ : g (p₀ + q) (p₀ + q) = g p₀ p₀
  · refine not_isCollinearSafe_leadingPairMassSq_of_ne hE₂ (fun h₂ => hq ?_) h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h₁ h₂
    linarith
  · exact not_isCollinearSafe_leadingPairMassSq_of_ne hE₁ h₁ h

end Linear

end EpsilonEridani.QFT.Jets

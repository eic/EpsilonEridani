/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.MassShell
public import EpsilonEridani.QFT.Jets.Observable.Recombination

/-!
# The `E`, `p` and `E₀` recombination schemes

The `E` scheme merges two pseudojets by adding their momenta, so the merged pseudojet of two
massless momenta is massive. The `p` and `E₀` schemes instead aim at a massless pseudojet, and to
do so they need a frame: relative to a frame `F` with energy `E` and spatial part `s ↦ s_s`, write
`s = a + b` for the sum of the pair.

* The **`p` scheme** `Frame.pScheme F` keeps the spatial part `s_s` and replaces the energy by the
  spatial norm `|s_s|`: the merged pseudojet is `F.onShellMomentum 0 s`
  (`Frame.pScheme_merge_eq_onShellMomentum`).
* The **`E₀` scheme** `Frame.e0Scheme F` keeps the energy `E(s)` and rescales the spatial part to
  `(E(s) / |s_s|) • s_s`, so that its spatial norm is `|E(s)|` when `|s_s| ≠ 0` (the rescaling
  factor is `0` otherwise).

For a symmetric `g` that is nonpositive on the spatial part of the sum, as for a Minkowski form,
the `p`-scheme pseudojet is massless (`Frame.apply_pScheme_merge_self_eq_zero`). The `E₀`-scheme
pseudojet is massless when `g` is negative on the spatial part of the sum, which for a Minkowski
form means that the sum has a nonzero spatial part
(`Frame.apply_e0Scheme_merge_self_eq_zero`). When the sum is at rest, the `E₀` scheme returns the
sum itself (`Frame.e0Scheme_merge_eq_add_iff`), a pseudojet at rest; for instance, two
back-to-back photons merge into a massive pseudojet
(`Frame.Witness.e0Scheme_merge_backToBack_restFrameWit`).

## Main statements

In the `E` scheme, each merge weakly decreases the sum of absolute energies of the pseudojets
(`Frame.sum_abs_energy_eScheme_merge_cons_le`).

The `p` and `E₀` schemes are symmetric and positively homogeneous of degree one
(`Frame.isPosHomogeneous_pScheme`, `Frame.isPosHomogeneous_e0Scheme`), but neither is additive
unless every momentum has spatial norm zero (for a Minkowski form: unless `V` has no spatial
directions): `Frame.isAdditive_pScheme_iff` and `Frame.isAdditive_e0Scheme_iff` show that either
scheme is additive exactly when every momentum has spatial norm zero. The `p` scheme is never
unital, and the `E₀` scheme is not unital as soon as some momentum has a nonzero spatial part
(`Frame.not_isUnital_pScheme`, `Frame.not_isUnital_e0Scheme`), so neither is collinear exact on
all of `V`. Merging two back-to-back photons by the `p` scheme gives the zero momentum
(`Frame.Witness.pScheme_merge_backToBack_restFrameWit`), although each photon merges with a
vanishing momentum into itself, so in the rest frame of the `+--` Minkowski form the `p` scheme is
not additive (`Frame.Witness.not_isAdditive_pScheme_restFrameWit`); nor is the `E₀` scheme
(`Frame.Witness.not_isAdditive_e0Scheme_restFrameWit`).

What survives, for a symmetric `g`, is exactness on the massless momenta of nonnegative (for `E₀`,
positive) energy. A `p`-scheme merge returns
the sum of the pair exactly when the spatial norm of the sum equals its energy
(`Frame.pScheme_merge_eq_add_iff`), and an `E₀`-scheme merge exactly when the sum is at rest or
has nonzero spatial norm equal to its energy (`Frame.e0Scheme_merge_eq_add_iff`). Each scheme is
therefore collinear exact on a set exactly when every member satisfies the same condition
(`Frame.isCollinearExactOn_pScheme_iff`, `Frame.isCollinearExactOn_e0Scheme_iff`); in particular
the `p` scheme is collinear exact on the massless momenta of nonnegative energy
(`Frame.isCollinearExactOn_pScheme`) and the `E₀` scheme on those of positive energy
(`Frame.isCollinearExactOn_e0Scheme`); these sets are closed under positive rescaling, as the
schemes are positively homogeneous. The safety of the observables built from the merged pseudojets
then goes through this exactness relative to the frame
(`RecombinationScheme.isCollinearExactOn_iff_of_merge_eq`) rather than through additivity:

* for a symmetric `g`, an observable unchanged when a pair of parallel massless momenta is replaced
  by its merged pseudojet is invariant under the collinear splittings of every massless momentum
  of nonnegative (for `E₀`, positive) energy (`Frame.apply_smul_cons_one_sub_smul_cons_of_pScheme`,
  `Frame.apply_smul_cons_one_sub_smul_cons_of_e0Scheme`);
* on a finite-dimensional `V`, merging a fixed pseudojet by the `p` scheme is continuous in the
  other momentum (`Frame.continuous_pScheme_merge`), and by the `E₀` scheme wherever the sum has
  nonzero spatial norm (`Frame.continuousAt_e0Scheme_merge`), so an observable that absorbs a soft
  momentum by merging it into a pseudojet of spatial norm equal to its energy, positive for `E₀`
  (for a symmetric `g`, a massless pseudojet of nonnegative, respectively positive, energy), and
  that is continuous at that pseudojet, has the infrared limit there
  (`Frame.tendsto_cons_of_pScheme_merge`, `Frame.tendsto_cons_of_e0Scheme_merge`).

## References

* S. Bethke, Z. Kunszt, D. E. Soper and W. J. Stirling, *New jet cluster algorithms:
  next-to-leading order QCD and hadronization corrections*, Nucl. Phys. B 370 (1992) 310.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

namespace Frame

variable (F : Frame g)

/-! ### The `E` scheme -/

/-- Merging two pseudojets in the `E` scheme cannot increase the sum of absolute energies. -/
theorem sum_abs_energy_eScheme_merge_cons_le (a b : V) (r : Multiset V) :
    (((eScheme V).merge a b ::ₘ r).map fun p => |F.energy p|).sum ≤
      ((a ::ₘ b ::ₘ r).map fun p => |F.energy p|).sum := by
  simpa only [eScheme_merge, map_add, Multiset.map_cons, Multiset.sum_cons, add_assoc] using
    add_le_add_left (abs_add_le (F.energy a) (F.energy b)) (r.map fun p => |F.energy p|).sum

/-! ### The `p` scheme -/

/-- The `p` scheme relative to the frame `F`: the merged pseudojet of `a` and `b` has the spatial
part of `a + b` and energy equal to its spatial norm, so it is massless for a Minkowski form. -/
def pScheme : RecombinationScheme V where
  merge a b := F.onShellMomentum 0 (a + b)
  merge_comm a b := by rw [add_comm a b]

/-- The `p`-scheme pseudojet is the momentum of mass zero with the spatial part of the sum. -/
theorem pScheme_merge_eq_onShellMomentum (a b : V) :
    F.pScheme.merge a b = F.onShellMomentum 0 (a + b) :=
  (rfl)

theorem pScheme_merge (a b : V) :
    F.pScheme.merge a b =
      (F.spatialNorm (a + b) / Real.sqrt (g F.n F.n)) • F.n + F.spatialPart (a + b) := by
  rw [pScheme_merge_eq_onShellMomentum, onShellMomentum_def, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (F.spatialNorm_nonneg _)]

/-- The `p` scheme gives the merged pseudojet the spatial norm of the sum as its energy. -/
@[simp]
theorem energy_pScheme_merge (a b : V) :
    F.energy (F.pScheme.merge a b) = F.spatialNorm (a + b) := by
  rw [pScheme_merge_eq_onShellMomentum, energy_onShellMomentum, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (F.spatialNorm_nonneg _)]

/-- The `p` scheme keeps the spatial part of the sum. -/
@[simp]
theorem spatialPart_pScheme_merge (a b : V) :
    F.spatialPart (F.pScheme.merge a b) = F.spatialPart (a + b) :=
  F.spatialPart_onShellMomentum 0 (a + b)

@[simp]
theorem spatialNorm_pScheme_merge (a b : V) :
    F.spatialNorm (F.pScheme.merge a b) = F.spatialNorm (a + b) :=
  F.spatialNorm_onShellMomentum 0 (a + b)

/-- For a symmetric `g` that is nonpositive on the spatial part of the sum, as for a Minkowski
form, the `p`-scheme pseudojet is massless. -/
theorem apply_pScheme_merge_self_eq_zero (hg : g.IsSymm) {a b : V}
    (hs : g (F.spatialPart (a + b)) (F.spatialPart (a + b)) ≤ 0) :
    g (F.pScheme.merge a b) (F.pScheme.merge a b) = 0 := by
  rw [pScheme_merge_eq_onShellMomentum, F.apply_onShellMomentum_self hg hs, zero_pow two_ne_zero]

/-- The `p` scheme returns the sum of the pair exactly when the spatial norm of the sum equals its
energy. -/
theorem pScheme_merge_eq_add_iff {a b : V} :
    F.pScheme.merge a b = a + b ↔ F.spatialNorm (a + b) = F.energy (a + b) := by
  refine ⟨fun h => ?_, fun h => F.eq_of_energy_eq_of_spatialPart_eq ?_ ?_⟩
  · rw [← energy_pScheme_merge, h]
  · rw [energy_pScheme_merge, h]
  · rw [spatialPart_pScheme_merge]

/-- The `p` scheme is positively homogeneous of degree one. -/
theorem isPosHomogeneous_pScheme : F.pScheme.IsPosHomogeneous :=
  RecombinationScheme.isPosHomogeneous_def.2 fun c hc a b => by
    simp only [pScheme_merge, ← smul_add, spatialNorm_smul, abs_of_pos hc, map_smul]
    rw [smul_add, smul_smul, mul_div_assoc]

/-- The `p` scheme is additive exactly when every momentum has spatial norm zero. Splitting the
sum `0 = p + (-p)` witnesses the failure for a momentum `p` of nonzero spatial norm: the merged
pseudojets of `p` and of `-p` each carry the energy `|p_s|`, while that of `0` carries none. -/
theorem isAdditive_pScheme_iff : F.pScheme.IsAdditive ↔ ∀ p : V, F.spatialNorm p = 0 := by
  rw [RecombinationScheme.isAdditive_def]
  refine ⟨fun h p => ?_, fun h a₁ a₂ b₁ b₂ => ?_⟩
  · have hE := congrArg F.energy (h p (-p) 0 0)
    simp only [add_neg_cancel, add_zero, energy_pScheme_merge, spatialNorm_zero, map_add,
      spatialNorm_neg] at hE
    linarith
  · simp only [pScheme_merge, h, zero_div, zero_smul, zero_add, ← map_add]
    congr 1
    abel

/-- The `p` scheme is not unital: merging a vanishing momentum into the frame vector, which has
no spatial part, gives the zero momentum. -/
theorem not_isUnital_pScheme : ¬ F.pScheme.IsUnital := fun h => by
  have hE := congrArg F.energy (h.merge_zero_right F.n)
  rw [energy_pScheme_merge, add_zero, spatialNorm_n] at hE
  exact F.energy_n_pos.ne hE

/-- The `p` scheme is not collinear exact on the whole momentum space. -/
theorem not_isCollinearExact_pScheme : ¬ F.pScheme.IsCollinearExact := fun h =>
  F.not_isUnital_pScheme h.isUnital

/-- The `p` scheme is collinear exact on a set exactly when the spatial norm of each of its members
equals its energy. -/
theorem isCollinearExactOn_pScheme_iff {S : Set V} :
    F.pScheme.IsCollinearExactOn S ↔ ∀ p ∈ S, F.spatialNorm p = F.energy p := by
  refine (RecombinationScheme.isCollinearExactOn_iff_of_merge_eq (f := (F.pScheme.merge · 0))
    fun a b => by rw [pScheme_merge, pScheme_merge, add_zero]).trans (forall₂_congr fun p _ => ?_)
  have h := F.pScheme_merge_eq_add_iff (a := p) (b := 0)
  rwa [add_zero] at h

/-- For a symmetric `g`, the `p` scheme is collinear exact on the massless momenta of nonnegative
energy. -/
theorem isCollinearExactOn_pScheme (hg : g.IsSymm) :
    F.pScheme.IsCollinearExactOn {p | g p p = 0 ∧ 0 ≤ F.energy p} :=
  F.isCollinearExactOn_pScheme_iff.2 fun _ hp => F.spatialNorm_eq_energy_of_massless hg hp.1 hp.2

/-! ### The `E₀` scheme -/

/-- The `E₀` scheme relative to the frame `F`: the merged pseudojet of `a` and `b` has the energy
of `a + b` and, as its spatial part, the spatial part of `a + b` multiplied by the ratio of the
energy of `a + b` to its spatial norm. When the sum has nonzero spatial norm, the merged
pseudojet has spatial norm equal to the absolute value of the energy of `a + b`, with its
direction reversed when that energy is negative, and for a Minkowski form it is massless. When
the sum has spatial norm zero the rescaling factor is `0` by Lean's convention for division by
zero, and the merge returns the energy component of `a + b` alone, a pseudojet at rest that is
massive when its energy is nonzero. -/
def e0Scheme : RecombinationScheme V where
  merge a b := (F.energy (a + b) / Real.sqrt (g F.n F.n)) • F.n +
    (F.energy (a + b) / F.spatialNorm (a + b)) • F.spatialPart (a + b)
  merge_comm a b := by rw [add_comm a b]

theorem e0Scheme_merge (a b : V) :
    F.e0Scheme.merge a b = (F.energy (a + b) / Real.sqrt (g F.n F.n)) • F.n +
      (F.energy (a + b) / F.spatialNorm (a + b)) • F.spatialPart (a + b) :=
  (rfl)

/-- The `E₀` scheme keeps the energy of the sum. -/
@[simp]
theorem energy_e0Scheme_merge (a b : V) :
    F.energy (F.e0Scheme.merge a b) = F.energy (a + b) := by
  simp [e0Scheme_merge, (Real.sqrt_pos.2 F.timelike).ne']

/-- The `E₀` scheme rescales the spatial part of the sum by the energy over the spatial norm. -/
@[simp]
theorem spatialPart_e0Scheme_merge (a b : V) :
    F.spatialPart (F.e0Scheme.merge a b) =
      (F.energy (a + b) / F.spatialNorm (a + b)) • F.spatialPart (a + b) := by
  simp [e0Scheme_merge]

/-- When the sum has nonzero spatial norm, the `E₀`-scheme pseudojet has spatial norm equal to the
absolute value of the energy. -/
theorem spatialNorm_e0Scheme_merge {a b : V} (h : F.spatialNorm (a + b) ≠ 0) :
    F.spatialNorm (F.e0Scheme.merge a b) = |F.energy (a + b)| := by
  rw [← spatialNorm_spatialPart, spatialPart_e0Scheme_merge, spatialNorm_smul,
    spatialNorm_spatialPart]
  simp [abs_div, abs_of_nonneg (F.spatialNorm_nonneg _), h]

/-- For a symmetric `g` that is negative on the spatial part of the sum, as for a Minkowski form
when the sum has a nonzero spatial part, the `E₀`-scheme pseudojet is massless. -/
theorem apply_e0Scheme_merge_self_eq_zero (hg : g.IsSymm) {a b : V}
    (hs : g (F.spatialPart (a + b)) (F.spatialPart (a + b)) < 0) :
    g (F.e0Scheme.merge a b) (F.e0Scheme.merge a b) = 0 := by
  have hN : F.spatialNorm (a + b) ≠ 0 := ((F.spatialNorm_pos_iff _).2 hs).ne'
  -- The spatial part `s_s` of the sum has `g s_s s_s = -|s_s|²` ...
  have hsq : g (F.spatialPart (a + b)) (F.spatialPart (a + b)) = -F.spatialNorm (a + b) ^ 2 := by
    rw [F.spatialNorm_sq hs.le, neg_neg]
  -- ... so the merged spatial part `(E / |s_s|) • s_s` pairs with itself to `-E²`.
  have hm : g (F.spatialPart (F.e0Scheme.merge a b)) (F.spatialPart (F.e0Scheme.merge a b)) =
      -F.energy (a + b) ^ 2 := by
    simp only [spatialPart_e0Scheme_merge, map_smul, LinearMap.smul_apply, smul_eq_mul, hsq]
    field_simp
  -- With `g m_s m_s = g m m - E(m)²` and `E(m) = E`, this leaves `g m m = 0`.
  have h := F.spatialPart_pairing_spatialPart hg (F.e0Scheme.merge a b) (F.e0Scheme.merge a b)
  rw [hm, energy_e0Scheme_merge] at h
  linarith

/-- The `E₀` scheme returns the sum of the pair exactly when the sum is at rest, or has nonzero
spatial norm equal to its energy. At spatial norm zero the merge drops the spatial part of the sum,
so it returns the sum only when that spatial part vanishes. -/
theorem e0Scheme_merge_eq_add_iff {a b : V} :
    F.e0Scheme.merge a b = a + b ↔ F.spatialPart (a + b) = 0 ∨
      (F.spatialNorm (a + b) ≠ 0 ∧ F.spatialNorm (a + b) = F.energy (a + b)) := by
  by_cases h : F.spatialNorm (a + b) = 0
  · have hm : F.spatialPart (F.e0Scheme.merge a b) = 0 := by
      rw [spatialPart_e0Scheme_merge, h, div_zero, zero_smul]
    simp only [h, ne_eq, not_true_eq_false, false_and, or_false]
    refine ⟨fun hab => ?_, fun hs => F.eq_of_energy_eq_of_spatialPart_eq ?_ ?_⟩
    · rw [← hab, hm]
    · rw [energy_e0Scheme_merge]
    · rw [hm, hs]
  have hsp : F.spatialPart (a + b) ≠ 0 := fun h0 =>
    h (F.spatialNorm_eq_zero_of_spatialPart_eq_zero h0)
  simp only [hsp, ne_eq, h, not_false_eq_true, true_and, false_or]
  refine ⟨fun hm => ?_, fun hE => F.eq_of_energy_eq_of_spatialPart_eq ?_ ?_⟩
  · have hs := congrArg F.spatialPart hm
    rw [spatialPart_e0Scheme_merge] at hs
    have h1 : (F.energy (a + b) / F.spatialNorm (a + b) - 1) • F.spatialPart (a + b) = 0 := by
      rw [sub_smul, one_smul, hs, sub_self]
    rcases smul_eq_zero.1 h1 with h1 | h1
    · rw [sub_eq_zero, div_eq_one_iff_eq h] at h1
      exact h1.symm
    · exact absurd h1 hsp
  · rw [energy_e0Scheme_merge]
  · rw [spatialPart_e0Scheme_merge, ← hE, div_self h, one_smul]

/-- The `E₀` scheme is positively homogeneous of degree one. -/
theorem isPosHomogeneous_e0Scheme : F.e0Scheme.IsPosHomogeneous :=
  RecombinationScheme.isPosHomogeneous_def.2 fun c hc a b => by
    simp only [e0Scheme_merge, ← smul_add, spatialNorm_smul, abs_of_pos hc, map_smul, smul_eq_mul,
      mul_div_mul_left _ _ hc.ne']
    module

/-- The `E₀` scheme is additive exactly when every momentum has spatial norm zero. For a momentum
`p` of nonzero spatial norm, merging `n + p_s` with a vanishing momentum gives a pseudojet with a
nonzero spatial part, while the merged pseudojets of `n` and of `p_s` have none. -/
theorem isAdditive_e0Scheme_iff : F.e0Scheme.IsAdditive ↔ ∀ p : V, F.spatialNorm p = 0 := by
  rw [RecombinationScheme.isAdditive_def]
  refine ⟨fun h p => by_contra fun hp => ?_, fun h a₁ a₂ b₁ b₂ => ?_⟩
  · have hk : F.spatialNorm (F.n + F.spatialPart p) = F.spatialNorm p := by
      rw [← spatialNorm_spatialPart]
      simp
    have hs := congrArg F.spatialPart (h F.n (F.spatialPart p) 0 0)
    simp only [add_zero, spatialPart_e0Scheme_merge, map_add, spatialPart_n, energy_spatialPart,
      spatialPart_spatialPart, zero_add, hk, zero_div, zero_smul, smul_zero] at hs
    rw [energy_n, smul_eq_zero, div_eq_zero_iff] at hs
    rcases hs with (hs | hs) | hs
    · exact (Real.sqrt_pos.2 F.timelike).ne' hs
    · exact hp hs
    · exact hp (F.spatialNorm_eq_zero_of_spatialPart_eq_zero hs)
  · simp only [e0Scheme_merge, h, div_zero, zero_smul, add_zero, map_add, add_div, add_smul]
    abel

/-- The `E₀` scheme is not unital when some momentum has a nonzero spatial part: merging a
vanishing momentum into that spatial part, which carries no energy, gives the zero momentum. -/
theorem not_isUnital_e0Scheme {p : V} (hp : F.spatialPart p ≠ 0) : ¬ F.e0Scheme.IsUnital :=
  fun h => hp (by
    simpa [eq_comm] using congrArg F.spatialPart (h.merge_zero_right (F.spatialPart p)))

/-- The `E₀` scheme is not collinear exact on the whole momentum space when some momentum has a
nonzero spatial part. -/
theorem not_isCollinearExact_e0Scheme {p : V} (hp : F.spatialPart p ≠ 0) :
    ¬ F.e0Scheme.IsCollinearExact := fun h =>
  F.not_isUnital_e0Scheme hp h.isUnital

/-- The `E₀` scheme is collinear exact on a set exactly when each of its members is at rest, or has
nonzero spatial norm equal to its energy. -/
theorem isCollinearExactOn_e0Scheme_iff {S : Set V} :
    F.e0Scheme.IsCollinearExactOn S ↔ ∀ p ∈ S, F.spatialPart p = 0 ∨
      (F.spatialNorm p ≠ 0 ∧ F.spatialNorm p = F.energy p) := by
  refine (RecombinationScheme.isCollinearExactOn_iff_of_merge_eq (f := (F.e0Scheme.merge · 0))
    fun a b => by rw [e0Scheme_merge, e0Scheme_merge, add_zero]).trans (forall₂_congr fun p _ => ?_)
  have h := F.e0Scheme_merge_eq_add_iff (a := p) (b := 0)
  rwa [add_zero] at h

/-- For a symmetric `g`, the `E₀` scheme is collinear exact on the massless momenta of positive
energy. -/
theorem isCollinearExactOn_e0Scheme (hg : g.IsSymm) :
    F.e0Scheme.IsCollinearExactOn {p | g p p = 0 ∧ 0 < F.energy p} :=
  F.isCollinearExactOn_e0Scheme_iff.2 fun _ hp =>
    have h := F.spatialNorm_eq_energy_of_massless hg hp.1 hp.2.le
    Or.inr ⟨h ▸ hp.2.ne', h⟩

/-! ### Safety of the observables built from the merged pseudojets -/

/-- The massless momenta whose energy satisfies `P` are closed under positive rescaling when `P`
is. -/
private theorem smul_mem_massless {P : ℝ → Prop} (hP : IsPosScaleClosed P) :
    IsPosScaleClosed (· ∈ {p : V | g p p = 0 ∧ P (F.energy p)}) := by
  have hg : IsPosScaleClosed fun p : V => g p p = 0 :=
    isPosScaleClosed_def.2 fun _ _ _ hp => by simp [hp]
  have hE : IsPosScaleClosed fun p : V => P (F.energy p) :=
    isPosScaleClosed_def.2 fun _ hc _ hp => by simpa using hP.smul hc hp
  simpa only [Set.mem_ofPred_eq] using hg.and hE

variable {X : Type*}

/-- For a symmetric `g`, an observable unchanged when a pair of parallel massless momenta of
nonnegative energy is replaced by its `p`-scheme pseudojet is invariant under the collinear
splittings of every massless momentum of nonnegative energy. -/
theorem apply_smul_cons_one_sub_smul_cons_of_pScheme (hg : g.IsSymm) {J : Multiset V → X}
    (s : Multiset V)
    (hJ : ∀ a : V, g a a = 0 → 0 ≤ F.energy a → ∀ t : ℝ, 0 ≤ t →
      J (a ::ₘ t • a ::ₘ s) = J (F.pScheme.merge a (t • a) ::ₘ s))
    {p : V} (hp : g p p = 0) (hE : 0 ≤ F.energy p) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    J (z • p ::ₘ (1 - z) • p ::ₘ s) = J (p ::ₘ s) :=
  (F.isCollinearExactOn_pScheme hg).apply_smul_cons_one_sub_smul_cons
    (F.smul_mem_massless (isPosScaleClosed_def.2 fun _ hc _ hE => by
      simpa only [smul_eq_mul] using mul_nonneg hc.le hE)) s
    (fun a ha => hJ a ha.1 ha.2) ⟨hp, hE⟩ hz

/-- For a symmetric `g`, an observable unchanged when a pair of parallel massless momenta of
positive energy is replaced by its `E₀`-scheme pseudojet is invariant under the collinear
splittings of every massless momentum of positive energy. -/
theorem apply_smul_cons_one_sub_smul_cons_of_e0Scheme (hg : g.IsSymm) {J : Multiset V → X}
    (s : Multiset V)
    (hJ : ∀ a : V, g a a = 0 → 0 < F.energy a → ∀ t : ℝ, 0 ≤ t →
      J (a ::ₘ t • a ::ₘ s) = J (F.e0Scheme.merge a (t • a) ::ₘ s))
    {p : V} (hp : g p p = 0) (hE : 0 < F.energy p) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    J (z • p ::ₘ (1 - z) • p ::ₘ s) = J (p ::ₘ s) :=
  (F.isCollinearExactOn_e0Scheme hg).apply_smul_cons_one_sub_smul_cons
    (F.smul_mem_massless (isPosScaleClosed_def.2 fun _ hc _ hE => by
      simpa only [smul_eq_mul] using mul_pos hc hE)) s
    (fun a ha => hJ a ha.1 ha.2) ⟨hp, hE⟩ hz

section Continuity

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]

/-- The canonical module topology makes addition continuous. -/
private local instance : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V

/-- On a finite-dimensional momentum space with its canonical topology, merging a fixed pseudojet
by the `p` scheme is continuous in the other momentum. -/
theorem continuous_pScheme_merge (a : V) : Continuous (F.pScheme.merge a) := by
  rw [funext (F.pScheme_merge_eq_onShellMomentum a)]
  exact (F.continuous_onShellMomentum 0).comp (continuous_const_add a)

/-- On a finite-dimensional momentum space with its canonical topology, merging a fixed pseudojet
`a` by the `E₀` scheme is continuous in the other momentum `b` wherever `a + b` has nonzero
spatial norm. -/
theorem continuousAt_e0Scheme_merge {a b : V} (h : F.spatialNorm (a + b) ≠ 0) :
    ContinuousAt (F.e0Scheme.merge a) b := by
  rw [funext (F.e0Scheme_merge a)]
  have ha : Continuous fun b : V => a + b := continuous_const_add a
  have hE := F.continuous_energy.comp ha
  exact (((hE.div_const _).smul continuous_const).continuousAt).add
    ((hE.continuousAt.div (F.continuous_spatialNorm.comp ha).continuousAt h).smul
      (F.continuous_spatialPart.comp ha).continuousAt)

variable [TopologicalSpace X]

/-- An observable `J` that near `p = 0` absorbs the added momentum `p` by merging it, in the `p`
scheme, into a pseudojet `a` of spatial norm equal to its energy (for a symmetric `g`, a massless
pseudojet of nonnegative energy, by `Frame.spatialNorm_eq_energy_of_massless`), and that is
continuous at `a`, tends to `J (a ::ₘ t)` as `p` tends to `0`. -/
theorem tendsto_cons_of_pScheme_merge {J : Multiset V → X} {a : V}
    {t : Multiset V} (ha : F.spatialNorm a = F.energy a)
    (hJc : ContinuousAt (fun v : V => J (v ::ₘ t)) a)
    (hJ : ∀ᶠ p : V in 𝓝 0, J (p ::ₘ a ::ₘ t) = J (F.pScheme.merge a p ::ₘ t)) :
    Tendsto (fun p : V => J (p ::ₘ a ::ₘ t)) (𝓝 0) (𝓝 (J (a ::ₘ t))) :=
  RecombinationScheme.tendsto_cons_of_merge_zero
    ((F.pScheme_merge_eq_add_iff.2 (by rwa [add_zero])).trans (add_zero a))
    (F.continuous_pScheme_merge a).continuousAt hJc hJ

/-- An observable `J` that near `p = 0` absorbs the added momentum `p` by merging it, in the `E₀`
scheme, into a pseudojet `a` of positive energy equal to its spatial norm (for a symmetric `g`, a
massless pseudojet of positive energy, by `Frame.spatialNorm_eq_energy_of_massless`), and that is
continuous at `a`, tends to `J (a ::ₘ t)` as `p` tends to `0`. -/
theorem tendsto_cons_of_e0Scheme_merge {J : Multiset V → X} {a : V}
    {t : Multiset V} (ha : F.spatialNorm a = F.energy a) (hE : 0 < F.energy a)
    (hJc : ContinuousAt (fun v : V => J (v ::ₘ t)) a)
    (hJ : ∀ᶠ p : V in 𝓝 0, J (p ::ₘ a ::ₘ t) = J (F.e0Scheme.merge a p ::ₘ t)) :
    Tendsto (fun p : V => J (p ::ₘ a ::ₘ t)) (𝓝 0) (𝓝 (J (a ::ₘ t))) := by
  have hn : F.spatialNorm (a + 0) ≠ 0 := by
    rw [add_zero, ha]
    exact hE.ne'
  exact RecombinationScheme.tendsto_cons_of_merge_zero
    ((F.e0Scheme_merge_eq_add_iff.2 (.inr ⟨hn, by rwa [add_zero]⟩)).trans (add_zero a))
    (F.continuousAt_e0Scheme_merge hn) hJc hJ

end Continuity

end Frame

end Jets
end QFT
end EpsilonEridani

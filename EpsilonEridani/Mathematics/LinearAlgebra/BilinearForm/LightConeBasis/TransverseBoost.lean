/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Transverse boosts of a light-cone basis

A light-cone basis `(n₊, n₋)` (`LinearMap.BilinForm.LightConeBasis`) aligned with a hadron
moving along `n₊` is not fixed by the direction of the hadron alone. For a reflexive form `B` and
a transverse vector `a`, the pair

  `(n₊, n₋ + a - ½ (a · a) n₊)`

is again a light-cone basis with the same `n₊` (`LightConeBasis.transverseBoost`). In Minkowski
space the change of frame it describes is a *transverse boost*, a null rotation about `n₊`: one of
the light-front Galilean transformations of Kogut and Soper, which together with the boosts along
the light-cone axis (`LightConeBasis.rescale`) and the rotations of the transverse plane make up
the transformations preserving the direction of `n₊`. Since a light-cone basis is determined by
the two vectors `n₊` and `n₋`, a rotation of the transverse plane, which fixes both, leaves the
basis unchanged; the frames sharing `n₊` with a given one are exactly its transverse boosts, and
the frames whose `n₊` is a unit multiple of a given one are exactly the transverse boosts of its
rescalings.

In the boosted frame the minus component `v⁻ = n₊ · v` of a vector is unchanged, its plus component
becomes `v⁺ + a · v - ½ (a · a) v⁻`, and its transverse part becomes
`v_T - v⁻ a + ((a · a) v⁻ - a · v) n₊`. Seen in the original frame, the transverse part is shifted
by `-v⁻ a`. For a momentum with `v⁺ ≠ 0` the minus component is `(v · v - v_T · v_T) / (2 v⁺)`, so
the shift of the transverse momentum of a parton with momentum fraction `x` of a hadron of plus
momentum `P⁺` is of order `1 / (x P⁺)` at fixed virtuality and transverse momentum: the parton
transverse momentum `k_T` is frame dependent only at subleading power in `1 / P⁺`. The transverse
part of `u` relative to a vector `v` with `v⁻ ≠ 0`, taken with respect to the minus components,
`u_T - (u⁻ / v⁻) v_T`, is invariant: seen in the original frame, it is the same in the boosted
frame.

## Main definitions

* `LightConeBasis.transverseBoost`: the light-cone basis `(n₊, n₋ + a - ½ (a · a) n₊)` for a
  transverse vector `a`.

## Main statements

* `LightConeBasis.minus_transverseBoost`, `LightConeBasis.plus_transverseBoost_apply`,
  `LightConeBasis.transverseProj_transverseBoost_apply`: the light-cone components and the
  transverse part in the boosted frame.
* `LightConeBasis.transverseProj_transverseProj_transverseBoost`: seen in the original frame, the
  transverse part in the boosted frame is `v_T - v⁻ a`.
* `LightConeBasis.transverseProj_transverseProj_transverseBoost_of_plus_ne_zero`: over a field of
  characteristic not two and for `v⁺ ≠ 0`, the shift is `-((v · v - v_T · v_T) / (2 v⁺)) a`.
* `LightConeBasis.eq_transverseBoost_iff`, `LightConeBasis.exists_eq_transverseBoost_iff`: a
  light-cone basis is the transverse boost of `L` by `a` iff it shares `n₊` with `L` and the
  transverse part of its `n₋` is `a`; the light-cone bases sharing `n₊` with `L` are exactly the
  transverse boosts of `L`, each by a unique transverse vector (`transverseBoost_injective`).
* `LightConeBasis.exists_eq_transverseBoost_rescale_iff`: the light-cone bases whose `n₊` is a unit
  multiple of that of `L` are exactly the transverse boosts of the rescalings of `L`.
* `LightConeBasis.transverseBoost_transverseBoost`: transverse boosts compose by adding the
  transverse parts of their parameters.
* `LightConeBasis.transverseProj_relativeTransverse_swap_transverseBoost`: the transverse part
  relative to a vector with non-vanishing minus component, taken with respect to the minus
  components, is invariant under a transverse boost.

## References

* J. B. Kogut and D. E. Soper, *Quantum electrodynamics in the infinite-momentum frame*,
  Phys. Rev. D1 (1970) 2901.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

namespace LinearMap.BilinForm.LightConeBasis

open LinearMap (BilinForm)

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B) [Invertible (2 : R)]

/-- The **transverse boost** of a light-cone basis by a transverse vector `a`: the light-cone
basis `(n₊, n₋ + a - ½ (a · a) n₊)`, which shares `n₊` with `L`. For Minkowski space this is the
frame obtained by a null rotation about `n₊`. -/
def transverseBoost (hB : B.IsRefl) (a : L.transverse) : LightConeBasis B where
  nPlus := L.nPlus
  nMinus := L.nMinus + (a : V) - (⅟2 * B a a) • L.nPlus
  nPlus_nPlus_eq_zero := L.nPlus_nPlus_eq_zero
  nMinus_nMinus_eq_zero := by
    obtain ⟨hp, hm⟩ := L.mem_transverse_iff.1 a.2
    obtain ⟨hp', hm'⟩ := (L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.2
    rw [plus_apply] at hp
    rw [minus_apply] at hm
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hp, hm, hp', hm', nPlus_nPlus_eq_zero,
      nMinus_nMinus_eq_zero, nPlus_nMinus_eq_one, nMinus_nPlus_eq_one]
    linear_combination (-B a a) * invOf_two_add_invOf_two (R := R)
  nPlus_nMinus_eq_one := by
    simp [← minus_apply, (L.mem_transverse_iff.1 a.2).2]
  nMinus_nPlus_eq_one := by
    simp [(L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.2]

variable (hB : B.IsRefl) (a : L.transverse)

@[simp]
theorem nPlus_transverseBoost : (L.transverseBoost hB a).nPlus = L.nPlus :=
  (rfl)

@[simp]
theorem nMinus_transverseBoost :
    (L.transverseBoost hB a).nMinus = L.nMinus + (a : V) - (⅟2 * B a a) • L.nPlus :=
  (rfl)

/-- The transverse boost by `0` is the identity. -/
@[simp]
theorem transverseBoost_zero : L.transverseBoost hB 0 = L := by
  ext <;> simp

/-- The minus component `v⁻ = n₊ · v` is unchanged by a transverse boost. -/
@[simp]
theorem minus_transverseBoost : (L.transverseBoost hB a).minus = L.minus := by
  ext v
  rw [minus_apply, minus_apply, nPlus_transverseBoost]

/-- The plus component in the boosted frame, `v⁺ + a · v - ½ (a · a) v⁻`. -/
@[simp]
theorem plus_transverseBoost_apply (v : V) :
    (L.transverseBoost hB a).plus v = L.plus v + B a v - ⅟2 * B a a * L.minus v := by
  simp [plus_apply, minus_apply, mul_assoc]

/-- The transverse part in the boosted frame, `v_T - v⁻ a + ((a · a) v⁻ - a · v) n₊`. -/
theorem transverseProj_transverseBoost_apply (v : V) :
    (L.transverseBoost hB a).transverseProj v =
      L.transverseProj v - L.minus v • (a : V) + (B a a * L.minus v - B a v) • L.nPlus := by
  simp only [transverseProj_apply, plus_transverseBoost_apply, minus_transverseBoost,
    nPlus_transverseBoost, nMinus_transverseBoost]
  -- the two `n₊` terms `½ (a · a) v⁻ n₊` add up to `(a · a) v⁻ n₊`, using `2 * ⅟2 = 1`
  linear_combination (norm := module) (B a a * L.minus v * mul_invOf_self (2 : R)) • L.nPlus

/-- **The shift of the transverse part under a transverse boost.** Seen in the original frame,
the transverse part of `v` in the frame boosted by `a` is `v_T - v⁻ a`. -/
@[simp]
theorem transverseProj_transverseProj_transverseBoost (v : V) :
    L.transverseProj ((L.transverseBoost hB a).transverseProj v) =
      L.transverseProj v - L.minus v • (a : V) := by
  simp [transverseProj_transverseBoost_apply, L.isProj_transverseProj.map_id _ a.2]

/-- The transverse part of `n₋` in the frame boosted by `a` is `a`. -/
theorem transverseProj_nMinus_transverseBoost :
    L.transverseProj (L.transverseBoost hB a).nMinus = a := by
  simp [L.isProj_transverseProj.map_id _ a.2]

/-- A transverse boost is determined by its parameter. -/
theorem transverseBoost_injective : Function.Injective (L.transverseBoost hB) := fun a b h => by
  have := congrArg (fun L' : LightConeBasis B => L.transverseProj L'.nMinus) h
  exact Subtype.ext <| by simpa only [transverseProj_nMinus_transverseBoost] using this

@[simp]
theorem transverseBoost_inj {a b : L.transverse} :
    L.transverseBoost hB a = L.transverseBoost hB b ↔ a = b :=
  (L.transverseBoost_injective hB).eq_iff

/-- **Characterisation of the transverse boosts.** A light-cone basis `L'` is the transverse
boost of `L` by `a` iff it shares `n₊` with `L` and the transverse part of its `n₋` is `a`. -/
theorem eq_transverseBoost_iff {L' : LightConeBasis B} :
    L' = L.transverseBoost hB a ↔ L'.nPlus = L.nPlus ∧ L.transverseProj L'.nMinus = a := by
  refine ⟨fun h => ?_, fun ⟨hP, hT⟩ => ?_⟩
  · subst h
    exact ⟨L.nPlus_transverseBoost hB a, L.transverseProj_nMinus_transverseBoost hB a⟩
  -- `n₋' = (n₋')⁺ n₊ + (n₋')⁻ n₋ + a`, where `(n₋')⁻ = n₊ · n₋' = 1` and `(n₋')⁺` is fixed by
  -- `n₋' · n₋' = 0`.
  have hm : L.minus L'.nMinus = 1 := by
    rw [minus_apply, ← hP, nPlus_nMinus_eq_one]
  have hsq := L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB L'.nMinus
  rw [nMinus_nMinus_eq_zero, hm, hT, mul_one] at hsq
  have hp : L.plus L'.nMinus = -(⅟2 * B a a) := by
    linear_combination (-⅟2 : R) * hsq - L.plus L'.nMinus * mul_invOf_self (2 : R)
  ext
  · exact hP
  · conv_lhs => rw [← L.plus_smul_add_minus_smul_add_transverseProj_eq L'.nMinus]
    rw [hp, hm, hT, nMinus_transverseBoost, one_smul, neg_smul]
    abel

/-- **The light-cone bases sharing `n₊`.** A light-cone basis shares `n₊` with `L` iff it is a
transverse boost of `L`. -/
theorem exists_eq_transverseBoost_iff {L' : LightConeBasis B} :
    (∃ a, L' = L.transverseBoost hB a) ↔ L'.nPlus = L.nPlus := by
  refine ⟨fun ⟨a, h⟩ => by rw [h, nPlus_transverseBoost],
    fun h => ⟨L.isProj_transverseProj.codRestrict L'.nMinus, ?_⟩⟩
  exact (L.eq_transverseBoost_iff hB _).2 ⟨h, by rw [LinearMap.IsProj.codRestrict_apply]⟩

/-- **The light-cone bases with `n₊` along a given direction.** A light-cone basis has `n₊` a
unit multiple of that of `L` iff it is a transverse boost of a rescaling of `L`: the frames
preserving the direction of `n₊` are generated by boosts along the light-cone axis and transverse
boosts. -/
theorem exists_eq_transverseBoost_rescale_iff {L' : LightConeBasis B} :
    (∃ (c : Rˣ) (a : (L.rescale c).transverse), L' = (L.rescale c).transverseBoost hB a) ↔
      ∃ c : Rˣ, L'.nPlus = (c : R) • L.nPlus := by
  refine ⟨fun ⟨c, a, h⟩ => ⟨c, by rw [h, nPlus_transverseBoost, nPlus_rescale]⟩,
    fun ⟨c, h⟩ => ⟨c, ?_⟩⟩
  exact ((L.rescale c).exists_eq_transverseBoost_iff hB).2 (by rw [h, nPlus_rescale])

/-- **Composition of transverse boosts.** Boosting by `a` and then by a vector `b` transverse in
the boosted frame is the transverse boost by `a` plus the transverse part of `b` in the original
frame. -/
theorem transverseBoost_transverseBoost (b : (L.transverseBoost hB a).transverse) :
    (L.transverseBoost hB a).transverseBoost hB b =
      L.transverseBoost hB (a + L.isProj_transverseProj.codRestrict b) := by
  refine (L.eq_transverseBoost_iff hB _).2 ⟨rfl, ?_⟩
  simp [LinearMap.IsProj.codRestrict_apply, L.isProj_transverseProj.map_id _ a.2]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
  (L : LightConeBasis B) [Invertible (2 : K)] (hB : B.IsRefl) (a : L.transverse)

/-- **The transverse part changes at order `1 / v⁺`.** Over a field of characteristic not two,
for `v⁺ ≠ 0` the transverse part of `v` in the frame boosted by `a`, seen in the original frame,
is `v_T - ((v · v - v_T · v_T) / (2 v⁺)) a`. For a momentum with fixed square and transverse part
the shift is suppressed by the inverse of its plus component. -/
theorem transverseProj_transverseProj_transverseBoost_of_plus_ne_zero {v : V}
    (hv : L.plus v ≠ 0) :
    L.transverseProj ((L.transverseBoost hB a).transverseProj v) =
      L.transverseProj v -
        ((B v v - B (L.transverseProj v) (L.transverseProj v)) / (2 * L.plus v)) • (a : V) := by
  have : NeZero (2 : K) := ⟨Invertible.ne_zero 2⟩
  rw [transverseProj_transverseProj_transverseBoost,
    L.minus_eq_bilinForm_self_sub_div_of_plus_ne_zero hB hv]

/-- **The relative transverse part is invariant under a transverse boost.** For `v⁻ ≠ 0`, the
transverse part of `u` relative to `v` taken with respect to the minus components,
`u_T - (u⁻ / v⁻) v_T` (`L.swap.relativeTransverse u v`), is the same in the frame boosted by `a`,
seen in the original frame. -/
theorem transverseProj_relativeTransverse_swap_transverseBoost (u : V) {v : V}
    (hv : L.minus v ≠ 0) :
    L.transverseProj ((L.transverseBoost hB a).swap.relativeTransverse u v) =
      L.swap.relativeTransverse u v := by
  simp only [relativeTransverse_def, plus_swap, minus_transverseBoost, transverseProj_swap,
    map_sub, map_smul, transverseProj_transverseProj_transverseBoost, smul_sub, smul_smul,
    div_mul_cancel₀ _ hv]
  abel

end Field

end LinearMap.BilinForm.LightConeBasis

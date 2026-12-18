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

The residual invariance group itself is stated for the transformations. For a symmetric form,
the boost along the axis (`LightConeBasis.rescaleMap`) and the transverse boost
(`LightConeBasis.transverseBoostMap`) are isometries of `B` taking `L` to `L.rescale c` and to
`L.transverseBoost hB a`. An isometry `g` preserves the direction of `n₊`, `g n₊ = c n₊` for a unit
`c`, iff it is a boost along the axis after a transverse boost after an isometry fixing `n₊` and
`n₋`. That last factor maps the transverse subspace to itself, so it is a rotation of the
transverse plane.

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
* `LightConeBasis.map`: the image `(g n₊, g n₋)` of a light-cone basis under an isometry `g`.
* `LightConeBasis.rescaleMap`: the boost along the light-cone axis, `v ↦ c v⁺ n₊ + c⁻¹ v⁻ n₋ + v_T`.
* `LightConeBasis.transverseBoostMap`: the transverse boost as a linear map, the null rotation
  `v ↦ v + v⁻ a - (a · v + ½ (a · a) v⁻) n₊`.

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
* `LightConeBasis.isOrthogonal_rescaleMap`, `LightConeBasis.isOrthogonal_transverseBoostMap`,
  `LightConeBasis.map_rescaleMap`, `LightConeBasis.map_transverseBoostMap`: both maps are isometries
  and take `L` to `L.rescale c` and to `L.transverseBoost hB a`. `rescaleMap_comp_rescaleMap` and
  `transverseBoostMap_comp_transverseBoostMap` give their composition laws.
* `LightConeBasis.map_mem_transverse_of_isOrthogonal`: an isometry fixing `n₊` and `n₋` maps the
  transverse subspace to itself.
* `LightConeBasis.isOrthogonal_and_exists_apply_nPlus_eq_smul_iff`: **the residual invariance
  group**. For a symmetric form the isometries preserving the direction of `n₊` are exactly the
  composites `rescaleMap c ∘ transverseBoostMap a ∘ r`, where `r` is an isometry fixing `n₊` and
  `n₋`, a rotation of the transverse plane.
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
unit multiple of that of `L` iff it is a transverse boost of a rescaling of `L`. This classifies
frames; for the transformations themselves, including the rotations of the transverse plane, see
`isOrthogonal_and_exists_apply_nPlus_eq_smul_iff`. -/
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

/-! ### The residual invariance group

The transformations preserving the direction of `n₊` are the isometries `g` of `B` with
`g n₊ = c n₊` for a unit `c`. Each is a boost along the light-cone axis (`rescaleMap`) after a
transverse boost (`transverseBoostMap`) after an isometry fixing both `n₊` and `n₋`; the last maps
the transverse subspace to itself (`map_mem_transverse_of_isOrthogonal`), so it is a rotation of
the transverse plane. -/

section Isometry

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B)

/-- The image of a light-cone basis under an isometry `g` of `B`: the light-cone basis
`(g n₊, g n₋)`. -/
def map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) : LightConeBasis B where
  nPlus := g L.nPlus
  nMinus := g L.nMinus
  nPlus_nPlus_eq_zero := by rw [hg, nPlus_nPlus_eq_zero]
  nMinus_nMinus_eq_zero := by rw [hg, nMinus_nMinus_eq_zero]
  nPlus_nMinus_eq_one := by rw [hg, nPlus_nMinus_eq_one]
  nMinus_nPlus_eq_one := by rw [hg, nMinus_nPlus_eq_one]

@[simp]
theorem nPlus_map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) : (L.map g hg).nPlus = g L.nPlus :=
  (rfl)

@[simp]
theorem nMinus_map (g : V →ₗ[R] V) (hg : B.IsOrthogonal g) : (L.map g hg).nMinus = g L.nMinus :=
  (rfl)

/-- The **boost along the light-cone axis** by a unit `c` as a linear map,
`v ↦ c v⁺ n₊ + c⁻¹ v⁻ n₋ + v_T`. It maps `L` to `L.rescale c` (`map_rescaleMap`). -/
def rescaleMap (c : Rˣ) : V →ₗ[R] V :=
  ((c : R) • L.plus).smulRight L.nPlus + ((↑c⁻¹ : R) • L.minus).smulRight L.nMinus +
    L.transverseProj

theorem rescaleMap_apply (c : Rˣ) (v : V) :
    L.rescaleMap c v =
      ((c : R) * L.plus v) • L.nPlus + ((↑c⁻¹ : R) * L.minus v) • L.nMinus + L.transverseProj v :=
  (rfl)

@[simp]
theorem plus_rescaleMap (c : Rˣ) (v : V) : L.plus (L.rescaleMap c v) = (c : R) * L.plus v := by
  simp [rescaleMap_apply]

@[simp]
theorem minus_rescaleMap (c : Rˣ) (v : V) :
    L.minus (L.rescaleMap c v) = (↑c⁻¹ : R) * L.minus v := by
  simp [rescaleMap_apply]

@[simp]
theorem transverseProj_rescaleMap (c : Rˣ) (v : V) :
    L.transverseProj (L.rescaleMap c v) = L.transverseProj v := by
  simp [rescaleMap_apply]

@[simp]
theorem rescaleMap_nPlus (c : Rˣ) : L.rescaleMap c L.nPlus = (c : R) • L.nPlus := by
  simp [rescaleMap_apply]

@[simp]
theorem rescaleMap_nMinus (c : Rˣ) : L.rescaleMap c L.nMinus = (↑c⁻¹ : R) • L.nMinus := by
  simp [rescaleMap_apply]

@[simp]
theorem rescaleMap_one : L.rescaleMap 1 = LinearMap.id := by
  ext v
  simp [rescaleMap_apply, L.plus_smul_add_minus_smul_add_transverseProj_eq]

/-- Boosts along the light-cone axis compose by multiplying their parameters. -/
@[simp]
theorem rescaleMap_comp_rescaleMap (c d : Rˣ) :
    L.rescaleMap c ∘ₗ L.rescaleMap d = L.rescaleMap (c * d) := by
  ext v
  simp only [LinearMap.comp_apply, rescaleMap_apply (v := L.rescaleMap d v), plus_rescaleMap,
    minus_rescaleMap, transverseProj_rescaleMap, rescaleMap_apply (c := c * d), Units.val_mul,
    mul_inv_rev]
  module

/-- For a reflexive form, a boost along the light-cone axis is an isometry. -/
theorem isOrthogonal_rescaleMap (hB : B.IsRefl) (c : Rˣ) : B.IsOrthogonal (L.rescaleMap c) := by
  intro v w
  rw [L.bilinForm_eq_plus_mul_minus_add hB, L.bilinForm_eq_plus_mul_minus_add hB v]
  simp only [plus_rescaleMap, minus_rescaleMap, transverseProj_rescaleMap]
  linear_combination (L.plus v * L.minus w + L.minus v * L.plus w) * c.mul_inv

@[simp]
theorem map_rescaleMap (hB : B.IsRefl) (c : Rˣ) :
    L.map (L.rescaleMap c) (L.isOrthogonal_rescaleMap hB c) = L.rescale c := by
  ext <;> simp

/-- An isometry fixing `n₊` and `n₋` maps the transverse subspace to itself: it is a rotation of
the transverse plane. -/
theorem map_mem_transverse_of_isOrthogonal {r : V →ₗ[R] V} (hr : B.IsOrthogonal r)
    (hp : r L.nPlus = L.nPlus) (hm : r L.nMinus = L.nMinus) {v : V} (hv : v ∈ L.transverse) :
    r v ∈ L.transverse := by
  rw [mem_transverse_iff, plus_apply, minus_apply] at hv ⊢
  rw [← hp, ← hm, hr, hr]
  exact hv


end Isometry

section ResidualGroup

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B) [Invertible (2 : R)] (a : L.transverse)

/-- The **transverse boost** by a transverse vector `a` as a linear map, the null rotation
`v ↦ v + v⁻ a - (a · v + ½ (a · a) v⁻) n₊`. It maps `L` to `L.transverseBoost hB a`
(`map_transverseBoostMap`). -/
def transverseBoostMap (a : L.transverse) : V →ₗ[R] V :=
  LinearMap.id + L.minus.smulRight (a : V) - (B a + (⅟2 * B a a) • L.minus).smulRight L.nPlus

theorem transverseBoostMap_apply (v : V) :
    L.transverseBoostMap a v =
      v + L.minus v • (a : V) - (B a v + ⅟2 * B a a * L.minus v) • L.nPlus :=
  (rfl)

@[simp]
theorem transverseBoostMap_nPlus (hB : B.IsRefl) : L.transverseBoostMap a L.nPlus = L.nPlus := by
  simp [transverseBoostMap_apply, ((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.2).1]

@[simp]
theorem transverseBoostMap_nMinus (hB : B.IsRefl) :
    L.transverseBoostMap a L.nMinus = (L.transverseBoost hB a).nMinus := by
  simp [transverseBoostMap_apply, ((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.2).2]

@[simp]
theorem transverseBoostMap_zero : L.transverseBoostMap 0 = LinearMap.id := by
  ext v
  simp [transverseBoostMap_apply]

/-- For a symmetric form, transverse boosts compose by adding their parameters. -/
theorem transverseBoostMap_comp_transverseBoostMap (hS : B.IsSymm) (b : L.transverse) :
    L.transverseBoostMap a ∘ₗ L.transverseBoostMap b = L.transverseBoostMap (a + b) := by
  obtain ⟨-, hm⟩ := L.mem_transverse_iff.1 b.2
  have hb := ((L.mem_transverse_iff_bilinForm_right_eq_zero hS.isRefl).1 a.2).1
  ext v
  simp only [LinearMap.comp_apply, transverseBoostMap_apply, Submodule.coe_add, map_add,
    map_sub, map_smul, LinearMap.add_apply, hb, hm, minus_nPlus_eq_zero, hS.eq (b : V) a]
  linear_combination (norm := module) (L.minus v * B a b * mul_invOf_self (2 : R)) • L.nPlus

/-- For a symmetric form, a transverse boost is an isometry. -/
theorem isOrthogonal_transverseBoostMap (hS : B.IsSymm) :
    B.IsOrthogonal (L.transverseBoostMap a) := by
  have ha := (L.mem_transverse_iff_bilinForm_right_eq_zero hS.isRefl).1 a.2
  have hm := (L.mem_transverse_iff.1 a.2).2
  rw [minus_apply] at hm
  intro v w
  simp only [transverseBoostMap_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha.1, hm, minus_nPlus_eq_zero,
    L.bilinForm_nPlus_right_eq_minus hS.isRefl, ← minus_apply, hS.eq v a]
  linear_combination (-(B a a * L.minus v * L.minus w)) * invOf_two_add_invOf_two (R := R)

@[simp]
theorem map_transverseBoostMap (hS : B.IsSymm) :
    L.map (L.transverseBoostMap a) (L.isOrthogonal_transverseBoostMap a hS) =
      L.transverseBoost hS.isRefl a := by
  ext <;> simp [L.transverseBoostMap_nPlus a hS.isRefl, L.transverseBoostMap_nMinus a hS.isRefl]

/-- **The residual invariance group.** For a symmetric form, the isometries `g` that preserve the
direction of `n₊`, `g n₊ = c n₊` for a unit `c`, are exactly the composites of a boost along the
light-cone axis, a transverse boost and an isometry `r` fixing `n₊` and `n₋`, which is a rotation
of the transverse plane (`map_mem_transverse_of_isOrthogonal`). -/
theorem isOrthogonal_and_exists_apply_nPlus_eq_smul_iff (hS : B.IsSymm) (g : V →ₗ[R] V) :
    (B.IsOrthogonal g ∧ ∃ c : Rˣ, g L.nPlus = (c : R) • L.nPlus) ↔
      ∃ (c : Rˣ) (a : L.transverse) (r : V →ₗ[R] V), B.IsOrthogonal r ∧ r L.nPlus = L.nPlus ∧
        r L.nMinus = L.nMinus ∧ g = L.rescaleMap c ∘ₗ L.transverseBoostMap a ∘ₗ r := by
  have hcomp {f h : V →ₗ[R] V} (hf : B.IsOrthogonal f) (hh : B.IsOrthogonal h) :
      B.IsOrthogonal (f ∘ₗ h) := fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hh]
  refine ⟨fun ⟨hg, c, hc⟩ => ?_, fun ⟨c, a, r, hr, hp, hm, h⟩ => ?_⟩
  · -- `h = D_{c⁻¹} g` fixes `n₊`, so it maps `L` to the transverse boost of `L` by `a`.
    set h := L.rescaleMap c⁻¹ ∘ₗ g with hh_def
    have hh : B.IsOrthogonal h := hcomp (L.isOrthogonal_rescaleMap hS.isRefl _) hg
    have hhp : h L.nPlus = L.nPlus := by
      simp [hh_def, hc, smul_smul]
    set a := L.isProj_transverseProj.codRestrict (h L.nMinus)
    have hhm : h L.nMinus = L.transverseBoostMap a L.nMinus := by
      have := (L.eq_transverseBoost_iff hS.isRefl a (L' := L.map h hh)).2
        ⟨hhp, by rw [nMinus_map, LinearMap.IsProj.codRestrict_apply]⟩
      rw [L.transverseBoostMap_nMinus a hS.isRefl, ← this, nMinus_map]
    have hinv : L.transverseBoostMap a ∘ₗ L.transverseBoostMap (-a) = LinearMap.id := by
      rw [transverseBoostMap_comp_transverseBoostMap _ _ hS, add_neg_cancel,
        transverseBoostMap_zero]
    refine ⟨c, a, L.transverseBoostMap (-a) ∘ₗ h,
      hcomp (L.isOrthogonal_transverseBoostMap _ hS) hh, ?_, ?_, ?_⟩
    · rw [LinearMap.comp_apply, hhp, L.transverseBoostMap_nPlus _ hS.isRefl]
    · rw [LinearMap.comp_apply, hhm, ← LinearMap.comp_apply (L.transverseBoostMap (-a)),
        transverseBoostMap_comp_transverseBoostMap _ _ hS, neg_add_cancel,
        transverseBoostMap_zero, LinearMap.id_apply]
    · rw [← LinearMap.comp_assoc h, hinv, LinearMap.id_comp, hh_def, ← LinearMap.comp_assoc g,
        rescaleMap_comp_rescaleMap, mul_inv_cancel, rescaleMap_one, LinearMap.id_comp]
  · subst h
    refine ⟨hcomp (L.isOrthogonal_rescaleMap hS.isRefl c)
      (hcomp (L.isOrthogonal_transverseBoostMap a hS) hr), c, ?_⟩
    simp [hp, hS.isRefl]

end ResidualGroup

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

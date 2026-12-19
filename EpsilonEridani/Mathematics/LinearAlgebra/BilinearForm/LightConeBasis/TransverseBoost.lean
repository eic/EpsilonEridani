/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import EpsilonEridani.Mathematics.LinearAlgebra.QuadraticForm.BasicExtensions
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Transverse boosts of a light-cone basis

A light-cone basis `(n₊, n₋)` (`LinearMap.BilinForm.LightConeBasis`) aligned with a hadron
moving along `n₊` is not fixed by the direction of the hadron alone. For a reflexive form `B` and
a transverse vector `a`, the pair

  `(n₊, n₋ + a - ½ (a · a) n₊)`

is again a light-cone basis with the same `n₊` (`LightConeBasis.transverseBoost`). In Minkowski
space the change of frame it describes is a *transverse boost* preserving the hadron direction,
the null rotation fixing `n₊`. Together with the rescalings along the light-cone axis
(`LightConeBasis.rescale`, boosts along the axis for positive parameter) and the isometries of the
transverse plane it makes up the transformations preserving the line of `n₊`. Since a light-cone
basis is determined by the two vectors `n₊` and `n₋`, an isometry of the transverse plane, which
fixes both, leaves the basis unchanged (`LightConeBasis.map_eq_self_iff`); the frames sharing `n₊`
with a given one are exactly its transverse boosts, and the frames whose `n₊` is a unit multiple
of a given one are exactly the transverse boosts of its rescalings.

This is not the light-front transverse boost of Kogut and Soper, formalised for Minkowski space as
`EpsilonEridani.LightFront.transverseBoost`. That boost keeps the plus component of every vector
and shifts transverse momenta by a multiple of it, so it is the null rotation fixing the other
null direction; for a light-cone basis it corresponds to `L.swap.transverseBoost`. The results
here are the counterparts, for an arbitrary form and with the roles of `n₊` and `n₋` exchanged, of
`LightFront.transverseBoost_zero`, `LightFront.transverseBoost_add`,
`LightFront.minkowskiProduct_transverseBoost` and `LightFront.relativeTransverse_transverseBoost`.

The residual invariance group itself is stated for the transformations. For a symmetric form,
the rescaling along the axis (`LightConeBasis.rescaleMap`) and the transverse boost
(`LightConeBasis.transverseBoostMap`) are isometries of `B` taking `L` to `L.rescale c` and to
`L.transverseBoost hB a`; both are bijective. A bijective isometry `g` maps `n₊` to a unit multiple
`c n₊` of itself iff it is a rescaling along the axis after a transverse boost after a bijective
isometry fixing `n₊` and `n₋` (`LinearMap.BilinForm.IsPairStabilizer`). That last factor maps the
transverse subspace to itself, so it acts as an isometry of the transverse plane: a rotation or a
reflection in Minkowski space. The same factorisation holds for isometric endomorphisms, which
need not be invertible for a degenerate form.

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
* `LightConeBasis.minus_transverseBoostMap`, `LightConeBasis.plus_transverseBoostMap`,
  `LightConeBasis.transverseProj_transverseBoostMap`: the components of the boosted vector.
* `LightConeBasis.transverseBoostMap_eq_quadraticMap_transvection`: for a symmetric form the
  transverse boost is TauCeti's Eichler transvection `QuadraticMap.transvection` of `v ↦ ½ (v · v)`
  with isotropic vector `n₊`. From it, `LightConeBasis.isOrthogonal_transverseBoostMap` (an
  isometry) and `LightConeBasis.transverseBoostMap_comp_transverseBoostMap` (the composition law,
  applied form
  `LightConeBasis.transverseBoostMap_transverseBoostMap`);
  `LightConeBasis.map_transverseBoostMap` says it takes `L` to `L.transverseBoost hB a`. The
  rescaling counterparts `isOrthogonal_rescaleMap` and `map_rescaleMap` are in
  `LightConeBasis/Basic.lean`; `LightConeBasis.rescaleMap_eq_hyperbolicPairTorus` identifies the
  rescaling with TauCeti's hyperbolic-pair torus `TauCeti.QuadraticMap.hyperbolicPairTorus`.
* `LightConeBasis.isPairStabilizer_transverseBoostMap_neg_comp`: for a symmetric form, an isometry
  fixing `n₊` is a transverse boost after an isometry fixing `n₊` and `n₋`.
* `LightConeBasis.isOrthogonal_and_bijective_and_exists_apply_nPlus_eq_smul_iff`: **the residual
  invariance group**. For a symmetric form the bijective isometries mapping `n₊` to a unit multiple
  of itself are exactly the composites `rescaleMap c ∘ transverseBoostMap a ∘ r`, where `r` is a
  bijective isometry fixing `n₊` and `n₋`, an isometry of the transverse plane
  (`apply_mem_transverse_of_isPairStabilizer`). `isOrthogonal_and_exists_apply_nPlus_eq_smul_iff`
  is the same classification for isometric endomorphisms, which need not be invertible for a
  degenerate form.
* `LightConeBasis.transverseProj_relativeTransverse_swap_transverseBoost`: the transverse part
  relative to a vector with non-vanishing minus component, taken with respect to the minus
  components, is invariant under a transverse boost. Its proof follows that of
  `EpsilonEridani.LightFront.relativeTransverse_transverseBoost`.

## References

* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Springer (1952), for the
  transvections `QuadraticMap.transvection` (formalised in TauCeti).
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
    obtain ⟨hp, hm⟩ := L.mem_transverse_iff.1 a.property
    obtain ⟨hp', hm'⟩ := (L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.property
    rw [plus_apply] at hp
    rw [minus_apply] at hm
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hp, hm, hp', hm', nPlus_nPlus_eq_zero,
      nMinus_nMinus_eq_zero, nPlus_nMinus_eq_one, nMinus_nPlus_eq_one]
    linear_combination (-B a a) * invOf_two_add_invOf_two (R := R)
  nPlus_nMinus_eq_one := by
    simp [← minus_apply, (L.mem_transverse_iff.1 a.property).2]
  nMinus_nPlus_eq_one := by
    simp [(L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.property]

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
  simp [transverseProj_transverseBoost_apply, L.isProj_transverseProj.map_id _ a.property]

-- Pre-order (`simp↓`), so this fires before `nMinus_transverseBoost` expands the inner `n₋`;
-- with a plain `@[simp]` the left-hand side is not in simp normal form.
/-- The transverse part of `n₋` in the frame boosted by `a` is `a`. -/
@[simp↓]
theorem transverseProj_nMinus_transverseBoost :
    L.transverseProj (L.transverseBoost hB a).nMinus = a := by
  simp [L.isProj_transverseProj.map_id _ a.property]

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
frames; for the transformations themselves, including the isometries of the transverse plane, see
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
  simp [LinearMap.IsProj.codRestrict_apply, L.isProj_transverseProj.map_id _ a.property]

end CommRing

/-! ### The residual invariance group

For a symmetric form, the transformations preserving the line of `n₊` are the bijective
isometries `g` of `B` with `g n₊ = c n₊` for a unit `c`. Each is a rescaling along the light-cone
axis (`rescaleMap`, a boost along the axis for `c > 0`) after a transverse boost
(`transverseBoostMap`) after a bijective isometry fixing both `n₊` and `n₋` (`IsPairStabilizer`).
The last maps the transverse subspace to itself (`apply_mem_transverse_of_isPairStabilizer`), so
it acts as an isometry of the transverse plane, a rotation or a reflection in Minkowski space. The
rescaling and the transverse boost are bijective, so the same factorisation of an isometric
endomorphism, which need not be invertible for a degenerate form, has a bijective last factor iff
the endomorphism is bijective. -/

section ResidualGroup

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B) [Invertible (2 : R)] (a : L.transverse)

/-- The **transverse boost** by a transverse vector `a` as a linear map, the null rotation
`v ↦ v + v⁻ a - (a · v + ½ (a · a) v⁻) n₊`. For a reflexive form it fixes `n₊`
(`transverseBoostMap_nPlus`). For a symmetric form it is TauCeti's Eichler transvection
`QuadraticMap.transvection` of the quadratic form `v ↦ ½ (v · v)` with isotropic vector `n₊` and
parameter `a` (`transverseBoostMap_eq_quadraticMap_transvection`), an isometry taking `L` to
`L.transverseBoost hS.isRefl a` (`map_transverseBoostMap`). -/
def transverseBoostMap : V →ₗ[R] V :=
  LinearMap.id + L.minus.smulRight (a : V) - (B a + (⅟2 * B a a) • L.minus).smulRight L.nPlus

theorem transverseBoostMap_apply (v : V) :
    L.transverseBoostMap a v =
      v + L.minus v • (a : V) - (B a v + ⅟2 * B a a * L.minus v) • L.nPlus :=
  (rfl)

/-- The minus component `v⁻` is unchanged by a transverse boost. -/
@[simp]
theorem minus_transverseBoostMap (v : V) : L.minus (L.transverseBoostMap a v) = L.minus v := by
  simp [transverseBoostMap_apply, (L.mem_transverse_iff.1 a.property).2]

/-- The plus component after a transverse boost, `v⁺ - a · v - ½ (a · a) v⁻`. -/
@[simp]
theorem plus_transverseBoostMap (v : V) :
    L.plus (L.transverseBoostMap a v) = L.plus v - B a v - ⅟2 * B a a * L.minus v := by
  simp [transverseBoostMap_apply, (L.mem_transverse_iff.1 a.property).1]
  ring

/-- The transverse part after a transverse boost, `v_T + v⁻ a`. -/
@[simp]
theorem transverseProj_transverseBoostMap (v : V) :
    L.transverseProj (L.transverseBoostMap a v) = L.transverseProj v + L.minus v • (a : V) := by
  simp [transverseBoostMap_apply, L.isProj_transverseProj.map_id _ a.property]

@[simp]
theorem transverseBoostMap_nPlus (hB : B.IsRefl) : L.transverseBoostMap a L.nPlus = L.nPlus := by
  simp [transverseBoostMap_apply,
    ((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.property).1]

@[simp]
theorem transverseBoostMap_nMinus (hB : B.IsRefl) :
    L.transverseBoostMap a L.nMinus = L.nMinus + (a : V) - (⅟2 * B a a) • L.nPlus := by
  simp [transverseBoostMap_apply,
    ((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.property).2]

@[simp]
theorem transverseBoostMap_zero : L.transverseBoostMap 0 = LinearMap.id := by
  ext v
  simp [transverseBoostMap_apply]

/-- For a symmetric form, the transverse boost by `a` is TauCeti's Eichler transvection
`E_{n₊, a}` of the quadratic form `v ↦ ½ (v · v)`, whose polar form is `B`. -/
theorem transverseBoostMap_eq_quadraticMap_transvection (hS : B.IsSymm) :
    L.transverseBoostMap a =
      (QuadraticMap.transvection ((⅟2 : R) • B.toQuadraticMap) (u := L.nPlus) (w := (a : V))
        (by simp) (by
          rw [hS.polar_invOf_two_smul_toQuadraticMap, ← minus_apply]
          exact (L.mem_transverse_iff.1 a.property).2) : V →ₗ[R] V) := by
  ext v
  simp only [LinearEquiv.coe_toLinearMap, QuadraticMap.transvection_apply,
    hS.polar_invOf_two_smul_toQuadraticMap, transverseBoostMap_apply,
    L.bilinForm_nPlus_right_eq_minus hS.isRefl, hS.eq v a, _root_.smul_apply,
    BilinMap.toQuadraticMap_apply, smul_eq_mul]
  module

/-- For a symmetric form, the rescaling along the light-cone axis by `c` is TauCeti's
hyperbolic-pair torus element `c` of the quadratic form `v ↦ ½ (v · v)`, whose polar form is `B`,
for the hyperbolic pair `(n₊, n₋)`. -/
theorem rescaleMap_eq_hyperbolicPairTorus (hS : B.IsSymm) (c : Rˣ) :
    L.rescaleMap c =
      ((TauCeti.QuadraticMap.hyperbolicPairTorus ((⅟2 : R) • B.toQuadraticMap)
        (u := L.nPlus) (v := L.nMinus) (by simp) (by simp)
        (by rw [hS.polar_invOf_two_smul_toQuadraticMap, nPlus_nMinus_eq_one]) c : V ≃ₗ[R] V) :
        V →ₗ[R] V) := by
  ext v
  simp only [LinearEquiv.coe_toLinearMap, TauCeti.QuadraticMap.hyperbolicPairTorus_apply,
    hS.polar_invOf_two_smul_toQuadraticMap, L.bilinForm_nMinus_right_eq_plus hS.isRefl,
    L.bilinForm_nPlus_right_eq_minus hS.isRefl, rescaleMap_apply, transverseProj_apply]
  module

/-- For a symmetric form, transverse boosts compose by adding their parameters
(`QuadraticMap.transvection_add`). -/
@[simp]
theorem transverseBoostMap_comp_transverseBoostMap (hS : B.IsSymm) (b : L.transverse) :
    L.transverseBoostMap a ∘ₗ L.transverseBoostMap b = L.transverseBoostMap (a + b) := by
  rw [L.transverseBoostMap_eq_quadraticMap_transvection a hS,
    L.transverseBoostMap_eq_quadraticMap_transvection b hS,
    L.transverseBoostMap_eq_quadraticMap_transvection (a + b) hS, ← Module.End.mul_eq_comp,
    ← LinearEquiv.coe_toLinearMap_mul, ← QuadraticMap.transvection_add]
  -- both sides are now the transvection with parameter `↑(a + b)`, which is `↑a + ↑b` by
  -- definition of the submodule addition (`Submodule.coe_add` is `rfl`)

/-- For a symmetric form, transverse boosts compose by adding their parameters. -/
@[simp]
theorem transverseBoostMap_transverseBoostMap (hS : B.IsSymm) (b : L.transverse) (v : V) :
    L.transverseBoostMap a (L.transverseBoostMap b v) = L.transverseBoostMap (a + b) v := by
  rw [← LinearMap.comp_apply, L.transverseBoostMap_comp_transverseBoostMap a hS]

/-- For a reflexive form, the transverse boost by `a` undoes the transverse boost by `-a`. -/
@[simp]
theorem transverseBoostMap_neg_transverseBoostMap (hB : B.IsRefl) (v : V) :
    L.transverseBoostMap (-a) (L.transverseBoostMap a v) = v := by
  have ha : B a L.nPlus = 0 := ((L.mem_transverse_iff_bilinForm_right_eq_zero hB).1 a.property).1
  have hm : L.minus a = 0 := (L.mem_transverse_iff.1 a.property).2
  simp only [transverseBoostMap_apply, NegMemClass.coe_neg, map_neg, LinearMap.neg_apply, map_add,
    map_sub, map_smul, ha, hm, L.minus_nPlus_eq_zero]
  linear_combination (norm := module) (-(B a a * L.minus v)) • (invOf_mul_self (2 : R)) • L.nPlus

/-- For a reflexive form, the transverse boost by `-a` undoes the transverse boost by `a`. -/
@[simp]
theorem transverseBoostMap_transverseBoostMap_neg (hB : B.IsRefl) (v : V) :
    L.transverseBoostMap a (L.transverseBoostMap (-a) v) = v := by
  simpa using L.transverseBoostMap_neg_transverseBoostMap (-a) hB v

/-- For a reflexive form, a transverse boost is bijective, with inverse the transverse boost by
`-a`. -/
theorem transverseBoostMap_bijective (hB : B.IsRefl) :
    Function.Bijective (L.transverseBoostMap a) :=
  Function.bijective_iff_has_inverse.2 ⟨L.transverseBoostMap (-a),
    L.transverseBoostMap_neg_transverseBoostMap a hB,
    L.transverseBoostMap_transverseBoostMap_neg a hB⟩

/-- For a symmetric form, a transverse boost is an isometry
(`QuadraticMap.transvection_mem_orthogonalGroup`). -/
theorem isOrthogonal_transverseBoostMap (hS : B.IsSymm) :
    B.IsOrthogonal (L.transverseBoostMap a) := fun v w => by
  rw [L.transverseBoostMap_eq_quadraticMap_transvection a hS, LinearEquiv.coe_toLinearMap]
  exact (hS.polar_invOf_two_smul_toQuadraticMap _ _).symm.trans
    ((TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup
      (QuadraticMap.transvection_mem_orthogonalGroup _ _) v w).trans
      (hS.polar_invOf_two_smul_toQuadraticMap v w))

/-- The image of `L` under the transverse boost map by `a` is the transverse-boost frame
`L.transverseBoost hB a`; `hg` is any proof that the map is an isometry, such as
`isOrthogonal_transverseBoostMap` for a symmetric form. -/
@[simp]
theorem map_transverseBoostMap (hB : B.IsRefl) (hg : B.IsOrthogonal (L.transverseBoostMap a)) :
    L.map (L.transverseBoostMap a) hg = L.transverseBoost hB a := by
  ext <;> simp [hB]

/-- **An isometry fixing `n₊` is a transverse boost after a pair stabilizer.** For a symmetric
form and an isometry `h` with `h n₊ = n₊`, undoing the transverse boost by the transverse part
`a` of `h n₋` leaves an isometry fixing both `n₊` and `n₋`. -/
theorem isPairStabilizer_transverseBoostMap_neg_comp (hS : B.IsSymm) {h : V →ₗ[R] V}
    (hh : B.IsOrthogonal h) (hp : h L.nPlus = L.nPlus) :
    B.IsPairStabilizer L.nPlus L.nMinus
      (L.transverseBoostMap (-L.isProj_transverseProj.codRestrict (h L.nMinus)) ∘ₗ h) := by
  set a := L.isProj_transverseProj.codRestrict (h L.nMinus)
  have hm : h L.nMinus = L.transverseBoostMap a L.nMinus := by
    have := (L.eq_transverseBoost_iff hS.isRefl a (L' := L.map h hh)).2
      ⟨by rw [nPlus_map, hp], by rw [nMinus_map, LinearMap.IsProj.codRestrict_apply]⟩
    simpa [hS.isRefl] using congrArg nMinus this
  refine ⟨(L.isOrthogonal_transverseBoostMap _ hS).comp hh, ?_, ?_⟩
  · rw [LinearMap.comp_apply, hp, L.transverseBoostMap_nPlus _ hS.isRefl]
  · rw [LinearMap.comp_apply, hm, L.transverseBoostMap_neg_transverseBoostMap a hS.isRefl]

/-- **Isometries preserving the line of `n₊`.** For a symmetric form, the isometries `g` with
`g n₊ = c n₊` for a unit `c` are exactly the composites of a rescaling along the light-cone axis
(a boost for `c > 0`), a transverse boost and an isometry `r` fixing `n₊` and `n₋`. The last acts
as an isometry of the transverse plane (`apply_mem_transverse_of_isPairStabilizer`), a rotation or
a reflection in Minkowski space. Here `g` and `r` are endomorphisms, which need not be invertible
for a degenerate form, so they form a monoid; the group of invertible ones is classified by
`isOrthogonal_and_bijective_and_exists_apply_nPlus_eq_smul_iff`. -/
theorem isOrthogonal_and_exists_apply_nPlus_eq_smul_iff (hS : B.IsSymm) (g : V →ₗ[R] V) :
    (B.IsOrthogonal g ∧ ∃ c : Rˣ, g L.nPlus = (c : R) • L.nPlus) ↔
      ∃ (c : Rˣ) (a : L.transverse) (r : V →ₗ[R] V), B.IsPairStabilizer L.nPlus L.nMinus r ∧
        g = L.rescaleMap c ∘ₗ L.transverseBoostMap a ∘ₗ r := by
  have hD := L.isOrthogonal_rescaleMap hS.isRefl
  refine ⟨fun ⟨hg, c, hc⟩ => ?_, fun ⟨c, a, r, hr, h⟩ => ?_⟩
  · -- `h = D_{c⁻¹} g` is an isometry fixing `n₊`, so it is a transverse boost after a stabilizer.
    set h := L.rescaleMap c⁻¹ ∘ₗ g with hh_def
    have hh : B.IsOrthogonal h := (hD _).comp hg
    have hhp : h L.nPlus = L.nPlus := by
      simp [hh_def, hc, smul_smul]
    refine ⟨c, L.isProj_transverseProj.codRestrict (h L.nMinus), _,
      L.isPairStabilizer_transverseBoostMap_neg_comp hS hh hhp, ?_⟩
    ext v
    simp [hh_def, L.transverseBoostMap_transverseBoostMap_neg _ hS.isRefl]
  · subst h
    exact ⟨(hD c).comp ((L.isOrthogonal_transverseBoostMap a hS).comp hr.isOrthogonal), c,
      by simp [hr.fixes_left, hS.isRefl]⟩

/-- **The residual invariance group.** For a symmetric form, the bijective isometries `g` that
preserve the line of `n₊`, `g n₊ = c n₊` for a unit `c`, are exactly the composites of a rescaling
along the light-cone axis (a boost for `c > 0`), a transverse boost and a bijective isometry `r`
fixing `n₊` and `n₋`. The last acts as an isometry of the transverse plane
(`apply_mem_transverse_of_isPairStabilizer`), a rotation or a reflection in Minkowski space. The
rescaling and the transverse boost are bijective (`rescaleMap_bijective`,
`transverseBoostMap_bijective`), so `g` is bijective iff `r` is. -/
theorem isOrthogonal_and_bijective_and_exists_apply_nPlus_eq_smul_iff (hS : B.IsSymm)
    (g : V →ₗ[R] V) :
    (B.IsOrthogonal g ∧ Function.Bijective g ∧ ∃ c : Rˣ, g L.nPlus = (c : R) • L.nPlus) ↔
      ∃ (c : Rˣ) (a : L.transverse) (r : V →ₗ[R] V), B.IsPairStabilizer L.nPlus L.nMinus r ∧
        Function.Bijective r ∧ g = L.rescaleMap c ∘ₗ L.transverseBoostMap a ∘ₗ r := by
  have hb (c : Rˣ) (a : L.transverse) (r : V →ₗ[R] V) :
      Function.Bijective (L.rescaleMap c ∘ₗ L.transverseBoostMap a ∘ₗ r) ↔
        Function.Bijective r := by
    rw [LinearMap.coe_comp, LinearMap.coe_comp, (L.rescaleMap_bijective c).of_comp_iff',
      (L.transverseBoostMap_bijective a hS.isRefl).of_comp_iff']
  constructor
  · rintro ⟨hg, hgb, hc⟩
    obtain ⟨c, a, r, hr, rfl⟩ := (L.isOrthogonal_and_exists_apply_nPlus_eq_smul_iff hS g).1 ⟨hg, hc⟩
    exact ⟨c, a, r, hr, (hb c a r).1 hgb, rfl⟩
  · rintro ⟨c, a, r, hr, hrb, rfl⟩
    obtain ⟨hg, hc⟩ :=
      (L.isOrthogonal_and_exists_apply_nPlus_eq_smul_iff hS _).2 ⟨c, a, r, hr, rfl⟩
    exact ⟨hg, (hb c a r).2 hrb, hc⟩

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
seen in the original frame. This is the counterpart, with `n₊` and `n₋` exchanged, of the
Minkowski-space `EpsilonEridani.LightFront.relativeTransverse_transverseBoost`, whose proof this
one follows. -/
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

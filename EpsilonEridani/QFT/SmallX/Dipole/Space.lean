/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

/-!
# The dipole space and its admissible set

Rapidity evolution of the colour dipole amplitude `N x y` — the linear BFKL equation and the
non-linear Balitsky-Kovchegov equation — is posed as an evolution equation on a Banach space of
amplitudes. This file constructs that space and two subsets of it: the amplitudes that satisfy the
unitarity bound `0 ≤ N x y ≤ 1`, and the smaller set of admissible amplitudes.

The *dipole space* `SmallX.dipoleSpace` consists of the bounded uniformly continuous real
functions `N (x, y)` of the two transverse endpoints that vanish on the diagonal, `N (x, x) = 0`,
with the supremum norm. It is the intersection of the closed subspace of bounded uniformly
continuous functions (`BoundedContinuousFunction.uniformContinuousSubmodule`) with the kernels of
the evaluations on the diagonal, so it is a closed subspace of a Banach space and hence itself a
Banach space: the diagonal constraint, colour transparency, survives every limit in the supremum
norm. The supremum norm is used, rather than an `L²` norm, because the unitarity bound
`0 ≤ N x y ≤ 1` is a pointwise statement, and in this norm it describes a closed, bounded set.

The *unitarity set* `SmallX.unitaritySet` consists of the elements of the dipole space whose
amplitude satisfies `0 ≤ N x y ≤ 1` at every pair of endpoints. A rapidity evolution preserves
unitarity if it leaves this set invariant.

The *admissible set* `SmallX.admissibleSet` consists of the elements of the dipole space whose
amplitude `SmallX.toAmplitude f` is admissible in the sense of `SmallX.IsAdmissible`: its S-matrix
`1 - N` is a positive-semidefinite kernel with values in `[0, 1]`. It is closed, convex and bounded,
but it is not a linear subspace: an admissible amplitude is non-negative, so its negative is
admissible only when it vanishes. It is contained in the unitarity set. That an evolution leaves the
admissible set invariant is a stronger statement than that it preserves unitarity for admissible
initial amplitudes: it also requires `1 - N` to stay positive semidefinite.

The Golec-Biernat-Wüsthoff amplitude is uniformly continuous and gives an element
`SmallX.golecBiernatWusthoffDipole` of the admissible set, nonzero for a nonzero saturation scale.
The black disc `SmallX.blackDisc`, although admissible, is discontinuous on the diagonal and does
not lie in the dipole space.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for the
dipole amplitude and its evolution, and Engel and Nagel, *One-Parameter Semigroups for Linear
Evolution Equations*, Springer 2000, ch. I, for semigroups on spaces of bounded uniformly
continuous functions.

## Main definitions

- `SmallX.dipoleSpace`: the closed subspace of bounded uniformly continuous functions of two
  transverse positions vanishing on the diagonal; as a type it is a real Banach space.
- `SmallX.toAmplitude`: an element of the dipole space as an amplitude `N x y`, a continuous
  linear map, injective by `SmallX.toAmplitude_injective`.
- `SmallX.ofAmplitude`: the element of the dipole space with a given uniformly continuous, bounded
  amplitude vanishing on the diagonal.
- `SmallX.admissibleSet`: the elements of the dipole space whose amplitude is admissible.
- `SmallX.unitaritySet`: the elements of the dipole space whose amplitude satisfies the unitarity
  bound `0 ≤ N x y ≤ 1`.
- `SmallX.golecBiernatWusthoffDipole`: the Golec-Biernat-Wüsthoff amplitude as an element of the
  dipole space.

## Main results

- `SmallX.mem_dipoleSpace_iff`: membership in the dipole space, with
  `SmallX.uniformContinuous_coe_dipoleSpace` and `SmallX.coe_dipoleSpace_apply_self` its
  consequences for an element.
- `SmallX.toAmplitude_le_toAmplitude`: the order on the dipole space is the pointwise order of
  amplitudes.
- `HasDerivWithinAt.toAmplitude_apply` and `HasDerivAt.toAmplitude_apply`: the values of the
  amplitude along a differentiable curve in the dipole space are differentiable.
- `SmallX.isClosed_admissibleSet`, `SmallX.convex_admissibleSet` and
  `SmallX.isBounded_admissibleSet`: the admissible set is closed, convex and bounded, with
  `SmallX.norm_le_one_of_mem_admissibleSet` the explicit bound.
- `SmallX.admissibleSet_subset_unitaritySet`: admissible amplitudes satisfy the unitarity bound.
- `SmallX.dipoleSpace.norm_le_iff` and `SmallX.norm_toAmplitude_apply_le`: the supremum norm in
  terms of the values of the amplitude.
- `SmallX.smul_notMem_admissibleSet` and `SmallX.not_exists_submodule_coe_eq_admissibleSet`: a
  negative multiple of a nonzero admissible amplitude is not admissible, so the admissible set is
  not a linear subspace.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open BoundedContinuousFunction Filter

/-- The **dipole space**: the bounded uniformly continuous real functions `N (x, y)` of the quark
position `x` and the antiquark position `y` in the transverse plane that vanish on the diagonal,
`N (x, x) = 0`, with the supremum norm. It is a closed subspace of the bounded continuous
functions, so as a type it is a real Banach space. -/
def dipoleSpace :
    ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) :=
  uniformContinuousSubmodule ℝ _ ℝ ⊓
    ⨅ x : EuclideanSpace ℝ (Fin 2), (⊥ : ClosedSubmodule ℝ ℝ).comap (evalCLM ℝ (x, x))

/-- The supremum norm on the dipole space. This is the instance of a closed submodule, restated so
that the norms on the spaces of bounded linear and bilinear maps of the dipole space are found by
instance search. -/
instance : SeminormedAddCommGroup dipoleSpace :=
  ClosedSubmodule.seminormedAddCommGroup dipoleSpace

/-- The dipole space is a real normed space. This is the instance of a closed submodule, restated
for the same reason as its norm. -/
instance : NormedSpace ℝ dipoleSpace :=
  ClosedSubmodule.normedSpace dipoleSpace

/-- A bounded continuous function of two transverse positions lies in the dipole space if and only
if it is uniformly continuous and vanishes on the diagonal. -/
@[simp]
theorem mem_dipoleSpace_iff {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ} :
    f ∈ dipoleSpace ↔ UniformContinuous f ∧ ∀ x, f (x, x) = 0 := by
  simp [dipoleSpace]

/-- An element of the dipole space is uniformly continuous in the pair of endpoints. -/
theorem uniformContinuous_coe_dipoleSpace (f : dipoleSpace) :
    UniformContinuous (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) :=
  (mem_dipoleSpace_iff.1 f.property).1

/-- An element of the dipole space vanishes on the diagonal: a dipole of zero size does not
scatter. -/
@[simp]
theorem coe_dipoleSpace_apply_self (f : dipoleSpace) (x : EuclideanSpace ℝ (Fin 2)) :
    (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) (x, x) = 0 :=
  (mem_dipoleSpace_iff.1 f.property).2 x

/-- An element of the dipole space as a dipole amplitude `N x y` of the quark and antiquark
positions, the form in which `SmallX.IsAdmissible` takes it. As a map into the amplitudes with
the topology of pointwise convergence it is continuous and linear. -/
def toAmplitude :
    dipoleSpace →L[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.pi fun y =>
    (evalCLM ℝ (x, y)).comp dipoleSpace.toSubmodule.subtypeL

/-- The values of the amplitude of an element of the dipole space. -/
@[simp]
theorem toAmplitude_apply (f : dipoleSpace) (x y : EuclideanSpace ℝ (Fin 2)) :
    toAmplitude f x y = (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) (x, y) :=
  (rfl)

/-- An element of the dipole space is determined by its amplitude. -/
theorem toAmplitude_injective : Function.Injective toAmplitude := fun f g h =>
  Subtype.ext <| BoundedContinuousFunction.ext fun ⟨x, y⟩ => by
    simpa using congrFun₂ h x y

/-- Two elements of the dipole space with the same amplitude are equal. -/
@[ext]
theorem dipoleSpace.ext {f g : dipoleSpace} (h : ∀ x y, toAmplitude f x y = toAmplitude g x y) :
    f = g :=
  toAmplitude_injective <| funext fun x => funext (h x)

/-- The order on the dipole space is the pointwise order of amplitudes. -/
@[simp]
theorem toAmplitude_le_toAmplitude {f g : dipoleSpace} :
    toAmplitude f ≤ toAmplitude g ↔ f ≤ g :=
  ⟨fun h p => by simpa using h p.1 p.2, fun h x y => by simpa using h (x, y)⟩

/-- An element of the dipole space is non-negative if and only if its amplitude is. -/
@[simp]
theorem toAmplitude_nonneg {f : dipoleSpace} : 0 ≤ toAmplitude f ↔ 0 ≤ f := by
  rw [← toAmplitude_le_toAmplitude, map_zero]

/-- An element of the dipole space is non-negative if and only if every value of its amplitude is
non-negative. -/
theorem dipoleSpace.nonneg_iff {f : dipoleSpace} : 0 ≤ f ↔ ∀ x y, 0 ≤ toAmplitude f x y := by
  simp only [← toAmplitude_nonneg, Pi.le_def, Pi.zero_apply]

/-- The element of the dipole space with amplitude `N`, for an amplitude `N` that is uniformly
continuous in the pair of endpoints, bounded by `C`, and vanishes on the diagonal. -/
def ofAmplitude (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hN : UniformContinuous (Function.uncurry N)) (C : ℝ) (hC : ∀ x y, ‖N x y‖ ≤ C)
    (h0 : ∀ x, N x x = 0) : dipoleSpace :=
  ⟨ofNormedAddCommGroup (Function.uncurry N) hN.continuous C fun p => hC p.1 p.2,
    mem_dipoleSpace_iff.2 ⟨hN, h0⟩⟩

/-- The amplitude of `SmallX.ofAmplitude N` is `N`. -/
@[simp]
theorem toAmplitude_ofAmplitude (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hN : UniformContinuous (Function.uncurry N)) (C : ℝ) (hC : ∀ x y, ‖N x y‖ ≤ C)
    (h0 : ∀ x, N x x = 0) : toAmplitude (ofAmplitude N hN C hC h0) = N :=
  (rfl)

/-- The values of `SmallX.ofAmplitude N` as a bounded continuous function are those of `N`. -/
@[simp]
theorem coe_ofAmplitude_apply (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hN : UniformContinuous (Function.uncurry N)) (C : ℝ) (hC : ∀ x y, ‖N x y‖ ≤ C)
    (h0 : ∀ x, N x x = 0) (x y : EuclideanSpace ℝ (Fin 2)) :
    (ofAmplitude N hN C hC h0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) (x, y) =
      N x y :=
  (rfl)

/-- Each value of the amplitude of an element of the dipole space is bounded by its supremum
norm. -/
theorem norm_toAmplitude_apply_le (f : dipoleSpace) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖toAmplitude f x y‖ ≤ ‖f‖ := by
  rw [toAmplitude_apply, ← ClosedSubmodule.norm_coe]
  exact norm_coe_le_norm _ (x, y)

/-- The supremum norm of an element of the dipole space is at most `C` if and only if every
value of its amplitude has absolute value at most `C`. -/
theorem dipoleSpace.norm_le_iff {f : dipoleSpace} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ x y, ‖toAmplitude f x y‖ ≤ C := by
  rw [← ClosedSubmodule.norm_coe, BoundedContinuousFunction.norm_le_of_nonempty, Prod.forall]
  simp only [toAmplitude_apply]

/-- The values of the amplitude along a curve in the dipole space that is differentiable within a
set are differentiable within that set, with derivative the values of the amplitude of the
derivative. -/
theorem _root_.HasDerivWithinAt.toAmplitude_apply {N : ℝ → dipoleSpace} {N' : dipoleSpace}
    {s : Set ℝ} {Y : ℝ} (hN : HasDerivWithinAt N N' s Y) (x y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivWithinAt (fun Y ↦ toAmplitude (N Y) x y) (toAmplitude N' x y) s Y := by
  have h := (.comp (.proj y) (.comp (.proj x) toAmplitude) :
    dipoleSpace →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt Y hN
  simpa [Function.comp_def] using h

/-- The values of the amplitude along a differentiable curve in the dipole space are differentiable,
with derivative the values of the amplitude of the derivative. -/
theorem _root_.HasDerivAt.toAmplitude_apply {N : ℝ → dipoleSpace} {N' : dipoleSpace} {Y : ℝ}
    (hN : HasDerivAt N N' Y) (x y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun Y ↦ toAmplitude (N Y) x y) (toAmplitude N' x y) Y :=
  hasDerivWithinAt_univ.1 (hN.hasDerivWithinAt.toAmplitude_apply x y)

/-- The **admissible set**: the elements of the dipole space whose amplitude is admissible,
`SmallX.IsAdmissible`. -/
def admissibleSet : Set dipoleSpace :=
  toAmplitude ⁻¹' {N | IsAdmissible N}

/-- An element of the dipole space lies in the admissible set if and only if its amplitude is
admissible. -/
@[simp]
theorem mem_admissibleSet_iff {f : dipoleSpace} :
    f ∈ admissibleSet ↔ IsAdmissible (toAmplitude f) :=
  (Iff.rfl)

/-- The zero amplitude, a completely transparent target, is admissible. -/
theorem zero_mem_admissibleSet : (0 : dipoleSpace) ∈ admissibleSet := by
  rw [mem_admissibleSet_iff, map_zero]
  exact isAdmissible_zero

/-- The admissible set is closed in the dipole space: a limit in the supremum norm is in
particular a pointwise limit, and admissibility is preserved by pointwise limits
(`SmallX.isClosed_setOfPred_isAdmissible`). -/
theorem isClosed_admissibleSet : IsClosed admissibleSet :=
  isClosed_setOfPred_isAdmissible.preimage toAmplitude.continuous

/-- The admissible set is convex: a mixture of two admissible amplitudes is admissible
(`SmallX.convex_setOfPred_isAdmissible`). -/
theorem convex_admissibleSet : Convex ℝ admissibleSet :=
  convex_setOfPred_isAdmissible.linear_preimage toAmplitude.toLinearMap

/-- An admissible amplitude has supremum norm at most one: it takes values in `[0, 1]`. -/
theorem norm_le_one_of_mem_admissibleSet {f : dipoleSpace} (hf : f ∈ admissibleSet) :
    ‖f‖ ≤ 1 :=
  dipoleSpace.norm_le_iff.2 (mem_admissibleSet_iff.1 hf).norm_le_one

/-- The admissible set is bounded in the dipole space, by the bound
`SmallX.norm_le_one_of_mem_admissibleSet`. -/
theorem isBounded_admissibleSet : Bornology.IsBounded admissibleSet :=
  isBounded_iff_forall_norm_le.2 ⟨1, fun _ hf => norm_le_one_of_mem_admissibleSet hf⟩

/-- The **unitarity set**: the elements of the dipole space whose amplitude satisfies the unitarity
bound `0 ≤ N x y ≤ 1` at every pair of endpoints. It contains the admissible set
(`SmallX.admissibleSet_subset_unitaritySet`), which in addition requires the S-matrix `1 - N` to be
a positive-semidefinite kernel. -/
def unitaritySet : Set dipoleSpace :=
  toAmplitude ⁻¹' Set.Icc 0 1

/-- An element of the dipole space lies in the unitarity set if and only if its amplitude takes
values in the unit interval. -/
@[simp]
theorem mem_unitaritySet_iff {f : dipoleSpace} :
    f ∈ unitaritySet ↔ ∀ x y, toAmplitude f x y ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitaritySet, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
    forall_and]

/-- Admissible amplitudes satisfy the unitarity bound (`SmallX.IsAdmissible.mem_Icc`). -/
theorem admissibleSet_subset_unitaritySet : admissibleSet ⊆ unitaritySet := fun _ hf =>
  mem_unitaritySet_iff.2 (mem_admissibleSet_iff.1 hf).mem_Icc

/-- The unitarity set is closed in the dipole space. -/
theorem isClosed_unitaritySet : IsClosed unitaritySet :=
  isClosed_Icc.preimage toAmplitude.continuous

/-- The unitarity set is convex. -/
theorem convex_unitaritySet : Convex ℝ unitaritySet :=
  (convex_Icc 0 1).linear_preimage toAmplitude.toLinearMap

/-- An amplitude that satisfies the unitarity bound has supremum norm at most one. -/
theorem norm_le_one_of_mem_unitaritySet {f : dipoleSpace} (hf : f ∈ unitaritySet) : ‖f‖ ≤ 1 :=
  dipoleSpace.norm_le_iff.2 fun x y => by
    have h := mem_unitaritySet_iff.1 hf x y
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- A negative multiple of a nonzero admissible amplitude is not admissible: admissible amplitudes
are non-negative, so `N` and `c • N` with `c < 0` are both admissible only for `N = 0`. -/
theorem smul_notMem_admissibleSet {f : dipoleSpace} (hf : f ∈ admissibleSet) (hf₀ : f ≠ 0)
    {c : ℝ} (hc : c < 0) : c • f ∉ admissibleSet := by
  intro hcf
  refine hf₀ (dipoleSpace.ext fun x y => ?_)
  have h₁ := (mem_admissibleSet_iff.1 hf).nonneg x y
  have h₂ := (mem_admissibleSet_iff.1 hcf).nonneg x y
  simp only [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h₂ ⊢
  nlinarith

/-- The **Golec-Biernat-Wüsthoff amplitude** `N x y = 1 - exp (-Q_s² ‖x - y‖² / 4)` at
saturation scale `Q_s`, as an element of the dipole space. -/
def golecBiernatWusthoffDipole (Qs : ℝ) : dipoleSpace :=
  ofAmplitude (golecBiernatWusthoff Qs) (uniformContinuous_uncurry_golecBiernatWusthoff Qs) 1
    (isAdmissible_golecBiernatWusthoff Qs).norm_le_one (golecBiernatWusthoff_self Qs)

/-- The values of the Golec-Biernat-Wüsthoff element of the dipole space. -/
@[simp]
theorem coe_golecBiernatWusthoffDipole_apply (Qs : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    (golecBiernatWusthoffDipole Qs : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ)
      (x, y) = golecBiernatWusthoff Qs x y :=
  coe_ofAmplitude_apply _ _ _ _ _ x y

/-- The amplitude of the Golec-Biernat-Wüsthoff element of the dipole space is the
Golec-Biernat-Wüsthoff amplitude. -/
@[simp]
theorem toAmplitude_golecBiernatWusthoffDipole (Qs : ℝ) :
    toAmplitude (golecBiernatWusthoffDipole Qs) = golecBiernatWusthoff Qs :=
  toAmplitude_ofAmplitude _ _ _ _ _

/-- The Golec-Biernat-Wüsthoff amplitude lies in the admissible set
(`SmallX.isAdmissible_golecBiernatWusthoff`). -/
theorem golecBiernatWusthoffDipole_mem_admissibleSet (Qs : ℝ) :
    golecBiernatWusthoffDipole Qs ∈ admissibleSet := by
  simpa using isAdmissible_golecBiernatWusthoff Qs

/-- For a nonzero saturation scale the Golec-Biernat-Wüsthoff amplitude is nonzero: a dipole of
nonzero size scatters. -/
theorem golecBiernatWusthoffDipole_ne_zero {Qs : ℝ} (hQs : Qs ≠ 0) :
    golecBiernatWusthoffDipole Qs ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  intro h
  have h₁ : golecBiernatWusthoff Qs x 0 = 0 := by
    simpa using congrFun₂ (congrArg toAmplitude h) x 0
  have h₂ : Real.exp (-(Qs ^ 2 / 4 * ‖x‖ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  simp only [golecBiernatWusthoff_def, sub_zero] at h₁
  linarith

/-- The admissible set is **not a linear subspace** of the dipole space: it contains the nonzero
Golec-Biernat-Wüsthoff amplitude but not its negative (`SmallX.smul_notMem_admissibleSet`). -/
theorem not_exists_submodule_coe_eq_admissibleSet :
    ¬ ∃ p : Submodule ℝ dipoleSpace, (p : Set dipoleSpace) = admissibleSet := by
  rintro ⟨p, hp⟩
  have hg := golecBiernatWusthoffDipole_mem_admissibleSet 1
  refine smul_notMem_admissibleSet hg (golecBiernatWusthoffDipole_ne_zero one_ne_zero)
    (neg_one_lt_zero (R := ℝ)) ?_
  rw [← hp, SetLike.mem_coe] at hg ⊢
  exact p.smul_mem (-1) hg

end SmallX
end QFT
end EpsilonEridani

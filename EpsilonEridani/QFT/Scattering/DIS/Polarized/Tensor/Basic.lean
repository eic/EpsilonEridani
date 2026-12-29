/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck, witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Kinematics
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import EpsilonEridani.Mathematics.LinearAlgebra.Alternating.BilinMap
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearMap
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The antisymmetric hadronic tensor of polarised DIS

The spin-dependent part of the hadronic tensor is antisymmetric. With the factor `i` divided
out it is a real alternating bilinear form, decomposed on the two covariant structures

- `E₁(v, w) = ε(v, w, q, S)` (`spinStructureOne`),
- `E₂(v, w) = ε(v, w, q, (p·q) S − (S·q) p)` (`spinStructureTwo`),

built from an alternating four-form `ε`, the momentum transfer `q`, the hadron momentum `p` and
the spin vector `S` of `PolarizedKinematics`. Both are alternating, so they satisfy
`TensorAssumptions` by `tensorAssumptions_iff_isAlt` (`tensorAssumptions_spinStructureOne`,
`tensorAssumptions_spinStructureTwo`), and both are conserved: they vanish when either argument
is `q`; `E₁` also vanishes when either argument is `S`, and `E₂` when either argument is its own
fixed vector `(p·q) S − (S·q) p`. Both are odd under spin reversal
`PolarizedKinematics.reverse`.

`spinStructureOneLinearMap` and `spinStructureTwoLinearMap` describe the two structures as
linear families of spin vectors at fixed unpolarised kinematics. Both are alternating and
conserved at every spin, and evaluation at `S` recovers the corresponding fixed-spin structure.
`vectorPolarizedFamilies` is the space of all covariant, conserved and alternating families of
this kind; `Polarized.Tensor.Completeness` shows that the two structures span it.

`fromG1G2 ε K g₁ g₂` is the tensor with structure-function values `g₁`, `g₂`, that is
```text
(M / (p·q)) · g₁ · E₁ + (M / (p·q)²) · g₂ · E₂ = (M / (p·q)) · ε(·, ·, q, g₁ S + g₂ S_⊥),
```
with `M = √(p·p)` the target mass and `S_⊥ = S − ((S·q)/(p·q)) p` (the second form is
`fromG1G2_eq_smul_bilinMap`). Its spin-linear form `fromG1G2LinearMap g ε K g₁ g₂` sends an
arbitrary spin vector to the corresponding tensor, alternating and conserved at every spin,
and recovers `fromG1G2` at `S`.
`IsG1G2Decomposition ε K G W` says that `W` is `fromG1G2` at the
values of `G` at the kinematic point of `K`. These are the antisymmetric counterparts of
`Tensors.Hadronic.IsF1F2Decomposition` and `Tensors.Hadronic.fromF1F2`.

`SpinUniquenessAssumptions` collects two probe pairs distinguishing `E₁` from `E₂`; under it the
two structures are linearly independent (`LinearMap.DistinguishingProbes.linearIndependent`).
If `E₁`, `E₂` are linearly independent, `M² > 0` and `p·q ≠ 0`, then `fromG1G2` determines
`g₁`, `g₂` (`fromG1G2_inj`), so it is non-zero unless both structure-function values vanish
(`fromG1G2_ne_zero`) and a decomposition fixes the structure-function values
(`IsG1G2Decomposition.unique`).
`Witness.polFour` gives Minkowski kinematics on `ℝ⁴` where such probes exist for the volume form
`ε = (Pi.basisFun ℝ (Fin 4)).det` of the standard basis (`Witness.spinUniquenessWit`).

## Orientation

An abstract `V` carrying only a bilinear form has no volume form, so the four-form `ε` is
explicit data, as for `Tensors.Leptonic.lMuNuOdd`. Replacing `ε` by `-ε` flips the sign
of both structures (`spinStructureOne_neg_orientation`, `spinStructureTwo_neg_orientation`) and
of `fromG1G2` (`fromG1G2_neg_orientation`), hence of every asymmetry built from them
(`IsG1G2Decomposition.neg_orientation`), so these signs are meaningful only once `ε` is fixed.

## Geometric non-degeneracy

`Polarized.Tensor.Uniqueness` establishes independence of the spin structures
for independent `p, q, S` on a four-dimensional space, a nonzero volume form
and `S·q ≠ 0`. At `S·q = 0` the structures degenerate, `E₂ = (p·q) E₁`
(`spinStructureTwo_eq_smul_spinStructureOne_of_S_q_eq_zero`).

The alternating forms vanishing on `q` form a three-dimensional space.
For a parity-conserving spin-linear tensor family, spin transforms as an axial vector.
Under the physical spectator anisotropy hypothesis this forces its value on
`(p, S)` to vanish. The resulting two-dimensional space at fixed spin is
characterised in `Polarized.Tensor.Uniqueness`, which also proves the axial
covariance of the two spin structures and exhibits the failure of current
conservation for the candidate `ε(v, w, p, S)`.

## References

* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1; arXiv:hep-ph/9501369, §§2–3.
* A. V. Manohar, *An introduction to spin dependent deep inelastic scattering*,
  arXiv:hep-ph/9204208, §§2–3.
* B. Lampe and E. Reya, *Spin physics and polarized structure functions*, Phys. Rept. **332**
  (2000) 1; arXiv:hep-ph/9810270, §2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Polarized

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Tensors.Hadronic (IsKinematicStabilizer pTransverse pTransverse_eq_sub_smul)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

/-! ### The two covariant structures -/

/-- The first covariant structure of the antisymmetric hadronic tensor,
`E₁(v, w) = ε(v, w, q, S)`. -/
def spinStructureOne (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) : Bilin V :=
  ε.bilinMap ![K.q, K.S]

/-- `E₁` unfolded to its definition. -/
lemma spinStructureOne_def (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    spinStructureOne ε K = ε.bilinMap ![K.q, K.S] :=
  (rfl)

/-- Pointwise value of `E₁`. -/
lemma spinStructureOne_apply (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (v w : V) :
    spinStructureOne ε K v w = ε ![v, w, K.q, K.S] :=
  ε.bilinMap_apply _ _ _

/-- The second covariant structure of the antisymmetric hadronic tensor,
`E₂(v, w) = ε(v, w, q, (p·q) S − (S·q) p)`. -/
def spinStructureTwo (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) : Bilin V :=
  ε.bilinMap ![K.q, g K.p K.q • K.S - g K.S K.q • K.p]

/-- `E₂` unfolded to its definition. -/
lemma spinStructureTwo_def (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    spinStructureTwo ε K = ε.bilinMap ![K.q, g K.p K.q • K.S - g K.S K.q • K.p] :=
  (rfl)

/-- Pointwise value of `E₂`. -/
lemma spinStructureTwo_apply (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (v w : V) :
    spinStructureTwo ε K v w = ε ![v, w, K.q, g K.p K.q • K.S - g K.S K.q • K.p] :=
  ε.bilinMap_apply _ _ _

/-- `E₂ = (p·q) E₁ − (S·q) ε(·, ·, q, p)`. -/
theorem spinStructureTwo_eq_smul_sub_smul (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) :
    spinStructureTwo ε K =
      g K.p K.q • spinStructureOne ε K - g K.S K.q • ε.bilinMap ![K.q, K.p] := by
  rw [spinStructureTwo_def, spinStructureOne_def, ε.bilinMap_pair_sub_snd, ε.bilinMap_pair_smul_snd,
    ε.bilinMap_pair_smul_snd]

/-- At `S·q = 0` the two covariant structures degenerate: `E₂ = (p·q) E₁`. -/
theorem spinStructureTwo_eq_smul_spinStructureOne_of_S_q_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (hSq : g K.S K.q = 0) :
    spinStructureTwo ε K = g K.p K.q • spinStructureOne ε K := by
  rw [spinStructureTwo_eq_smul_sub_smul, hSq, zero_smul]
  -- `rw [sub_zero]` cannot see the subtraction on `Bilin V = LinearMap.BilinForm ℝ V`, so the
  -- group is named explicitly.
  exact sub_zero (G := Bilin V) _

/-! ### Spin-linear families -/

/-- The first tensor structure as a linear family of spin vectors at fixed
unpolarized kinematics. -/
def spinStructureOneLinearMap (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) :
    V →ₗ[ℝ] Bilin V where
  toFun s := ε.bilinMap ![K.q, s]
  map_add' s t := ε.bilinMap_pair_add_snd K.q s t
  map_smul' c s := ε.bilinMap_pair_smul_snd K.q s c

/-- Evaluation of the first spin-linear family. -/
@[simp low] lemma spinStructureOneLinearMap_apply (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) :
    spinStructureOneLinearMap ε K s = ε.bilinMap ![K.q, s] := (rfl)

/-- At every spin the first family is alternating. -/
theorem isAlt_spinStructureOneLinearMap (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) : (spinStructureOneLinearMap ε K s).IsAlt := by
  rw [spinStructureOneLinearMap_apply]
  exact ε.isAlt_bilinMap _

-- Pre-order simplification of conservation avoids expanding the spin-linear family first.
/-- At every spin the first family is conserved in its first slot. -/
@[simp↓] theorem spinStructureOneLinearMap_conserved_left (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s w : V) : spinStructureOneLinearMap ε K s K.q w = 0 := by
  rw [spinStructureOneLinearMap_apply]
  exact ε.bilinMap_apply_left_eq_zero ![K.q, s] 0 w

/-- At every spin the first family is conserved in its second slot. -/
@[simp↓] theorem spinStructureOneLinearMap_conserved_right (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s v : V) : spinStructureOneLinearMap ε K s v K.q = 0 := by
  rw [spinStructureOneLinearMap_apply]
  exact ε.bilinMap_apply_right_eq_zero ![K.q, s] 0 v

/-- At the normalized spin vector this family gives the existing first structure. -/
@[simp] lemma spinStructureOneLinearMap_apply_S (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureOneLinearMap ε K.toDisKinematics K.S =
      spinStructureOne ε K := by
  rw [spinStructureOneLinearMap_apply, spinStructureOne_def]

/-- The value of the first family, as a linear map on `V`, at the target momentum `p`. -/
@[simp] lemma spinStructureOneLinearMap_apply_p (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) :
    spinStructureOneLinearMap ε K K.p = -ε.bilinMap ![K.p, K.q] := by
  have hswap : ![K.q, K.p] = ![K.p, K.q] ∘ Equiv.swap 0 1 := by
    ext1 i
    fin_cases i <;> rfl
  rw [spinStructureOneLinearMap_apply, hswap, ε.bilinMap_comp_swap _ (by decide)]

/-- The first family at a vector `s`, evaluated on `(p_T, w)`, contracts the four-form with `s`,
`w`, `p` and `q`. -/
lemma spinStructureOneLinearMap_apply_pTransverse (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s w : V) :
    spinStructureOneLinearMap ε K s (pTransverse g K) w = ε ![s, w, K.p, K.q] := by
  have hperm : ![K.p, w, K.q, s] = ![s, w, K.p, K.q] ∘ c[0, 2, 3] := by
    ext1 i
    fin_cases i <;> rfl
  have hsign : Equiv.Perm.sign (c[0, 2, 3] : Equiv.Perm (Fin 4)) = 1 := by decide
  rw [pTransverse_eq_sub_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    spinStructureOneLinearMap_conserved_left, smul_zero, sub_zero, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply, hperm, ε.map_perm, hsign, one_smul]

/-- The second tensor structure as a linear family of spin vectors at fixed
unpolarized kinematics. Its spin argument in the volume form is
`(p·q) s - (s·q) p`. -/
def spinStructureTwoLinearMap (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) : V →ₗ[ℝ] Bilin V :=
  (spinStructureOneLinearMap ε K).comp
    ((g K.p K.q) • LinearMap.id - (g.flip K.q).smulRight K.p)

/-- Evaluation of the second spin-linear family. -/
@[simp low] lemma spinStructureTwoLinearMap_apply (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) :
    spinStructureTwoLinearMap g ε K s =
      spinStructureOneLinearMap ε K (g K.p K.q • s - g s K.q • K.p) := by
  simp only [spinStructureTwoLinearMap, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.BilinForm.flip_apply]

/-- At every spin the second family is alternating. -/
theorem isAlt_spinStructureTwoLinearMap (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) : (spinStructureTwoLinearMap g ε K s).IsAlt := by
  rw [spinStructureTwoLinearMap_apply]
  exact isAlt_spinStructureOneLinearMap ε K _

/-- At every spin the second family is conserved in its first slot. -/
@[simp↓] theorem spinStructureTwoLinearMap_conserved_left (g : Bilin V)
    (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) (s w : V) :
    spinStructureTwoLinearMap g ε K s K.q w = 0 := by
  rw [spinStructureTwoLinearMap_apply, spinStructureOneLinearMap_conserved_left]

/-- At every spin the second family is conserved in its second slot. -/
@[simp↓] theorem spinStructureTwoLinearMap_conserved_right (g : Bilin V)
    (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) (s v : V) :
    spinStructureTwoLinearMap g ε K s v K.q = 0 := by
  rw [spinStructureTwoLinearMap_apply, spinStructureOneLinearMap_conserved_right]

/-- At the normalized spin vector this family gives the existing second structure. -/
@[simp] lemma spinStructureTwoLinearMap_apply_S (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureTwoLinearMap g ε K.toDisKinematics K.S =
      spinStructureTwo ε K := by
  rw [spinStructureTwoLinearMap_apply, spinStructureOneLinearMap_apply, spinStructureTwo_def]

/-- A combination of the two structures at a vector `s` orthogonal to `q`, on `(p_T, w)`. For `s`
and `w` the two spectator directions this is the transverse component of the tensor. -/
lemma smul_add_smul_spinStructures_apply_pTransverse (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) {s : V} (hs : g s K.q = 0) (w : V) (a₁ a₂ : ℝ) :
    (a₁ • spinStructureOneLinearMap ε K + a₂ • spinStructureTwoLinearMap g ε K) s
        (pTransverse g K) w = ε ![s, w, K.p, K.q] * (a₁ + g K.p K.q * a₂) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, spinStructureTwoLinearMap_apply, hs,
    zero_smul, sub_zero, map_smul, spinStructureOneLinearMap_apply_pTransverse, smul_eq_mul]
  ring

/-- A combination of the two structures at the part of `q` orthogonal to `p`. For `v` and `w` the
two spectator directions this is the longitudinal component of the tensor. For null `p` the
totalized projection is `q` itself. -/
lemma smul_add_smul_spinStructures_apply_orthogonalProjectionCompl (hSymm : g.IsSymm)
    (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) (v w : V) (a₁ a₂ : ℝ) :
    (a₁ • spinStructureOneLinearMap ε K + a₂ • spinStructureTwoLinearMap g ε K)
        (g.orthogonalProjectionCompl K.p K.q) v w =
      ε ![v, w, K.p, K.q] * (g K.p K.q / g K.p K.p * a₁ + g K.q K.q * a₂) := by
  have hq : spinStructureOneLinearMap ε K K.q = 0 := by
    rw [spinStructureOneLinearMap_apply, ε.bilinMap_pair_self]
  simp only [spinStructureTwoLinearMap_apply, LinearMap.BilinForm.orthogonalProjectionCompl_apply,
    map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_eq_mul, hq, spinStructureOneLinearMap_apply_p, LinearMap.zero_apply,
    AlternatingMap.bilinMap_apply, hSymm.eq K.q K.p, div_eq_mul_inv]
  ring

/-! ### Covariant, conserved and alternating families -/

/-- The families of tensors linear in the spin vector `s` of a target, `s·p = 0`, that can occur in
its hadronic tensor: those that are covariant, meaning that an isometry `f` fixing `p` and `q`
carries the value at `s` to the value at the transformed spin vector `det f • f s`, conserved, and
alternating. In a finite-dimensional space with a nondegenerate metric this is the transformation
law of an axial vector, and covariance under the reflections contains parity; in infinite dimension
`LinearMap.det` is `1` for every map. Alternation expresses invariance under time reversal;
conservation in the second slot follows from it. -/
def vectorPolarizedFamilies (g : Bilin V) (K : DisKinematics V) :
    Submodule ℝ (LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) where
  carrier := {Φ | (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ s s' : LinearMap.ker (g K.p), (s' : V) = LinearMap.det f • f s →
        ∀ v w, Φ s' (f v) (f w) = Φ s v w) ∧
    (∀ s v, Φ s K.q v = 0) ∧ ∀ s, (Φ s).IsAlt}
  add_mem' := by
    rintro Φ Ψ ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨fun f hf s s' h v w => ?_, fun s v => ?_, fun s => (h₃ s).add (h₃' s)⟩
    · simp only [LinearMap.add_apply, h₁ f hf s s' h, h₁' f hf s s' h]
    · simp only [LinearMap.add_apply, h₂, h₂', add_zero]
  zero_mem' := ⟨by simp, by simp, fun _ => LinearMap.BilinForm.isAlt_zero⟩
  smul_mem' := by
    rintro c Φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun f hf s s' h v w => ?_, fun s v => ?_, fun s => (h₃ s).smul c⟩
    · simp only [LinearMap.smul_apply, h₁ f hf s s' h]
    · simp only [LinearMap.smul_apply, h₂, smul_zero]

/-- Membership in `vectorPolarizedFamilies`: covariance, conservation and alternation. -/
@[simp]
lemma mem_vectorPolarizedFamilies_iff {K : DisKinematics V}
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} :
    Φ ∈ vectorPolarizedFamilies g K ↔
      (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
        ∀ s s' : LinearMap.ker (g K.p), (s' : V) = LinearMap.det f • f s →
          ∀ v w, Φ s' (f v) (f w) = Φ s v w) ∧
      (∀ s v, Φ s K.q v = 0) ∧ ∀ s, (Φ s).IsAlt := Iff.rfl

/-- A family in `vectorPolarizedFamilies` is conserved in the second slot too, by alternation. -/
lemma apply_apply_q_eq_zero_of_mem_vectorPolarizedFamilies {K : DisKinematics V}
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K)
    (s : LinearMap.ker (g K.p)) (v : V) : Φ s v K.q = 0 := by
  obtain ⟨-, hcons, halt⟩ := mem_vectorPolarizedFamilies_iff.mp hΦ
  rw [← (halt s).neg_eq, hcons, neg_zero]

/-! ### Alternation and conservation -/

/-- The first covariant structure is alternating. -/
theorem isAlt_spinStructureOne (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    (spinStructureOne ε K).IsAlt :=
  ε.isAlt_bilinMap _

/-- The second covariant structure is alternating. -/
theorem isAlt_spinStructureTwo (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    (spinStructureTwo ε K).IsAlt :=
  ε.isAlt_bilinMap _

/-- The first covariant structure satisfies the antisymmetry interface `TensorAssumptions`. -/
theorem tensorAssumptions_spinStructureOne (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    TensorAssumptions V (spinStructureOne ε K) :=
  tensorAssumptions_iff_isAlt.mpr (isAlt_spinStructureOne ε K)

/-- The second covariant structure satisfies the antisymmetry interface `TensorAssumptions`. -/
theorem tensorAssumptions_spinStructureTwo (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    TensorAssumptions V (spinStructureTwo ε K) :=
  tensorAssumptions_iff_isAlt.mpr (isAlt_spinStructureTwo ε K)

/-- `E₁` vanishes on the diagonal. -/
@[simp] theorem spinStructureOne_apply_self (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (v : V) : spinStructureOne ε K v v = 0 :=
  ε.bilinMap_apply_self _ v

/-- `E₂` vanishes on the diagonal. -/
@[simp] theorem spinStructureTwo_apply_self (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (v : V) : spinStructureTwo ε K v v = 0 :=
  ε.bilinMap_apply_self _ v

/-- `E₁` is conserved in its first slot. -/
@[simp] theorem spinStructureOne_conserved_left (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (w : V) : spinStructureOne ε K K.q w = 0 := by
  simpa only [spinStructureOne, Matrix.cons_val_zero] using
    ε.bilinMap_apply_left_eq_zero ![K.q, K.S] 0 w

/-- `E₁` is conserved in its second slot. -/
@[simp] theorem spinStructureOne_conserved_right (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (v : V) : spinStructureOne ε K v K.q = 0 := by
  simpa only [spinStructureOne, Matrix.cons_val_zero] using
    ε.bilinMap_apply_right_eq_zero ![K.q, K.S] 0 v

/-- `E₁` annihilates the spin vector in its first slot. -/
@[simp] theorem spinStructureOne_apply_S_left_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (w : V) : spinStructureOne ε K K.S w = 0 := by
  simpa only [spinStructureOne, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    ε.bilinMap_apply_left_eq_zero ![K.q, K.S] 1 w

/-- `E₁` annihilates the spin vector in its second slot. -/
@[simp] theorem spinStructureOne_apply_S_right_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (v : V) : spinStructureOne ε K v K.S = 0 := by
  simpa only [spinStructureOne, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    ε.bilinMap_apply_right_eq_zero ![K.q, K.S] 1 v

/-- `E₂` is conserved in its first slot. -/
@[simp] theorem spinStructureTwo_conserved_left (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (w : V) : spinStructureTwo ε K K.q w = 0 := by
  simpa only [spinStructureTwo, Matrix.cons_val_zero] using
    ε.bilinMap_apply_left_eq_zero ![K.q, g K.p K.q • K.S - g K.S K.q • K.p] 0 w

/-- `E₂` is conserved in its second slot. -/
@[simp] theorem spinStructureTwo_conserved_right (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (v : V) : spinStructureTwo ε K v K.q = 0 := by
  simpa only [spinStructureTwo, Matrix.cons_val_zero] using
    ε.bilinMap_apply_right_eq_zero ![K.q, g K.p K.q • K.S - g K.S K.q • K.p] 0 v

/-- `E₂` annihilates its own fixed vector `(p·q) S − (S·q) p` in its first slot. -/
theorem spinStructureTwo_apply_smul_S_sub_smul_p_left_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (w : V) :
    spinStructureTwo ε K (g K.p K.q • K.S - g K.S K.q • K.p) w = 0 := by
  simpa only [spinStructureTwo, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    ε.bilinMap_apply_left_eq_zero ![K.q, g K.p K.q • K.S - g K.S K.q • K.p] 1 w

/-- `E₂` annihilates its own fixed vector `(p·q) S − (S·q) p` in its second slot. -/
theorem spinStructureTwo_apply_smul_S_sub_smul_p_right_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) (v : V) :
    spinStructureTwo ε K v (g K.p K.q • K.S - g K.S K.q • K.p) = 0 := by
  simpa only [spinStructureTwo, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
    ε.bilinMap_apply_right_eq_zero ![K.q, g K.p K.q • K.S - g K.S K.q • K.p] 1 v

/-- The second spin structure vanishes on the target momentum and spin vector. -/
@[simp] theorem spinStructureTwo_apply_p_S_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureTwo ε K K.p K.S = 0 := by
  have hz : ε.bilinMap ![K.q, K.p] K.p K.S = 0 :=
    ε.bilinMap_apply_left_eq_zero ![K.q, K.p] 1 K.S
  simp [spinStructureTwo_eq_smul_sub_smul, hz]

/-- The second spin structure also vanishes on the reversed pair of arguments. -/
@[simp] theorem spinStructureTwo_apply_S_p_eq_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureTwo ε K K.S K.p = 0 :=
  (isAlt_spinStructureTwo ε K).isRefl.eq_zero (spinStructureTwo_apply_p_S_eq_zero ε K)

/-! ### Spin reversal and orientation -/

/-- `E₁` is odd under spin reversal `S ↦ -S`. -/
@[simp] theorem spinStructureOne_reverse (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureOne ε K.reverse = -spinStructureOne ε K := by
  simp only [spinStructureOne, PolarizedKinematics.reverse_S,
    PolarizedKinematics.reverse_toDisKinematics, ε.bilinMap_pair_neg_snd]

/-- `E₂` is odd under spin reversal `S ↦ -S`. -/
@[simp] theorem spinStructureTwo_reverse (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureTwo ε K.reverse = -spinStructureTwo ε K := by
  have h : g K.p K.q • -K.S - g (-K.S) K.q • K.p = -(g K.p K.q • K.S - g K.S K.q • K.p) := by
    rw [map_neg, LinearMap.neg_apply]
    module
  simp only [spinStructureTwo, PolarizedKinematics.reverse_S,
    PolarizedKinematics.reverse_toDisKinematics]
  rw [h, ε.bilinMap_pair_neg_snd]

/-- Reversing the orientation `ε ↦ -ε` negates `E₁`. -/
@[simp] theorem spinStructureOne_neg_orientation (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) :
    spinStructureOne (-ε) K = -spinStructureOne ε K :=
  ε.neg_bilinMap _

/-- Reversing the orientation `ε ↦ -ε` negates `E₂`. -/
@[simp] theorem spinStructureTwo_neg_orientation (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) :
    spinStructureTwo (-ε) K = -spinStructureTwo ε K :=
  ε.neg_bilinMap _

/-! ### The tensor built from `g₁`, `g₂` -/

/-- The antisymmetric tensor with structure-function values `g₁`, `g₂`,
```text
(M / (p·q)) · g₁ · E₁ + (M / (p·q)²) · g₂ · E₂,
```
where `M = √(p·p)` is the target mass. Equivalently it is
`(M / (p·q)) · ε(·, ·, q, g₁ S + g₂ (S − ((S·q)/(p·q)) p))` (`fromG1G2_eq_smul_bilinMap`),
the standard form of the spin-dependent hadronic tensor for a spin vector normalised to
`S·S = -1`. -/
def fromG1G2 (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (g₁ g₂ : ℝ) : Bilin V :=
  (√(K.M2 g) / g K.p K.q * g₁) • spinStructureOne ε K
    + (√(K.M2 g) / g K.p K.q ^ 2 * g₂) • spinStructureTwo ε K

/-- `fromG1G2` unfolded to its definition. -/
lemma fromG1G2_def (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (g₁ g₂ : ℝ) :
    fromG1G2 ε K g₁ g₂ = (√(K.M2 g) / g K.p K.q * g₁) • spinStructureOne ε K
      + (√(K.M2 g) / g K.p K.q ^ 2 * g₂) • spinStructureTwo ε K :=
  (rfl)

/-- Pointwise value of `fromG1G2`. -/
lemma fromG1G2_apply (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (g₁ g₂ : ℝ)
    (v w : V) :
    fromG1G2 ε K g₁ g₂ v w = √(K.M2 g) / g K.p K.q * g₁ * spinStructureOne ε K v w
      + √(K.M2 g) / g K.p K.q ^ 2 * g₂ * spinStructureTwo ε K v w := by
  simp only [fromG1G2, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- `fromG1G2` in standard form, as a single contraction of `ε` with `q` and a combination of
the spin vector `S` and its projection `S − ((S·q)/(p·q)) p`:
`(M / (p·q)) · ε(·, ·, q, g₁ S + g₂ (S − ((S·q)/(p·q)) p))`. Both sides vanish when `p·q = 0`, by
the convention `x / 0 = 0`. -/
theorem fromG1G2_eq_smul_bilinMap (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) :
    fromG1G2 ε K g₁ g₂ = (√(K.M2 g) / g K.p K.q) •
      ε.bilinMap ![K.q, g₁ • K.S + g₂ • (K.S - (g K.S K.q / g K.p K.q) • K.p)] := by
  have hvec : g₁ • K.S + g₂ • (K.S - (g K.S K.q / g K.p K.q) • K.p) =
      (g₁ + g₂) • K.S - (g₂ * (g K.S K.q / g K.p K.q)) • K.p := by
    module
  rw [fromG1G2_def, spinStructureTwo_eq_smul_sub_smul, hvec, ε.bilinMap_pair_sub_snd,
    ε.bilinMap_pair_smul_snd, ε.bilinMap_pair_smul_snd, ← spinStructureOne_def]
  rcases eq_or_ne (g K.p K.q) 0 with hpq | hpq
  · simp [hpq]
  · match_scalars <;> field_simp

/-- `fromG1G2` vanishes when both structure-function values vanish. -/
@[simp] lemma fromG1G2_zero_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    fromG1G2 ε K 0 0 = 0 := by
  simp only [fromG1G2, mul_zero, zero_smul, add_zero]

/-- `fromG1G2` is alternating. -/
theorem isAlt_fromG1G2 (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (g₁ g₂ : ℝ) :
    (fromG1G2 ε K g₁ g₂).IsAlt :=
  ((isAlt_spinStructureOne ε K).smul _).add ((isAlt_spinStructureTwo ε K).smul _)

/-- `fromG1G2` vanishes on the diagonal. -/
@[simp] theorem fromG1G2_apply_self (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) (v : V) : fromG1G2 ε K g₁ g₂ v v = 0 :=
  isAlt_fromG1G2 ε K g₁ g₂ v

/-- `fromG1G2` satisfies the antisymmetry interface `TensorAssumptions`. -/
theorem tensorAssumptions_fromG1G2 (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) : TensorAssumptions V (fromG1G2 ε K g₁ g₂) :=
  tensorAssumptions_iff_isAlt.mpr (isAlt_fromG1G2 ε K g₁ g₂)

/-- `fromG1G2` is conserved in its first slot. -/
@[simp] theorem fromG1G2_conserved_left (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) (w : V) : fromG1G2 ε K g₁ g₂ K.q w = 0 := by
  simp [fromG1G2_apply]

/-- `fromG1G2` is conserved in its second slot. -/
@[simp] theorem fromG1G2_conserved_right (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) (v : V) : fromG1G2 ε K g₁ g₂ v K.q = 0 := by
  simp [fromG1G2_apply]

/-- `fromG1G2` is odd under spin reversal `S ↦ -S`. -/
@[simp] theorem fromG1G2_reverse (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) : fromG1G2 ε K.reverse g₁ g₂ = -fromG1G2 ε K g₁ g₂ := by
  ext v w
  simp only [fromG1G2_apply, LinearMap.neg_apply, spinStructureOne_reverse,
    spinStructureTwo_reverse, PolarizedKinematics.reverse_toDisKinematics]
  ring

/-- Reversing the orientation `ε ↦ -ε` negates `fromG1G2`. -/
@[simp] theorem fromG1G2_neg_orientation (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) :
    fromG1G2 (-ε) K g₁ g₂ = -fromG1G2 ε K g₁ g₂ := by
  ext v w
  simp only [fromG1G2_apply, LinearMap.neg_apply, spinStructureOne_neg_orientation,
    spinStructureTwo_neg_orientation]
  ring

/-- `fromG1G2` as a linear family of spin vectors at fixed unpolarised kinematics: the spin
vector `s` is sent to `(M / (p·q)) · g₁ · E₁(s) + (M / (p·q)²) · g₂ · E₂(s)`, built from
`spinStructureOneLinearMap` and `spinStructureTwoLinearMap`. It is the spin-dependent tensor
for an arbitrary spin vector, and agrees with `fromG1G2` at the spin vector of a
`PolarizedKinematics` (`fromG1G2LinearMap_apply_S`). -/
def fromG1G2LinearMap (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    (g₁ g₂ : ℝ) : V →ₗ[ℝ] Bilin V :=
  (√(K.M2 g) / g K.p K.q * g₁) • spinStructureOneLinearMap ε K
    + (√(K.M2 g) / g K.p K.q ^ 2 * g₂) • spinStructureTwoLinearMap g ε K

/-- `fromG1G2LinearMap` unfolded to its definition. -/
lemma fromG1G2LinearMap_def (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    (g₁ g₂ : ℝ) : fromG1G2LinearMap g ε K g₁ g₂ =
      (√(K.M2 g) / g K.p K.q * g₁) • spinStructureOneLinearMap ε K
        + (√(K.M2 g) / g K.p K.q ^ 2 * g₂) • spinStructureTwoLinearMap g ε K :=
  (rfl)

/-- Evaluation of `fromG1G2LinearMap` at a spin vector. -/
@[simp low] lemma fromG1G2LinearMap_apply (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (g₁ g₂ : ℝ) (s : V) :
    fromG1G2LinearMap g ε K g₁ g₂ s =
      (√(K.M2 g) / g K.p K.q * g₁) • spinStructureOneLinearMap ε K s
        + (√(K.M2 g) / g K.p K.q ^ 2 * g₂) • spinStructureTwoLinearMap g ε K s :=
  (rfl)

/-- At the spin vector of a `PolarizedKinematics`, `fromG1G2LinearMap` is `fromG1G2`. -/
@[simp] lemma fromG1G2LinearMap_apply_S (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g ε K.toDisKinematics g₁ g₂ K.S = fromG1G2 ε K g₁ g₂ := by
  rw [fromG1G2LinearMap_apply, spinStructureOneLinearMap_apply_S,
    spinStructureTwoLinearMap_apply_S, fromG1G2_def]

/-- `fromG1G2LinearMap` vanishes when both structure-function values vanish. -/
@[simp] lemma fromG1G2LinearMap_zero_zero (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) : fromG1G2LinearMap g ε K 0 0 = 0 := by
  simp only [fromG1G2LinearMap, mul_zero, zero_smul, add_zero]

/-- `fromG1G2LinearMap` is additive in the structure functions. -/
lemma fromG1G2LinearMap_add (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    (g₁ g₂ g₁' g₂' : ℝ) : fromG1G2LinearMap g ε K (g₁ + g₁') (g₂ + g₂') =
      fromG1G2LinearMap g ε K g₁ g₂ + fromG1G2LinearMap g ε K g₁' g₂' := by
  simp only [fromG1G2LinearMap]
  module

/-- `fromG1G2LinearMap` scales with the structure functions. -/
lemma fromG1G2LinearMap_smul (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    (c g₁ g₂ : ℝ) :
    fromG1G2LinearMap g ε K (c * g₁) (c * g₂) = c • fromG1G2LinearMap g ε K g₁ g₂ := by
  simp only [fromG1G2LinearMap]
  module

/-- At a spin vector orthogonal to `q`, the two structures coincide up to the factor `p·q`, so
`fromG1G2LinearMap` is `(M / (p·q)) · (g₁ + g₂) · ε(·, ·, q, s)`. -/
theorem fromG1G2LinearMap_apply_of_apply_q_eq_zero (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (g₁ g₂ : ℝ) {s : V} (hs : g s K.q = 0) :
    fromG1G2LinearMap g ε K g₁ g₂ s =
      (√(K.M2 g) / g K.p K.q * (g₁ + g₂)) • spinStructureOneLinearMap ε K s := by
  rw [fromG1G2LinearMap_apply, spinStructureTwoLinearMap_apply, hs, zero_smul, sub_zero,
    map_smul, smul_smul, ← add_smul]
  rcases eq_or_ne (g K.p K.q) 0 with hpq | hpq
  · simp [hpq]
  · congr 1
    field_simp

/-- At every spin, `fromG1G2LinearMap` is alternating. -/
theorem isAlt_fromG1G2LinearMap (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (g₁ g₂ : ℝ) (s : V) : (fromG1G2LinearMap g ε K g₁ g₂ s).IsAlt :=
  ((isAlt_spinStructureOneLinearMap ε K s).smul _).add
    ((isAlt_spinStructureTwoLinearMap g ε K s).smul _)

/-- At every spin, `fromG1G2LinearMap` is conserved in its first slot. -/
@[simp↓] theorem fromG1G2LinearMap_conserved_left (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (g₁ g₂ : ℝ) (s w : V) : fromG1G2LinearMap g ε K g₁ g₂ s K.q w = 0 := by
  simp only [fromG1G2LinearMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    spinStructureOneLinearMap_conserved_left, spinStructureTwoLinearMap_conserved_left,
    smul_zero, add_zero]

/-- At every spin, `fromG1G2LinearMap` is conserved in its second slot. -/
@[simp↓] theorem fromG1G2LinearMap_conserved_right (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (g₁ g₂ : ℝ) (s v : V) : fromG1G2LinearMap g ε K g₁ g₂ s v K.q = 0 := by
  simp only [fromG1G2LinearMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    spinStructureOneLinearMap_conserved_right, spinStructureTwoLinearMap_conserved_right,
    smul_zero, add_zero]

/-! ### The decomposition predicate -/

/-- The antisymmetric hadronic tensor `W` decomposes on `E₁`, `E₂` with the structure functions
of `G`:
```text
W = (M / (p·q)) · g₁(x, Q²) · E₁ + (M / (p·q)²) · g₂(x, Q²) · E₂
```
at the kinematic point `(x, Q²) = (x_B, -q²)` of `K`, where `M = √(p·p)` is the target mass.
This is the antisymmetric counterpart of `Tensors.Hadronic.IsF1F2Decomposition`. -/
def IsG1G2Decomposition (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (G : StructureFunctions) (W : Bilin V) : Prop :=
  W = fromG1G2 ε K (G.g1 (K.xBj g) (K.Q2 g)) (G.g2 (K.xBj g) (K.Q2 g))

/-- `fromG1G2` at the values of `g₁`, `g₂` at the kinematic point decomposes with those
structure functions. -/
theorem fromG1G2_isDecomposition (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (G : StructureFunctions) :
    IsG1G2Decomposition ε K G (fromG1G2 ε K (G.g1 (K.xBj g) (K.Q2 g)) (G.g2 (K.xBj g) (K.Q2 g))) :=
  -- `IsG1G2Decomposition` is by definition this equation, so it holds by reflexivity; the
  -- bare `rfl` term does not unfold the definition to expose the equation.
  Eq.refl _

namespace IsG1G2Decomposition

variable {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {K : PolarizedKinematics g} {G : StructureFunctions}
  {W : Bilin V}

/-- A tensor decomposing on `E₁`, `E₂` is `fromG1G2` at the values of `G`. -/
theorem eq (h : IsG1G2Decomposition ε K G W) :
    W = fromG1G2 ε K (G.g1 (K.xBj g) (K.Q2 g)) (G.g2 (K.xBj g) (K.Q2 g)) := h

/-- Pointwise value of a tensor decomposing on `E₁`, `E₂`. -/
theorem apply (h : IsG1G2Decomposition ε K G W) (v w : V) :
    W v w = √(K.M2 g) / g K.p K.q * G.g1 (K.xBj g) (K.Q2 g) * spinStructureOne ε K v w
      + √(K.M2 g) / g K.p K.q ^ 2 * G.g2 (K.xBj g) (K.Q2 g) * spinStructureTwo ε K v w := by
  rw [h.eq, fromG1G2_apply]

/-- A tensor decomposing on `E₁`, `E₂` is alternating. -/
theorem isAlt (h : IsG1G2Decomposition ε K G W) : W.IsAlt :=
  h ▸ isAlt_fromG1G2 ε K _ _

/-- A tensor decomposing on `E₁`, `E₂` is conserved in its first slot. -/
theorem conserved_left (h : IsG1G2Decomposition ε K G W) (w : V) : W K.q w = 0 :=
  h ▸ fromG1G2_conserved_left ε K _ _ w

/-- A tensor decomposing on `E₁`, `E₂` is conserved in its second slot. -/
theorem conserved_right (h : IsG1G2Decomposition ε K G W) (v : V) : W v K.q = 0 :=
  h ▸ fromG1G2_conserved_right ε K _ _ v

/-- Under spin reversal `S ↦ -S` a tensor decomposing on `E₁`, `E₂` is negated: `-W`
decomposes with the same structure functions at the reversed kinematics. -/
theorem reverse (h : IsG1G2Decomposition ε K G W) : IsG1G2Decomposition ε K.reverse G (-W) := by
  rw [IsG1G2Decomposition, fromG1G2_reverse, h.eq, PolarizedKinematics.reverse_toDisKinematics]

/-- Under orientation reversal `ε ↦ -ε` a tensor decomposing on `E₁`, `E₂` is negated: `-W`
decomposes with the same structure functions at the negated orientation. -/
theorem neg_orientation (h : IsG1G2Decomposition ε K G W) : IsG1G2Decomposition (-ε) K G (-W) := by
  rw [IsG1G2Decomposition, fromG1G2_neg_orientation, h.eq]

end IsG1G2Decomposition

/-! ### Non-degeneracy -/

/-- Probe vectors distinguishing the two covariant structures: one pair sees `E₁` but not `E₂`,
and one pair does the reverse. This is the antisymmetric counterpart of
`Tensors.Hadronic.UniquenessAssumptions`. Its `.linearIndependent` discharges the
linear-independence hypothesis of `fromG1G2_inj`, `fromG1G2_ne_zero` and
`IsG1G2Decomposition.unique`. -/
abbrev SpinUniquenessAssumptions (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) :
    Type _ :=
  LinearMap.DistinguishingProbes (spinStructureOne ε K) (spinStructureTwo ε K)

/-- If `E₁` and `E₂` are linearly independent, the target mass is positive and `p·q ≠ 0`, the
tensor `fromG1G2` determines its structure-function values. -/
theorem fromG1G2_inj (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g)
    (hLI : LinearIndependent ℝ ![spinStructureOne ε K, spinStructureTwo ε K]) (hM : 0 < K.M2 g)
    (hpq : g K.p K.q ≠ 0)
    {g₁ g₂ g₁' g₂' : ℝ} :
    fromG1G2 ε K g₁ g₂ = fromG1G2 ε K g₁' g₂' ↔ g₁ = g₁' ∧ g₂ = g₂' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  simp only [fromG1G2] at h
  obtain ⟨h1, h2⟩ := hLI.eq_of_pair h
  have hs : √(K.M2 g) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  exact ⟨mul_left_cancel₀ (div_ne_zero hs hpq) h1,
    mul_left_cancel₀ (div_ne_zero hs (pow_ne_zero 2 hpq)) h2⟩

/-- If `E₁` and `E₂` are linearly independent, the target mass is positive and `p·q ≠ 0`, the
tensor `fromG1G2` with `(g₁, g₂) ≠ (0, 0)` is non-zero. -/
theorem fromG1G2_ne_zero (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : PolarizedKinematics g) (g₁ g₂ : ℝ)
    (hLI : LinearIndependent ℝ ![spinStructureOne ε K, spinStructureTwo ε K]) (hM : 0 < K.M2 g)
    (hpq : g K.p K.q ≠ 0) (h : g₁ ≠ 0 ∨ g₂ ≠ 0) : fromG1G2 ε K g₁ g₂ ≠ 0 := by
  rw [← fromG1G2_zero_zero ε K, Ne, fromG1G2_inj ε K hLI hM hpq]
  exact not_and_or.mpr h

/-- If `E₁` and `E₂` are linearly independent, the target mass is positive and `p·q ≠ 0`, two
decompositions of the same tensor have the same structure-function values at the kinematic
point. -/
theorem IsG1G2Decomposition.unique {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {K : PolarizedKinematics g}
    {G G' : StructureFunctions} {W : Bilin V}
    (hLI : LinearIndependent ℝ ![spinStructureOne ε K, spinStructureTwo ε K]) (hM : 0 < K.M2 g)
    (hpq : g K.p K.q ≠ 0) (h : IsG1G2Decomposition ε K G W)
    (h' : IsG1G2Decomposition ε K G' W) :
    G.g1 (K.xBj g) (K.Q2 g) = G'.g1 (K.xBj g) (K.Q2 g) ∧
      G.g2 (K.xBj g) (K.Q2 g) = G'.g2 (K.xBj g) (K.Q2 g) :=
  (fromG1G2_inj ε K hLI hM hpq).mp (h.eq.symm.trans h'.eq)

/-! ### Non-degeneracy on the four-dimensional witness -/

namespace Witness

open Kinematics.Witness (gFour)

/-- The probe pair `(p + S, e₁)` on the witness, which sees `E₁` but not `E₂`. -/
private def probeOne : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (![1, 0, 0, 1], ![0, 1, 0, 0])

/-- The probe pair `(e₁, S)` on the witness, which sees `E₂` but not `E₁`. -/
private def probeTwo : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (![0, 1, 0, 0], ![0, 0, 0, 1])

/-- `E₁(p + S, e₁) = 1` on the witness. -/
private lemma spinStructureOne_probeOne_eq_one :
    spinStructureOne (Pi.basisFun ℝ (Fin 4)).det polFour probeOne.1 probeOne.2 = 1 := by
  rw [spinStructureOne_apply, Pi.basisFun_det_apply, Matrix.det_fin_four]
  norm_num [probeOne]

/-- `E₂(p + S, e₁) = 0` on the witness: there `(p·q) S − (S·q) p = p + S`, one of the vectors
fixed in `E₂`. -/
private lemma spinStructureTwo_probeOne_eq_zero :
    spinStructureTwo (Pi.basisFun ℝ (Fin 4)).det polFour probeOne.1 probeOne.2 = 0 := by
  have h : probeOne.1 =
      gFour polFour.p polFour.q • polFour.S - gFour polFour.S polFour.q • polFour.p := by
    ext i
    fin_cases i <;> norm_num [probeOne]
  rw [h]
  exact spinStructureTwo_apply_smul_S_sub_smul_p_left_eq_zero (Pi.basisFun ℝ (Fin 4)).det polFour
    probeOne.2

/-- `E₁(e₁, S) = 0` on the witness, since `E₁` annihilates `S`. -/
private lemma spinStructureOne_probeTwo_eq_zero :
    spinStructureOne (Pi.basisFun ℝ (Fin 4)).det polFour probeTwo.1 probeTwo.2 = 0 := by
  simpa only [probeTwo, polFour_S] using
    spinStructureOne_apply_S_right_eq_zero (Pi.basisFun ℝ (Fin 4)).det polFour probeTwo.1

/-- `E₂(e₁, S) = 1` on the witness. -/
private lemma spinStructureTwo_probeTwo_eq_one :
    spinStructureTwo (Pi.basisFun ℝ (Fin 4)).det polFour probeTwo.1 probeTwo.2 = 1 := by
  rw [spinStructureTwo_apply, Pi.basisFun_det_apply, Matrix.det_fin_four]
  norm_num [probeTwo]

/-- **`SpinUniquenessAssumptions` is satisfiable.** The pair `(p + S, e₁)` sees only `E₁` and
the pair `(e₁, S)` sees only `E₂`. -/
def spinUniquenessWit : SpinUniquenessAssumptions (Pi.basisFun ℝ (Fin 4)).det polFour where
  v₁ := probeOne.1
  w₁ := probeOne.2
  apply₁₁_ne_zero := by rw [spinStructureOne_probeOne_eq_one]; exact one_ne_zero
  apply₂₁_eq_zero := spinStructureTwo_probeOne_eq_zero
  v₂ := probeTwo.1
  w₂ := probeTwo.2
  apply₁₂_eq_zero := spinStructureOne_probeTwo_eq_zero
  apply₂₂_ne_zero := by rw [spinStructureTwo_probeTwo_eq_one]; exact one_ne_zero

/-- On the witness, `fromG1G2` is non-zero unless both structure-function values vanish. -/
theorem fromG1G2_polFour_ne_zero (g₁ g₂ : ℝ) (h : g₁ ≠ 0 ∨ g₂ ≠ 0) :
    fromG1G2 (Pi.basisFun ℝ (Fin 4)).det polFour g₁ g₂ ≠ 0 :=
  fromG1G2_ne_zero (Pi.basisFun ℝ (Fin 4)).det polFour g₁ g₂
    spinUniquenessWit.linearIndependent
    (by rw [polFour_M2]; exact one_pos)
    (by rw [polFour_p_q]; exact one_ne_zero) h

end Witness

end Polarized
end DIS
end Scattering
end QFT
end EpsilonEridani

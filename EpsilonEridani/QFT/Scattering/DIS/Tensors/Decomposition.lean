/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ParityOdd
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.PropertiesExtensions

/-!
# The three invariant coefficients of the hadronic tensor

For an unpolarized spin-half target probed by a vector/axial-vector current, the inclusive
hadronic tensor is fixed by three invariant functions:

  `W^{μν} = F₁ (-g^{μν} + q^μ q^ν / q²) + (F₂ / (p·q)) p_T^μ p_T^ν + c ε^{μναβ} p_α q_β`,

where the coefficient `c` of the parity-odd structure is the literature's `F₃ / (2 p·q)`, up to
the normalization of `ε` (Devenish & Cooper-Sarkar, *Deep Inelastic Scattering* (2004), ch. 3;
Halzen & Martin, *Quarks and Leptons* (1984), ch. 8). This module proves that statement for the
real bilinear forms of `Tensors.Basic`: covariance under the proper kinematic stabilizer and
current conservation leave exactly the transverse pair `fromF1F2` and one parity-odd structure
`A`, and the three coefficients are determined by the tensor. The general theorems take any
non-zero parity-odd `A`, so `c` is fixed only relative to that choice; it is the literature's
coefficient when `A` is the contraction `ε(·, ·, p, q)` with the standard normalization of `ε`,
which is the structure used for the four-dimensional witness `Witness.aFour`. In `fromF1F2`,
the Lean coefficient `F₂` is the literature's `F₂ / (p·q)`; the Lean `F₁` is the literature's
`F₁`. The dimensionless constructor `fromF1F2F3` uses the coefficient `F₃ / (p·q)` of its
chosen structure `A`. For the literature's physical `F₃`, take `A = ε(·, ·, p, q) / 2`.
The uniqueness of the decomposition licenses reading three structure functions off a measured
cross section.

No symmetry hypothesis is placed on `W`. The symmetric part comes out as the parity-even pair and
the antisymmetric part as the parity-odd term (`inv_two_smul_fromF1F2_add_smul_add_flip`,
`inv_two_smul_fromF1F2_add_smul_sub_flip`): in the real model this split is what hermiticity of
the complex tensor means.

## Proper covariance on a spectator plane

The input is a `SpectatorPlane` `e₁`, `e₂` whose two norms have the same sign. Rescaling `e₂`
(`SpectatorPlane.equalizeNorms`) makes the norms equal, and then, besides the half-turn
`exists_half_turn`, which reverses both spectators, the proper stabilizer contains the
quarter-turn `e₁ ↦ e₂ ↦ -e₁` of `exists_quarter_turn` (both in `Tensors.Spectators`). These two
elements alone cut a conserved, properly covariant tensor down to three components,
`W(p_T, p_T)`, `W(e₁, e₁)` and `W(e₁, e₂)`: the half-turn removes the mixed components
(`IsProperLorentzCovariant.apply_eq_of_spectatorPair`), the quarter-turn relates the
spectator ones (`IsProperLorentzCovariant.apply_eq_of_spectatorPair_of_norm_eq`), and so two
such tensors agreeing on those three components are equal
(`IsProperLorentzCovariant.eq_of_apply_eq`), all in `Tensors.Spectators`.
For Minkowski space with `p` timelike and `q` spacelike the spectator plane is spacelike, and any
orthogonal basis of it qualifies.

## Main results

- `Assumptions.eq_fromF1F2_projected_of_spectatorPlane`: on a `SpectatorPlane` a conserved,
  covariant and symmetric tensor is `fromF1F2`, for `p_T` and `q` non-null and whatever the signs of
  the two spectator norms.
- `IsProperLorentzCovariant.eq_fromF1F2_add_div_smul`, `exists_eq_fromF1F2_add_smul`: every
  conserved, properly covariant `W` is `fromF1F2 g K F₁ F₂ + c • A` for a fixed non-zero
  parity-odd `A`, with the coefficients read off on `(p_T, p_T)`, `(e₁, e₁)` and `(e₁, e₂)`.
- `fromF1F2_add_smul_injective`: the coefficients `(F₁, F₂, c)` are determined by the tensor.
- `existsUnique_eq_fromF1F2_add_smul`: the two together.
- `fromF1F2F3`: the dimensionless structure functions give coefficients `F₁`, `F₂ / (p·q)`
  and `F₃ / (p·q)` relative to the transverse pair and the chosen structure `A`.
- `fromF1F2F3_injective`, `existsUnique_eq_fromF1F2F3`: uniqueness and existence of the
  dimensionless decomposition under the corresponding non-degeneracy conditions, with `p·q ≠ 0`.
- `fromF1F2F3_isProperLorentzCovariant`, `fromF1F2F3_conserved_left`,
  `fromF1F2F3_conserved_right`, `fromF1F2F3_flip`: proper covariance, conservation in both slots
  and the change of sign of the parity-odd coefficient on transposition.
- `inv_two_smul_fromF1F2_add_smul_add_flip`, `inv_two_smul_fromF1F2_add_smul_sub_flip`: the
  symmetric and antisymmetric parts of such a tensor are the parity-even pair and the parity-odd
  term.
- `exists_eq_fromF1F2_add_smul_iff`: a tensor is such a combination exactly when it is conserved
  and properly covariant.
- `Witness.existsUnique_eq_fromF1F2_add_smul_aFour`: on Minkowski space `ℝ⁴` at the witness
  kinematics of `Tensors.ParityOdd`, with `A = ε(·, ·, p, q)`, the hypotheses hold.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Tensors

variable {V : Type} [AddCommGroup V] [Module ℝ V]

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open LinearMap.BilinForm (inv_two_smul_add_flip_of_isSymm_of_isAlt
  inv_two_smul_sub_flip_of_isSymm_of_isAlt linMulLin)

namespace Hadronic

open Kinematics

variable {g : Bilin V} {K : DisKinematics V}

/-- The hadronic tensor with dimensionless structure functions. The coefficient of the
rank-one transverse momentum term is `F₂ / (p·q)`, and the coefficient of the parity-odd
structure `A` is `F₃ / (p·q)`. To use the physical
`F₃` of the inclusive cross section, supply half the contraction of the standard volume form
with `p` and `q` as `A`. -/
noncomputable def fromF1F2F3 (g : Bilin V) (K : DisKinematics V) (A : Bilin V)
    (F1 F2 F3 : ℝ) : Bilin V :=
  fromF1F2 g K F1 (F2 / g K.p K.q) + (F3 / g K.p K.q) • A

/-- The dimensionless normalisation expressed in the three invariant tensor coefficients. -/
lemma fromF1F2F3_def (g : Bilin V) (K : DisKinematics V) (A : Bilin V)
    (F1 F2 F3 : ℝ) :
    fromF1F2F3 g K A F1 F2 F3 =
      fromF1F2 g K F1 (F2 / g K.p K.q) + (F3 / g K.p K.q) • A := (rfl)

/-- Pointwise value of the hadronic tensor with dimensionless structure functions. -/
lemma fromF1F2F3_apply (g : Bilin V) (K : DisKinematics V) (A : Bilin V)
    (F1 F2 F3 : ℝ) (v w : V) :
    fromF1F2F3 g K A F1 F2 F3 v w = F1 * transverseMetric g K v w
      + (F2 / g K.p K.q) * (g (pTransverse g K) v * g (pTransverse g K) w)
      + (F3 / g K.p K.q) * A v w := by
  simp only [fromF1F2F3_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    fromF1F2_apply]

/-!
## The unpolarized tensor on a spectator plane
-/

/-- **Exhaustion of the transverse basis on a spectator plane.** A hadronic tensor satisfying
`Assumptions` is `fromF1F2` with the coefficients projected on the first spectator direction. Here a
`SpectatorPlane` with `p_T` non-null takes the place of the `SpectatorAssumptions` of
`exists_isF1F2Decomposition`, and the two spectator norms may have either sign. -/
theorem Assumptions.eq_fromF1F2_projected_of_spectatorPlane {W : Bilin V} (hA : Assumptions g K W)
    (hP : SpectatorPlane g K) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    W = fromF1F2 g K (projectedF1 g hP.e₁ W) (projectedF2Coeff g K hP.e₁ W) := by
  have h₁ := hP.e₁_self_ne_zero
  have h₂ := hP.e₂_self_ne_zero
  have hdec := fromF1F2_isDecomposition g K (projectedF1 g hP.e₁ W) (projectedF2Coeff g K hP.e₁ W)
  have hcov := fromF1F2_isLorentzCovariant g K (projectedF1 g hP.e₁ W)
    (projectedF2Coeff g K hP.e₁ W)
  have hsymm := fromF1F2_isSymm g K hSymm (projectedF1 g hP.e₁ W) (projectedF2Coeff g K hP.e₁ W)
  -- A covariant tensor has no component between orthogonal vectors, one a non-null spectator.
  have hoff₁ {T : Bilin V} (hT : IsLorentzCovariant g K T) {v : V} (hv : g hP.e₁ v = 0) :
      T hP.e₁ v = 0 := covariant_spectator_offDiagonal_zero g K T hSymm hT (fun _ => h₁)
    hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hv
  have hoff₂ {T : Bilin V} (hT : IsLorentzCovariant g K T) {v : V} (hv : g hP.e₂ v = 0) :
      T hP.e₂ v = 0 := covariant_spectator_offDiagonal_zero g K T hSymm hT (fun _ => h₂)
    hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂ hv
  have hT₁ : g hP.e₁ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₁]
  have hT₂ : g hP.e₂ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₂]
  refine hP.eq_of_isSymm_of_apply_eq hA.symm hsymm hA.conserved_left
    (fromF1F2_conserved_left g K hQ2 _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [apply_pTransverse_self g K _ hSymm hQ2 _ _ hdec, projectedF2Coeff_apply]
    field_simp
    ring
  · rw [hA.symm.eq, hsymm.eq, hoff₁ hA.covariant hT₁, hoff₁ hcov hT₁]
  · rw [hA.symm.eq, hsymm.eq, hoff₂ hA.covariant hT₂, hoff₂ hcov hT₂]
  · rw [apply_self_of_isF1F2Decomposition_of_spectator g K hdec hP.q_orthogonal_e₁
      hP.pT_orthogonal_e₁, projectedF1_apply]
    field_simp
  · rw [apply_self_of_isF1F2Decomposition_of_spectator g K hdec hP.q_orthogonal_e₂
      hP.pT_orthogonal_e₂, projectedF1_apply]
    field_simp
    linear_combination hA.covariant.apply_e₂_e₂_mul_eq_of_spectatorPair hSymm hP.toSpectatorPair
  · rw [hoff₁ hA.covariant hP.e₁_orthogonal_e₂, hoff₁ hcov hP.e₁_orthogonal_e₂]

/-!
## The transverse pair plus a parity-odd structure
-/

/-- The transverse pair plus a multiple of a properly covariant structure is properly
covariant. -/
lemma fromF1F2_add_smul_isProperLorentzCovariant {A : Bilin V}
    (hA : IsProperLorentzCovariant g K A) (F1 F2 c : ℝ) :
    IsProperLorentzCovariant g K (fromF1F2 g K F1 F2 + c • A) :=
  (fromF1F2_isLorentzCovariant g K F1 F2).isProperLorentzCovariant.add (hA.smul c)

/-- The transverse pair plus a multiple of a structure conserved in the first slot is
conserved in the first slot. -/
lemma fromF1F2_add_smul_conserved_left {A : Bilin V} (hQ2 : g K.q K.q ≠ 0)
    (hA : ∀ v : V, A K.q v = 0) (F1 F2 c : ℝ) (v : V) :
    (fromF1F2 g K F1 F2 + c • A) K.q v = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, fromF1F2_conserved_left g K hQ2, hA,
    smul_zero, add_zero]

/-- The transverse pair plus a multiple of a structure conserved in the second slot is
conserved in the second slot. -/
lemma fromF1F2_add_smul_conserved_right {A : Bilin V} (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hA : ∀ v : V, A v K.q = 0) (F1 F2 c : ℝ) (v : V) :
    (fromF1F2 g K F1 F2 + c • A) v K.q = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    fromF1F2_conserved_right g K hSymm hQ2, hA, smul_zero, add_zero]

/-- The dimensionless hadronic tensor is properly covariant if the structure `A` is. -/
lemma fromF1F2F3_isProperLorentzCovariant {A : Bilin V}
    (hA : IsProperLorentzCovariant g K A) (F1 F2 F3 : ℝ) :
    IsProperLorentzCovariant g K (fromF1F2F3 g K A F1 F2 F3) := by
  simpa only [fromF1F2F3_def] using
    fromF1F2_add_smul_isProperLorentzCovariant hA F1 (F2 / g K.p K.q) (F3 / g K.p K.q)

/-- The dimensionless hadronic tensor is conserved in the first slot if `q` is non-null and
the structure `A` is conserved in that slot. -/
lemma fromF1F2F3_conserved_left {A : Bilin V} (hQ2 : g K.q K.q ≠ 0)
    (hA : ∀ v : V, A K.q v = 0) (F1 F2 F3 : ℝ) (v : V) :
    fromF1F2F3 g K A F1 F2 F3 K.q v = 0 := by
  simpa only [fromF1F2F3_def] using
    fromF1F2_add_smul_conserved_left hQ2 hA F1 (F2 / g K.p K.q) (F3 / g K.p K.q) v

/-- For a symmetric metric and non-null `q`, the dimensionless hadronic tensor is conserved
in the second slot if the structure `A` is conserved in that slot. -/
lemma fromF1F2F3_conserved_right {A : Bilin V} (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hA : ∀ v : V, A v K.q = 0) (F1 F2 F3 : ℝ) (v : V) :
    fromF1F2F3 g K A F1 F2 F3 v K.q = 0 := by
  simpa only [fromF1F2F3_def] using
    fromF1F2_add_smul_conserved_right hSymm hQ2 hA F1 (F2 / g K.p K.q) (F3 / g K.p K.q) v

/-- Transposing the dimensionless hadronic tensor negates `F₃` for a symmetric metric and an
alternating structure `A`. -/
lemma fromF1F2F3_flip {A : Bilin V} (hSymm : g.IsSymm) (hA : A.IsAlt) (F1 F2 F3 : ℝ) :
    (fromF1F2F3 g K A F1 F2 F3).flip = fromF1F2F3 g K A F1 F2 (-F3) := by
  rw [fromF1F2F3_def, LinearMap.BilinForm.flip_add_smul_of_isSymm_of_isAlt
    (fromF1F2_isSymm g K hSymm F1 _) hA, fromF1F2F3_def]
  module

/-- On `(p_T, p_T)` the transverse pair plus a multiple of an alternating structure takes the
value `-F₁ (p_T·p_T) + F₂ (p_T·p_T)²`. -/
lemma fromF1F2_add_smul_apply_pTransverse {A : Bilin V} (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hA : A.IsAlt) (F1 F2 c : ℝ) :
    (fromF1F2 g K F1 F2 + c • A) (pTransverse g K) (pTransverse g K) =
      -(F1 * g (pTransverse g K) (pTransverse g K))
        + F2 * g (pTransverse g K) (pTransverse g K) ^ 2 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [apply_pTransverse_self g K _ hSymm hQ2 F1 F2 (fromF1F2_isDecomposition g K F1 F2),
    hA.self_eq_zero, smul_zero, add_zero]
  ring

/-- On a spectator `e`, `(e, e)` sees only the transverse projector: the transverse pair plus a
multiple of an alternating structure takes the value `-F₁ (e·e)`. -/
lemma fromF1F2_add_smul_apply_self_of_spectator {A : Bilin V} (hA : A.IsAlt) {e : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (F1 F2 c : ℝ) :
    (fromF1F2 g K F1 F2 + c • A) e e = -(F1 * g e e) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [apply_self_of_isF1F2Decomposition_of_spectator g K (fromF1F2_isDecomposition g K F1 F2) heq
      heT, hA.self_eq_zero, smul_zero, add_zero]
  ring

/-- On a spectator `e` and a vector `e'` orthogonal to it the transverse pair vanishes, so
`fromF1F2 g K F1 F2 + c • A` takes the value `c * A e e'`. -/
lemma fromF1F2_add_smul_apply_of_spectator (A : Bilin V) {e e' : V} (heq : g K.q e = 0)
    (heT : g (pTransverse g K) e = 0) (hee' : g e e' = 0) (F1 F2 c : ℝ) :
    (fromF1F2 g K F1 F2 + c • A) e e' = c * A e e' := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, fromF1F2_apply,
    transverseMetric_apply, heq, heT, hee', mul_zero, zero_mul, neg_zero, add_zero, zero_add]

/-- The symmetric part of the transverse pair plus a multiple of an alternating structure is the
transverse pair. -/
theorem inv_two_smul_fromF1F2_add_smul_add_flip {A : Bilin V} (hSymm : g.IsSymm) (hA : A.IsAlt)
    (F1 F2 c : ℝ) :
    (2 : ℝ)⁻¹ • (fromF1F2 g K F1 F2 + c • A + (fromF1F2 g K F1 F2 + c • A).flip) =
      fromF1F2 g K F1 F2 :=
  inv_two_smul_add_flip_of_isSymm_of_isAlt (fromF1F2_isSymm g K hSymm F1 F2) hA c

/-- The antisymmetric part of the transverse pair plus a multiple of an alternating structure is
the alternating term. -/
theorem inv_two_smul_fromF1F2_add_smul_sub_flip {A : Bilin V} (hSymm : g.IsSymm) (hA : A.IsAlt)
    (F1 F2 c : ℝ) :
    (2 : ℝ)⁻¹ • (fromF1F2 g K F1 F2 + c • A - (fromF1F2 g K F1 F2 + c • A).flip) = c • A :=
  inv_two_smul_sub_flip_of_isSymm_of_isAlt (fromF1F2_isSymm g K hSymm F1 F2) hA c

/-!
## Existence and uniqueness of the three coefficients
-/

/-- **The three coefficients, explicitly.** Under a `SpectatorPlane` whose two norms have the
same sign, with `Q² ≠ 0` and `p_T` non-null, every tensor conserved in both slots and properly
covariant is the transverse pair `fromF1F2 g K F₁ F₂` plus `c • A`, for a fixed non-zero
parity-odd structure `A`, with `F₁ = -W(e₁, e₁) / (e₁·e₁)`,
`F₂ = (W(p_T, p_T) + F₁ (p_T·p_T)) / (p_T·p_T)²` and `c = W(e₁, e₂) / A(e₁, e₂)`. No symmetry
of `W` is assumed. -/
theorem IsProperLorentzCovariant.eq_fromF1F2_add_div_smul {W A : Bilin V}
    (hcov : IsProperLorentzCovariant g K W) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hP : SpectatorPlane g K) (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : ParityOddAssumptions g K A)
    (hA0 : A ≠ 0) (hleft : ∀ v : V, W K.q v = 0) (hright : ∀ v : V, W v K.q = 0) :
    W = fromF1F2 g K (projectedF1 g hP.e₁ W) (projectedF2Coeff g K hP.e₁ W)
      + (W hP.e₁ hP.e₂ / A hP.e₁ hP.e₂) • A := by
  have hA₁₂ := hA.apply_e₁_e₂_ne_zero hSymm hP hA0
  have he₁ := hP.e₁_self_ne_zero
  refine hcov.eq_of_apply_eq hSymm hP hsign hleft hright
    (fromF1F2_add_smul_isProperLorentzCovariant hA.proper_covariant _ _ _)
    (fromF1F2_add_smul_conserved_left hQ2 hA.conserved_left _ _ _)
    (fromF1F2_add_smul_conserved_right hSymm hQ2 hA.conserved_right _ _ _) ?_ ?_ ?_
  · -- The `(p_T, p_T)` component fixes `F₂` once `F₁` is known.
    rw [fromF1F2_add_smul_apply_pTransverse hSymm hQ2 hA.isAlt, projectedF2Coeff_apply]
    field_simp [hTT]
    ring
  · -- The `(e₁, e₁)` component sees only the transverse projector.
    rw [fromF1F2_add_smul_apply_self_of_spectator hA.isAlt hP.q_orthogonal_e₁
      hP.pT_orthogonal_e₁, projectedF1_apply, div_neg_eq_neg_div]
    field_simp [he₁]
  · -- The `(e₁, e₂)` component sees only the parity-odd structure.
    rw [fromF1F2_add_smul_apply_of_spectator A hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁
      hP.e₁_orthogonal_e₂]
    field_simp [hA₁₂]

/-- **Three structures are enough.** Under a `SpectatorPlane` whose two norms have the same
sign, with `Q² ≠ 0` and `p_T` non-null, every tensor conserved in both slots and properly
covariant is the transverse pair `fromF1F2 g K F1 F2` plus a multiple of a fixed non-zero
parity-odd structure `A`. No symmetry of `W` is assumed. -/
theorem exists_eq_fromF1F2_add_smul {W A : Bilin V} (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hP : SpectatorPlane g K) (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : ParityOddAssumptions g K A)
    (hA0 : A ≠ 0) (hcov : IsProperLorentzCovariant g K W) (hleft : ∀ v : V, W K.q v = 0)
    (hright : ∀ v : V, W v K.q = 0) :
    ∃ F1 F2 c : ℝ, W = fromF1F2 g K F1 F2 + c • A :=
  ⟨_, _, _, hcov.eq_fromF1F2_add_div_smul hSymm hQ2 hP hsign hTT hA hA0 hleft hright⟩

/-- **The three coefficients are determined by the tensor.** Given linear independence of the
two transverse structures (the `.linearIndependent` of the probe pairs that
`uniquenessAssumptionsOfSpectator` builds from one non-null spectator), and a spectator `e`
with a vector `e'` `g`-orthogonal to it such that `A e e' ≠ 0`, the map
`(F₁, F₂, c) ↦ fromF1F2 g K F₁ F₂ + c • A` is injective. -/
theorem fromF1F2_add_smul_injective {A : Bilin V}
    (hLI : LinearIndependent ℝ ![transverseMetric g K,
      linMulLin (g (pTransverse g K)) (g (pTransverse g K))]) {e e' : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (hee' : g e e' = 0)
    (hA : A e e' ≠ 0) :
    Function.Injective fun F : ℝ × ℝ × ℝ => fromF1F2 g K F.1 F.2.1 + F.2.2 • A := by
  rintro ⟨F1, F2, c⟩ ⟨F1', F2', c'⟩ h
  -- Only beta-reduces the lambda applied to the two triples.
  dsimp only at h
  -- The parity-odd coefficient is read off on `(e, e')`, where the transverse pair vanishes.
  have hee := LinearMap.congr_fun₂ h e e'
  rw [fromF1F2_add_smul_apply_of_spectator A heq heT hee',
    fromF1F2_add_smul_apply_of_spectator A heq heT hee'] at hee
  obtain rfl : c = c' := mul_right_cancel₀ hA hee
  -- Cancel `c • A` in the additive group `Bilin V`; the other two coefficients then follow
  -- from `fromF1F2_inj`.
  have h' : fromF1F2 g K F1 F2 = fromF1F2 g K F1' F2' := by
    have h2 := congrArg (fun x : Bilin V => x + -(c • A)) h
    rw [add_neg_cancel_right (fromF1F2 g K F1 F2) (c • A),
      add_neg_cancel_right (fromF1F2 g K F1' F2') (c • A)] at h2
    exact h2
  obtain ⟨rfl, rfl⟩ := (fromF1F2_inj g K hLI).mp h'
  rfl

/-- The dimensionless structure functions are uniquely determined by the tensor when the
three invariant structures are independent and `p·q ≠ 0`. -/
theorem fromF1F2F3_injective {A : Bilin V} (hpq : g K.p K.q ≠ 0)
    (hLI : LinearIndependent ℝ ![transverseMetric g K,
      linMulLin (g (pTransverse g K)) (g (pTransverse g K))]) {e e' : V}
    (heq : g K.q e = 0) (heT : g (pTransverse g K) e = 0) (hee' : g e e' = 0)
    (hA : A e e' ≠ 0) :
    Function.Injective fun F : ℝ × ℝ × ℝ => fromF1F2F3 g K A F.1 F.2.1 F.2.2 := by
  intro F G h
  have hinj := fromF1F2_add_smul_injective hLI heq heT hee' hA
  have hcoeff : (F.1, F.2.1 / g K.p K.q, F.2.2 / g K.p K.q) =
      (G.1, G.2.1 / g K.p K.q, G.2.2 / g K.p K.q) :=
    hinj (by simpa only [fromF1F2F3_def] using h)
  simp only [Prod.mk.injEq] at hcoeff
  exact Prod.ext hcoeff.1 (Prod.ext ((div_left_inj₀ hpq).mp hcoeff.2.1)
    ((div_left_inj₀ hpq).mp hcoeff.2.2))

/-- **The hadronic tensor has exactly three invariant coefficients.** Under a `SpectatorPlane`
whose two norms have the same sign, with `Q² ≠ 0` and `p_T` non-null, every tensor conserved in
both slots and properly covariant is `fromF1F2 g K F₁ F₂ + c • A` for a unique triple
`(F₁, F₂, c)`, where `A` is a fixed non-zero parity-odd structure. -/
theorem existsUnique_eq_fromF1F2_add_smul {W A : Bilin V} (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hP : SpectatorPlane g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : ParityOddAssumptions g K A)
    (hA0 : A ≠ 0) (hcov : IsProperLorentzCovariant g K W) (hleft : ∀ v : V, W K.q v = 0)
    (hright : ∀ v : V, W v K.q = 0) :
    ∃! F : ℝ × ℝ × ℝ, W = fromF1F2 g K F.1 F.2.1 + F.2.2 • A := by
  obtain ⟨F1, F2, c, hW⟩ :=
    exists_eq_fromF1F2_add_smul hSymm hQ2 hP hsign hTT hA hA0 hcov hleft hright
  exact ⟨(F1, F2, c), hW, fun F hF =>
    fromF1F2_add_smul_injective
      (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁
        hP.e₁_self_ne_zero).linearIndependent
      hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.e₁_orthogonal_e₂
      (hA.apply_e₁_e₂_ne_zero hSymm hP hA0) (hF.symm.trans hW)⟩

/-- Under the non-degeneracy conditions of the three-coefficient decomposition and with
`p·q ≠ 0`, the three dimensionless structure functions parameterise every conserved,
properly covariant hadronic tensor uniquely. -/
theorem existsUnique_eq_fromF1F2F3 {W A : Bilin V} (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0) (hP : SpectatorPlane g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : ParityOddAssumptions g K A)
    (hA0 : A ≠ 0) (hcov : IsProperLorentzCovariant g K W) (hleft : ∀ v : V, W K.q v = 0)
    (hright : ∀ v : V, W v K.q = 0) :
    ∃! F : ℝ × ℝ × ℝ, W = fromF1F2F3 g K A F.1 F.2.1 F.2.2 := by
  let e : (ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ) :=
    (Equiv.refl ℝ).prodCongr ((Equiv.divRight₀ (g K.p K.q) hpq).prodCongr
      (Equiv.divRight₀ (g K.p K.q) hpq))
  refine (e.existsUnique_congr
    (q := fun F => W = fromF1F2 g K F.1 F.2.1 + F.2.2 • A) ?_).mpr
    (existsUnique_eq_fromF1F2_add_smul hSymm hQ2 hP hsign hTT hA hA0 hcov hleft hright)
  intro F
  simp [e, fromF1F2F3_def, Equiv.prodCongr_apply]

/-- **Characterization of the hadronic tensor.** Under a `SpectatorPlane` whose two norms have
the same sign, with `Q² ≠ 0` and `p_T` non-null, a tensor is the transverse pair plus a
multiple of a fixed non-zero parity-odd structure `A` exactly when it is conserved in both
slots and properly covariant. -/
theorem exists_eq_fromF1F2_add_smul_iff {W A : Bilin V} (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hP : SpectatorPlane g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hA : ParityOddAssumptions g K A)
    (hA0 : A ≠ 0) :
    (∃ F1 F2 c : ℝ, W = fromF1F2 g K F1 F2 + c • A) ↔
      IsProperLorentzCovariant g K W ∧ (∀ v : V, W K.q v = 0) ∧ ∀ v : V, W v K.q = 0 := by
  refine ⟨?_, fun ⟨hcov, hleft, hright⟩ =>
    exists_eq_fromF1F2_add_smul hSymm hQ2 hP hsign hTT hA hA0 hcov hleft hright⟩
  rintro ⟨F1, F2, c, rfl⟩
  exact ⟨fromF1F2_add_smul_isProperLorentzCovariant hA.proper_covariant F1 F2 c,
    fromF1F2_add_smul_conserved_left hQ2 hA.conserved_left F1 F2 c,
    fromF1F2_add_smul_conserved_right hSymm hQ2 hA.conserved_right F1 F2 c⟩

/-!
## The four-dimensional witness

On Minkowski space `ℝ⁴` at the witness kinematics `kFour` of `Tensors.ParityOdd`, the spectator
plane `spectatorPlaneFour` is orthonormal (`e₁·e₁ = e₂·e₂ = -1`), `Q² = 1` and `p_T·p_T = 1`, so
every hypothesis above holds with `A = aFour = ε(·, ·, p, q)`.
-/

namespace Witness

open Kinematics.Witness (gFour gFour_isSymm)

/-- **The three-coefficient decomposition on Minkowski space.** On the witness kinematics,
every tensor conserved in both slots and properly covariant is
`fromF1F2 gFour kFour F₁ F₂ + c • aFour` for a unique triple `(F₁, F₂, c)`. -/
theorem existsUnique_eq_fromF1F2_add_smul_aFour {W : Bilin (Fin 4 → ℝ)}
    (hcov : IsProperLorentzCovariant gFour kFour W) (hleft : ∀ v, W kFour.q v = 0)
    (hright : ∀ v, W v kFour.q = 0) :
    ∃! F : ℝ × ℝ × ℝ, W = fromF1F2 gFour kFour F.1 F.2.1 + F.2.2 • aFour :=
  existsUnique_eq_fromF1F2_add_smul gFour_isSymm (by simp) spectatorPlaneFour (by simp)
    (by simp) parityOddAssumptions_aFour aFour_ne_zero hcov hleft hright

end Witness

end Hadronic

end Tensors
end DIS
end Scattering
end QFT
end EpsilonEridani

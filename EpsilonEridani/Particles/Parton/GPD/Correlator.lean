/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.Analysis.Distribution.TemperedDistributionExtensions
public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Orbit
public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Particles.Parton.MomentumFractionFourier
public import EpsilonEridani.Particles.Parton.QuarkSpinor
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.Chirality
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions

/-!
# Straight-link quark light-cone correlators

The quark field maps external states to colour-valued Dirac spinors, using the
`QuarkSpinor` model. The spin endomorphism represents `γ⁰Γ`, and the Hermitian
pairing supplies the conjugation in the Dirac adjoint. `TMD.GaugeLink` gives the straight
transport from `b` to `a` as an external classical (c-number) link. Where the link is the
identity, as in light-cone gauge along the link direction, the formula reduces to the
link-free quark matrix element used in QCD. The bilocal is built from
`quarkBilocalOfOperator`, which takes the colour operator between the two fields as an argument,
through its case `quarkBilocalOfLink`, which takes the link element; their expansion, rescaling,
conjugation, spin-congruence, chirality-split, unitary- and antiunitary-transformation,
identity-link and gauge lemmas serve every choice of link, such as the link along a staple path,
and every colour insertion between links.

The light-cone separation is `z = s n̂`, with `P · n̂ = 1`. The two fields are evaluated at
`-z/2` and `z/2` and Fourier transformed with phase `exp(i x s)` and measure `ds/(4π)`.
For the vector insertion, `γ⁺ dz⁻` becomes `γ·n̂ ds`. Rescaling the original direction
leaves this normalized formula invariant. The external states belong to the translation
eigenspaces of the outgoing and incoming hadron momenta. For a scalar channel with a
Lorentz-invariant profile, the correlator factors through skewness and momentum transfer at
fixed scale. The momentum-fraction correlator uses Mathlib’s inverse Fourier transform on
tempered distributions when the bilocal profile has a tempered representative. The pointwise
inverse Fourier formula applies to integrable profiles.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac
open TemperedDistribution (IsRepresentedBy)
open scoped InnerProductSpace ComplexConjugate Matrix SchwartzMap

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-- The flavour-`f` quark bilocal between bra `v` and ket `u` with a colour operator `M` standing
between the field at `a` and the field at `b`. The spin endomorphism `A` represents `γ⁰Γ`. A link
element `U` gives `quarkBilocalOfLink` (the case `M = ρ U`); a product of links with an insertion
between them, such as a field strength, gives the bilocal form of a multi-parton operator. -/
def quarkBilocalOfOperator (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) : ℂ :=
  ∑ i, ⟪ψ f a v (chiralBasis.coord i),
    M (QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i))⟫_ℂ

theorem quarkBilocalOfOperator_def (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f M a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        M (QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i))⟫_ℂ := (rfl)

/-- The bilocal with a given colour operator expanded in chiral spin components. -/
theorem quarkBilocalOfOperator_eq_sum (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f M a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), M (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  simp [quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, Module.End.chiralBasis_coord_comp,
    inner_sum, inner_smul_right]

/-- The bilocal with a given colour operator is additive in the spin insertion. -/
@[simp]
theorem quarkBilocalOfOperator_add_spin (A' : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ (A + A') f M a b v u =
      quarkBilocalOfOperator ψ A f M a b v u + quarkBilocalOfOperator ψ A' f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- The bilocal of the zero spin insertion vanishes, for every colour operator. -/
@[simp]
theorem quarkBilocalOfOperator_zero_spin (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ 0 f M a b v u = 0 := by
  simp [quarkBilocalOfOperator_eq_sum]

/-- Rescaling the spin insertion rescales the bilocal with a given colour operator. -/
@[simp]
theorem quarkBilocalOfOperator_smul_spin (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ (c • A) f M a b v u = c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- The bilocal is additive in the colour operator. -/
@[simp]
theorem quarkBilocalOfOperator_add_operator (M M' : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f (M + M') a b v u =
      quarkBilocalOfOperator ψ A f M a b v u + quarkBilocalOfOperator ψ A f M' a b v u := by
  simp only [quarkBilocalOfOperator_def, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]

/-- Rescaling the colour operator rescales the bilocal. -/
@[simp]
theorem quarkBilocalOfOperator_smul_operator (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f (c • M) a b v u = c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_def, LinearMap.smul_apply, inner_smul_right, Finset.mul_sum]

/-- The bilocal of the zero colour operator vanishes. -/
@[simp]
theorem quarkBilocalOfOperator_zero_operator (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f 0 a b v u = 0 := by
  simp [quarkBilocalOfOperator_def]

/-- Conjugation exchanges the states and endpoints, replaces the colour operator `M` by its
adjoint `M'` and takes the adjoint of the spin insertion. -/
theorem quarkBilocalOfOperator_swap {M M' : Module.End ℂ C}
    (hM : ∀ x y, ⟪M' x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ (chiralAdjoint A) f M' b a u v =
      conj (quarkBilocalOfOperator ψ A f M a b v u) := by
  rw [quarkBilocalOfOperator_eq_sum, quarkBilocalOfOperator_eq_sum, Finset.sum_comm]
  simp only [map_sum, map_mul, Module.End.toMatrix_chiralAdjoint, Matrix.conjTranspose_apply,
    Complex.star_def, inner_conj_symm, ← hM]

/-- Transforming the quark fields pointwise by linear isometries `S z` and conjugating the colour
operator by `S a` and `S b` preserves the bilocal. -/
theorem quarkBilocalOfOperator_comp_comp_symm (S : Lorentz.Vector → C ≃ₗᵢ[ℂ] C)
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (S z).toLinearEquiv.toLinearMap).comp (ψ f z)) A f
      ((S a).toLinearEquiv.toLinearMap ∘ₗ M ∘ₗ (S b).symm.toLinearEquiv.toLinearMap) a b v u =
      quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

/-- With the identity colour operator the bilocal is the spin-weighted pairing of the fields. -/
@[simp]
theorem quarkBilocalOfOperator_one (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator ψ A f 1 a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  simp [quarkBilocalOfOperator_def]

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence,
for every colour operator. -/
theorem quarkBilocalOfOperator_endLift (S : Module.End ℂ Dirac) (M : Module.End ℂ C)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f M a b v u =
      quarkBilocalOfOperator ψ (chiralAdjoint S * (A * S)) f M a b v u := by
  simp only [quarkBilocalOfOperator_def, LinearMap.comp_apply, QuarkSpinor.endLift_endLift]
  simp_rw [QuarkSpinor.endLift_apply, S.chiralBasis_coord_comp, map_sum, map_smul,
    sum_inner, inner_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Module.End.chiralBasis_coord_comp (chiralAdjoint S * (A * S)),
    Module.End.chiralBasis_coord_comp (A * S), LinearMap.toMatrix_mul,
    Module.End.toMatrix_chiralAdjoint, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum,
    map_smul, inner_sum, inner_smul_right, Finset.sum_mul, Finset.mul_sum, mul_assoc,
    starRingEnd_apply]
  rw [Finset.sum_comm]

/-- **Chirality split of the bilocal.** Projecting both quark fields onto the same chirality and
summing over the two chiralities gives the bilocal with the chiral-even part `P_L A P_L + P_R A P_R`
of the spin insertion, for every colour operator. -/
theorem quarkBilocalOfOperator_leftChiralProjector_add_rightChiralProjector (M : Module.End ℂ C)
    (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z)) A f
        M a b v u +
      quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z))
        A f M a b v u =
      quarkBilocalOfOperator ψ (chiralEvenPart A) f M a b v u := by
  rw [quarkBilocalOfOperator_endLift, quarkBilocalOfOperator_endLift,
    chiralAdjoint_leftChiralProjector, chiralAdjoint_rightChiralProjector,
    ← quarkBilocalOfOperator_add_spin, chiralEvenPart_apply, mul_assoc, mul_assoc]

/-- **Chiral-odd bilocals connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the bilocal of the left-handed projections of the quark fields vanishes, for every colour
operator. -/
theorem quarkBilocalOfOperator_leftChiralProjector_eq_zero (hA : gamma5 * A = -(A * gamma5))
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift leftChiralProjector).comp (ψ f z)) A f
      M a b v u = 0 := by
  rw [quarkBilocalOfOperator_endLift, chiralAdjoint_leftChiralProjector,
    leftChiralProjector_mul_mul_leftChiralProjector_eq_zero hA, quarkBilocalOfOperator_zero_spin]

/-- **Chiral-odd bilocals connect opposite chiralities.** For a spin insertion anticommuting with
`γ⁵`, the bilocal of the right-handed projections of the quark fields vanishes, for every colour
operator. -/
theorem quarkBilocalOfOperator_rightChiralProjector_eq_zero (hA : gamma5 * A = -(A * gamma5))
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfOperator (fun f z => (QuarkSpinor.endLift rightChiralProjector).comp (ψ f z)) A
      f M a b v u = 0 := by
  rw [quarkBilocalOfOperator_endLift, chiralAdjoint_rightChiralProjector,
    rightChiralProjector_mul_mul_rightChiralProjector_eq_zero hA, quarkBilocalOfOperator_zero_spin]

/-- **Antiunitary transformation of the bilocal with a colour operator.** Suppose the chiral
components of the two fields `ψ'` (at `a'`, `b'`, on the states `v'`, `u'`) are the images under an
antiunitary colour map `κ` of those of `ψ` (at `a`, `b`, on `v`, `u`), and the colour operator
`M'` acts on `κ`-images as `M` acts before `κ`. Then the bilocal with insertion `A` is the complex
conjugate of the bilocal with the chirally conjugated insertion `chiralConj A`. -/
theorem quarkBilocalOfOperator_eq_conj_chiralConj
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ) {M M' : Module.End ℂ C} (hM : ∀ c, M' (κ c) = κ (M c))
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = κ (ψ f a v (chiralBasis.coord i)))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = κ (ψ f b u (chiralBasis.coord i))) :
    quarkBilocalOfOperator ψ' A f M' a' b' v' u' =
      conj (quarkBilocalOfOperator ψ (chiralConj A) f M a b v u) := by
  simp only [quarkBilocalOfOperator_eq_sum, hv, hu, hM, hκ, map_sum, map_mul,
    Module.End.toMatrix_chiralConj, Matrix.map_apply, RCLike.conj_conj, inner_conj_symm]

/-- **Unitary transformation of the bilocal with a colour operator.** Suppose the chiral components
of the two fields `ψ'` (at `a'`, `b'`, on the states `v'`, `u'`) are the images under an
inner-product-preserving colour map `κ` of those of `ψ` (at `a`, `b`, on `v`, `u`), and the colour
operator `M'` acts on `κ`-images as `M` acts before `κ`. Then the two bilocals are equal. -/
theorem quarkBilocalOfOperator_eq_of_inner_map_map
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪c, d⟫_ℂ) {M M' : Module.End ℂ C} (hM : ∀ c, M' (κ c) = κ (M c))
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = κ (ψ f a v (chiralBasis.coord i)))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = κ (ψ f b u (chiralBasis.coord i))) :
    quarkBilocalOfOperator ψ' A f M' a' b' v' u' = quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, hv, hu, hM, hκ]

/-- The bilocal with a colour operator depends on the fields only through the chiral components
of the bra field at `a` on `v` and of the ket field at `b` on `u`: fields `ψ'` (at `a'`, `b'`, on
`v'`, `u'`) with the same components give the same bilocal. -/
theorem quarkBilocalOfOperator_congr_fields
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (M : Module.End ℂ C)
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = ψ f a v (chiralBasis.coord i))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = ψ f b u (chiralBasis.coord i)) :
    quarkBilocalOfOperator ψ' A f M a' b' v' u' = quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, hv, hu]

/-- The bilocal with a colour operator is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocalOfOperator_smul_bra (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f M a b (c • v) u =
      conj c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_smul, LinearMap.smul_apply, inner_smul_left,
    Finset.mul_sum, mul_left_comm]

/-- The bilocal with a colour operator is linear in the ket. -/
@[simp]
theorem quarkBilocalOfOperator_smul_ket (c : ℂ) (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfOperator ψ A f M a b v (c • u) = c * quarkBilocalOfOperator ψ A f M a b v u := by
  simp only [quarkBilocalOfOperator_eq_sum, map_smul, LinearMap.smul_apply, inner_smul_right,
    Finset.mul_sum, mul_left_comm]

/-- The bilocal with a colour operator is additive in the bra. -/
@[simp]
theorem quarkBilocalOfOperator_add_bra (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v v' u : H) :
    quarkBilocalOfOperator ψ A f M a b (v + v') u =
      quarkBilocalOfOperator ψ A f M a b v u + quarkBilocalOfOperator ψ A f M a b v' u := by
  simp only [quarkBilocalOfOperator_def, map_add, LinearMap.add_apply, inner_add_left,
    Finset.sum_add_distrib]

/-- The bilocal with a colour operator is additive in the ket. -/
@[simp]
theorem quarkBilocalOfOperator_add_ket (M : Module.End ℂ C) (a b : Lorentz.Vector)
    (v u u' : H) :
    quarkBilocalOfOperator ψ A f M a b v (u + u') =
      quarkBilocalOfOperator ψ A f M a b v u + quarkBilocalOfOperator ψ A f M a b v u' := by
  simp only [quarkBilocalOfOperator_def, map_add, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]

/-- The bilocal with a colour operator between two linear combinations of states is the
corresponding sesquilinear combination of the bilocals between the states. -/
theorem quarkBilocalOfOperator_sum_smul_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Module.End ℂ C) (a b : Lorentz.Vector) (c : ι → ℂ) (d : κ → ℂ) (v : ι → H) (u : κ → H) :
    quarkBilocalOfOperator ψ A f M a b (∑ i, c i • v i) (∑ j, d j • u j) =
      ∑ i, ∑ j, conj (c i) * d j * quarkBilocalOfOperator ψ A f M a b (v i) (u j) := by
  simp only [quarkBilocalOfOperator_def, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum,
    mul_assoc]
  -- Move the sum over the spin components inside the sums over the states.
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Fintype.sum_congr _ _ fun i => Finset.sum_comm.trans ?_
  exact Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun _ =>
    mul_left_comm (d j) (conj (c i)) _

/-- The flavour-`f` quark bilocal between bra `v` and ket `u` with a given colour link element `U`
transporting from the field point `b` to the field point `a`. The spin endomorphism `A` represents
`γ⁰Γ`. The straight-link bilocal `quarkBilocal` is the case `U = W a b`; a link along a path
other than the straight line gives the bilocals of transverse-momentum-dependent correlators. -/
def quarkBilocalOfLink (U : G) (a b : Lorentz.Vector) (v u : H) : ℂ :=
  quarkBilocalOfOperator ψ A f (ρ U).toLinearEquiv.toLinearMap a b v u

/-- The bilocal with a link element is the bilocal with the colour operator `ρ U`. -/
theorem quarkBilocalOfLink_def (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b v u =
      quarkBilocalOfOperator ψ A f (ρ U).toLinearEquiv.toLinearMap a b v u := (rfl)

/-- The bilocal with a given link element expanded in chiral spin components. -/
theorem quarkBilocalOfLink_eq_sum (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), ρ U (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  simp only [quarkBilocalOfLink_def, quarkBilocalOfOperator_eq_sum, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]

/-- An elementary chiral spin insertion selects one color pairing for the given link. -/
theorem quarkBilocalOfLink_single (i j : Fin 4) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ
        (chiralBasis.end (i, j)) f U a b v u =
      ⟪ψ f a v (chiralBasis.coord i), ρ U (ψ f b u (chiralBasis.coord j))⟫_ℂ := by
  rw [quarkBilocalOfLink_eq_sum, Module.Basis.end_apply, LinearMap.toMatrix_toLin,
    Matrix.stdBasis_eq_single]
  simp [Matrix.single_apply, ite_and]

/-- The bilocal with a given link element is additive in the spin insertion. -/
@[simp]
theorem quarkBilocalOfLink_add_spin (A' : Module.End ℂ Dirac) (U : G) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLink ρ ψ (A + A') f U a b v u =
      quarkBilocalOfLink ρ ψ A f U a b v u + quarkBilocalOfLink ρ ψ A' f U a b v u :=
  quarkBilocalOfOperator_add_spin ψ A f A' _ a b v u

/-- Rescaling the spin insertion rescales the bilocal with a given link element. -/
@[simp]
theorem quarkBilocalOfLink_smul_spin (c : ℂ) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ (c • A) f U a b v u = c * quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_smul_spin ψ A f c _ a b v u

/-- Conjugation exchanges the states and endpoints, inverts the link element and takes the
adjoint of the spin insertion. -/
theorem quarkBilocalOfLink_swap (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ (chiralAdjoint A) f U⁻¹ b a u v =
      conj (quarkBilocalOfLink ρ ψ A f U a b v u) :=
  quarkBilocalOfOperator_swap ψ A f (fun x y => by
    simp [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.inner_map_eq_flip]) a b v u

/-- **Gauge invariance** of the bilocal with a given link element: gauge transforming the quark
fields by `Ω` and conjugating the link element by `Ω a` and `Ω b` preserves the bilocal. -/
theorem quarkBilocalOfLink_mul_mul_inv (Ω : Lorentz.Vector → G) (U : G) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLink ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f (Ω a * U * (Ω b)⁻¹) a b v u = quarkBilocalOfLink ρ ψ A f U a b v u := by
  rw [quarkBilocalOfLink_def, quarkBilocalOfLink_def,
    ← quarkBilocalOfOperator_comp_comp_symm ψ A f (fun z => ρ (Ω z))]
  congr 1
  ext x
  simp [map_inv, LinearIsometryEquiv.coe_inv]

/-- With the identity link element the bilocal is the spin-weighted pairing of the fields. -/
@[simp]
theorem quarkBilocalOfLink_one (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f 1 a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  have h1 : (1 : C ≃ₗᵢ[ℂ] C).toLinearEquiv.toLinearMap = 1 := by ext; simp
  rw [quarkBilocalOfLink_def, map_one, h1, quarkBilocalOfOperator_one]

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence,
for every link element. -/
theorem quarkBilocalOfLink_endLift (S : Module.End ℂ Dirac) (U : G) (a b : Lorentz.Vector)
    (v u : H) :
    quarkBilocalOfLink ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f U a b v u =
      quarkBilocalOfLink ρ ψ (chiralAdjoint S * (A * S)) f U a b v u :=
  quarkBilocalOfOperator_endLift ψ A f S _ a b v u

/-- **Antiunitary transformation of the bilocal.** Suppose the chiral components of the two fields
`ψ'` (at `a'`, `b'`, on the states `v'`, `u'`) are the images under an antiunitary colour map `κ`
of those of `ψ` (at `a`, `b`, on `v`, `u`), and the link element `U'` acts on `κ`-images as `U`
acts before `κ`. Then the bilocal with insertion `A` is the complex conjugate of the bilocal with
the chirally conjugated insertion `chiralConj A`. -/
theorem quarkBilocalOfLink_eq_conj_chiralConj
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪d, c⟫_ℂ) {U U' : G} (hU : ∀ c, ρ U' (κ c) = κ (ρ U c))
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = κ (ψ f a v (chiralBasis.coord i)))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = κ (ψ f b u (chiralBasis.coord i))) :
    quarkBilocalOfLink ρ ψ' A f U' a' b' v' u' =
      conj (quarkBilocalOfLink ρ ψ (chiralConj A) f U a b v u) :=
  quarkBilocalOfOperator_eq_conj_chiralConj ψ A f κ hκ
    (fun c => by
      simpa only [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv] using hU c)
    hv hu

/-- The bilocal with a link element depends on the fields only through the chiral components of
the bra field at `a` on `v` and of the ket field at `b` on `u`: fields `ψ'` (at `a'`, `b'`, on
`v'`, `u'`) with the same components give the same bilocal. -/
theorem quarkBilocalOfLink_congr_fields
    {ψ' : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} (U : G)
    {a b a' b' : Lorentz.Vector} {v u v' u' : H}
    (hv : ∀ i, ψ' f a' v' (chiralBasis.coord i) = ψ f a v (chiralBasis.coord i))
    (hu : ∀ i, ψ' f b' u' (chiralBasis.coord i) = ψ f b u (chiralBasis.coord i)) :
    quarkBilocalOfLink ρ ψ' A f U a' b' v' u' = quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_congr_fields ψ A f _ hv hu

/-- The bilocal with a link element is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocalOfLink_smul_bra (c : ℂ) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b (c • v) u = conj c * quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_smul_bra ψ A f c _ a b v u

/-- The bilocal with a link element is linear in the ket. -/
@[simp]
theorem quarkBilocalOfLink_smul_ket (c : ℂ) (U : G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocalOfLink ρ ψ A f U a b v (c • u) = c * quarkBilocalOfLink ρ ψ A f U a b v u :=
  quarkBilocalOfOperator_smul_ket ψ A f c _ a b v u

/-- The bilocal with a link element is additive in the bra. -/
@[simp]
theorem quarkBilocalOfLink_add_bra (U : G) (a b : Lorentz.Vector) (v v' u : H) :
    quarkBilocalOfLink ρ ψ A f U a b (v + v') u =
      quarkBilocalOfLink ρ ψ A f U a b v u + quarkBilocalOfLink ρ ψ A f U a b v' u :=
  quarkBilocalOfOperator_add_bra ψ A f _ a b v v' u

/-- The bilocal with a link element is additive in the ket. -/
@[simp]
theorem quarkBilocalOfLink_add_ket (U : G) (a b : Lorentz.Vector) (v u u' : H) :
    quarkBilocalOfLink ρ ψ A f U a b v (u + u') =
      quarkBilocalOfLink ρ ψ A f U a b v u + quarkBilocalOfLink ρ ψ A f U a b v u' :=
  quarkBilocalOfOperator_add_ket ψ A f _ a b v u u'

/-- The flavour-`f` quark bilocal between bra `v` and ket `u`, with an external classical
colour link. The spin endomorphism `A` represents `γ⁰Γ`. -/
def quarkBilocal (a b : Lorentz.Vector) (v u : H) : ℂ :=
  quarkBilocalOfLink ρ ψ A f (W a b) a b v u

/-- The straight-link bilocal is the bilocal with the link element `W a b`. -/
theorem quarkBilocal_def (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u = quarkBilocalOfLink ρ ψ A f (W a b) a b v u := (rfl)

/-- The bilocal expanded in chiral spin components. -/
theorem quarkBilocal_eq_sum (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        ⟪ψ f a v (chiralBasis.coord i), ρ (W a b) (ψ f b u (chiralBasis.coord j))⟫_ℂ :=
  quarkBilocalOfLink_eq_sum ρ ψ A f (W a b) a b v u

/-- The bilocal matrix element is additive in the spin insertion. -/
@[simp]
theorem quarkBilocal_add_spin (A' : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (A + A') f a b v u =
      quarkBilocal W ρ ψ A f a b v u + quarkBilocal W ρ ψ A' f a b v u :=
  quarkBilocalOfLink_add_spin ρ ψ A f A' (W a b) a b v u

/-- Rescaling the spin insertion rescales the bilocal matrix element. -/
@[simp]
theorem quarkBilocal_smul_spin (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (c • A) f a b v u = c * quarkBilocal W ρ ψ A f a b v u :=
  quarkBilocalOfLink_smul_spin ρ ψ A f c (W a b) a b v u

/-- The bilocal is conjugate-linear in the bra. -/
@[simp]
theorem quarkBilocal_smul_bra (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b (c • v) u = conj c * quarkBilocal W ρ ψ A f a b v u :=
  quarkBilocalOfLink_smul_bra ρ ψ A f c (W a b) a b v u

/-- The bilocal is linear in the ket. -/
@[simp]
theorem quarkBilocal_smul_ket (c : ℂ) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ A f a b v (c • u) = c * quarkBilocal W ρ ψ A f a b v u :=
  quarkBilocalOfLink_smul_ket ρ ψ A f c (W a b) a b v u

/-- The bilocal is additive in the bra. -/
@[simp]
theorem quarkBilocal_add_bra (a b : Lorentz.Vector) (v v' u : H) :
    quarkBilocal W ρ ψ A f a b (v + v') u =
      quarkBilocal W ρ ψ A f a b v u + quarkBilocal W ρ ψ A f a b v' u :=
  quarkBilocalOfLink_add_bra ρ ψ A f (W a b) a b v v' u

/-- The bilocal is additive in the ket. -/
@[simp]
theorem quarkBilocal_add_ket (a b : Lorentz.Vector) (v u u' : H) :
    quarkBilocal W ρ ψ A f a b v (u + u') =
      quarkBilocal W ρ ψ A f a b v u + quarkBilocal W ρ ψ A f a b v u' :=
  quarkBilocalOfLink_add_ket ρ ψ A f (W a b) a b v u u'

/-- When the link is the identity the bilocal is the spin-weighted pairing of the fields. -/
theorem quarkBilocal_of_link_eq_one {a b : Lorentz.Vector} (h : W a b = 1) (v u : H) :
    quarkBilocal W ρ ψ A f a b v u =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f b u) (chiralBasis.coord i)⟫_ℂ := by
  rw [quarkBilocal_def, h, quarkBilocalOfLink_one]

/-- Conjugation exchanges the states and endpoints and takes the adjoint of the spin insertion. -/
theorem quarkBilocal_swap (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ ψ (chiralAdjoint A) f b a u v = conj (quarkBilocal W ρ ψ A f a b v u) := by
  rw [quarkBilocal_def, W.apply_swap_eq_inv a b]
  exact quarkBilocalOfLink_swap ρ ψ A f (W a b) a b v u

/-- Acting by the same spin endomorphism on both fields transforms the insertion by congruence. -/
theorem quarkBilocal_endLift (S : Module.End ℂ Dirac) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal W ρ (fun f z => (QuarkSpinor.endLift S).comp (ψ f z)) A f a b v u =
      quarkBilocal W ρ ψ (chiralAdjoint S * (A * S)) f a b v u :=
  quarkBilocalOfLink_endLift ρ ψ A f S (W a b) a b v u

/-- Simultaneous gauge transformation of the link and quark fields preserves the bilocal. -/
@[simp]
theorem quarkBilocal_gaugeLink_smul (Ω : Lorentz.Vector → G) (a b : Lorentz.Vector) (v u : H) :
    quarkBilocal (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a b v u = quarkBilocal W ρ ψ A f a b v u := by
  rw [quarkBilocal_def, TMD.GaugeLink.smul_apply]
  exact quarkBilocalOfLink_mul_mul_inv ρ ψ A f Ω (W a b) a b v u

variable {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H}

/-- Translation covariance of a bilocal with a colour operator. A translation by `c` acts on the
colour components of the fields at both endpoints by a linear isometry `τ`. If `τ` intertwines the
colour operators `M` and `M'`, shifting both endpoints replaces `M` by `M'` and gives the relative
translation phase of the outgoing and incoming states. -/
theorem quarkBilocalOfOperator_translate {p p' : Lorentz.Vector} (v : MomentumEigenstate T p')
    (u : MomentumEigenstate T p) {M M' : Module.End ℂ C} (τ : C →ₗᵢ[ℂ] C) (a b c : Lorentz.Vector)
    (hM : ∀ x, M' (τ x) = τ (M x))
    (hbra : ∀ ℓ, ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ (ψ f a v.val ℓ))
    (hket : ∀ ℓ, ψ f (b + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ (ψ f b u.val ℓ)) :
    quarkBilocalOfOperator ψ A f M a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocalOfOperator ψ A f M' (a + c) (b + c) v.val u.val := by
  have heq : quarkBilocalOfOperator ψ A f M' (a + c) (b + c)
      (T (Multiplicative.ofAdd c) v.val) (T (Multiplicative.ofAdd c) u.val) =
      quarkBilocalOfOperator ψ A f M a b v.val u.val :=
    quarkBilocalOfOperator_eq_of_inner_map_map ψ A f τ τ.inner_map_map hM (fun _ => hbra _)
      fun _ => hket _
  rw [v.property c, u.property c] at heq
  rw [← heq, quarkBilocalOfOperator_smul_bra, quarkBilocalOfOperator_smul_ket, mul_assoc]

/-- Between states of equal momentum the translation phases cancel: shifting both endpoints of a
bilocal only replaces the colour operator `M` by the operator `M'` that it is intertwined with. -/
theorem quarkBilocalOfOperator_add_add {p : Lorentz.Vector} (v u : MomentumEigenstate T p)
    {M M' : Module.End ℂ C} (τ : C →ₗᵢ[ℂ] C) (a b c : Lorentz.Vector)
    (hM : ∀ x, M' (τ x) = τ (M x))
    (hbra : ∀ ℓ, ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ (ψ f a v.val ℓ))
    (hket : ∀ ℓ, ψ f (b + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ (ψ f b u.val ℓ)) :
    quarkBilocalOfOperator ψ A f M' (a + c) (b + c) v.val u.val =
      quarkBilocalOfOperator ψ A f M a b v.val u.val := by
  rw [quarkBilocalOfOperator_translate ψ A f v u τ a b c hM hbra hket, ← Complex.exp_conj,
    ← Complex.exp_add]
  simp

/-- When the link and the fields at both endpoints obey translation covariance up to a colour
rotation `τ`, shifting both endpoints gives the relative translation phase of the outgoing and
incoming states. Strict covariance is the case `τ = LinearIsometry.id`. -/
theorem quarkBilocal_translate {p p' : Lorentz.Vector}
    (v : MomentumEigenstate T p') (u : MomentumEigenstate T p) (τ : C →ₗᵢ[ℂ] C)
    (a b c : Lorentz.Vector) (hlink : ∀ x, ρ (W (a + c) (b + c)) (τ x) = τ (ρ (W a b) x))
    (hbra : ∀ ℓ, ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ (ψ f a v.val ℓ))
    (hket : ∀ ℓ, ψ f (b + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ (ψ f b u.val ℓ)) :
    quarkBilocal W ρ ψ A f a b v.val u.val =
      (conj (Complex.exp (↑⟪p', c⟫ₘ * Complex.I)) *
        Complex.exp (↑⟪p, c⟫ₘ * Complex.I)) *
        quarkBilocal W ρ ψ A f (a + c) (b + c) v.val u.val := by
  simp only [quarkBilocal_def, quarkBilocalOfLink_def]
  exact quarkBilocalOfOperator_translate ψ A f v u τ a b c (by simpa using hlink) hbra hket

/-- Between states of equal momentum the bilocal depends only on the separation of its endpoints,
when the link and the fields obey translation covariance up to a colour rotation `τ`. -/
theorem quarkBilocal_add_add {p : Lorentz.Vector} (v u : MomentumEigenstate T p) (τ : C →ₗᵢ[ℂ] C)
    (a b c : Lorentz.Vector) (hlink : ∀ x, ρ (W (a + c) (b + c)) (τ x) = τ (ρ (W a b) x))
    (hbra : ∀ ℓ, ψ f (a + c) (T (Multiplicative.ofAdd c) v.val) ℓ = τ (ψ f a v.val ℓ))
    (hket : ∀ ℓ, ψ f (b + c) (T (Multiplicative.ofAdd c) u.val) ℓ = τ (ψ f b u.val ℓ)) :
    quarkBilocal W ρ ψ A f (a + c) (b + c) v.val u.val =
      quarkBilocal W ρ ψ A f a b v.val u.val := by
  simp only [quarkBilocal_def, quarkBilocalOfLink_def]
  exact quarkBilocalOfOperator_add_add ψ A f v u τ a b c (by simpa using hlink) hbra hket

variable (K : OffForwardKinematics 3 M)
  (v : MomentumEigenstate T K.pPrime) (u : MomentumEigenstate T K.p)

/-- The quark bilocal at symmetric endpoints along the normalized light-cone direction,
between the outgoing state of momentum `p'` and the incoming state of momentum `p`. -/
def quarkLightConeProfile (s : ℝ) : ℂ :=
  quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection) v.val u.val

theorem quarkLightConeProfile_def (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s =
      quarkBilocal W ρ ψ A f (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection) v.val u.val := (rfl)

/-! Momentum eigenstates at a fixed momentum are a subtype without an addition, so linearity in the
bra and in the ket is stated for a state `w` whose vector is the given combination. -/

/-- The light-cone profile is additive in the bra. -/
theorem quarkLightConeProfile_add_bra (v v' : MomentumEigenstate T K.pPrime)
    (u : MomentumEigenstate T K.p) {w : MomentumEigenstate T K.pPrime}
    (hw : w.val = v.val + v'.val) :
    quarkLightConeProfile W ρ ψ A f K w u =
      quarkLightConeProfile W ρ ψ A f K v u + quarkLightConeProfile W ρ ψ A f K v' u := by
  ext s
  simp [quarkLightConeProfile_def, hw]

/-- The light-cone profile is additive in the ket. -/
theorem quarkLightConeProfile_add_ket (v : MomentumEigenstate T K.pPrime)
    (u u' : MomentumEigenstate T K.p) {w : MomentumEigenstate T K.p}
    (hw : w.val = u.val + u'.val) :
    quarkLightConeProfile W ρ ψ A f K v w =
      quarkLightConeProfile W ρ ψ A f K v u + quarkLightConeProfile W ρ ψ A f K v u' := by
  ext s
  simp [quarkLightConeProfile_def, hw]

/-- Rescaling the bra rescales the light-cone profile by the conjugate factor. -/
theorem quarkLightConeProfile_smul_bra (c : ℂ) (v : MomentumEigenstate T K.pPrime)
    (u : MomentumEigenstate T K.p) {w : MomentumEigenstate T K.pPrime} (hw : w.val = c • v.val) :
    quarkLightConeProfile W ρ ψ A f K w u = conj c • quarkLightConeProfile W ρ ψ A f K v u := by
  ext s
  simp [quarkLightConeProfile_def, hw]

/-- Rescaling the ket rescales the light-cone profile. -/
theorem quarkLightConeProfile_smul_ket (c : ℂ) (v : MomentumEigenstate T K.pPrime)
    (u : MomentumEigenstate T K.p) {w : MomentumEigenstate T K.p} (hw : w.val = c • u.val) :
    quarkLightConeProfile W ρ ψ A f K v w = c • quarkLightConeProfile W ρ ψ A f K v u := by
  ext s
  simp [quarkLightConeProfile_def, hw]

/-- **Transformation of the light-cone profile under a symmetry that fixes the light cone.**
Suppose that along the light-cone direction the chiral components of the quark field on the states
`v'` and `u'` are those of the field on `v` and `u` after the spin action of `S` and a colour map
`κ` that preserves the inner product and commutes with the links. Then the profile between `v'` and
`u'` is the profile between `v` and `u` with the spin insertion transformed by congruence with
`S`. -/
theorem quarkLightConeProfile_eq_of_endLift (S : Module.End ℂ Dirac) (κ : C → C)
    (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪c, d⟫_ℂ)
    (hW : ∀ (s : ℝ) (c : C), ρ (W (-(s / 2) • K.normalizedLightConeDirection)
      ((s / 2) • K.normalizedLightConeDirection)) (κ c) =
        κ (ρ (W (-(s / 2) • K.normalizedLightConeDirection)
          ((s / 2) • K.normalizedLightConeDirection)) c))
    {v' : MomentumEigenstate T K.pPrime} {u' : MomentumEigenstate T K.p}
    (hv : ∀ (s : ℝ) (ℓ : Module.Dual ℂ Dirac), ψ f (s • K.normalizedLightConeDirection) v'.val ℓ =
      κ (QuarkSpinor.endLift S (ψ f (s • K.normalizedLightConeDirection) v.val) ℓ))
    (hu : ∀ (s : ℝ) (ℓ : Module.Dual ℂ Dirac), ψ f (s • K.normalizedLightConeDirection) u'.val ℓ =
      κ (QuarkSpinor.endLift S (ψ f (s • K.normalizedLightConeDirection) u.val) ℓ)) (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v' u' s =
      quarkLightConeProfile W ρ ψ (chiralAdjoint S * (A * S)) f K v u s := by
  rw [quarkLightConeProfile_def, quarkLightConeProfile_def, ← quarkBilocal_endLift,
    quarkBilocal_def, quarkBilocal_def, quarkBilocalOfLink_def, quarkBilocalOfLink_def]
  exact quarkBilocalOfOperator_eq_of_inner_map_map _ A f κ hκ (by simpa using hW s)
    (fun _ => hv _ _) fun _ => hu _ _

/-- For a link and fields that are translation covariant along the light-cone direction up to a
colour rotation `τ t`, moving the left endpoint of the profile to the origin gives the phase
`exp(i ξ s)`. Strict covariance is the case `τ t = LinearIsometry.id`. -/
theorem quarkLightConeProfile_eq_exp_mul_quarkBilocal (τ : ℝ → C →ₗᵢ[ℂ] C)
    (hW : ∀ (t : ℝ) (a b : Lorentz.Vector) (x : C), ρ (W (a + t • K.normalizedLightConeDirection)
      (b + t • K.normalizedLightConeDirection)) (τ t x) = τ t (ρ (W a b) x))
    (hv : ∀ (t : ℝ) (z : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac),
      ψ f (z + t • K.normalizedLightConeDirection)
        (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) v.val) ℓ =
          τ t (ψ f z v.val ℓ))
    (hu : ∀ (t : ℝ) (z : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac),
      ψ f (z + t • K.normalizedLightConeDirection)
        (T (Multiplicative.ofAdd (t • K.normalizedLightConeDirection)) u.val) ℓ =
          τ t (ψ f z u.val ℓ))
    (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s = Complex.exp (↑(K.skewness * s) * Complex.I) *
      quarkBilocal W ρ ψ A f 0 (s • K.normalizedLightConeDirection) v.val u.val := by
  rw [quarkLightConeProfile_def, quarkBilocal_translate W ρ ψ A f v u (τ (s / 2)) _ _
    ((s / 2) • K.normalizedLightConeDirection) (hW _ _ _) (hv _ _) (hu _ _)]
  simp only [K.conj_exp_pPrime_mul_exp_p, ← add_smul, neg_add_cancel, zero_smul, add_halves]

/-- Taking the spin adjoint and exchanging the hadron momenta and states conjugates and
reflects the profile. -/
theorem quarkLightConeProfile_swap (s : ℝ) :
    quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp)) s =
      conj (quarkLightConeProfile W ρ ψ A f K v u (-s)) := by
  simp only [quarkLightConeProfile_def, K.normalizedLightConeDirection_swap, neg_div, neg_neg,
    MomentumEigenstate.val_cast, quarkBilocal_swap]

/-- The off-forward correlator as a tempered distribution in the momentum fraction: the transform
`temperedMomentumFractionFourier` of the representative of the light-cone profile, with the phase
`exp(i x s)` and the measure `ds/(4π)`. -/
def quarkCorrelator (D : 𝓢'(ℝ, ℂ))
    (_hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u)) : 𝓢'(ℝ, ℂ) :=
  temperedMomentumFractionFourier D

/-- The off-forward correlator is the transform to momentum fraction of the representative of its
light-cone profile. -/
theorem quarkCorrelator_def (D : 𝓢'(ℝ, ℂ))
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u)) :
    quarkCorrelator W ρ ψ A f K v u D hD = temperedMomentumFractionFourier D := (rfl)

/-- Pair the off-forward correlator with a Schwartz function of the momentum fraction.
The test function is integrated against the phase `exp(i x s)` before pairing with the
light-cone profile. -/
theorem quarkCorrelator_apply (D : 𝓢'(ℝ, ℂ))
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u)) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s,
        (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          quarkLightConeProfile W ρ ψ A f K v u s := by
  rw [quarkCorrelator_def]
  exact temperedMomentumFractionFourier_apply_of_isRepresentedBy hD φ

/-- **From the derivative along the light cone to the momentum fraction.** If the distributional
derivative of one profile is a combination of another profile and a tempered distribution `S`, then
`x` times the correlator of the first is `i` times that combination of the correlator of the second
and the transform of `S`. The profile need not be differentiable, and `S` need not be a function. -/
theorem smulLeftCLM_quarkCorrelator_of_derivCLM_eq {B : Module.End ℂ Dirac} {D D' S : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u))
    (hD' : IsRepresentedBy D' (quarkLightConeProfile W ρ ψ B f K v u)) {a b : ℂ}
    (h : TemperedDistribution.derivCLM ℂ D = a • D' + b • S) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
        (quarkCorrelator W ρ ψ A f K v u D hD) =
      (Complex.I * a) • quarkCorrelator W ρ ψ B f K v u D' hD' +
        (Complex.I * b) • temperedMomentumFractionFourier S := by
  ext φ
  simp only [quarkCorrelator_def, smulLeftCLM_temperedMomentumFractionFourier, h, map_add,
    map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- A plane-wave profile with phase `exp(-i x₀ s)` gives a delta at `x₀` with half its
amplitude, by inverse Fourier inversion and the measure `ds/(4π)`. -/
theorem quarkCorrelator_of_planeWave (D : 𝓢'(ℝ, ℂ))
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u)) (c : ℂ) (x₀ : ℝ)
    (hw : ∀ s, quarkLightConeProfile W ρ ψ A f K v u s =
      c * Complex.exp (↑(-(x₀ * s)) * Complex.I)) :
    quarkCorrelator W ρ ψ A f K v u D hD = ((2 : ℂ)⁻¹ * c) • TemperedDistribution.delta x₀ := by
  rw [quarkCorrelator_def]
  exact temperedMomentumFractionFourier_of_planeWave (funext hw ▸ hD)

variable (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))

/-- The ordinary function representing the off-forward correlator for an integrable profile: the
Fourier transform `momentumFractionFourier` of the profile, with the phase `exp(i x s)` and the
measure `ds/(4π)`. -/
def regularQuarkCorrelator (_h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (x : ℝ) : ℂ :=
  momentumFractionFourier (quarkLightConeProfile W ρ ψ A f K v u) x

/-- The off-forward quark correlator is the Fourier transform of its light-cone profile. -/
theorem regularQuarkCorrelator_def (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      momentumFractionFourier (quarkLightConeProfile W ρ ψ A f K v u) x := (rfl)

/-- The light-cone correlator uses the symmetric endpoints and the phase `exp(i x s)`. -/
theorem regularQuarkCorrelator_eq_integral (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        quarkLightConeProfile W ρ ψ A f K v u s :=
  momentumFractionFourier_eq_integral _ x

/-- On an integrable profile the tempered correlator pairs with test functions by
integrating the ordinary Fourier correlator. -/
theorem quarkCorrelator_eq_integral_regularQuarkCorrelator
    (D : 𝓢'(ℝ, ℂ)) (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u)) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      ∫ x, φ x * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simpa only [quarkCorrelator_def, regularQuarkCorrelator_def, smul_eq_mul] using
    (isRepresentedBy_temperedMomentumFractionFourier
      hD
      h).apply_eq_integral φ

/-- Rescaling the spin insertion rescales the light-cone profile. -/
@[simp]
theorem quarkLightConeProfile_smul_spin (c : ℂ) (s : ℝ) :
    quarkLightConeProfile W ρ ψ (c • A) f K v u s =
      c * quarkLightConeProfile W ρ ψ A f K v u s := by
  simp [quarkLightConeProfile_def]

/-- The light-cone profile is additive in the spin insertion. -/
@[simp]
theorem quarkLightConeProfile_add_spin (A' : Module.End ℂ Dirac) (s : ℝ) :
    quarkLightConeProfile W ρ ψ (A + A') f K v u s =
      quarkLightConeProfile W ρ ψ A f K v u s + quarkLightConeProfile W ρ ψ A' f K v u s := by
  simp [quarkLightConeProfile_def]

/-- Simultaneous gauge transformation of the link and quark fields preserves the profile. -/
@[simp]
theorem quarkLightConeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (s : ℝ) :
    quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u s = quarkLightConeProfile W ρ ψ A f K v u s := by
  simp [quarkLightConeProfile_def]

/-- Rescaling the spin insertion rescales the tempered correlator. -/
theorem quarkCorrelator_smul_spin (c : ℂ) {D Dc : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u))
    (hc : IsRepresentedBy Dc (quarkLightConeProfile W ρ ψ (c • A) f K v u)) :
    quarkCorrelator W ρ ψ (c • A) f K v u Dc hc =
      c • quarkCorrelator W ρ ψ A f K v u D hD := by
  ext φ
  simp only [smul_apply, smul_eq_mul, quarkCorrelator_apply, quarkLightConeProfile_smul_spin,
    mul_left_comm _ c, integral_const_mul]

/-- The tempered correlator is additive in the spin insertion, for any representatives of the three
profiles. -/
theorem quarkCorrelator_add_spin {A' : Module.End ℂ Dirac} {D D' Ds : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u))
    (hD' : IsRepresentedBy D' (quarkLightConeProfile W ρ ψ A' f K v u))
    (hs : IsRepresentedBy Ds (quarkLightConeProfile W ρ ψ (A + A') f K v u)) :
    quarkCorrelator W ρ ψ (A + A') f K v u Ds hs =
      quarkCorrelator W ρ ψ A f K v u D hD + quarkCorrelator W ρ ψ A' f K v u D' hD' := by
  have hP : quarkLightConeProfile W ρ ψ (A + A') f K v u =
      quarkLightConeProfile W ρ ψ A f K v u + quarkLightConeProfile W ρ ψ A' f K v u :=
    funext (quarkLightConeProfile_add_spin W ρ ψ A f K v u A')
  have hadd : Ds = D + D' := hs.unique (hP ▸ hD.add hD')
  simp only [quarkCorrelator_def, hadd, map_add]

/-- Simultaneous gauge transformation of the link and quark fields preserves the tempered
correlator from any representatives of the two profiles. -/
theorem quarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) {D DΩ : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u))
    (hΩ : IsRepresentedBy DΩ (quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u)) :
    quarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u DΩ hΩ = quarkCorrelator W ρ ψ A f K v u D hD := by
  ext φ
  simp only [quarkCorrelator_apply, quarkLightConeProfile_gaugeLink_smul]

/-- Swapping the states and taking the spin adjoint conjugates the tempered correlator
paired with the conjugated test function. -/
theorem quarkCorrelator_swap {D Ds : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u))
    (hDs : IsRepresentedBy Ds (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) (v.cast (by simp)))) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap
        (u.cast (by simp)) (v.cast (by simp)) Ds hDs φ =
      conj (quarkCorrelator W ρ ψ A f K v u D hD
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) := by
  simp only [quarkCorrelator_def]
  exact temperedMomentumFractionFourier_apply_eq_conj_of_eq_conj_neg hD hDs
    (quarkLightConeProfile_swap W ρ ψ A f K v u) φ

/-- Rescaling the spin insertion preserves integrability of the profile. -/
theorem integrable_quarkLightConeProfile_smul_spin
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (c : ℂ) :
    Integrable (quarkLightConeProfile W ρ ψ (c • A) f K v u) := by
  convert h.const_mul c using 1
  funext s
  exact quarkLightConeProfile_smul_spin W ρ ψ A f K v u c s

/-- Rescaling the spin insertion rescales the momentum-space correlator. -/
@[simp]
theorem regularQuarkCorrelator_smul_spin (c : ℂ) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (c • A) f K v u
        (integrable_quarkLightConeProfile_smul_spin W ρ ψ A f K v u h c) x =
      c * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  have hP : quarkLightConeProfile W ρ ψ (c • A) f K v u =
      c • quarkLightConeProfile W ρ ψ A f K v u :=
    funext (quarkLightConeProfile_smul_spin W ρ ψ A f K v u c)
  simp only [regularQuarkCorrelator_def, hP, momentumFractionFourier_smul]

/-- The profile of a sum of two spin insertions with integrable profiles is integrable. -/
theorem integrable_quarkLightConeProfile_add_spin {A' : Module.End ℂ Dirac}
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))
    (h' : Integrable (quarkLightConeProfile W ρ ψ A' f K v u)) :
    Integrable (quarkLightConeProfile W ρ ψ (A + A') f K v u) :=
  (h.add h').congr (.of_forall fun s =>
    (quarkLightConeProfile_add_spin W ρ ψ A f K v u A' s).symm)

/-- The momentum-space correlator is additive in the spin insertion. -/
@[simp]
theorem regularQuarkCorrelator_add_spin {A' : Module.End ℂ Dirac}
    (h' : Integrable (quarkLightConeProfile W ρ ψ A' f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (A + A') f K v u
        (integrable_quarkLightConeProfile_add_spin W ρ ψ A f K v u h h') x =
      regularQuarkCorrelator W ρ ψ A f K v u h x +
        regularQuarkCorrelator W ρ ψ A' f K v u h' x := by
  have hP : quarkLightConeProfile W ρ ψ (A + A') f K v u =
      quarkLightConeProfile W ρ ψ A f K v u + quarkLightConeProfile W ρ ψ A' f K v u :=
    funext (quarkLightConeProfile_add_spin W ρ ψ A f K v u A')
  simp only [regularQuarkCorrelator_def, hP, momentumFractionFourier_add h h']

/-- The momentum-space correlator is additive in the bra. -/
theorem regularQuarkCorrelator_add_bra {v v' w : MomentumEigenstate T K.pPrime}
    {u : MomentumEigenstate T K.p} (hw : w.val = v.val + v'.val)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))
    (h' : Integrable (quarkLightConeProfile W ρ ψ A f K v' u))
    (hs : Integrable (quarkLightConeProfile W ρ ψ A f K w u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K w u hs x =
      regularQuarkCorrelator W ρ ψ A f K v u h x +
        regularQuarkCorrelator W ρ ψ A f K v' u h' x := by
  simp only [regularQuarkCorrelator_def, quarkLightConeProfile_add_bra W ρ ψ A f K v v' u hw,
    momentumFractionFourier_add h h']

/-- The momentum-space correlator is additive in the ket. -/
theorem regularQuarkCorrelator_add_ket {v : MomentumEigenstate T K.pPrime}
    {u u' w : MomentumEigenstate T K.p} (hw : w.val = u.val + u'.val)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))
    (h' : Integrable (quarkLightConeProfile W ρ ψ A f K v u'))
    (hs : Integrable (quarkLightConeProfile W ρ ψ A f K v w)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v w hs x =
      regularQuarkCorrelator W ρ ψ A f K v u h x +
        regularQuarkCorrelator W ρ ψ A f K v u' h' x := by
  simp only [regularQuarkCorrelator_def, quarkLightConeProfile_add_ket W ρ ψ A f K v u u' hw,
    momentumFractionFourier_add h h']

/-- Rescaling the bra rescales the momentum-space correlator by the conjugate factor. -/
theorem regularQuarkCorrelator_smul_bra {c : ℂ} {v w : MomentumEigenstate T K.pPrime}
    {u : MomentumEigenstate T K.p} (hw : w.val = c • v.val)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))
    (hs : Integrable (quarkLightConeProfile W ρ ψ A f K w u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K w u hs x =
      conj c * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simp only [regularQuarkCorrelator_def, quarkLightConeProfile_smul_bra W ρ ψ A f K c v u hw,
    momentumFractionFourier_smul]

/-- Rescaling the ket rescales the momentum-space correlator. -/
theorem regularQuarkCorrelator_smul_ket {c : ℂ} {v : MomentumEigenstate T K.pPrime}
    {u w : MomentumEigenstate T K.p} (hw : w.val = c • u.val)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u))
    (hs : Integrable (quarkLightConeProfile W ρ ψ A f K v w)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v w hs x =
      c * regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simp only [regularQuarkCorrelator_def, quarkLightConeProfile_smul_ket W ρ ψ A f K c v u hw,
    momentumFractionFourier_smul]

/-- A simultaneous gauge transformation preserves integrability of the profile. -/
theorem integrable_quarkLightConeProfile_gaugeLink_smul
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) (Ω : Lorentz.Vector → G) :
    Integrable (quarkLightConeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u) := by
  convert h using 1
  funext s
  exact quarkLightConeProfile_gaugeLink_smul W ρ ψ A f K v u Ω s

/-- Simultaneous gauge transformation of the link and fields preserves the correlator. -/
@[simp]
theorem regularQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ) :
    regularQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f K v u (integrable_quarkLightConeProfile_gaugeLink_smul W ρ ψ A f K v u h Ω) x =
      regularQuarkCorrelator W ρ ψ A f K v u h x := by
  simp only [regularQuarkCorrelator_eq_integral, quarkLightConeProfile_gaugeLink_smul]

/-- The exchanged profile with adjoint spin insertion is integrable. -/
theorem integrable_quarkLightConeProfile_swap
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K v u)) :
    Integrable (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) (v.cast (by simp))) :=
  h.of_eq_conj_neg (quarkLightConeProfile_swap W ρ ψ A f K v u)

/-- Exchanging the incoming and outgoing momenta and states and taking the spin adjoint
conjugates the correlator at the same momentum fraction. -/
theorem regularQuarkCorrelator_swap (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (chiralAdjoint A) f K.swap (u.cast (by simp)) (v.cast (by simp))
        (integrable_quarkLightConeProfile_swap W ρ ψ A f K v u h) x =
      conj (regularQuarkCorrelator W ρ ψ A f K v u h x) :=
  momentumFractionFourier_eq_conj_of_eq_conj_neg (quarkLightConeProfile_swap W ρ ψ A f K v u) x

section Forward

variable (w : MomentumEigenstate T K.p) (hp : K.p = K.pPrime)

/-- In a forward matrix element, taking the spin adjoint and exchanging the two states, which may
differ in their spin, conjugates and reflects the profile. -/
theorem quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime (s : ℝ) :
    quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K (u.cast hp) w s =
      conj (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u (-s)) := by
  rw [← quarkLightConeProfile_swap]
  simp only [quarkLightConeProfile_def, K.normalizedLightConeDirection_swap,
    MomentumEigenstate.val_cast]

/-- In a forward matrix element the profile with the adjoint spin insertion and exchanged states is
integrable. -/
theorem integrable_quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u)) :
    Integrable (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K (u.cast hp) w) :=
  h.of_eq_conj_neg (quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime W ρ ψ A f K u w hp)

/-- In a forward matrix element, taking the spin adjoint and exchanging the two states conjugates
the correlator. -/
theorem regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (chiralAdjoint A) f K (u.cast hp) w
        (integrable_quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime W ρ ψ A f K u w hp h) x =
      conj (regularQuarkCorrelator W ρ ψ A f K (w.cast hp) u h x) :=
  momentumFractionFourier_eq_conj_of_eq_conj_neg
    (quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime W ρ ψ A f K u w hp) x

/-- In a forward matrix element, taking the spin adjoint and exchanging the two states conjugates
the tempered correlator paired with the conjugated test function. -/
theorem quarkCorrelator_chiralAdjoint_of_p_eq_pPrime {D Ds : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K (w.cast hp) u))
    (hDs : IsRepresentedBy Ds (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K (u.cast hp) w))
    (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ (chiralAdjoint A) f K (u.cast hp) w Ds hDs φ =
      conj (quarkCorrelator W ρ ψ A f K (w.cast hp) u D hD
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap)) := by
  have hDs' : IsRepresentedBy Ds (quarkLightConeProfile W ρ ψ (chiralAdjoint A) f K.swap
      (u.cast (by simp)) ((w.cast hp).cast (by simp))) := by
    simpa only [TemperedDistribution.isRepresentedBy_iff, quarkLightConeProfile_swap,
      quarkLightConeProfile_chiralAdjoint_of_p_eq_pPrime] using hDs
  rw [← quarkCorrelator_swap W ρ ψ A f K (w.cast hp) u hD hDs', quarkCorrelator_def,
    quarkCorrelator_def]

/-- In a forward matrix element between a state and itself, a self-adjoint spin insertion has a
real correlator. -/
theorem ofReal_re_regularQuarkCorrelator_of_p_eq_pPrime (hA : chiralAdjoint A = A)
    (h : Integrable (quarkLightConeProfile W ρ ψ A f K (u.cast hp) u)) (x : ℝ) :
    ((regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u h x).re : ℂ) =
      regularQuarkCorrelator W ρ ψ A f K (u.cast hp) u h x := by
  rw [← Complex.conj_eq_iff_re, ← regularQuarkCorrelator_chiralAdjoint_of_p_eq_pPrime]
  simp only [hA]

end Forward

/-- The light-cone profile is the link-free pairing of the fields in light-cone gauge. -/
theorem quarkLightConeProfile_of_isAxialGauge (hW : W.IsAxialGauge K.n) (s : ℝ) :
    quarkLightConeProfile W ρ ψ A f K v u s =
      ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
        QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
          (chiralBasis.coord i)⟫_ℂ := by
  rw [quarkLightConeProfile_def, quarkBilocal_of_link_eq_one W ρ ψ A f
    (hW.apply_eq_one_of_sub_eq_smul (t := s * ⟪K.n, K.avgMomentum⟫ₘ⁻¹) ?_)]
  rw [K.normalizedLightConeDirection_def, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- In light-cone gauge, the link drops out of the tempered correlator's pairing. -/
theorem quarkCorrelator_apply_of_isAxialGauge (hW : W.IsAxialGauge K.n) {D : 𝓢'(ℝ, ℂ)}
    (hD : IsRepresentedBy D (quarkLightConeProfile W ρ ψ A f K v u)) (φ : 𝓢(ℝ, ℂ)) :
    quarkCorrelator W ρ ψ A f K v u D hD φ =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s,
        (∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) * φ x) *
          ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
            QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
              (chiralBasis.coord i)⟫_ℂ := by
  simp only [quarkCorrelator_apply, quarkLightConeProfile_of_isAxialGauge W ρ ψ A f K v u hW]

/-- In light-cone gauge, the link drops out of the regular correlator's Fourier integrand. -/
theorem regularQuarkCorrelator_eq_integral_of_isAxialGauge (hW : W.IsAxialGauge K.n) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ A f K v u h x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, Complex.exp (↑(x * s) * Complex.I) *
        ∑ i, ⟪ψ f (-(s / 2) • K.normalizedLightConeDirection) v.val (chiralBasis.coord i),
          QuarkSpinor.endLift A (ψ f ((s / 2) • K.normalizedLightConeDirection) u.val)
            (chiralBasis.coord i)⟫_ℂ := by
  simp only [regularQuarkCorrelator_eq_integral,
    quarkLightConeProfile_of_isAxialGauge W ρ ψ A f K v u hW]

/-- The vector correlator in the original light-cone coordinate `z^-` along `n`.
The change of variables `s = (n · P) z^-` cancels the inverse momentum in `n̂` against the
Jacobian of the integral. -/
theorem regularQuarkCorrelator_vector_eq_integral
    (hV : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K v u hV x =
      (4 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ,
        Complex.exp (↑(x * ⟪K.n, K.avgMomentum⟫ₘ * z) * Complex.I) *
          quarkBilocal W ρ ψ (vectorSpinInsertion K.n) f (-(z / 2) • K.n) ((z / 2) • K.n)
            v.val u.val := by
  set pPlus := ⟪K.n, K.avgMomentum⟫ₘ with hpPlus
  have hp : 0 < pPlus := K.minkowskiProduct_n_avgMomentum_pos
  rw [regularQuarkCorrelator_eq_integral]
  simp only [quarkLightConeProfile_def]
  congr 1
  have hpℂ : (pPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hj (g : ℝ → ℂ) : (∫ s, g s) = (pPlus : ℂ) * ∫ z, g (pPlus * z) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp)]
    simp only [Complex.real_smul, Complex.ofReal_inv]
    field_simp
  rw [hj, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hz : pPlus * z / 2 * pPlus⁻¹ = z / 2 := by
    field_simp [hp.ne']
  simp only [K.normalizedLightConeDirection_def, ← hpPlus, vectorSpinInsertion_smul,
    Complex.ofReal_inv, smul_smul, neg_mul, hz, quarkBilocal_smul_spin, mul_assoc]
  field_simp

/-- Exchanging the hadron momenta and states conjugates the vector correlator. -/
theorem regularQuarkCorrelator_vector_swap
    (hV : Integrable (quarkLightConeProfile W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K v u)) (x : ℝ) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.swap.normalizedLightConeDirection) f K.swap
        (u.cast (by simp)) (v.cast (by simp))
        (by
          simpa only [K.normalizedLightConeDirection_swap, chiralAdjoint_vectorSpinInsertion]
          using integrable_quarkLightConeProfile_swap W ρ ψ
            (vectorSpinInsertion K.normalizedLightConeDirection) f K v u hV) x =
      conj (regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
        f K v u hV x) := by
  simpa only [K.normalizedLightConeDirection_swap, chiralAdjoint_vectorSpinInsertion] using
    regularQuarkCorrelator_swap W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K v u hV x

section Covariance

variable
    (spin : OffForwardKinematics 3 M → Module.End ℂ Dirac)
    (outgoing incoming : (p : Lorentz.Vector) → MomentumEigenstate T p)
    (hcov : ∀ (K₁ K₂ : OffForwardKinematics 3 M)
      (e : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
        (minkowskiQuadraticForm (d := 3))),
      e K₁.p = K₂.p → e K₁.pPrime = K₂.pPrime →
      e K₁.normalizedLightConeDirection = K₂.normalizedLightConeDirection →
      ∃ (U : H ≃ₗ[ℂ] H) (S : Dirac ≃ₗ[ℂ] Dirac),
        (∀ a b, W (e a) (e b) = W a b) ∧
        (∀ z w, ψ f (e z) (U w) = QuarkSpinor.endLift S.toLinearMap (ψ f z w)) ∧
        U (outgoing K₁.pPrime).val = (outgoing K₂.pPrime).val ∧
        U (incoming K₁.p).val = (incoming K₂.p).val ∧
        spin K₁ = chiralAdjoint S.toLinearMap * (spin K₂ * S.toLinearMap))

include hcov

/-- At fixed mass and scale, covariantly transported fields, link, external states and spin
insertion give the same light-cone profile at equal skewness and momentum transfer. The
spin insertion transforms by inverse congruence with the Dirac spin transformation. -/
theorem quarkLightConeProfile_factorsThrough_skewness_tMom :
    Function.FactorsThrough
      (fun L => quarkLightConeProfile W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p))
      (fun L : OffForwardKinematics 3 M => (L.skewness, L.tMom)) := by
  intro K₁ K₂ h
  obtain ⟨e, hp, hp', hn⟩ :=
    OffForwardKinematics.exists_isometryEquiv_of_skewness_eq_of_tMom_eq
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨U, S, hlink, hfield, hv, hu, hspin⟩ := hcov K₁ K₂ e hp hp' hn
  funext s
  simp only [quarkLightConeProfile_def]
  rw [← hn, ← map_smul, ← map_smul, ← hv, ← hu, hspin]
  rw [← quarkBilocal_endLift, quarkBilocal_def, quarkBilocal_def, hlink]
  exact quarkBilocalOfLink_congr_fields _ _ _ f _
    (fun i => by simp only [hfield, LinearMap.comp_apply])
    (fun i => by simp only [hfield, LinearMap.comp_apply])

/-- The tempered scalar correlator in a covariantly transported channel depends on skewness
and momentum transfer at fixed mass and scale. -/
theorem quarkCorrelator_factorsThrough_skewness_tMom
    (D : OffForwardKinematics 3 M → 𝓢'(ℝ, ℂ))
    (hD : ∀ L, IsRepresentedBy (D L) (quarkLightConeProfile W ρ ψ (spin L) f L
      (outgoing L.pPrime) (incoming L.p))) :
    Function.FactorsThrough
      (fun L => quarkCorrelator W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p) (D L) (hD L))
      (fun L : OffForwardKinematics 3 M => (L.skewness, L.tMom)) := by
  intro L L' hEq
  have hProfile := quarkLightConeProfile_factorsThrough_skewness_tMom W ρ ψ f
    spin outgoing incoming hcov hEq
  ext φ
  simp only [quarkCorrelator_apply, hProfile]

/-- The ordinary scalar correlator in a covariantly transported channel depends on skewness
and momentum transfer at fixed momentum fraction, mass and scale. -/
theorem regularQuarkCorrelator_factorsThrough_skewness_tMom
    (hInt : ∀ L : OffForwardKinematics 3 M,
      Integrable (quarkLightConeProfile W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p))) (x : ℝ) :
    Function.FactorsThrough
      (fun L => regularQuarkCorrelator W ρ ψ (spin L) f L
        (outgoing L.pPrime) (incoming L.p) (hInt L) x)
      (fun K₀ : OffForwardKinematics 3 M => (K₀.skewness, K₀.tMom)) := by
  intro L L' hEq
  have hProfile := quarkLightConeProfile_factorsThrough_skewness_tMom W ρ ψ f
    spin outgoing incoming hcov hEq
  simp only [regularQuarkCorrelator_def, hProfile]

end Covariance

end EpsilonEridani.Particles.Parton.GPD

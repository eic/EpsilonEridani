/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import EpsilonEridani.Relativity.PauliMatrices.VectorMatrixOp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The one-body NRQCD bilinears

The heavy-quark and heavy-antiquark fields have two spin components. The colour and spacetime
operators act in a complex algebra `A`, for instance `Module.End ℂ V` for a common invariant
space `V` of colour-valued test fields. Thus each one-body operator is a two-by-two matrix with
entries in `A`. Products of entries are ordered compositions of covariant differential operators.
In the convention `D_t = ∂_t + igφ`, `D_j = ∂_j - igA_j`, the electric and magnetic insertions
are `gE_j = -i[D_t,D_j]` and `gB_j = i[D_{j+1},D_{j+2}]` with cyclic spatial indices.

The kinetic terms are spin-independent powers of the covariant Laplacian. The Darwin and
spin-orbit terms use the chromoelectric insertion, and the magnetic term uses the chromomagnetic
insertion. The magnetic and spin-orbit terms involve the spatial Pauli matrices of Physlib.
The Pauli identity relates the square of the contracted covariant derivative to the kinetic and
magnetic terms. A matrix of differential operators acts on the two-component field via
Mathlib's `endVecAlgEquivMatrixEnd`. Contracting the
result against the conjugate field at a point gives the bilinear density. The Wilson coefficients
are independent multipliers of the operators, with their values to be fixed by matching.
The field `ψ` annihilates a quark, and `χ` creates an antiquark. Both fields transform in the
fundamental colour representation, as in Brambilla et al., Section II.A, and use the same
covariant derivatives.
The spatial kinetic, relativistic kinetic and magnetic terms have the opposite sign from the
quark terms.

The grading records the declared Coulombic velocity order of each term relative to the mass term,
and the explicit inverse mass power, as two separate coordinates. These are formal power-counting
labels, not estimates of arbitrary elements of `A`. The bilinears are the number-conserving
one-body terms; this module does not classify operators modulo equations of motion or field
redefinitions, or construct the four-fermion sector.

## References

* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, equations (2.4), (2.5) and Table I.
* N. Brambilla, A. Pineda, J. Soto and A. Vairo, *Effective-field theories for heavy quarkonium*,
  Rev. Mod. Phys. 77 (2005) 1423, Section II.A.
-/

public section

noncomputable section

open Matrix Complex

namespace EpsilonEridani.QFT.Quarkonium

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The coupling-weighted chromoelectric field, given by covariant derivative commutators. -/
def chromoelectric (Dt : A) (D : Fin 3 → A) (j : Fin 3) : A :=
  -I • ⁅Dt, D j⁆

/-- The coupling-weighted chromomagnetic field in cyclic spatial coordinates. -/
def chromomagnetic (D : Fin 3 → A) (j : Fin 3) : A :=
  I • ⁅D (j + 1), D (j + 2)⁆

-- Keep the component equations explicit so simp can use the algebra-map covariance rules.
theorem chromoelectric_apply (Dt : A) (D : Fin 3 → A) (j : Fin 3) :
    chromoelectric Dt D j = -I • ⁅Dt, D j⁆ := (rfl)

theorem chromomagnetic_apply (D : Fin 3 → A) (j : Fin 3) :
    chromomagnetic D j = I • ⁅D (j + 1), D (j + 2)⁆ := (rfl)

/-- Applying a complex algebra homomorphism to a chromoelectric component is equivalent to
mapping the covariant derivatives before forming the component. -/
@[simp]
theorem map_chromoelectric {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B]
    (f : F) (Dt : A) (D : Fin 3 → A) (j : Fin 3) :
    f (chromoelectric Dt D j) = chromoelectric (f Dt) (fun k => f (D k)) j := by
  simp [chromoelectric, Ring.lie_def]

/-- Applying a complex algebra homomorphism to a chromomagnetic component is equivalent to
mapping the spatial covariant derivatives before forming the component. -/
@[simp]
theorem map_chromomagnetic {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B]
    (f : F) (D : Fin 3 → A) (j : Fin 3) :
    f (chromomagnetic D j) = chromomagnetic (fun k => f (D k)) j := by
  simp [chromomagnetic, Ring.lie_def]

/-- The six number-conserving one-body terms retained through velocity order four. -/
inductive BilinearTerm
  | timeDeriv
  | kinetic
  | relativisticKinetic
  | magnetic
  | darwin
  | spinOrbit
  deriving DecidableEq, Fintype

namespace BilinearTerm

/-- The Coulombic velocity order and explicit inverse-mass order of each one-body term.
The velocity order is relative to the heavy-quark mass term. -/
@[simp]
def degree : BilinearTerm → ℕ × ℕ
  | timeDeriv => (2, 0)
  | kinetic => (2, 1)
  | relativisticKinetic => (4, 3)
  | magnetic => (4, 1)
  | darwin => (4, 2)
  | spinOrbit => (4, 2)

/-- The induced power counting on words in the one-body bilinear labels. -/
def powerCounting : PowerCounting BilinearTerm :=
  PowerCounting.ofFinite degree (by intro b; cases b <;> simp [totalDegree_apply])

@[simp]
theorem powerCounting_deg (b : BilinearTerm) : powerCounting.deg b = degree b := by
  simp [powerCounting]

/-- The terms of leading velocity order are exactly the time derivative and spatial kinetic term. -/
theorem degree_fst_le_two_iff (b : BilinearTerm) :
    (degree b).1 ≤ 2 ↔ b = timeDeriv ∨ b = kinetic := by
  cases b <;> simp

/-- The explicit total-degree-four truncation of the free words in the one-body labels. -/
theorem powerCounting_truncation_four :
    (powerCounting.truncation 4 : Set (FreeMonoid BilinearTerm)) =
    {1, FreeMonoid.of timeDeriv, FreeMonoid.of kinetic, (FreeMonoid.of timeDeriv) ^ 2} := by
  classical
  ext o
  rw [Finset.mem_coe, PowerCounting.mem_truncation]
  constructor
  · intro h
    have hlen : o.toList.length ≤ 2 := by
      have hsum := mul_length_le_totalDegree_compositeDeg powerCounting.deg (k := 2)
        (by intro b; cases b <;> simp [totalDegree_apply]) o
      omega
    obtain ⟨l⟩ := o
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => cases b <;> simp_all [compositeDeg_def, totalDegree_apply, FreeMonoid.ext_iff]
      | cons c l =>
        have : l = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at hlen
          omega
        subst l
        cases b <;> cases c <;>
          simp_all [compositeDeg_def, totalDegree_apply, pow_two, FreeMonoid.ext_iff]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [totalDegree_apply]

/-- The one-body operator acting on the quark field. The positive mass `m` occurs with the
normalisation of the dimensionless matching coefficients. -/
def operator (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    BilinearTerm → Matrix (Fin 2) (Fin 2) A
  | timeDeriv => Matrix.scalar _ (I • Dt)
  | kinetic => ((1 / (2 * (m.val : ℂ))) : ℂ) • Matrix.scalar _ (∑ j, D j ^ 2)
  | relativisticKinetic => ((1 / (8 * (m.val : ℂ) ^ 3)) : ℂ) •
      Matrix.scalar _ ((∑ j, D j ^ 2) ^ 2)
  | magnetic => ((1 / (2 * (m.val : ℂ))) : ℂ) • vectorMatrixOp (chromomagnetic D)
  | darwin => ((1 / (8 * (m.val : ℂ) ^ 2)) : ℂ) • Matrix.scalar _
      (∑ j, ⁅D j, chromoelectric Dt D j⁆)
  | spinOrbit => (I / (8 * (m.val : ℂ) ^ 2)) • vectorMatrixOp (fun j =>
      D (j + 1) * chromoelectric Dt D (j + 2) +
      chromoelectric Dt D (j + 2) * D (j + 1) -
      D (j + 2) * chromoelectric Dt D (j + 1) -
      chromoelectric Dt D (j + 1) * D (j + 2))

-- These equations simplify concrete labels without unfolding the match on an arbitrary label.
@[simp]
theorem operator_timeDeriv (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D timeDeriv = Matrix.scalar _ (I • Dt) := (rfl)

@[simp]
theorem operator_kinetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D kinetic =
      (1 / (2 * (m.val : ℂ))) • Matrix.scalar _ (∑ j, D j ^ 2) := (rfl)

@[simp]
theorem operator_relativisticKinetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D relativisticKinetic =
      (1 / (8 * (m.val : ℂ) ^ 3)) • Matrix.scalar _ ((∑ j, D j ^ 2) ^ 2) := (rfl)

/-- The spatial kinetic square is the quark relativistic kinetic operator times twice the mass. -/
@[simp↓]
theorem operator_kinetic_sq (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    (operator m Dt D kinetic) ^ 2 = (2 * (m.val : ℂ)) •
      operator m Dt D relativisticKinetic := by
  simp only [operator_kinetic, operator_relativisticKinetic, smul_pow, smul_smul]
  have hpow : (Matrix.scalar (Fin 2) (∑ j, D j ^ 2)) ^ 2 =
      Matrix.scalar (Fin 2) ((∑ j, D j ^ 2) ^ 2) := by
    simpa only [Matrix.scalarAlgHom_apply] using
      (map_pow (Matrix.scalarAlgHom (Fin 2) ℂ) (∑ j, D j ^ 2) 2).symm
  rw [hpow]
  congr 1
  have hm : (m.val : ℂ) ≠ 0 := by exact_mod_cast m.property.ne'
  field_simp
  ring

/-- The temporal kinetic operator is self-adjoint when the time derivative is skew-adjoint. -/
theorem isSelfAdjoint_operator_timeDeriv [StarRing A] [StarModule ℂ A]
    (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) (hDt : star Dt = -Dt) :
    IsSelfAdjoint (operator m Dt D timeDeriv) := by
  rw [operator_timeDeriv, Matrix.scalar_apply]
  refine (Matrix.isHermitian_diagonal_iff.mpr fun _ => ?_).isSelfAdjoint
  simp [IsSelfAdjoint, star_smul, hDt]

/-- The spatial kinetic operator is self-adjoint when each spatial derivative is skew-adjoint. -/
theorem isSelfAdjoint_operator_kinetic [StarRing A] [StarModule ℂ A]
    (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) (hD : ∀ j, star (D j) = -D j) :
    IsSelfAdjoint (operator m Dt D kinetic) := by
  rw [operator_kinetic, Matrix.scalar_apply]
  apply IsSelfAdjoint.smul
  · simp [IsSelfAdjoint]
  · refine (Matrix.isHermitian_diagonal_iff.mpr fun _ => ?_).isSelfAdjoint
    simp only [isSelfAdjoint_iff, star_sum, star_pow, hD, neg_sq]

@[simp]
theorem operator_magnetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D magnetic =
      (1 / (2 * (m.val : ℂ))) • vectorMatrixOp (chromomagnetic D) := (rfl)

@[simp]
theorem operator_darwin (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D darwin =
      (1 / (8 * (m.val : ℂ) ^ 2)) • Matrix.scalar _
        (∑ j, ⁅D j, chromoelectric Dt D j⁆) := (rfl)

@[simp]
theorem operator_spinOrbit (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D spinOrbit = (I / (8 * (m.val : ℂ) ^ 2)) • vectorMatrixOp (fun j =>
      D (j + 1) * chromoelectric Dt D (j + 2) +
      chromoelectric Dt D (j + 2) * D (j + 1) -
      D (j + 2) * chromoelectric Dt D (j + 1) -
      chromoelectric Dt D (j + 1) * D (j + 2)) := (rfl)

/-- The corresponding operator for a field that creates an antiquark. -/
def antiquarkOperator (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) (b : BilinearTerm) :
    Matrix (Fin 2) (Fin 2) A :=
  match b with
  | kinetic | relativisticKinetic | magnetic => -operator m Dt D b
  | timeDeriv | darwin | spinOrbit => operator m Dt D b

@[simp]
theorem antiquarkOperator_timeDeriv (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    antiquarkOperator m Dt D timeDeriv = operator m Dt D timeDeriv := (rfl)

@[simp]
theorem antiquarkOperator_kinetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    antiquarkOperator m Dt D kinetic = -operator m Dt D kinetic := (rfl)

@[simp]
theorem antiquarkOperator_relativisticKinetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    antiquarkOperator m Dt D relativisticKinetic = -operator m Dt D relativisticKinetic := (rfl)

/-- The antiquark spatial kinetic square is the antiquark relativistic kinetic operator
times minus twice the mass. -/
@[simp↓]
theorem antiquarkOperator_kinetic_sq (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    (antiquarkOperator m Dt D kinetic) ^ 2 = -(2 * (m.val : ℂ)) •
      antiquarkOperator m Dt D relativisticKinetic := by
  simpa only [antiquarkOperator_kinetic, antiquarkOperator_relativisticKinetic,
    neg_sq, smul_neg, neg_smul, neg_neg] using operator_kinetic_sq m Dt D

@[simp]
theorem antiquarkOperator_magnetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    antiquarkOperator m Dt D magnetic = -operator m Dt D magnetic := (rfl)

@[simp]
theorem antiquarkOperator_darwin (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    antiquarkOperator m Dt D darwin = operator m Dt D darwin := (rfl)

@[simp]
theorem antiquarkOperator_spinOrbit (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    antiquarkOperator m Dt D spinOrbit = operator m Dt D spinOrbit := (rfl)

/-- Every term is covariant under maps of the differential-operator algebra. In particular a
change of gauge that conjugates the covariant derivatives conjugates the resulting operator
entries by the same transformation. -/
@[simp]
theorem operator_map {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B]
    (f : F) (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) (b : BilinearTerm) :
    (operator m Dt D b).map f = operator m (f Dt) (fun j => f (D j)) b := by
  cases b <;> simp [operator, Matrix.map_smul f _ (map_smul f _),
    Matrix.diagonal_map (map_zero f), Ring.lie_def, -map_sum, map_sum f]

/-- The same covariance law holds for the antiquark operators. -/
@[simp]
theorem antiquarkOperator_map {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B]
    (f : F) (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) (b : BilinearTerm) :
    (antiquarkOperator m Dt D b).map f =
      antiquarkOperator m (f Dt) (fun j => f (D j)) b := by
  cases b <;> simp only [antiquarkOperator, Matrix.map_neg f (map_neg f), operator_map]

/-- The sum of the quark spatial kinetic and magnetic terms has the Pauli-square form. -/
theorem operator_kinetic_add_operator_magnetic (m : {x : ℝ // 0 < x}) (Dt : A) (D : Fin 3 → A) :
    operator m Dt D kinetic + operator m Dt D magnetic =
      (1 / (2 * (m.val : ℂ))) • vectorMatrixOp D ^ 2 := by
  simp only [vectorMatrixOp_sq, operator_kinetic, operator_magnetic, smul_add]
  unfold chromomagnetic
  rfl

end BilinearTerm

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Local quark or antiquark bilinear `ψ† Kψ`, with `K` a matrix of differential operators
on the two spin components and `ev` evaluation of the colour-valued test fields at a point.
The evaluation can also be the inclusion into a space with an integrated inner product.
For a fixed field `ψ` the density is complex-linear in `K`. -/
def bilinearDensity (ev : V →ₗ[ℂ] W) (ψ : Fin 2 → V) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ V) →ₗ[ℂ] ℂ :=
  innerₛₗ ℂ (WithLp.toLp 2 (ev ∘ ψ)) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (Fin 2 → W)).symm.toLinearMap ∘ₗ
    ev.compLeft (Fin 2) ∘ₗ LinearMap.applyₗ (R := ℂ) ψ ∘ₗ
    (endVecAlgEquivMatrixEnd (Fin 2) ℂ ℂ V).symm.toLinearMap

/-- The bilinear density is the spin sum of the colour inner products with the action of
all the operator entries. -/
@[simp]
theorem bilinearDensity_apply (ev : V →ₗ[ℂ] W) (ψ : Fin 2 → V)
    (K : Matrix (Fin 2) (Fin 2) (Module.End ℂ V)) :
    bilinearDensity ev ψ K = ∑ a, inner ℂ (ev (ψ a)) (ev (∑ b, K a b (ψ b))) := by
  simp [bilinearDensity, PiLp.inner_apply]

/-- A bilinear is invariant under a simultaneous field and operator transformation when the
operators intertwine the field transformation and its point evaluation preserves inner products.
For a gauge transformation, the latter condition expresses unitarity at the evaluation point. -/
theorem bilinearDensity_eq_of_intertwines {V' W' : Type*} [AddCommGroup V'] [Module ℂ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (ev : V →ₗ[ℂ] W) (ev' : V' →ₗ[ℂ] W') (U : V →ₗ[ℂ] V')
    (K : Matrix (Fin 2) (Fin 2) (Module.End ℂ V))
    (K' : Matrix (Fin 2) (Fin 2) (Module.End ℂ V'))
    (hK : ∀ a b x, K' a b (U x) = U (K a b x))
    (hU : ∀ x y, inner ℂ (ev' (U x)) (ev' (U y)) = inner ℂ (ev x) (ev y))
    (ψ : Fin 2 → V) :
    bilinearDensity ev' (fun a => U (ψ a)) K' = bilinearDensity ev ψ K := by
  simp only [bilinearDensity_apply, hK, ← map_sum, hU]

/-- The one-body quark and antiquark contribution to the NRQCD Lagrangian through relative
velocity order four, at the evaluation point, with positive heavy-quark mass `m` and a common
coefficient assignment `c` for both fields. In the usual kinetic normalisation
`c timeDeriv = c kinetic = 1`, and the four remaining values are the Wilson coefficients at the
chosen coupling order and matching scale. -/
def bilinearLagrangian (ev : V →ₗ[ℂ] W) (m : {x : ℝ // 0 < x}) (Dt : Module.End ℂ V)
    (D : Fin 3 → Module.End ℂ V) (c : BilinearTerm → ℝ) (ψ χ : Fin 2 → V) : ℂ :=
  ∑ b, (c b : ℂ) * (bilinearDensity ev ψ (BilinearTerm.operator m Dt D b) +
    bilinearDensity ev χ (BilinearTerm.antiquarkOperator m Dt D b))

/-- The bilinear Lagrangian in terms of its quark and antiquark densities. -/
theorem bilinearLagrangian_def (ev : V →ₗ[ℂ] W) (m : {x : ℝ // 0 < x})
    (Dt : Module.End ℂ V) (D : Fin 3 → Module.End ℂ V)
    (c : BilinearTerm → ℝ) (ψ χ : Fin 2 → V) :
    bilinearLagrangian ev m Dt D c ψ χ =
      ∑ b, (c b : ℂ) * (bilinearDensity ev ψ (BilinearTerm.operator m Dt D b) +
        bilinearDensity ev χ (BilinearTerm.antiquarkOperator m Dt D b)) := (rfl)

/-- Covariance of the bilinear Lagrangian. Conjugate the covariant derivatives by a linear
field equivalence `U` and transform both fields by `U`. If the equivalence preserves the colour
inner product at evaluation, the Lagrangian is invariant. -/
theorem bilinearLagrangian_conjAlgEquiv {V' W' : Type*} [AddCommGroup V'] [Module ℂ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (ev : V →ₗ[ℂ] W) (ev' : V' →ₗ[ℂ] W') (U : V ≃ₗ[ℂ] V')
    (hU : ∀ x y, inner ℂ (ev' (U x)) (ev' (U y)) = inner ℂ (ev x) (ev y))
    (m : {x : ℝ // 0 < x}) (Dt : Module.End ℂ V) (D : Fin 3 → Module.End ℂ V)
    (c : BilinearTerm → ℝ) (ψ χ : Fin 2 → V) :
    bilinearLagrangian ev' m (U.conjAlgEquiv ℂ Dt) (fun j => U.conjAlgEquiv ℂ (D j))
      c (fun a => U (ψ a)) (fun a => U (χ a)) = bilinearLagrangian ev m Dt D c ψ χ := by
  rw [bilinearLagrangian_def, bilinearLagrangian_def]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hq := BilinearTerm.operator_map (U.conjAlgEquiv ℂ) m Dt D b
  have ha := BilinearTerm.antiquarkOperator_map (U.conjAlgEquiv ℂ) m Dt D b
  rw [← hq, ← ha]
  congr 1
  congr 1 <;>
    apply bilinearDensity_eq_of_intertwines ev ev' U.toLinearMap _ _ _ hU <;> simp

end EpsilonEridani.QFT.Quarkonium

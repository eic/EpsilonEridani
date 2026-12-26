/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Multilinear.Basis
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.InvariantTensor

/-!
# Orthogonally invariant four-linear forms on the Euclidean plane

A complex-valued real four-linear form on the plane invariant under simultaneous linear
isometries is a unique linear combination of the three metric pairings. Evaluating it on
the mixed-axis tuples `0011`, `0101` and `0110` recovers the coefficients.

Completeness uses TauCeti's four-slot case of Brauer's orthogonal invariant theorem,
`TauCeti.invariants_eq_span_matchingTensor_two`.
-/

public section

noncomputable section

namespace EpsilonEridani

open scoped InnerProductSpace

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The three metric pairings of four vectors in the Euclidean plane. The coefficients
multiply the `01|23`, `02|13` and `03|12` pairings in that order. -/
def planePairingTensor : (Fin 3 → ℂ) →ₗ[ℂ]
    ((Fin 4 → EuclideanSpace ℝ (Fin 2)) →ₘₗ[ℝ] ℂ) where
  toFun c :=
    { toFun := fun v =>
        (⟪v 0, v 1⟫_ℝ * ⟪v 2, v 3⟫_ℝ) • c 0 +
        (⟪v 0, v 2⟫_ℝ * ⟪v 1, v 3⟫_ℝ) • c 1 +
        (⟪v 0, v 3⟫_ℝ * ⟪v 1, v 2⟫_ℝ) • c 2
      map_update_add' v i x y := by
        fin_cases i <;> simp only [Function.update_apply] <;> split_ifs <;> try omega
        all_goals
          simp only [inner_add_left, inner_add_right, Complex.real_smul, Complex.ofReal_mul,
            Complex.ofReal_add]
          ring
      map_update_smul' v i r x := by
        fin_cases i <;> simp only [Function.update_apply] <;> split_ifs <;> try omega
        all_goals
          simp only [real_inner_smul_left, real_inner_smul_right, RingHom.id_apply,
            Complex.real_smul, Complex.ofReal_mul]
          ring }
  map_add' c d := by
    ext v
    simp only [Pi.add_apply, add_apply, MultilinearMap.coe_mk, smul_add, Complex.real_smul]
    ring
  map_smul' z c := by
    ext v
    simp only [Pi.smul_apply, smul_apply, MultilinearMap.coe_mk, RingHom.id_apply,
      Complex.real_smul, smul_eq_mul]
    ring

/-- Evaluation of the three metric pairings on the four arguments. -/
@[simp]
theorem planePairingTensor_apply (c : Fin 3 → ℂ) (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    planePairingTensor c v =
      (⟪v 0, v 1⟫_ℝ * ⟪v 2, v 3⟫_ℝ) • c 0 +
      (⟪v 0, v 2⟫_ℝ * ⟪v 1, v 3⟫_ℝ) • c 1 +
      (⟪v 0, v 3⟫_ℝ * ⟪v 1, v 2⟫_ℝ) • c 2 := (rfl)

private def mixedAxes (i : Fin 3) : Fin 4 → Fin 2 :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]] i

/-- The coefficients of the three metric pairings are read from the `0011`, `0101` and
`0110` components in the standard orthonormal basis of the Euclidean plane. -/
def planePairingCoefficients :
    ((Fin 4 → EuclideanSpace ℝ (Fin 2)) →ₘₗ[ℝ] ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun T i := T (e ∘ mixedAxes i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The mixed-axis evaluations that recover the three coefficients. -/
@[simp]
theorem planePairingCoefficients_def (T : (Fin 4 → EuclideanSpace ℝ (Fin 2)) →ₘₗ[ℝ] ℂ) :
    planePairingCoefficients T =
      ![T ![e 0, e 0, e 1, e 1], T ![e 0, e 1, e 0, e 1], T ![e 0, e 1, e 1, e 0]] := by
  have he (a b c d : Fin 2) : e ∘ ![a, b, c, d] = ![e a, e b, e c, e d] := by
    funext j
    fin_cases j <;> rfl
  funext i
  fin_cases i
  · exact congrArg T (he 0 0 1 1)
  · exact congrArg T (he 0 1 0 1)
  · exact congrArg T (he 0 1 1 0)

/-- Reading the coefficients of a tensor assembled from the three pairings recovers
the original coefficients. -/
@[simp high] -- Simplify the composition before expanding the mixed-axis evaluations.
theorem planePairingCoefficients_planePairingTensor (c : Fin 3 → ℂ) :
    planePairingCoefficients (planePairingTensor c) = c := by
  have h₀₁ : ⟪e 0, e 1⟫_ℝ = 0 := (e).inner_eq_zero (by decide)
  have h₁₀ : ⟪e 1, e 0⟫_ℝ = 0 := (e).inner_eq_zero (by decide)
  funext i
  fin_cases i <;>
    simp only [planePairingCoefficients_def, planePairingTensor_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, h₀₁, h₁₀, OrthonormalBasis.inner_eq_one,
      mul_zero, one_mul, one_smul, zero_smul, add_zero, zero_add] <;> rfl

/-- Every metric pairing is invariant under a simultaneous linear isometry. -/
theorem planePairingTensor_comp_linearIsometryEquiv (c : Fin 3 → ℂ)
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    planePairingTensor c (R ∘ v) = planePairingTensor c v := by
  simp

open TauCeti
open scoped Matrix TensorProduct

/-- The basis components of an invariant real multilinear form give an invariant boundary tensor.
The transpose acts on the arguments because those components are evaluations of a form. -/
private theorem boundaryTensor_mem_invariants {n k : ℕ}
    (T : (Fin k ⊕ Fin k → EuclideanSpace ℝ (Fin n)) →ₘₗ[ℝ] ℝ)
    (hT : ∀ (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) v,
      T (R ∘ v) = T v) :
    (boundaryTensorBasis ℝ n k).equivFun.symm
        (fun w => T (EuclideanSpace.basisFun (Fin n) ℝ ∘ w)) ∈
      (Representation.piTensorProduct fun _ : Fin k ⊕ Fin k =>
        stdOrthogonalRep ℝ n).invariants := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B := boundaryTensorBasis ℝ n k
  rw [Representation.mem_invariants]
  intro g
  let A : Matrix (Fin n) (Fin n) ℝ := g
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv (Matrix.UnitaryGroup.transpose g)
  have hR (j : Fin n) : R (b j) = ∑ i, A j i • b i := by
    apply WithLp.ofLp_injective 2
    suffices A.row j = ∑ i, A j i • Pi.single i (1 : ℝ) by
      simpa [R, A, b, WithLp.ofLp_sum] using this
    funext l
    simp [Matrix.row, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  apply B.ext_elem
  intro w
  have hcoord (m) : B.repr (B.equivFun.symm (fun w => T (b ∘ w))) m = T (b ∘ m) :=
    congrFun (B.equivFun.apply_symm_apply _) m
  rw [hcoord, Representation.piTensorProduct_apply]
  simp_rw [stdOrthogonalRep_apply, Module.Basis.equivFun_symm_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hexpand : T (b ∘ w) = ∑ m : Fin k ⊕ Fin k → Fin n,
      (∏ s, A (w s) (m s)) * T (b ∘ m) := by
    calc
      T (b ∘ w) = T (R ∘ b ∘ w) := (hT R (b ∘ w)).symm
      _ = T (fun s => ∑ i, A (w s) i • b i) := congrArg T (funext fun s => hR (w s))
      _ = _ := by
        rw [T.map_sum]
        simp only [T.map_smul_univ, RingHom.id_apply, smul_eq_mul, Function.comp_def]
  rw [hexpand]
  apply Finset.sum_congr rfl
  intro m _
  rw [boundaryTensorBasis_apply, PiTensorProduct.map_tprod, repr_boundaryTensorBasis_tprod,
    mul_comm]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, A, b]

private abbrev boundarySlot : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private def pairingDiagram (i : Fin 3) : BrauerDiagram 2 :=
  ![capCup 0 1, permToBrauer 1, permToBrauer (Equiv.swap 0 1)] i

private theorem isConstantOnArcs_mixedAxes (i j : Fin 3) :
    (pairingDiagram i).IsConstantOnArcs (mixedAxes j ∘ boundarySlot) ↔ i = j := by
  rw [BrauerDiagram.isConstantOnArcs_def, Sum.forall, Fin.forall_fin_two, Fin.forall_fin_two]
  have hl₀ : boundarySlot (Sum.inl 0) = 0 := rfl
  have hl₁ : boundarySlot (Sum.inl 1) = 1 := rfl
  have hr₀ : boundarySlot (Sum.inr 0) = 2 := rfl
  have hr₁ : boundarySlot (Sum.inr 1) = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [pairingDiagram, mixedAxes, Equiv.Perm.one_def, hl₀, hl₁, hr₀, hr₁]

private theorem pairingDiagram_surjective : Function.Surjective pairingDiagram := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩).surjective
  · intro i j h
    exact (isConstantOnArcs_mixedAxes i j).mp
      (h ▸ (isConstantOnArcs_mixedAxes j j).mpr rfl)
  · rw [Fintype.card_fin]
    exact (card_perfectMatching (Fin 2 ⊕ Fin 2) (m := 2) (by decide)).symm

/-- An invariant boundary tensor with all three mixed-axis entries zero is zero. -/
private theorem boundaryTensor_eq_zero
    (x : ⨂[ℝ] _ : Fin 2 ⊕ Fin 2, Fin 2 → ℝ)
    (hx : x ∈ (Representation.piTensorProduct fun _ : Fin 2 ⊕ Fin 2 =>
      stdOrthogonalRep ℝ 2).invariants)
    (h : ∀ i, (boundaryTensorBasis ℝ 2 2).repr x (mixedAxes i ∘ boundarySlot) = 0) : x = 0 := by
  rw [invariants_eq_span_matchingTensor_two,
    ← pairingDiagram_surjective.range_comp (fun D => BrauerDiagram.matchingTensor ℝ 2 D)] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hc (i) : c i = 0 := by
    simpa [Function.comp_apply, isConstantOnArcs_mixedAxes, mul_ite, eq_comm] using h i
  simp [hc]

/-- The three mixed-axis evaluations separate invariant four-linear forms. -/
private theorem eq_zero_of_planePairingCoefficients_eq_zero
    (T : (Fin 4 → EuclideanSpace ℝ (Fin 2)) →ₘₗ[ℝ] ℂ)
    (hT : ∀ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) v,
      T (R ∘ v) = T v)
    (h : planePairingCoefficients T = 0) : T = 0 := by
  have hm (i : Fin 3) : T (e ∘ mixedAxes i) = 0 := congrFun h i
  have hcomponent (f : ℂ →ₗ[ℝ] ℝ) (w : Fin 4 → Fin 2) : f (T (e ∘ w)) = 0 := by
    let B := boundaryTensorBasis ℝ 2 2
    let S := (f.compMultilinearMap T).domDomCongr boundarySlot.symm
    have hS : ∀ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) v,
        S (R ∘ v) = S v := fun R v => congrArg f (hT R (v ∘ boundarySlot.symm))
    let x := B.equivFun.symm (fun l => S (e ∘ l))
    have hcoord (v : Fin 4 → Fin 2) :
        B.repr x (v ∘ boundarySlot) = f (T (e ∘ v)) := by
      rw [← Module.Basis.equivFun_apply]
      dsimp only [x]
      rw [LinearEquiv.apply_symm_apply]
      simp [S, Function.comp_def]
    have hx : x = 0 := boundaryTensor_eq_zero x (boundaryTensor_mem_invariants S hS) fun i => by
      rw [hcoord, hm, f.map_zero]
    rw [← hcoord, hx, B.repr.map_zero]
    rfl
  apply Module.Basis.ext_multilinear (fun _ => (e).toBasis)
  intro w
  exact Complex.ext (hcomponent Complex.reLm w) (hcomponent Complex.imLm w)

/-- A form invariant under simultaneous linear isometries is recovered by inserting
its mixed-axis coefficients into the three metric pairings. -/
theorem planePairingTensor_planePairingCoefficients
    (T : (Fin 4 → EuclideanSpace ℝ (Fin 2)) →ₘₗ[ℝ] ℂ)
    (hT : ∀ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) v,
      T (R ∘ v) = T v) :
    planePairingTensor (planePairingCoefficients T) = T := by
  apply sub_eq_zero.mp
  apply eq_zero_of_planePairingCoefficients_eq_zero
  · intro R v
    simp only [sub_apply, hT, planePairingTensor_comp_linearIsometryEquiv]
  · simp only [map_sub, planePairingCoefficients_planePairingTensor, sub_self]

/-- Orthogonal invariance characterizes the four-linear forms with a unique triple of
metric-pairing coefficients. -/
theorem existsUnique_eq_planePairingTensor_iff
    (T : (Fin 4 → EuclideanSpace ℝ (Fin 2)) →ₘₗ[ℝ] ℂ) :
    (∃! c, T = planePairingTensor c) ↔
      ∀ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) v,
        T (R ∘ v) = T v := by
  constructor
  · rintro ⟨c, rfl, _⟩
    exact planePairingTensor_comp_linearIsometryEquiv c
  · intro h
    refine ⟨planePairingCoefficients T, (planePairingTensor_planePairingCoefficients T h).symm,
      fun d hd => ?_⟩
    simpa only [planePairingCoefficients_planePairingTensor] using
      congrArg planePairingCoefficients hd.symm

end EpsilonEridani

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
import EpsilonEridani.Mathematics.RepresentationTheory.Orthogonal.InvariantMultilinearForm
import TauCeti.Combinatorics.Brauer.TwoStrands

/-!
# Orthogonally invariant four-linear forms on Euclidean space

In a finite-dimensional real inner-product space of dimension at least two, a complex-valued
four-linear form invariant under simultaneous linear isometries is a unique linear combination
of the three metric pairings. In Euclidean coordinates, the mixed-axis tuples `0011`, `0101`
and `0110` recover the coefficients.
-/

public section

noncomputable section

namespace EpsilonEridani

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three metric pairings of four vectors in a real inner-product space. The coefficients
multiply the `01|23`, `02|13` and `03|12` pairings in that order. -/
def pairingTensor : (Fin 3 → ℂ) →ₗ[ℂ] ((Fin 4 → E) →ₘₗ[ℝ] ℂ) where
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
theorem pairingTensor_apply (c : Fin 3 → ℂ) (v : Fin 4 → E) :
    pairingTensor c v =
      (⟪v 0, v 1⟫_ℝ * ⟪v 2, v 3⟫_ℝ) • c 0 +
      (⟪v 0, v 2⟫_ℝ * ⟪v 1, v 3⟫_ℝ) • c 1 +
      (⟪v 0, v 3⟫_ℝ * ⟪v 1, v 2⟫_ℝ) • c 2 := (rfl)

/-- Every metric pairing is invariant under a simultaneous linear isometry. -/
theorem pairingTensor_comp_linearIsometryEquiv (c : Fin 3 → ℂ)
    (R : E ≃ₗᵢ[ℝ] E) (v : Fin 4 → E) :
    pairingTensor c (R ∘ v) = pairingTensor c v := by
  simp

variable {n : ℕ}

local notation "e" => EuclideanSpace.basisFun (Fin (n + 2)) ℝ

private def mixedAxes (i : Fin 3) : Fin 4 → Fin (n + 2) :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]] i

/-- The `0011`, `0101` and `0110` mixed-axis evaluations in the standard orthonormal basis.
They recover the three metric-pairing coefficients for forms in the pairing span, including
forms invariant under simultaneous linear isometries. -/
def pairingCoefficients :
    ((Fin 4 → EuclideanSpace ℝ (Fin (n + 2))) →ₘₗ[ℝ] ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun T i := T (e ∘ mixedAxes i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The three mixed-axis evaluations of a four-linear form, written as a tuple.
For a form in the pairing span, including any invariant form, these are its pairing coefficients. -/
theorem pairingCoefficients_apply
    (T : (Fin 4 → EuclideanSpace ℝ (Fin (n + 2))) →ₘₗ[ℝ] ℂ) :
    pairingCoefficients T =
      ![T ![e 0, e 0, e 1, e 1], T ![e 0, e 1, e 0, e 1], T ![e 0, e 1, e 1, e 0]] := by
  have he (a b c d : Fin (n + 2)) : e ∘ ![a, b, c, d] = ![e a, e b, e c, e d] := by
    funext j
    fin_cases j <;> rfl
  funext i
  fin_cases i
  · exact congrArg T (he 0 0 1 1)
  · exact congrArg T (he 0 1 0 1)
  · exact congrArg T (he 0 1 1 0)

/-- Reading the coefficients of a tensor assembled from the three pairings recovers
the original coefficients. -/
@[simp]
theorem pairingCoefficients_pairingTensor (c : Fin 3 → ℂ) :
    pairingCoefficients (n := n) (pairingTensor c) = c := by
  have h₀₁ : ⟪e 0, e 1⟫_ℝ = 0 := (e).inner_eq_zero Fin.zero_ne_one'
  have h₁₀ : ⟪e 1, e 0⟫_ℝ = 0 := (e).inner_eq_zero Fin.zero_ne_one'.symm
  funext i
  fin_cases i <;>
    simp only [pairingCoefficients_apply, pairingTensor_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, h₀₁, h₁₀, OrthonormalBasis.inner_eq_one,
      mul_zero, one_mul, one_smul, zero_smul, add_zero, zero_add] <;> rfl

open TauCeti
open scoped Matrix TensorProduct

private abbrev boundarySlot : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private def pairingDiagram (i : Fin 3) : BrauerDiagram 2 :=
  ![capCup 0 1, permToBrauer 1, permToBrauer (Equiv.swap 0 1)] i

private theorem isConstantOnArcs_mixedAxes (i j : Fin 3) :
    (pairingDiagram i).IsConstantOnArcs (mixedAxes (n := n) j ∘ boundarySlot) ↔ i = j := by
  rw [BrauerDiagram.isConstantOnArcs_def, Sum.forall, Fin.forall_fin_two, Fin.forall_fin_two]
  have hl₀ : boundarySlot (Sum.inl 0) = 0 := rfl
  have hl₁ : boundarySlot (Sum.inl 1) = 1 := rfl
  have hr₀ : boundarySlot (Sum.inr 0) = 2 := rfl
  have hr₁ : boundarySlot (Sum.inr 1) = 3 := rfl
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one'
  fin_cases i <;> fin_cases j <;>
    simp [pairingDiagram, mixedAxes, Equiv.Perm.one_def, hl₀, hl₁, hr₀, hr₁, h01, Ne.symm h01]

private theorem pairingDiagram_surjective : Function.Surjective pairingDiagram := by
  intro D
  rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩

/-- An invariant boundary tensor with all three mixed-axis entries zero is zero. -/
private theorem boundaryTensor_eq_zero
    (x : ⨂[ℝ] _ : Fin 2 ⊕ Fin 2, Fin (n + 2) → ℝ)
    (hx : x ∈ (Representation.piTensorProduct fun _ : Fin 2 ⊕ Fin 2 =>
      stdOrthogonalRep ℝ (n + 2)).invariants)
    (h : ∀ i, (boundaryTensorBasis ℝ (n + 2) 2).repr x (mixedAxes i ∘ boundarySlot) = 0) :
    x = 0 := by
  -- The coordinate proof uses `TauCeti.invariants_eq_span_matchingTensor_two` for the span
  -- and `TauCeti.BrauerDiagram.repr_matchingTensor` for the matching-tensor coordinates.
  rw [invariants_eq_span_matchingTensor_two,
    ← pairingDiagram_surjective.range_comp (BrauerDiagram.matchingTensor ℝ (n + 2))] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hc (i) : c i = 0 := by
    simpa [Function.comp_apply, isConstantOnArcs_mixedAxes, mul_ite, eq_comm] using h i
  simp [hc]

/-- An invariant four-linear form vanishes exactly when its three mixed-axis evaluations do. -/
theorem pairingCoefficients_eq_zero_iff
    (T : (Fin 4 → EuclideanSpace ℝ (Fin (n + 2))) →ₘₗ[ℝ] ℂ)
    (hT : ∀ (R : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) v,
      T (R ∘ v) = T v) : pairingCoefficients T = 0 ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have hm (i : Fin 3) : T (e ∘ mixedAxes i) = 0 := congrFun h i
  have hcomponent (f : ℂ →ₗ[ℝ] ℝ) (w : Fin 4 → Fin (n + 2)) : f (T (e ∘ w)) = 0 := by
    let B := boundaryTensorBasis ℝ (n + 2) 2
    let S := (f.compMultilinearMap T).domDomCongr boundarySlot.symm
    have hS : ∀ (R : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) v,
        S (R ∘ v) = S v := fun R v => congrArg f (hT R (v ∘ boundarySlot.symm))
    let x := B.equivFun.symm (fun l => S (e ∘ l))
    have hcoord (v : Fin 4 → Fin (n + 2)) :
        B.repr x (v ∘ boundarySlot) = f (T (e ∘ v)) := by
      rw [← Module.Basis.equivFun_apply]
      dsimp only [x]
      rw [LinearEquiv.apply_symm_apply]
      simp [S, Function.comp_def]
    have hx : x = 0 :=
      boundaryTensor_eq_zero x
        (boundaryTensor_mem_invariants_of_forall_comp_linearIsometryEquiv_eq hS) fun i => by
          rw [hcoord, hm, f.map_zero]
    rw [← hcoord, hx, B.repr.map_zero]
    rfl
  apply Module.Basis.ext_multilinear (fun _ => (e).toBasis)
  intro w
  exact Complex.ext (hcomponent Complex.reLm w) (hcomponent Complex.imLm w)

/-- A form invariant under simultaneous linear isometries is recovered by inserting
its mixed-axis coefficients into the three metric pairings. -/
theorem pairingTensor_pairingCoefficients
    (T : (Fin 4 → EuclideanSpace ℝ (Fin (n + 2))) →ₘₗ[ℝ] ℂ)
    (hT : ∀ (R : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) v,
      T (R ∘ v) = T v) :
    pairingTensor (pairingCoefficients T) = T := by
  refine sub_eq_zero.mp ((pairingCoefficients_eq_zero_iff _ ?_).mp ?_)
  · intro R v
    simp only [sub_apply, hT, pairingTensor_comp_linearIsometryEquiv]
  · simp only [map_sub, pairingCoefficients_pairingTensor, sub_self]

private theorem existsUnique_eq_pairingTensor_of_invariant_euclidean
    (T : (Fin 4 → EuclideanSpace ℝ (Fin (n + 2))) →ₘₗ[ℝ] ℂ)
    (h : ∀ (R : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) v,
      T (R ∘ v) = T v) : ∃! c, T = pairingTensor c := by
  refine ⟨pairingCoefficients T, (pairingTensor_pairingCoefficients T h).symm,
    fun d hd => ?_⟩
  simpa only [pairingCoefficients_pairingTensor] using
    congrArg pairingCoefficients hd.symm

/-- In a real inner-product space of finite dimension at least two, orthogonal
invariance characterizes the four-linear forms with a unique triple of metric-pairing
coefficients. -/
theorem existsUnique_eq_pairingTensor_iff (hE : 2 ≤ Module.finrank ℝ E)
    (T : (Fin 4 → E) →ₘₗ[ℝ] ℂ) :
    (∃! c, T = pairingTensor c) ↔ ∀ (R : E ≃ₗᵢ[ℝ] E) v, T (R ∘ v) = T v := by
  constructor
  · rintro ⟨c, rfl, _⟩
    exact pairingTensor_comp_linearIsometryEquiv c
  · intro h
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    let n := Module.finrank ℝ E - 2
    let coordinates : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
      ((stdOrthonormalBasis ℝ E).reindex (finCongr (Nat.sub_add_cancel hE).symm)).repr
    let S := T.compLinearMap (fun _ => coordinates.symm.toLinearEquiv.toLinearMap)
    have hcoeff (c : Fin 3 → ℂ) : S = pairingTensor c ↔ T = pairingTensor c := by
      have hpair : (pairingTensor (E := E) c).compLinearMap
          (fun _ => coordinates.symm.toLinearEquiv.toLinearMap) = pairingTensor c := by
        ext v
        simp only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap,
          LinearIsometryEquiv.coe_toLinearEquiv, pairingTensor_apply,
          LinearIsometryEquiv.inner_map_map]
      rw [← hpair]
      exact MultilinearMap.compLinearMap_inj _ (fun _ => coordinates.symm.surjective) _ _
    apply (existsUnique_congr hcoeff).mp
    apply existsUnique_eq_pairingTensor_of_invariant_euclidean S
    intro R v
    simpa only [S, MultilinearMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, Function.comp_def] using
      h ((coordinates.trans R).trans coordinates.symm) (coordinates.symm ∘ v)

end EpsilonEridani

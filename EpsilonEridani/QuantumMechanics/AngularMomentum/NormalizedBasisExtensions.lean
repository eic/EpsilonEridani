/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.NormalizedBasis
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Infinitesimal

/-!
# Normalized magnetic basis

The weight vectors of the standard complex angular momentum representation are rescaled
to unit length using the squared norms of the contravariant form.
-/

public section

open PhyslibAlpha.Sl2

namespace EpsilonEridani

/-- The normalized magnetic basis of the complex highest-weight-`n` representation.
Its vectors use the normalization of `PhyslibAlpha.Sl2.normVec`, with squared norms
given by `PhyslibAlpha.Sl2.normSq`. -/
noncomputable def magneticBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℂ (StandardSl2Module ℂ n) :=
  (Pi.basisFun ℂ _).isUnitSMul (w := fun a ↦ ((Real.sqrt (normSq n a) : ℝ) : ℂ)⁻¹)
    fun a ↦ isUnit_iff_ne_zero.mpr <| inv_ne_zero <| Complex.ofReal_ne_zero.mpr <|
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ a.isLt))

/-- A magnetic basis vector is the standard weight vector divided by its norm. -/
theorem magneticBasis_apply (n : ℕ) (a : Fin (n + 1)) :
    magneticBasis n a =
      ((Real.sqrt (normSq n a) : ℝ) : ℂ)⁻¹ • Pi.single a 1 := by
  rw [magneticBasis, Module.Basis.isUnitSMul_apply, Pi.basisFun_apply]

open StandardSl2Module TauCeti.SU2

/-- The weight vector has one magnetic coordinate, given by its normalization. -/
theorem magneticBasis_repr_v (d : ℕ) (i j : Fin (d + 1)) :
    (magneticBasis d).repr (StandardSl2Module.v (K := ℂ) j) i =
      if i = j then (Real.sqrt (normSq d j) : ℂ) else 0 := by
  have hs : (Real.sqrt (normSq d j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (by exact_mod_cast normSq_pos (Nat.le_of_lt_succ j.isLt)))
  have hv : StandardSl2Module.v (K := ℂ) j =
      (Real.sqrt (normSq d j) : ℂ) • magneticBasis d j := by
    rw [magneticBasis_apply, smul_smul, mul_inv_cancel₀ hs, one_smul]
    rfl
  rw [hv, map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h]

private def complexify {d : ℕ} (u : StandardSl2Module ℝ d) : StandardSl2Module ℂ d :=
  fun i ↦ (u i : ℂ)

private theorem complexify_vNat (d a : ℕ) :
    complexify (vNat (K := ℝ) d a) = vNat (K := ℂ) d a := by
  ext i
  simp only [complexify, vNat_apply]
  split_ifs <;> simp

private theorem complexify_smul {d : ℕ} (r : ℝ) (u : StandardSl2Module ℝ d) :
    complexify (r • u) = (r : ℂ) • complexify u := by
  ext i
  simp [complexify, smul_eq_mul]

private theorem complexify_normVec (d : ℕ) (j : Fin (d + 1)) :
    complexify (normVec d j) = magneticBasis d j := by
  rw [normVec, complexify_smul, complexify_vNat, Complex.ofReal_inv, magneticBasis_apply,
    vNat_eq_v (Nat.le_of_lt_succ j.isLt)]
  rfl

/-- The weight action on a normalized magnetic basis vector. -/
theorem rhoH_magneticBasis (d : ℕ) (j : Fin (d + 1)) :
    (ρH : Module.End ℂ (StandardSl2Module ℂ d)) (magneticBasis d j) =
      ((d : ℂ) - 2 * (j : ℕ)) • magneticBasis d j := by
  have h := congrArg complexify (ρH_normVec (n := d) j)
  have hc : complexify (ρH (normVec d (j : ℕ))) =
      (ρH : Module.End ℂ (StandardSl2Module ℂ d)) (complexify (normVec d j)) := by
    simp only [normVec, map_smul, ρH_vNat, complexify_smul, complexify_vNat]
    push_cast
    rfl
  rw [hc, complexify_smul, complexify_normVec] at h
  push_cast at h
  exact h

/-- The raising action in the normalized magnetic basis. -/
theorem rhoE_magneticBasis_succ (d a : ℕ) (ha : a < d) :
    (ρE : Module.End ℂ (StandardSl2Module ℂ d)) (magneticBasis d ⟨a + 1, by omega⟩) =
      (Real.sqrt (((a : ℝ) + 1) * ((d : ℝ) - a)) : ℂ) • magneticBasis d ⟨a, by omega⟩ := by
  have h := congrArg complexify (ρE_normVec_succ ha)
  rw [complexify_smul] at h
  have h₁ := complexify_normVec d ⟨a + 1, by omega⟩
  have h₂ := complexify_normVec d ⟨a, by omega⟩
  rw [h₂] at h
  rw [← h, ← h₁]
  simp only [normVec, map_smul, ρE_vNat_succ, complexify_smul, complexify_vNat]
  push_cast
  rfl

/-- The lowering action in the normalized magnetic basis. -/
theorem rhoF_magneticBasis (d a : ℕ) (ha : a < d) :
    (ρF : Module.End ℂ (StandardSl2Module ℂ d)) (magneticBasis d ⟨a, by omega⟩) =
      (Real.sqrt (((a : ℝ) + 1) * ((d : ℝ) - a)) : ℂ) •
        magneticBasis d ⟨a + 1, by omega⟩ := by
  have h := congrArg complexify (ρF_normVec ha)
  rw [complexify_smul] at h
  have h₁ := complexify_normVec d ⟨a, by omega⟩
  have h₂ := complexify_normVec d ⟨a + 1, by omega⟩
  rw [h₂] at h
  rw [← h, ← h₁]
  simp [normVec, ρF_vNat, complexify_smul, complexify_vNat]

/-- The magnetic matrix of `ρE`, in descending magnetic weight order. -/
theorem toMatrix_rhoE (d : ℕ) :
    LinearMap.toMatrix (magneticBasis d) (magneticBasis d) ρE = loweringMatrix d := by
  ext i j
  rw [LinearMap.toMatrix_apply, loweringMatrix_apply]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [show (⟨0, hj⟩ : Fin (d + 1)) = 0 from Fin.ext rfl, magneticBasis_apply, map_smul]
    have hz : (ρE : Module.End ℂ (StandardSl2Module ℂ d)) (Pi.single 0 1) = 0 := ρE_v_zero
    rw [hz, smul_zero, map_zero]
    simp
  | succ a =>
    rw [rhoE_magneticBasis_succ d a (by omega), map_smul, Module.Basis.repr_self, smul_apply,
      Finsupp.single_apply]
    have hn : d - (a + 1) + 1 = d - a := by omega
    rw [hn, Nat.cast_sub (by omega : a ≤ d)]
    simp [Fin.ext_iff, smul_eq_mul]

/-- The magnetic matrix of `ρF`, in descending magnetic weight order. -/
theorem toMatrix_rhoF (d : ℕ) :
    LinearMap.toMatrix (magneticBasis d) (magneticBasis d) ρF = raisingMatrix d := by
  ext i j
  rw [LinearMap.toMatrix_apply, raisingMatrix_apply]
  obtain ⟨j, hj⟩ := j
  by_cases h : j < d
  · rw [rhoF_magneticBasis d j h, map_smul, Module.Basis.repr_self, smul_apply,
      Finsupp.single_apply]
    simp only [Nat.cast_sub h.le]
    simp [Fin.ext_iff, smul_eq_mul, mul_comm]
  · have he : (⟨j, hj⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp; omega)
    rw [he, magneticBasis_apply]
    have hn : (i : ℕ) ≠ d + 1 := by omega
    rw [map_smul]
    have hz : (ρF : Module.End ℂ (StandardSl2Module ℂ d))
        (Pi.single (Fin.last d) 1) = 0 := ρF_v_last
    rw [hz, smul_zero, map_zero]
    simp [hn]

/-- The magnetic matrix of the weight operator is diagonal. -/
theorem toMatrix_rhoH (d : ℕ) :
    LinearMap.toMatrix (magneticBasis d) (magneticBasis d) ρH =
      Matrix.diagonal (fun j : Fin (d + 1) ↦ (d : ℂ) - 2 * (j : ℕ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, rhoH_magneticBasis, map_smul,
    Module.Basis.repr_self, smul_apply, Finsupp.single_apply]
  by_cases h : i = j <;> simp [h]

end EpsilonEridani

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# A positive semidefinite real form as a dot product

This file extends `TauCeti.LinearAlgebra.BilinearForm.PosSemidef`. A positive semidefinite bilinear
form `B` of rank at most `d` on a real vector space, which may be infinite-dimensional, is the
pullback of the dot product of `ℝᵈ` along a linear map `x`, `B v w = x v ⬝ᵥ x w`
(`LinearMap.BilinForm.IsPosSemidef.exists_linearMap_apply_eq_dotProduct_of_rank_range_le`). On a
space of finite dimension `d` the rank hypothesis always holds, by `rank_range_le`. The kernel of
`x` is the radical of `B`, so `x` is injective exactly when `B` is definite. A statement about
finitely many vectors that involves only their pairings under `B` therefore reduces to one about
vectors of `ℝᵈ`.

The form descends to the quotient of the space by the radical, which has dimension at most `d`.
There the map comes from TauCeti's Gram factorisation `M = Aᴴ * A` of a positive semidefinite matrix
of bounded rank (`Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le`), applied to the
matrix of the form in a basis.
-/

public section

namespace LinearMap.BilinForm

open Matrix (star_dotProduct_conjTranspose_mul_mulVec)
open scoped Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- A positive semidefinite bilinear form of rank at most `d` on a real vector space is the pullback
of the dot product along a linear map to `ℝᵈ`. -/
theorem IsPosSemidef.exists_linearMap_apply_eq_dotProduct_of_rank_range_le
    (hB : B.IsPosSemidef) {d : ℕ} (hd : Module.rank ℝ (LinearMap.range B) ≤ d) :
    ∃ x : V →ₗ[ℝ] (Fin d → ℝ), ∀ v w, B v w = x v ⬝ᵥ x w := by
  have hd' : Module.rank ℝ (V ⧸ LinearMap.ker B) ≤ d := B.quotKerEquivRange.rank_eq.trans_le hd
  have : Module.Finite ℝ (V ⧸ LinearMap.ker B) :=
    Module.rank_lt_aleph0_iff.1 (hd'.trans_lt Cardinal.natCast_lt_aleph0)
  -- A linear section `s` of the quotient map `π` carries `B` to a form `C` on the quotient.
  let π := (LinearMap.ker B).mkQ
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have hs' (v : V) : B (s (π v)) = B v :=
    LinearMap.sub_mem_ker_iff.1 ((Submodule.Quotient.eq _).1 (LinearMap.congr_fun hs (π v)))
  let C : LinearMap.BilinForm ℝ (V ⧸ LinearMap.ker B) := B.compl₁₂ s s
  have hC : C.IsPosSemidef :=
    isPosSemidef_def.2 ⟨⟨fun v w => hB.isSymm.eq (s v) (s w)⟩, ⟨fun v => hB.nonneg (s v)⟩⟩
  have hsymm (v w : V) : B v w = B w v := hB.isSymm.eq v w
  have hBC (v w : V) : B v w = C (π v) (π w) := by
    rw [LinearMap.compl₁₂_apply, hs', hsymm v, hsymm v, hs']
  let b := Module.finBasis ℝ (V ⧸ LinearMap.ker B)
  have hM : (toMatrix b C).PosSemidef :=
    (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b).1 (isPosSemidef_iff.1 hC)
  have hr : (toMatrix b C).rank ≤ Fintype.card (Fin d) := by
    refine (Matrix.rank_le_card_width _).trans ?_
    simpa using Module.finrank_le_of_rank_le hd'
  obtain ⟨A, hA⟩ := hM.exists_eq_conjTranspose_mul_self_of_rank_le hr
  refine ⟨A.mulVecLin ∘ₗ b.equivFun.toLinearMap ∘ₗ π, fun v w => ?_⟩
  have h := star_dotProduct_conjTranspose_mul_mulVec A A (b.repr (π v)) (b.repr (π w))
  rw [star_trivial, star_trivial] at h
  rw [hBC, apply_eq_dotProduct_toMatrix_mulVec b, hA, h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
    Module.Basis.equivFun_apply]

end LinearMap.BilinForm

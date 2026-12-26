/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Transverse
import Mathlib.LinearAlgebra.Multilinear.Basis
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Algebra.BigOperators.Fin

/-!
# Transverse tensor structures of twist-three three-gluon correlators

For a forward collinear matrix element, each `F^{+i}` supplies one polar transverse slot.
In the part linear in transverse spin, the fourth slot takes the polar vector
`ε_T S_T` in the oriented transverse plane. The orientation sign of the transverse
Levi-Civita tensor cancels that of the axial spin under a reflection. In these variables
the transverse covariance law is simultaneous orthogonal invariance in four slots.
There are exactly three metric pairings, and the same kinematic classification applies in
each colour channel at any fixed pair of momentum fractions and link choice.

The tensor structures are those of Beppu, Koike, Tanaka and Yoshida, *Contribution of twist-3
multi-gluon correlation functions to single spin asymmetry in semi-inclusive deep inelastic
scattering*, Phys. Rev. D **82** (2010), 054005, equations (7) and (8), arXiv:1007.2034.
The classification here precedes relations between coefficients at different momentum
fractions from permuting the insertions.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open GTMD (Transverse)
open scoped InnerProductSpace

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The three transverse metric pairings in the twist-three three-gluon spin tensor.
Slots `0`, `1` and `2` test the three field strengths. Slot `3` takes the polar vector
`ε_T S_T`. The coefficients multiply the `01|23`, `02|13` and `03|12` pairings in that order. -/
def threeGluonTransverseTensor (c : Fin 3 → ℂ) :
    (Fin 4 → Transverse) →ₘₗ[ℝ] ℂ where
  toFun v :=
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
      simp only [real_inner_smul_left, real_inner_smul_right, RingHom.id_apply, Complex.real_smul,
        Complex.ofReal_mul]
      ring

/-- Evaluation of the three metric pairings on the four transverse arguments. -/
@[simp]
theorem threeGluonTransverseTensor_apply (c : Fin 3 → ℂ) (v : Fin 4 → Transverse) :
    threeGluonTransverseTensor c v =
      (⟪v 0, v 1⟫_ℝ * ⟪v 2, v 3⟫_ℝ) • c 0 +
      (⟪v 0, v 2⟫_ℝ * ⟪v 1, v 3⟫_ℝ) • c 1 +
      (⟪v 0, v 3⟫_ℝ * ⟪v 1, v 2⟫_ℝ) • c 2 := (rfl)

/-- The coefficients of the three metric pairings are read from the `0011`, `0101` and
`0110` components in the standard transverse orthonormal basis. -/
def threeGluonTransverseCoefficients (T : (Fin 4 → Transverse) →ₘₗ[ℝ] ℂ) : Fin 3 → ℂ :=
  ![T ![e 0, e 0, e 1, e 1], T ![e 0, e 1, e 0, e 1], T ![e 0, e 1, e 1, e 0]]

/-- The mixed-axis evaluations that recover the three transverse coefficients. -/
theorem threeGluonTransverseCoefficients_def (T : (Fin 4 → Transverse) →ₘₗ[ℝ] ℂ) :
    threeGluonTransverseCoefficients T =
      ![T ![e 0, e 0, e 1, e 1], T ![e 0, e 1, e 0, e 1], T ![e 0, e 1, e 1, e 0]] := (rfl)

/-- Reading the coefficients of a tensor assembled from the three pairings recovers
the original coefficients. -/
@[simp]
theorem threeGluonTransverseCoefficients_tensor (c : Fin 3 → ℂ) :
    threeGluonTransverseCoefficients (threeGluonTransverseTensor c) = c := by
  have h₀₁ : ⟪e 0, e 1⟫_ℝ = 0 := (e).inner_eq_zero (by decide)
  have h₁₀ : ⟪e 1, e 0⟫_ℝ = 0 := (e).inner_eq_zero (by decide)
  funext i
  fin_cases i <;>
    simp only [threeGluonTransverseCoefficients_def, threeGluonTransverseTensor_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, h₀₁, h₁₀, OrthonormalBasis.inner_eq_one,
      mul_zero, one_mul, one_smul, zero_smul, add_zero, zero_add] <;> rfl

/-- Every metric pairing is invariant under a simultaneous transverse isometry. -/
theorem threeGluonTransverseTensor_comp_transverseIsometry (c : Fin 3 → ℂ)
    (R : Transverse ≃ₗᵢ[ℝ] Transverse) (v : Fin 4 → Transverse) :
    threeGluonTransverseTensor c (R ∘ v) = threeGluonTransverseTensor c v := by
  simp

/-- Invariance under transverse orthogonal transformations implies that an invariant
tensor is determined by its three mixed-axis evaluations. -/
private theorem eq_zero_of_threeGluon_axis_evaluations
    (T : (Fin 4 → Transverse) →ₘₗ[ℝ] ℂ)
    (hT : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) v, T (R ∘ v) = T v)
    (h₁ : T ![e 0, e 0, e 1, e 1] = 0)
    (h₂ : T ![e 0, e 1, e 0, e 1] = 0)
    (h₃ : T ![e 0, e 1, e 1, e 0] = 0) : T = 0 := by
  have eq_of_inner {v w : Fin 4 → Transverse}
      (h : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ) : T v = T w := by
    obtain ⟨R, hR⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq h
    simpa [Function.comp_def, hR] using (hT R v).symm
  -- Axis sign reversal kills words with odd multiplicity of either axis. Axis exchange
  -- relates the complementary words, leaving just the three mixed tests and a diagonal value.
  let value (w : Fin 4 → Fin 2) := T (e ∘ w)
  let sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1
  have hsign (w : Fin 4 → Fin 2) : (∏ i, sign (w i)) • value w = value w := by
    calc
      _ = T (fun i => sign (w i) • e (w i)) :=
        (T.map_smul_univ (fun i => sign (w i)) (e ∘ w)).symm
      _ = value w := eq_of_inner ?_
    intro i j
    simp only [Function.comp_apply, real_inner_smul_left, real_inner_smul_right,
      OrthonormalBasis.inner_eq_ite]
    by_cases hij : w i = w j
    · rw [hij, ite_eq_left rfl]
      by_cases hw : w j = 0 <;> simp [sign, hw]
    · simp [hij]
  have hswap (w : Fin 4 → Fin 2) : value (fun i => 1 - w i) = value w := by
    apply eq_of_inner
    intro i j
    simp only [Function.comp_apply, OrthonormalBasis.inner_eq_ite]
    have h (a b : Fin 2) : 1 - a = 1 - b ↔ a = b := by
      fin_cases a <;> fin_cases b <;> decide
    simp [h]
  have hmixed (i j k l : Fin 2) :
      value ![i, j, k, l] = if i = j ∧ j = k ∧ k = l then value ![0, 0, 0, 0] else 0 := by
    have hs (a b d f : Fin 2) :
        value ![1 - a, 1 - b, 1 - d, 1 - f] = value ![a, b, d, f] := by
      convert hswap ![a, b, d, f] using 2
      funext t
      fin_cases t <;> rfl
    have hz₁ : value ![0, 0, 1, 1] = 0 := by
      convert h₁ using 2
      funext t
      fin_cases t <;> rfl
    have hz₂ : value ![0, 1, 0, 1] = 0 := by
      convert h₂ using 2
      funext t
      fin_cases t <;> rfl
    have hz₃ : value ![0, 1, 1, 0] = 0 := by
      convert h₃ using 2
      funext t
      fin_cases t <;> rfl
    have hs₀ := hs 0 0 0 0
    have hs₁ := hs 0 0 1 1
    have hs₂ := hs 0 1 0 1
    have hs₃ := hs 0 1 1 0
    have hp := hsign ![i, j, k, l]
    norm_num at hs₀ hs₁ hs₂ hs₃
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Fin.prod_univ_succ, sign, Complex.real_smul] at hp ⊢
    all_goals first
      | assumption
      | exact hs₁.trans hz₁
      | exact hs₂.trans hz₂
      | exact hs₃.trans hz₃
      | linear_combination -hp / 2
  -- The diagonal evaluated on the sum of the two axes scales by four. Expanding it by
  -- multilinearity leaves two equal terms because every mixed word vanishes.
  have hdiag : value ![0, 0, 0, 0] = 0 := by
    have hrotate : T (fun _ => e 0 + e 1) = T (fun _ => √2 • e 0) := by
      apply eq_of_inner
      intro i j
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        OrthonormalBasis.inner_eq_ite]
      norm_num [← mul_assoc, Real.mul_self_sqrt]
    have hsum : T (fun _ => e 0 + e 1) = ∑ w : Fin 4 → Fin 2, value w := by
      simpa [Fin.sum_univ_two, value, Function.comp_def] using
        (T.map_sum (fun (_ : Fin 4) (i : Fin 2) => e i))
    have hscale : T (fun _ => √2 • e 0) = (4 : ℝ) • value ![0, 0, 0, 0] := by
      have hfour : (√(2 : ℝ)) ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [T.map_smul_univ]
      simp only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfour]
      congr 2
      funext i
      fin_cases i <;> rfl
    rw [hsum, hscale] at hrotate
    rw [Fintype.sum_piFinSucc] at hrotate
    simp only [Fintype.sum_finThreeArrow, Fin.sum_univ_two] at hrotate
    have hzero (i j k l : Fin 2) (h : ¬ (i = j ∧ j = k ∧ k = l)) :
        value ![i, j, k, l] = 0 :=
      (hmixed i j k l).trans (ite_eq_right h)
    have hones : value ![1, 1, 1, 1] = value ![0, 0, 0, 0] := by
      convert hswap ![0, 0, 0, 0] using 2
      funext i
      fin_cases i <;> decide
    have hcons (a b c d : Fin 2) : Fin.cons a ![b, c, d] = ![a, b, c, d] := by
      funext i
      fin_cases i <;> rfl
    simp (disch := decide) only [hcons, hzero, hones, zero_add, add_zero, Complex.real_smul,
      Complex.ofReal_ofNat] at hrotate
    linear_combination -hrotate / 2
  apply Module.Basis.ext_multilinear (fun _ => (e).toBasis)
  intro w
  have hw : ![w 0, w 1, w 2, w 3] = w := by
    funext j
    fin_cases j <;> rfl
  have h := hmixed (w 0) (w 1) (w 2) (w 3)
  rw [hw, hdiag, ite_self] at h
  exact h

/-- Transverse orthogonal covariance characterizes the twist-three three-gluon spin tensors.
Every covariant tensor has a unique triple of metric-pairing coefficients. -/
theorem threeGluonTransverseTensor_existsUnique_iff (T : (Fin 4 → Transverse) →ₘₗ[ℝ] ℂ) :
    (∃! c, T = threeGluonTransverseTensor c) ↔
      ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) v, T (R ∘ v) = T v := by
  constructor
  · rintro ⟨c, rfl, _⟩
    exact threeGluonTransverseTensor_comp_transverseIsometry c
  · intro h
    let c := threeGluonTransverseCoefficients T
    have hc := threeGluonTransverseCoefficients_tensor c
    have heq : T = threeGluonTransverseTensor c := by
      apply sub_eq_zero.mp
      apply eq_zero_of_threeGluon_axis_evaluations
      · intro R v
        simp only [sub_apply, h R v, threeGluonTransverseTensor_comp_transverseIsometry]
      · rw [sub_apply, sub_eq_zero]
        exact (congrFun hc 0).symm
      · rw [sub_apply, sub_eq_zero]
        exact (congrFun hc 1).symm
      · rw [sub_apply, sub_eq_zero]
        exact (congrFun hc 2).symm
    refine ⟨c, heq, fun d hd => ?_⟩
    simpa only [threeGluonTransverseCoefficients_tensor] using
      congrArg threeGluonTransverseCoefficients hd.symm

/-- A twist-three three-gluon tensor in an unpolarised or longitudinally polarised
state vanishes by half-turn invariance. The half-turn fixes these target polarisation
data, and negates each of the three transverse arguments. -/
theorem threeGluonTensor_eq_zero_of_halfTurn
    (T : (Fin 3 → Transverse) →ₘₗ[ℝ] ℂ)
    (h : ∀ v, T (fun i => -v i) = T v) : T = 0 := by
  ext v
  have hn := T.map_smul_univ (fun _ => (-1 : ℝ)) v
  norm_num [Finset.prod_const, h] at hn
  rw [zero_apply]
  linear_combination hn / 2

end EpsilonEridani.Particles.Parton.HigherTwist

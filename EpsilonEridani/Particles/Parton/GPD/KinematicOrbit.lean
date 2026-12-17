/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics
public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Lorentz orbits of normalized off-forward kinematics

The momentum pair and normalized null direction lie in the same Lorentz orbit whenever
the skewness and momentum transfer agree at fixed mass. Their Gram matrices agree, and
their spans contain timelike vectors, so TauCeti's Witt extension theorem applies even
when the three vectors are linearly dependent.
-/

public section

namespace EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics

open Lorentz Lorentz.Vector QuadraticMap
open scoped Matrix

/-- At fixed mass, equal skewness and momentum transfer give a Minkowski isometry
carrying the incoming and outgoing momenta and the normalized light-cone direction to
their counterparts. -/
theorem exists_isometryEquiv_of_skewness_eq_of_tMom_eq {d : ℕ} {M : ℝ}
    {K K' : OffForwardKinematics d M} (hξ : K.skewness = K'.skewness) (ht : K.tMom = K'.tMom) :
    ∃ e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap,
      e K.p = K'.p ∧ e K.pPrime = K'.pPrime ∧
        e K.normalizedLightConeDirection = K'.normalizedLightConeDirection := by
  let v (L : OffForwardKinematics d M) : Fin 3 → Vector d :=
    ![L.normalizedLightConeDirection, L.p, L.pPrime]
  let F (L : OffForwardKinematics d M) := Fintype.linearCombination ℝ (v L)
  have hn (L : OffForwardKinematics d M) :
      ⟪L.normalizedLightConeDirection, L.p⟫ₘ = 1 + L.skewness := by
    rw [L.normalizedLightConeDirection_def, map_smul, _root_.smul_apply, smul_eq_mul,
      L.minkowskiProduct_n_p_eq]
    field_simp [L.minkowskiProduct_n_avgMomentum_pos.ne']
  have hn' (L : OffForwardKinematics d M) :
      ⟪L.normalizedLightConeDirection, L.pPrime⟫ₘ = 1 - L.skewness := by
    rw [L.normalizedLightConeDirection_def, map_smul, _root_.smul_apply, smul_eq_mul,
      L.minkowskiProduct_n_pPrime_eq]
    field_simp [L.minkowskiProduct_n_avgMomentum_pos.ne']
  have hn_rev (L : OffForwardKinematics d M) := (minkowskiProduct_symm L.p _).trans (hn L)
  have hn'rev (L : OffForwardKinematics d M) := (minkowskiProduct_symm L.pPrime _).trans (hn' L)
  have hGram : ∀ x y, ⟪F K x, F K y⟫ₘ = ⟪F K' x, F K' y⟫ₘ := by
    let B := (minkowskiProduct (d := d)).toBilinForm
    suffices h : B.comp (F K) (F K) = B.comp (F K') (F K') by
      exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y
    apply LinearMap.ext_basis (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
    intro i j
    simp only [LinearMap.BilinForm.comp_apply, Pi.basisFun_apply, F,
      Fintype.linearCombination_apply_single, one_smul, B]
    have hp (L : OffForwardKinematics d M) := L.minkowskiProduct_p_pPrime_eq
    fin_cases i <;> fin_cases j <;>
      simp [v, hξ, ht, hn, hn', hn_rev, hn'rev, hp,
        minkowskiProduct_symm K.pPrime K.p, minkowskiProduct_symm K'.pPrime K'.p]
  have ha : 0 < ⟪F K ![1, 1, 0], F K ![1, 1, 0]⟫ₘ := by
    simp [F, Fintype.linearCombination_apply, Fin.sum_univ_three, v, hn, hn_rev]
    linarith [sq_nonneg M, neg_abs_le K.skewness, K.abs_skewness_lt_one]
  obtain ⟨e, he⟩ := exists_minkowskiIsometryEquiv_of_pullback_eq (F K) (F K') hGram ![1, 1, 0] ha
  have hgen (i : Fin 3) := he (Pi.single i 1)
  simp only [F, Fintype.linearCombination_apply_single, one_smul] at hgen
  exact ⟨e, by simpa [v] using hgen 1, by simpa [v] using hgen 2, by simpa [v] using hgen 0⟩

end EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics

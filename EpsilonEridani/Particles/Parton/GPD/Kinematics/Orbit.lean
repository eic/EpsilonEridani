/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic
public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

/-!
# Lorentz orbits of normalized off-forward kinematics

The momentum pair and normalized null direction lie in the same Lorentz orbit whenever
the skewness and momentum transfer agree at fixed mass. A quantity invariant under
simultaneous Lorentz transport of these data can therefore be expressed in terms of just
skewness and momentum transfer.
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
  have hGram : ∀ i j, ⟪v K i, v K j⟫ₘ = ⟪v K' i, v K' j⟫ₘ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, hξ, ht, K.minkowskiProduct_p_pPrime_eq, K'.minkowskiProduct_p_pPrime_eq,
        minkowskiProduct_symm K.pPrime K.p, minkowskiProduct_symm K'.pPrime K'.p]
  obtain ⟨e, he⟩ := exists_minkowskiIsometryEquiv_of_gram_eq (v K) (v K') hGram
    (Finsupp.single 0 1 + Finsupp.single 1 1) (by
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        one_smul, one_smul, minkowskiProduct_add_self]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
        minkowskiProduct_normalizedLightConeDirection_self,
        minkowskiProduct_normalizedLightConeDirection_p_eq, OnShellPair.minkowskiProduct_p_self,
        zero_add]
      linarith [sq_nonneg M, neg_abs_le K.skewness, K.abs_skewness_lt_one])
  exact ⟨e, by simpa [v] using he 1, by simpa [v] using he 2, by simpa [v] using he 0⟩

end EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics

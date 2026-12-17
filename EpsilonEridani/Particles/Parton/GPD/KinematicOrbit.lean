/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Basis.Bilinear
import Physlib.Relativity.Causality.TimeLike
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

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

private theorem eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal {d : ℕ}
    {a b : Vector d} (ha : 0 < ⟪a, a⟫ₘ) (hb : ⟪b, b⟫ₘ = 0) (hab : ⟪a, b⟫ₘ = 0) :
    b = 0 := by
  by_contra h
  exact (minkowskiProduct_self_neg_of_timeLike_orthogonal
    ((timeLike_iff_norm_sq_pos _).2 ha) h hab).ne hb

private theorem exists_isometryEquiv_of_pullback_eq {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (F F' : E →ₗ[ℝ] Vector d)
    (hGram : ∀ x y, ⟪F x, F y⟫ₘ = ⟪F' x, F' y⟫ₘ) (a : E) (ha : 0 < ⟪F a, F a⟫ₘ) :
    ∃ e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap,
      ∀ x, e (F x) = F' x := by
  let Q := (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap
  have hker : F.ker = F'.ker := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      refine eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal ((hGram a a) ▸ ha) ?_ ?_
      · simpa [hx] using (hGram x x).symm
      · simpa [hx] using (hGram a x).symm
    · intro hx
      refine eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal ha ?_ ?_
      · simpa [hx] using hGram x x
      · simpa [hx] using hGram a x
  let e := F.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    F'.quotKerEquivRange
  have he (x : E) : (e (F.rangeRestrict x) : Vector d) = F' x := by
    -- Display the range element as an image for quotKerEquivRange_symm_apply_image.
    rw [show F.rangeRestrict x = ⟨F x, F.mem_range_self x⟩ from rfl]
    simp [e]
  let iso : (Q.restrict F.range).IsometryEquiv (Q.restrict F'.range) :=
    { toLinearEquiv := e
      map_app' := by
        rintro ⟨_, x, rfl⟩
        exact (congrArg (fun z : Vector d => Q z) (he x)).trans (hGram x x).symm }
  have hnd : (Q.restrict F.range).Nondegenerate := by
    rw [nondegenerate_iff_radical_eq_bot, radical_eq_ker_polarBilin, Submodule.eq_bot_iff]
    intro x hx
    have hz (y : F.range) : ⟪(x : Vector d), (y : Vector d)⟫ₘ = 0 := by
      have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
      simp only [LinearMap.zero_apply, polarBilin_restrict, LinearMap.domRestrict₁₂_apply, Q,
        LinearMap.BilinMap.polarBilin_toQuadraticMap, LinearMap.add_apply,
        LinearMap.flip_apply] at h
      have hsum : ⟪(x : Vector d), (y : Vector d)⟫ₘ +
          ⟪(y : Vector d), (x : Vector d)⟫ₘ = 0 := h
      rw [minkowskiProduct_symm (y : Vector d) (x : Vector d)] at hsum
      linarith
    apply Subtype.ext
    exact eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal ha (hz x)
      ((minkowskiProduct_symm _ _).trans (hz (F.rangeRestrict a)))
  obtain ⟨g, hg⟩ := iso.exists_extension hnd
  exact ⟨g, fun x => (hg (F.rangeRestrict x)).trans (he x)⟩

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
  obtain ⟨e, he⟩ := exists_isometryEquiv_of_pullback_eq (F K) (F K') hGram ![1, 1, 0] ha
  have hgen (i : Fin 3) := he (Pi.single i 1)
  simp only [F, Fintype.linearCombination_apply_single, one_smul] at hgen
  exact ⟨e, by simpa [v] using hgen 1, by simpa [v] using hgen 2, by simpa [v] using hgen 0⟩

end EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics

/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Relativity.Causality.TimeLike
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Spanning
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Minkowski geometry of timelike vectors

A span containing a timelike vector has nondegenerate restricted Minkowski form. The
Witt extension theorem (as formalized in TauCeti) extends an isometry of such spans
to the ambient space.

The segment between two timelike vectors in a common time cone stays timelike
(`norm_spatialPart_lineMap_lt_timeComponent`, `norm_spatialPart_lineMap_lt_abs_timeComponent`).
The Minkowski product of a timelike vector with a causal vector of unit time component
is nonzero (`minkowskiProduct_ofTimeAndSpatial_one_ne_zero`).
-/

public section

namespace EpsilonEridani

open _root_.Lorentz _root_.Lorentz.Vector QuadraticMap

open scoped InnerProductSpace

/-- The segment between two future timelike Lorentz vectors is future timelike. -/
theorem norm_spatialPart_lineMap_lt_timeComponent {d : ℕ} {p q : Vector d}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hq : ‖q.spatialPart‖ < q.timeComponent)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(AffineMap.lineMap p q t).spatialPart‖ < (AffineMap.lineMap p q t).timeComponent := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [AffineMap.lineMap_apply_module, spatialPart_add, spatialPart_smul, timeComponent_add,
    timeComponent, apply_smul]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht', abs_of_nonneg ht.1]
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hp
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.le ht')
    (mul_lt_mul_of_pos_left hq h)

/-- Negating a past timelike vector makes it future timelike. -/
theorem norm_spatialPart_neg_lt_timeComponent {d : ℕ} {p : Vector d}
    (hp : ‖p.spatialPart‖ < -p.timeComponent) : ‖(-p).spatialPart‖ < (-p).timeComponent := by
  simpa only [spatialPart_neg, norm_neg, timeComponent_neg] using hp

/-- The segment between timelike vectors with positive mutual Minkowski product
stays timelike, in either time cone. -/
theorem norm_spatialPart_lineMap_lt_abs_timeComponent {d : ℕ} {p q : Vector d}
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ) (hpq : 0 < ⟪p, q⟫ₘ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(AffineMap.lineMap p q t).spatialPart‖ < |(AffineMap.lineMap p q t).timeComponent| := by
  have hp' := (minkowskiProduct_self_pos_iff p).mp hp
  have hq' := (minkowskiProduct_self_pos_iff q).mp hq
  rcases (minkowskiProduct_pos_iff_of_timeLike
    ((timeLike_iff_norm_sq_pos p).mpr hp) ((timeLike_iff_norm_sq_pos q).mpr hq)).mp hpq with
    ⟨hpt, hqt⟩ | ⟨hpt, hqt⟩
  · rw [abs_of_pos hpt] at hp'
    rw [abs_of_pos hqt] at hq'
    exact (norm_spatialPart_lineMap_lt_timeComponent hp' hq' ht).trans_le (le_abs_self _)
  · rw [abs_of_neg hpt] at hp'
    rw [abs_of_neg hqt] at hq'
    have h := norm_spatialPart_lineMap_lt_timeComponent
      (norm_spatialPart_neg_lt_timeComponent hp') (norm_spatialPart_neg_lt_timeComponent hq') ht
    have hflip : AffineMap.lineMap (-p) (-q) t = -AffineMap.lineMap p q t := by
      simp only [AffineMap.lineMap_apply_module, neg_add]
      exact congrArg₂ (· + ·) (smul_neg (1 - t) p) (smul_neg t q)
    rw [hflip, spatialPart_neg, norm_neg, timeComponent_neg] at h
    exact h.trans_le (neg_le_abs _)

/-- The product of a timelike vector with a causal vector of unit time component
is nonzero, in either time cone. -/
theorem minkowskiProduct_ofTimeAndSpatial_one_ne_zero {d : ℕ} {p : Vector d}
    (hp : ‖p.spatialPart‖ < |p.timeComponent|) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ ≤ 1) : ⟪p, ofTimeAndSpatial 1 u⟫ₘ ≠ 0 := by
  simp only [minkowskiProduct_eq_timeComponent_spatialPart, timeComponent_ofTimeAndSpatial_eq,
    spatialPart_ofTimeAndSpatial_eq, mul_one, sub_ne_zero]
  have hinner := (abs_real_inner_le_norm p.spatialPart u).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)
  exact fun h => (hinner.trans_lt hp).ne (congrArg abs h.symm)

/-- A null vector orthogonal to a timelike vector must vanish. -/
theorem eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal {d : ℕ}
    {a b : Vector d} (ha : 0 < ⟪a, a⟫ₘ) (hb : ⟪b, b⟫ₘ = 0) (hab : ⟪a, b⟫ₘ = 0) :
    b = 0 := by
  by_contra h
  exact (minkowskiProduct_self_neg_of_timeLike_orthogonal
    ((timeLike_iff_norm_sq_pos _).2 ha) h hab).ne hb

/-- The orthogonal complement of a pair containing a timelike vector is anisotropic. -/
theorem isAnisotropicOrthogonalCompl_minkowskiProduct_of_self_pos {d : ℕ} {a : Vector d}
    (ha : 0 < ⟪a, a⟫ₘ) (b : Vector d) :
    minkowskiProduct.toBilinForm.IsAnisotropicOrthogonalCompl a b :=
  ⟨fun _ hau _ hne huu => hne (eq_zero_of_minkowskiProduct_self_eq_zero_of_orthogonal ha huu hau)⟩

/-- Two families with the same Minkowski products are related by a Minkowski isometry
if one family contains a timelike vector. -/
theorem exists_minkowskiIsometryEquiv_of_pullback_eq {d : ℕ} {E : Type*}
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
    have hquot : F.quotKerEquivRange.symm (F.rangeRestrict x) = F.ker.mkQ x :=
      F.quotKerEquivRange_symm_apply_image x _
    simp [e, hquot]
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

/-- Families with the same Minkowski Gram matrix are related by a Minkowski isometry
if some finitely supported linear combination is timelike. -/
theorem exists_minkowskiIsometryEquiv_of_gram_eq {d : ℕ} {ι : Type*}
    (v v' : ι → Vector d) (hGram : ∀ i j, ⟪v i, v j⟫ₘ = ⟪v' i, v' j⟫ₘ)
    (a : ι →₀ ℝ)
    (ha : 0 < ⟪Finsupp.linearCombination ℝ v a, Finsupp.linearCombination ℝ v a⟫ₘ) :
    ∃ e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap,
      ∀ j, e (v j) = v' j := by
  let F := Finsupp.linearCombination ℝ v
  let F' := Finsupp.linearCombination ℝ v'
  have h : ∀ x y, ⟪F x, F y⟫ₘ = ⟪F' x, F' y⟫ₘ := by
    let B := (minkowskiProduct (d := d)).toBilinForm
    suffices h : B.comp F F = B.comp F' F' by
      exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y
    apply LinearMap.ext_basis Finsupp.basisSingleOne Finsupp.basisSingleOne
    intro j k
    simpa [B, F, F', Finsupp.coe_basisSingleOne] using hGram j k
  obtain ⟨e, he⟩ := exists_minkowskiIsometryEquiv_of_pullback_eq F F' h a ha
  refine ⟨e, fun j => ?_⟩
  simpa [F, F'] using he (Finsupp.single j 1)

end EpsilonEridani

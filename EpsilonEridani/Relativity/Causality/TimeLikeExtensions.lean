/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Physlib.Relativity.Causality.TimeLike
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Spanning
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Rescaling
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Minkowski geometry of timelike vectors

A span containing a timelike vector has nondegenerate restricted Minkowski form. The
Witt extension theorem (as formalized in TauCeti) extends an isometry of such spans
to the ambient space.

The open future time cone is convex (`convex_setOf_norm_spatialPart_lt_timeComponent`).
The segment between two timelike vectors in a common time cone stays timelike
(`norm_spatialPart_lineMap_lt_abs_timeComponent`), so its Minkowski square `interpolatedMassSq` is
positive (`interpolatedMassSq_pos`).
The reflection in a space-like vector keeps a future-directed timelike vector future-directed
(`timeComponent_reflection_pos`). The difference of two distinct vectors of equal Minkowski square
and positive mutual product is space-like (`minkowskiProduct_sub_self_neg_of_minkowskiProduct_pos`,
`minkowskiProduct_sub_self_neg`). Orthogonally to a timelike vector and fewer
further vectors than there are spatial dimensions there is a unit space-like vector
(`exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero`).
-/

public section

namespace EpsilonEridani

open _root_.Lorentz _root_.Lorentz.Vector QuadraticMap

open scoped InnerProductSpace

/-- The open future time cone at the origin is convex. -/
theorem convex_setOf_norm_spatialPart_lt_timeComponent (d : ℕ) :
    Convex ℝ {p : Vector d | ‖p.spatialPart‖ < p.timeComponent} := by
  refine convex_iff_segment_subset.mpr fun p hp q hq => ?_
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [Set.mem_ofPred_eq, AffineMap.lineMap_apply_module, spatialPart_add, spatialPart_smul,
    timeComponent_add, timeComponent, apply_smul]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht', abs_of_nonneg ht.1]
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using hp
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.le ht')
    (mul_lt_mul_of_pos_left hq h)

/-- The two Minkowski squares and mutual Minkowski product of future timelike vectors
are positive. -/
theorem minkowskiProducts_pos_of_norm_lt_timeComponent {d : ℕ} {p q : Vector d}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hq : ‖q.spatialPart‖ < q.timeComponent) :
    0 < ⟪p, p⟫ₘ ∧ 0 < ⟪q, q⟫ₘ ∧ 0 < ⟪p, q⟫ₘ := by
  have hp' := (minkowskiProduct_self_pos_iff p).mpr (hp.trans_le (le_abs_self _))
  have hq' := (minkowskiProduct_self_pos_iff q).mpr (hq.trans_le (le_abs_self _))
  exact ⟨hp', hq', (minkowskiProduct_pos_iff_of_timeLike
    ((timeLike_iff_norm_sq_pos p).mpr hp') ((timeLike_iff_norm_sq_pos q).mpr hq')).mpr
    (Or.inl ⟨(norm_nonneg _).trans_lt hp, (norm_nonneg _).trans_lt hq⟩)⟩

/-- The segment between timelike vectors with positive mutual Minkowski product
stays timelike, in either time cone. -/
theorem norm_spatialPart_lineMap_lt_abs_timeComponent {d : ℕ} {p q : Vector d}
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ) (hpq : 0 < ⟪p, q⟫ₘ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(AffineMap.lineMap p q t).spatialPart‖ < |(AffineMap.lineMap p q t).timeComponent| := by
  have hp' := (minkowskiProduct_self_pos_iff p).mp hp
  have hq' := (minkowskiProduct_self_pos_iff q).mp hq
  have hcone := (minkowskiProduct_pos_iff_of_timeLike
    ((timeLike_iff_norm_sq_pos p).mpr hp) ((timeLike_iff_norm_sq_pos q).mpr hq)).mp hpq
  have hconv := convex_setOf_norm_spatialPart_lt_timeComponent d
  rcases norm_spatialPart_lt_timeComponent_or_neg hp' with hpf | hpp
  · have hpt := (norm_nonneg _).trans_lt hpf
    have hqt := (hcone.resolve_right fun h => hpt.not_gt h.1).2
    rw [abs_of_pos hqt] at hq'
    have h := hconv.lineMap_mem hpf hq' ht
    rw [Set.mem_ofPred_eq] at h
    exact h.trans_le (le_abs_self _)
  · have hpt : p.timeComponent < 0 := by
      simpa only [timeComponent_neg, neg_pos] using (norm_nonneg _).trans_lt hpp
    have hqt := (hcone.resolve_left fun h => hpt.not_gt h.1).2
    rw [abs_of_neg hqt] at hq'
    have h := hconv.lineMap_mem hpp (norm_spatialPart_neg_lt_timeComponent hq') ht
    have hflip : AffineMap.lineMap (-p) (-q) t = -AffineMap.lineMap p q t := by
      simp only [AffineMap.lineMap_apply_module, neg_add]
      exact congrArg₂ (· + ·) (smul_neg (1 - t) p) (smul_neg t q)
    simp only [Set.mem_ofPred_eq, hflip, spatialPart_neg, norm_neg, timeComponent_neg] at h
    exact h.trans_le (neg_le_abs _)

/-- The Minkowski square of the momentum interpolated linearly from `p` at `t = 0` to `q` at
`t = 1`. For timelike momenta in a common time cone it is positive on `[0, 1]`. -/
noncomputable def interpolatedMassSq {d : ℕ} (p q : Vector d) (t : ℝ) : ℝ :=
  ⟪AffineMap.lineMap p q t, AffineMap.lineMap p q t⟫ₘ

lemma interpolatedMassSq_def {d : ℕ} (p q : Vector d) (t : ℝ) :
    interpolatedMassSq p q t = ⟪AffineMap.lineMap p q t, AffineMap.lineMap p q t⟫ₘ := (rfl)

/-- The interpolated squared mass as a quadratic polynomial in the interpolation parameter. -/
lemma interpolatedMassSq_eq {d : ℕ} (p q : Vector d) (t : ℝ) :
    interpolatedMassSq p q t =
      (1 - t) ^ 2 * ⟪p, p⟫ₘ + 2 * t * (1 - t) * ⟪p, q⟫ₘ + t ^ 2 * ⟪q, q⟫ₘ := by
  rw [interpolatedMassSq_def, minkowskiProduct_lineMap_self]

@[simp] lemma interpolatedMassSq_zero {d : ℕ} (p q : Vector d) :
    interpolatedMassSq p q 0 = ⟪p, p⟫ₘ := by
  simp [interpolatedMassSq_def]

@[simp] lemma interpolatedMassSq_one {d : ℕ} (p q : Vector d) :
    interpolatedMassSq p q 1 = ⟪q, q⟫ₘ := by
  simp [interpolatedMassSq_def]

/-- Coinciding momenta have a constant interpolated squared mass. -/
@[simp] lemma interpolatedMassSq_self {d : ℕ} (p : Vector d) :
    interpolatedMassSq p p = fun _ => ⟪p, p⟫ₘ := by
  funext t
  simp [interpolatedMassSq_def]

/-- Reversing the interpolation exchanges the two momenta. -/
lemma interpolatedMassSq_one_sub {d : ℕ} (p q : Vector d) (t : ℝ) :
    interpolatedMassSq p q (1 - t) = interpolatedMassSq q p t := by
  simp only [interpolatedMassSq_def, AffineMap.lineMap_apply_one_sub]

/-- The interpolated squared mass is Lorentz invariant. -/
@[simp] lemma interpolatedMassSq_invariant {d : ℕ} (p q : Vector d) (Λ : LorentzGroup d) :
    interpolatedMassSq (Λ • p) (Λ • q) = interpolatedMassSq p q := by
  funext t
  simp only [interpolatedMassSq_eq, minkowskiProduct_invariant]

@[fun_prop] lemma continuous_interpolatedMassSq {d : ℕ} (p q : Vector d) :
    Continuous (interpolatedMassSq p q) := by
  rw [funext (interpolatedMassSq_eq p q)]
  fun_prop

/-- For timelike momenta in a common time cone the interpolated momentum stays timelike. -/
lemma interpolatedMassSq_pos {d : ℕ} {p q : Vector d} (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ)
    (hpq : 0 < ⟪p, q⟫ₘ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 < interpolatedMassSq p q t := by
  rw [interpolatedMassSq_def]
  exact (minkowskiProduct_self_pos_iff _).2
    (norm_spatialPart_lineMap_lt_abs_timeComponent hp hq hpq ht)

/-- The reflection in a space-like vector `e` keeps a future timelike vector future-directed. The
hypothesis `⟪e, e⟫ₘ ≤ 0` allows a null `e` as well, for which the reflection is the identity. -/
theorem timeComponent_reflection_pos {d : ℕ} {e p : Vector d} (he : ⟪e, e⟫ₘ ≤ 0)
    (hp : 0 < ⟪p, p⟫ₘ) (hp0 : 0 < p.timeComponent) :
    0 < (LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e p).timeComponent := by
  -- `p · R p = p² - 2 (e·p)² / e² > 0`, so `p` and `R p` lie in the same light cone
  have hpR : 0 < ⟪p, LinearMap.BilinForm.reflection minkowskiProduct.toBilinForm e p⟫ₘ := by
    rw [LinearMap.BilinForm.reflection_apply, map_sub, map_smul, minkowskiProduct_symm p e]
    simp only [ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    linarith [mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr he) (mul_self_nonneg ⟪e, p⟫ₘ)]
  rcases (minkowskiProduct_pos_iff_of_timeLike ((timeLike_iff_norm_sq_pos _).mpr hp)
    ((timeLike_iff_norm_sq_pos _).mpr
      ((minkowskiProduct_reflection_reflection e p p).symm ▸ hp))).mp hpR with h | h
  · exact h.2
  · exact absurd h.1 hp0.not_gt

/-- The difference of two distinct vectors of equal Minkowski square and positive mutual product is
space-like. For timelike vectors it is orthogonal to their sum, which is timelike. -/
theorem minkowskiProduct_sub_self_neg_of_minkowskiProduct_pos {d : ℕ} {p q : Vector d}
    (hpq : ⟪p, p⟫ₘ = ⟪q, q⟫ₘ) (hprod : 0 < ⟪p, q⟫ₘ) (hne : p ≠ q) :
    ⟪p - q, p - q⟫ₘ < 0 := by
  rcases le_or_gt ⟪p, p⟫ₘ 0 with hp | hp
  · rw [minkowskiProduct_sub_self]
    linarith
  refine minkowskiProduct_self_neg_of_timeLike_orthogonal (u := p + q)
    ((timeLike_iff_norm_sq_pos _).mpr ?_) (sub_ne_zero.mpr hne) ?_
  · rw [minkowskiProduct_add_self]
    linarith
  · rw [add_comm, minkowskiProduct_add_sub_eq, hpq, sub_self]

/-- The difference of two distinct future-directed timelike vectors of equal Minkowski square is
space-like. -/
theorem minkowskiProduct_sub_self_neg {d : ℕ} {p q : Vector d} (hp : 0 < ⟪p, p⟫ₘ)
    (hpq : ⟪p, p⟫ₘ = ⟪q, q⟫ₘ) (hp0 : 0 < p.timeComponent) (hq0 : 0 < q.timeComponent)
    (hne : p ≠ q) : ⟪p - q, p - q⟫ₘ < 0 :=
  minkowskiProduct_sub_self_neg_of_minkowskiProduct_pos hpq
    ((minkowskiProduct_pos_iff_of_timeLike ((timeLike_iff_norm_sq_pos _).mpr hp)
      ((timeLike_iff_norm_sq_pos _).mpr (hpq ▸ hp))).mpr (Or.inl ⟨hp0, hq0⟩)) hne

/-- The difference of two vectors of equal Minkowski square and positive mutual product is
space-like or zero. -/
theorem minkowskiProduct_sub_self_nonpos_of_minkowskiProduct_pos {d : ℕ} {p q : Vector d}
    (hpq : ⟪p, p⟫ₘ = ⟪q, q⟫ₘ) (hprod : 0 < ⟪p, q⟫ₘ) : ⟪p - q, p - q⟫ₘ ≤ 0 := by
  rcases eq_or_ne p q with rfl | hne
  · simp
  · exact (minkowskiProduct_sub_self_neg_of_minkowskiProduct_pos hpq hprod hne).le

/-- Orthogonally to a timelike vector `u` and to a family of fewer than `d` further vectors there is
a unit space-like vector. -/
theorem exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero {d : ℕ}
    {ι : Type*} [Fintype ι] (hn : Fintype.card ι < d) {u : Vector d} (hu : 0 < ⟪u, u⟫ₘ)
    (a : ι → Vector d) :
    ∃ e : Vector d, ⟪e, e⟫ₘ = -1 ∧ ⟪u, e⟫ₘ = 0 ∧ ∀ i, ⟪a i, e⟫ₘ = 0 := by
  obtain ⟨e, he, h⟩ := exists_ne_zero_forall_minkowskiProduct_eq_zero
    (by rw [Fintype.card_option]; omega) fun i : Option ι => i.elim u a
  have hue : ⟪u, e⟫ₘ = 0 := h none
  have ha (i : ι) : ⟪a i, e⟫ₘ = 0 := h (some i)
  have hneg := minkowskiProduct_self_neg_of_timeLike_orthogonal
    ((timeLike_iff_norm_sq_pos _).mpr hu) he hue
  refine ⟨(√(-⟪e, e⟫ₘ))⁻¹ • e, ?_, by simp [hue], fun i => by simp [ha i]⟩
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (minkowskiProduct (d := d)).toBilinForm.apply_inv_sqrt_neg_smul_self (x := e)
      (by simpa only [ContinuousLinearMap.toBilinForm_apply] using hneg)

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
    ∃ e : (minkowskiQuadraticForm (d := d)).IsometryEquiv
        (minkowskiQuadraticForm (d := d)),
      ∀ x, e (F x) = F' x := by
  let Q := minkowskiQuadraticForm (d := d)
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
        refine (congrArg (fun z : Vector d => Q z) (he x)).trans ?_
        simpa only [QuadraticMap.restrict_apply, Q, minkowskiQuadraticForm_apply] using
          (hGram x x).symm }
  have hnd : (Q.restrict F.range).Nondegenerate := by
    rw [nondegenerate_iff_radical_eq_bot, radical_eq_ker_polarBilin, Submodule.eq_bot_iff]
    intro x hx
    have hz (y : F.range) : ⟪(x : Vector d), (y : Vector d)⟫ₘ = 0 := by
      have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
      simp only [LinearMap.zero_apply, polarBilin_restrict, LinearMap.domRestrict₁₂_apply, Q,
        minkowskiQuadraticForm_def, LinearMap.BilinMap.polarBilin_toQuadraticMap,
        LinearMap.add_apply, LinearMap.flip_apply] at h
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
    ∃ e : (minkowskiQuadraticForm (d := d)).IsometryEquiv
        (minkowskiQuadraticForm (d := d)),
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

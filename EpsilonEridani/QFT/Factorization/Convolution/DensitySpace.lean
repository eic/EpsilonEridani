/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Weighted
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The Banach space of densities with a convergent Mellin transform

The densities on the momentum-fraction interval whose Mellin transform converges absolutely at a
real index `σ` are the functions integrable against `x ^ (σ - 1) dx` on `(0, 1]`. Their
almost-everywhere classes form the Banach space `DensitySpace σ = L¹((0, 1], x ^ (σ - 1) dx)`, on
which collinear evolution is posed as a linear evolution equation: `σ = 1` is the space of
densities with a finite number of partons, `σ = 2` that of densities with a finite momentum.

The Mellin transform at an index `N` with `σ ≤ Re N` is a bounded functional on this space, and
the transforms on the line `Re N = σ` determine the element. Convolution against a kernel `K` with
a convergent transform at `σ` is a bounded operator, which these functionals diagonalise with
eigenvalue `M[K](N)`.

## Main definitions

* `momentMeasure σ`: the measure `x ^ (σ - 1) dx` on `(0, 1]`.
* `DensitySpace σ`: the real Banach space `L¹((0, 1], x ^ (σ - 1) dx)`.
* `MellinDisConvergent.toDensitySpace`: the class of a density with a convergent transform at `σ`.
* `mellinDisL hN`: the Mellin transform at `N`, `σ ≤ Re N`, as a bounded functional.
* `mellinConvL hK`: the convolution `f ↦ K ⊗ f` as a bounded operator.

## Main results

* `integrable_momentMeasure_iff`: integrability against `momentMeasure σ` is convergence of the
  Mellin transform at `σ`.
* `DensitySpace.ext_mellinDisL`: an element is determined by its transforms on the line `Re N = σ`.
* `MellinDisConvergent.toDensitySpace_eq_iff`: two densities have the same class exactly when they
  agree almost everywhere on `(0, 1]`.
* `norm_mellinDisL_le`: the Mellin transform at `N`, `σ ≤ Re N`, has norm at most `1`;
  `norm_mellinDisL_apply_le` is the bound `‖M[f](N)‖ ≤ ‖f‖`.
* `mellinDisL_two_eq_ofReal`: at `N = 2` the functional is the momentum fraction `∫₀¹ x f(x) dx`.
* `momentMeasure_one`, `DensitySpace.norm_eq_integral_norm`: at `σ = 1` the measure is Lebesgue
  measure on `(0, 1]` and the norm is the unweighted `L¹` norm.
* `DensitySpace.integrableOn_coeFn`: for `σ ≤ 1` the elements are integrable on `(0, 1]`.
* `mellinDisL_mellinConvL`: `M[K ⊗ f](N) = M[K](N) M[f](N)`.
* `norm_mellinConvL_le`: the norm of `f ↦ K ⊗ f` is at most `∫₀¹ x ^ (σ - 1) |K x| dx`.
* `DensitySpace.dense_hasCompactSupport_contDiff`: for `0 < σ` the smooth functions of compact
  support are dense.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace EpsilonEridani.QFT.Factorization.Convolution

variable {f g K : ℝ → ℝ} {σ : ℝ} {N : ℂ}

/-! ### The weighted measure -/

/-- The measure `x ^ (σ - 1) dx` on the momentum-fraction interval `(0, 1]`, whose integral is the
Mellin transform at the real index `σ`. -/
def momentMeasure (σ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun x => ENNReal.ofReal (x ^ (σ - 1))

/-- Defining equation of `momentMeasure`. -/
theorem momentMeasure_def (σ : ℝ) :
    momentMeasure σ =
      (volume.restrict (Ioc 0 1)).withDensity fun x => ENNReal.ofReal (x ^ (σ - 1)) :=
  (rfl)

/-- At `σ = 1` the weight is one, and `momentMeasure 1` is Lebesgue measure on `(0, 1]`. -/
theorem momentMeasure_one : momentMeasure 1 = volume.restrict (Ioc 0 1) := by
  simp [momentMeasure_def]

/-- A function is integrable against `x ^ (σ - 1) dx` on `(0, 1]` exactly when its Mellin transform
converges at `σ`. -/
theorem integrable_momentMeasure_iff :
    Integrable f (momentMeasure σ) ↔ MellinDisConvergent f σ := by
  rw [momentMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp),
    mellinDisConvergent_iff_integrableOn_rpow_mul, Complex.ofReal_re]
  refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioc
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx.1.le _), smul_eq_mul]

/-- The integral against `momentMeasure σ` is the moment `∫₀¹ x ^ (σ - 1) f x dx`. -/
theorem integral_momentMeasure (f : ℝ → ℝ) (σ : ℝ) :
    ∫ x, f x ∂momentMeasure σ = ∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * f x := by
  rw [momentMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg hx.1.le _), smul_eq_mul]

/-- The null sets of `momentMeasure σ` are those of Lebesgue measure on `(0, 1]`. -/
theorem ae_momentMeasure (σ : ℝ) : ae (momentMeasure σ) = ae (volume.restrict (Ioc 0 1)) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le.antisymm
    (withDensity_absolutelyContinuous' (by fun_prop) ?_).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa using Real.rpow_pos_of_pos hx.1 _

/-- For `0 < σ` the measure `x ^ (σ - 1) dx` on `(0, 1]` is finite. -/
theorem isFiniteMeasure_momentMeasure (hσ : 0 < σ) : IsFiniteMeasure (momentMeasure σ) := by
  have h : Integrable (fun _ => (1 : ℝ)) (momentMeasure σ) :=
    integrable_momentMeasure_iff.2 <| by
      simpa using (mellinDisConvergent_rpow_iff (a := 0) (N := σ)).2 (by simpa using hσ)
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h

/-! ### The space of densities -/

/-- The Banach space `L¹((0, 1], x ^ (σ - 1) dx)` of almost-everywhere classes of densities whose
Mellin transform converges absolutely at the real index `σ`. -/
abbrev DensitySpace (σ : ℝ) : Type := Lp ℝ 1 (momentMeasure σ)

/-- The Mellin transform of an element of `DensitySpace σ` converges at every index with
`σ ≤ Re N`. -/
theorem DensitySpace.mellinDisConvergent (f : DensitySpace σ) (hN : σ ≤ N.re) :
    MellinDisConvergent f N :=
  (integrable_momentMeasure_iff.1 (L1.integrable_coeFn f)).of_re_le_re (by simpa using hN)

/-- The norm of `DensitySpace σ` is `∫₀¹ x ^ (σ - 1) |f x| dx`. -/
theorem DensitySpace.norm_eq (f : DensitySpace σ) :
    ‖f‖ = ∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |f x| := by
  simp only [L1.norm_eq_integral_norm, ← integral_momentMeasure, Real.norm_eq_abs]

/-- For `σ ≤ 1` an element of `DensitySpace σ` is integrable on `(0, 1]`. -/
theorem DensitySpace.integrableOn_coeFn (f : DensitySpace σ) (hσ : σ ≤ 1) :
    IntegrableOn f (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (mellinDisConvergent_one_iff_intervalIntegrable.1 (f.mellinDisConvergent (by simpa using hσ)))

/-- For `σ ≤ 1` the extension by zero of an element of `DensitySpace σ` is integrable. -/
theorem DensitySpace.integrable_indicator_coeFn (f : DensitySpace σ) (hσ : σ ≤ 1) :
    Integrable ((Ioc 0 1).indicator f) :=
  (f.integrableOn_coeFn hσ).integrable_indicator measurableSet_Ioc

/-- The norm of `DensitySpace 1` is the unweighted `L¹` norm `∫₀¹ |f x| dx`. -/
theorem DensitySpace.norm_eq_integral_norm (f : DensitySpace 1) :
    ‖f‖ = ∫ x in Ioc (0 : ℝ) 1, ‖f x‖ := by
  simp only [f.norm_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs]

/-- The class in `DensitySpace σ` of a density whose Mellin transform converges at `σ`. -/
def MellinDisConvergent.toDensitySpace (hf : MellinDisConvergent f σ) : DensitySpace σ :=
  (integrable_momentMeasure_iff.2 hf).toL1 f

/-- The class of `f` is represented by `f`. -/
theorem MellinDisConvergent.coeFn_toDensitySpace (hf : MellinDisConvergent f σ) :
    hf.toDensitySpace =ᵐ[volume.restrict (Ioc 0 1)] f := by
  rw [← ae_momentMeasure σ]
  exact Integrable.coeFn_toL1 _

/-- Two densities have the same class exactly when they agree almost everywhere on `(0, 1]`. -/
@[simp]
theorem MellinDisConvergent.toDensitySpace_eq_iff (hf : MellinDisConvergent f σ)
    (hg : MellinDisConvergent g σ) :
    hf.toDensitySpace = hg.toDensitySpace ↔ f =ᵐ[volume.restrict (Ioc 0 1)] g := by
  rw [← ae_momentMeasure σ]
  exact Integrable.toL1_eq_toL1_iff f g _ _

/-- The class of a representative of an element of `DensitySpace σ` is that element. -/
@[simp]
theorem DensitySpace.toDensitySpace_coeFn (f : DensitySpace σ) (hf : MellinDisConvergent f σ) :
    hf.toDensitySpace = f :=
  Integrable.toL1_coeFn f _

/-- The class of the zero density is zero. -/
@[simp]
theorem MellinDisConvergent.toDensitySpace_zero (h : MellinDisConvergent (fun _ => (0 : ℝ)) σ) :
    h.toDensitySpace = 0 :=
  (integrable_momentMeasure_iff.2 h).toL1_zero

/-- The class of a sum is the sum of the classes. -/
@[simp]
theorem MellinDisConvergent.toDensitySpace_add (hf : MellinDisConvergent f σ)
    (hg : MellinDisConvergent g σ) :
    (hf.add hg).toDensitySpace = hf.toDensitySpace + hg.toDensitySpace :=
  Integrable.toL1_add f g _ _

/-- The class of a negation is the negation of the class. -/
@[simp]
theorem MellinDisConvergent.toDensitySpace_neg (hf : MellinDisConvergent f σ) :
    hf.neg.toDensitySpace = -hf.toDensitySpace :=
  Integrable.toL1_neg f _

/-- The class of a difference is the difference of the classes. -/
@[simp]
theorem MellinDisConvergent.toDensitySpace_sub (hf : MellinDisConvergent f σ)
    (hg : MellinDisConvergent g σ) :
    (hf.sub hg).toDensitySpace = hf.toDensitySpace - hg.toDensitySpace :=
  Integrable.toL1_sub f g _ _

/-- The class of a scalar multiple is the scalar multiple of the class. -/
@[simp]
theorem MellinDisConvergent.toDensitySpace_const_mul (hf : MellinDisConvergent f σ) (c : ℝ) :
    (hf.const_mul c).toDensitySpace = c • hf.toDensitySpace :=
  Integrable.toL1_smul f _ c

/-- The norm of the class of `f` is `∫₀¹ x ^ (σ - 1) |f x| dx`. -/
theorem MellinDisConvergent.norm_toDensitySpace (hf : MellinDisConvergent f σ) :
    ‖hf.toDensitySpace‖ = ∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |f x| := by
  rw [DensitySpace.norm_eq]
  exact integral_congr_ae (hf.coeFn_toDensitySpace.mono fun x hx => by simp only [hx])

/-- For `0 < σ` the classes of smooth functions of compact support are dense in
`DensitySpace σ`. -/
theorem DensitySpace.dense_hasCompactSupport_contDiff (hσ : 0 < σ) :
    Dense {f : DensitySpace σ | ∃ g : ℝ → ℝ, f =ᵐ[volume.restrict (Ioc 0 1)] g ∧
      HasCompactSupport g ∧ ContDiff ℝ ∞ g} := by
  have := isFiniteMeasure_momentMeasure hσ
  simpa only [ae_momentMeasure] using
    Lp.dense_hasCompactSupport_contDiff (μ := momentMeasure σ) (F := ℝ) ENNReal.one_ne_top

/-! ### The Mellin transform as a bounded functional -/

/-- The Mellin transform `f ↦ M[f](N)` at an index with `σ ≤ Re N`, as a bounded real-linear
functional on `DensitySpace σ`. -/
def mellinDisL (hN : σ ≤ N.re) : DensitySpace σ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => mellinDis f N
      map_add' := fun f g => by
        rw [← mellinDis_add _ _ N (f.mellinDisConvergent hN) (g.mellinDisConvergent hN)]
        exact mellinDis_congr_ae (ae_momentMeasure σ ▸ Lp.coeFn_add f g) N
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Complex.real_smul, ← mellinDis_const_mul]
        exact mellinDis_congr_ae (ae_momentMeasure σ ▸ Lp.coeFn_smul c f) N }
    1 fun f => by
      rw [one_mul, f.norm_eq]
      refine norm_integral_le_of_norm_le ((mellinDisConvergent_iff_integrableOn_rpow_mul.1
        (f.mellinDisConvergent (N := σ) (by simp)).abs).congr_fun (fun x _ => by simp)
        measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by simpa))
        (abs_nonneg _)

/-- The functional `mellinDisL` is the Mellin transform of any representative. -/
theorem mellinDisL_apply (hN : σ ≤ N.re) (f : DensitySpace σ) : mellinDisL hN f = mellinDis f N :=
  (rfl)

/-- At `N = 2` the functional `mellinDisL` is the first moment `∫₀¹ x f(x) dx` of the density, the
momentum fraction it carries. -/
theorem mellinDisL_two_eq_ofReal (hσ : σ ≤ (2 : ℂ).re) (f : DensitySpace σ) :
    mellinDisL hσ f = ((∫ x in (0 : ℝ)..1, x * f x : ℝ) : ℂ) := by
  rw [mellinDisL_apply, (by norm_num : (2 : ℂ) = ((1 : ℕ) : ℂ) + 1),
    mellinDis_natCast_add_one_eq_ofReal, intervalIntegral.integral_of_le zero_le_one]
  simp only [pow_one]

/-- The functional `mellinDisL` on the class of `f` is the Mellin transform of `f`. -/
@[simp]
theorem mellinDisL_toDensitySpace (hN : σ ≤ N.re) (hf : MellinDisConvergent f σ) :
    mellinDisL hN hf.toDensitySpace = mellinDis f N :=
  mellinDis_congr_ae hf.coeFn_toDensitySpace N

/-- The functional `mellinDisL` has norm at most `1`. -/
theorem norm_mellinDisL_le (hN : σ ≤ N.re) : ‖mellinDisL hN‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Mellin transform at `N`, `σ ≤ Re N`, is bounded by the norm of the density. -/
theorem norm_mellinDisL_apply_le (hN : σ ≤ N.re) (f : DensitySpace σ) :
    ‖mellinDisL hN f‖ ≤ ‖f‖ := by
  simpa using (mellinDisL hN).le_of_opNorm_le (norm_mellinDisL_le hN) f

/-- An element of `DensitySpace σ` is determined by its Mellin transform on the line
`Re N = σ`. -/
theorem DensitySpace.ext_mellinDisL {f g : DensitySpace σ}
    (h : ∀ (N : ℂ) (hN : N.re = σ), mellinDisL hN.ge f = mellinDisL hN.ge g) : f = g := by
  refine Lp.ext (ae_momentMeasure σ ▸ ?_)
  exact (f.mellinDisConvergent (N := σ) (by simp)).ae_eq_of_mellinDis_eq_on_verticalLine
    (g.mellinDisConvergent (N := σ) (by simp)) fun N hN => h N hN

/-! ### Convolution as a bounded operator -/

/-- Convolution `f ↦ K ⊗ f` against a kernel whose Mellin transform converges at `σ`, as a bounded
operator on `DensitySpace σ`. -/
def mellinConvL (hK : MellinDisConvergent K σ) : DensitySpace σ →L[ℝ] DensitySpace σ :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (hK.mellinConv (f.mellinDisConvergent (N := σ) (by simp))).toDensitySpace
      map_add' := fun f g => by
        rw [← MellinDisConvergent.toDensitySpace_add, MellinDisConvergent.toDensitySpace_eq_iff,
          mellinConv_congr_ae .rfl (ae_momentMeasure σ ▸ Lp.coeFn_add f g)]
        exact mellinConv_add_right_ae hK (f.mellinDisConvergent (by simp))
          (g.mellinDisConvergent (by simp))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MellinDisConvergent.toDensitySpace_const_mul,
          MellinDisConvergent.toDensitySpace_eq_iff,
          mellinConv_congr_ae .rfl (ae_momentMeasure σ ▸ Lp.coeFn_smul c f), mellinConv_smul_right]
        exact .rfl }
    (∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |K x|) fun f => by
      rw [DensitySpace.norm_eq, DensitySpace.norm_eq]
      refine le_of_eq_of_le (integral_congr_ae ?_) (integral_rpow_mul_abs_mellinConv_le hK
        (f.mellinDisConvergent (by simp)))
      filter_upwards [(hK.mellinConv
        (f.mellinDisConvergent (N := σ) (by simp))).coeFn_toDensitySpace] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hx]

/-- The operator `mellinConvL` is represented by the convolution of representatives. -/
theorem coeFn_mellinConvL (hK : MellinDisConvergent K σ) (f : DensitySpace σ) :
    mellinConvL hK f =ᵐ[volume.restrict (Ioc 0 1)] mellinConv K f :=
  (hK.mellinConv (f.mellinDisConvergent (by simp))).coeFn_toDensitySpace

/-- The operator `mellinConvL` sends the class of `f` to the class of `K ⊗ f`. -/
@[simp]
theorem mellinConvL_toDensitySpace (hK : MellinDisConvergent K σ) (hf : MellinDisConvergent f σ) :
    mellinConvL hK hf.toDensitySpace = (hK.mellinConv hf).toDensitySpace := by
  refine Lp.ext (ae_momentMeasure σ ▸ (coeFn_mellinConvL hK _).trans ?_)
  rw [mellinConv_congr_ae .rfl hf.coeFn_toDensitySpace]
  exact (hK.mellinConv hf).coeFn_toDensitySpace.symm

/-- **The convolution theorem on `DensitySpace σ`**: `M[K ⊗ f](N) = M[K](N) M[f](N)`. -/
@[simp]
theorem mellinDisL_mellinConvL (hK : MellinDisConvergent K σ) (hN : σ ≤ N.re) (f : DensitySpace σ) :
    mellinDisL hN (mellinConvL hK f) = mellinDis K N * mellinDisL hN f := by
  rw [mellinDisL_apply, mellinDis_congr_ae (coeFn_mellinConvL hK f), mellinDisL_apply,
    mellinDis_mellinConv (hK.of_re_le_re (by simpa using hN)) (f.mellinDisConvergent hN)]

/-- The norm of the convolution operator is at most the weighted `L¹` norm of its kernel. -/
theorem norm_mellinConvL_le (hK : MellinDisConvergent K σ) :
    ‖mellinConvL hK‖ ≤ ∫ x in Ioc (0 : ℝ) 1, x ^ (σ - 1) * |K x| :=
  LinearMap.mkContinuous_norm_le _ (setIntegral_nonneg measurableSet_Ioc fun _ hx =>
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (abs_nonneg _)) _

end EpsilonEridani.QFT.Factorization.Convolution

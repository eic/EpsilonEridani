/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Mellin
public import EpsilonEridani.Mathematics.HalfLine
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrability.BasicExtensions
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# The half-plane of convergence of the Mellin transform on the unit interval

A collinear density is a real function `f` of the momentum fraction, supported in `[0, 1]` and
locally integrable on the momentum-fraction interval. Its Mellin transform
`mellinDis f N = ∫_{(0,1]} x ^ (N - 1) * f x dx` converges at `N` exactly when `f` lies in the
weighted space `L¹((0, 1], x ^ (Re N - 1) dx)`. This file studies the set of such `N`.

On `(0, 1]` the weight `x ^ (σ - 1)` decreases as `σ` grows, so convergence at `σ₀` implies
convergence at every `σ ≥ σ₀`: the domain of convergence is a right half-plane, the form the usual
strip of convergence takes on the unit interval. Its position is controlled by the behaviour of `f`
as `x → 0`: if `f x = O(x ^ (-b))` there, the transform converges and is holomorphic for
`b < Re N`. A density behaving like `x ^ (-1 - λ)` at small `x` thus has its moments from
`Re N > 1 + λ` on. For the bound itself this half-plane is maximal: `x ^ (-b)` has a convergent
transform exactly for `b < Re N`.

The endpoint `x = 1` does not move the half-plane, but it decides whether there is one: the weight
is bounded above and below there, so convergence at any `N` requires `f` to be integrable near `1`.
For `f` locally integrable on the open interval `(0, 1)` only, a bound
`f x = O((1 - x) ^ β)` as `x → 1⁻` with `-1 < β` supplies this.

Convergence and holomorphy are obtained from Mathlib's `mellin`, the transform on the half-line,
through the extension of `f` by zero, `Set.indicator (Set.Ioc 0 1) fun x => (f x : ℂ)`: the two
transforms agree, and converge at the same indices. For a density supported in `[0, 1]` this reads
`mellinDis f = mellin f`. The transforms of powers come from the `MellinIoc` section of
`Mathlib/Analysis/MellinTransform.lean`, which treats functions on `(0, 1]`.

## Main results

* `mellinDisConvergent_iff_integrableOn_rpow_mul`: convergence at `N` is membership of `f` in the
  weighted space `L¹((0, 1], x ^ (Re N - 1) dx)`; `mellinDisConvergent_iff_re`: it depends only
  on `Re N`.
* `mellinDisConvergent_natCast_add_one_iff`: at `N = n + 1`, `n : ℕ`, convergence is
  integrability of the moment integrand `x ^ n * f x` on `(0, 1]`;
  `mellinDisConvergent_natCast_add_one_iff_intervalIntegrable`: the same as interval integrability.
  `aestronglyMeasurable_cpow_natCast_add_one_mul_iff`, `ae_rpow_natCast_add_one_mul_abs_le_iff`:
  measurability and domination of the Mellin integrand at `n + 1` are those of the moment integrand.
* `MellinDisConvergent.of_re_le_re`, `isUpperSet_setOfPred_mellinDisConvergent`,
  `ordConnected_setOfPred_mellinDisConvergent`: convergence propagates to larger real parts, so the
  real points of convergence form an upper set, in particular an interval.
* `mellinDis_eq_mellin_indicator`, `mellinDisConvergent_iff_mellinConvergent_indicator`: the bridge
  to Mathlib's `mellin`, for values and for convergence; `mellinDis_eq_mellin_of_support_subset`,
  `mellinDisConvergent_iff_mellinConvergent_of_support_subset` for a density supported in
  `[0, 1]`.
* `mellinDisConvergent_of_isBigO_rpow`, `mellinDis_differentiableAt_of_isBigO_rpow`,
  `mellinDis_differentiableOn_of_isBigO_rpow`: if `f` is locally integrable on `(0, 1]` and
  `f x = O(x ^ (-b))` as `x → 0⁺`, the transform converges and is holomorphic on `b < Re N`.
* `mellinDisConvergent_of_isBigO_rpow_of_isBigO_one_sub_rpow`,
  `mellinDis_differentiableOn_of_isBigO_rpow_of_isBigO_one_sub_rpow`: convergence and holomorphy on
  `b < Re N` from the bounds at the two endpoints, for `f` locally integrable on `(0, 1)`.
* `MellinDisConvergent.integrableAtFilter_nhdsLT_one`,
  `mellinDisConvergent_iff_integrableAtFilter_nhdsLT_one`: convergence at some `N` forces
  integrability near `1`, and on the half-plane of the small-`x` bound the two are equivalent.
* `mellinDisConvergent_of_rpow_neg_mul_of_isBounded`,
  `mellinDisConvergent_of_rpow_neg_mul_lipschitzOnWith`: in particular the transform of
  `x ^ (-α) g x` converges for `α < Re N` when `g` is measurable and bounded, or Lipschitz, on
  `(0, 1]`.
* `mellinDis_rpow`, `mellinDisConvergent_rpow_iff`: `x ^ a` has the transform `1 / (N + a)`, and
  converges exactly on `0 < Re N + a`; with `a = -b` this shows the half-plane above is maximal.

## References

* F. J. Ynduráin, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Asymptotics Topology

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

variable {f : ℝ → ℝ}

/-!
## The weighted spaces
-/

/-- Convergence of the Mellin transform on the unit interval forces `f` to be
a.e.-strongly-measurable on `(0, 1]`. -/
theorem MellinDisConvergent.aestronglyMeasurable {N : ℂ} (h : MellinDisConvergent f N) :
    AEStronglyMeasurable f (volume.restrict (Ioc 0 1)) := by
  have h' : AEStronglyMeasurable (fun x => (f x : ℂ)) (volume.restrict (Ioc 0 1)) :=
    aestronglyMeasurable_of_integrableOn_cpow_smul measurableSet_Ioc Ioc_subset_Ioi_self
      (c := N - 1) (by simpa only [smul_eq_mul] using mellinDisConvergent_def.mp h)
  simpa only [Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable h'

/-- On `(0, 1]` the integrand of `mellinDis` is that of `mellin` for the extension of `f` by
zero. -/
private theorem eqOn_indicator_smul (f : ℝ → ℝ) (N : ℂ) :
    EqOn (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f x : ℂ))
      (fun x : ℝ => (x : ℂ) ^ (N - 1) • (Ioc 0 1).indicator (fun x => (f x : ℂ)) x) (Ioc 0 1) :=
  fun x hx => by dsimp only; rw [indicator_of_mem hx, smul_eq_mul]

/-- The Mellin transform on the unit interval converges at `N` exactly when `f` lies in the
weighted space `L¹((0, 1], x ^ (Re N - 1) dx)`. In particular convergence depends on `N` only
through its real part. -/
theorem mellinDisConvergent_iff_integrableOn_rpow_mul {N : ℂ} :
    MellinDisConvergent f N ↔ IntegrableOn (fun x => x ^ (N.re - 1) * f x) (Ioc 0 1) := by
  -- Either side makes `f` measurable on `(0, 1]`; given that, the statement is Mathlib's
  -- `mellin_convergent_iff_norm` for the extension of `f` by zero.
  suffices key : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)) →
      (MellinDisConvergent f N ↔ IntegrableOn (fun x => x ^ (N.re - 1) * f x) (Ioc 0 1)) from
    ⟨fun h => (key h.aestronglyMeasurable).mp h, fun h => (key <|
      aestronglyMeasurable_of_integrableOn_rpow_smul measurableSet_Ioc Ioc_subset_Ioi_self
        (σ := N.re - 1) (by simpa only [smul_eq_mul] using h)).mpr h⟩
  intro hf
  have hg : AEStronglyMeasurable ((Ioc 0 1).indicator fun x => (f x : ℂ))
      (volume.restrict (Ioi 0)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hf
  -- On `(0, 1]` the integrand of `mellinDis` is that of `mellin` for the extension by zero.
  have h₁ : MellinDisConvergent f N ↔ IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (N - 1) • (Ioc 0 1).indicator (fun x => (f x : ℂ)) x) (Ioc 0 1) :=
    mellinDisConvergent_def.trans <| integrableOn_congr_fun (eqOn_indicator_smul f N)
      measurableSet_Ioc
  have h₂ : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (N - 1) • (Ioc 0 1).indicator (fun x => (f x : ℂ)) x) (Ioc 0 1) ↔
      IntegrableOn (fun x : ℝ => x ^ (N.re - 1) * ‖(Ioc 0 1).indicator (fun x => (f x : ℂ)) x‖)
        (Ioc 0 1) :=
    mellin_convergent_iff_norm Ioc_subset_Ioi_self measurableSet_Ioc hg
  have h₃ : IntegrableOn
      (fun x : ℝ => x ^ (N.re - 1) * ‖(Ioc 0 1).indicator (fun x => (f x : ℂ)) x‖) (Ioc 0 1) ↔
      IntegrableOn (fun x => ‖x ^ (N.re - 1) * f x‖) (Ioc 0 1) :=
    integrableOn_congr_fun (fun x hx => by
      rw [indicator_of_mem hx, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hx.1 _).le]) measurableSet_Ioc
  have h₄ : IntegrableOn (fun x => ‖x ^ (N.re - 1) * f x‖) (Ioc 0 1) ↔
      IntegrableOn (fun x => x ^ (N.re - 1) * f x) (Ioc 0 1) :=
    integrable_norm_iff <| (measurable_id.pow_const _).aestronglyMeasurable.mul hf
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- At Mellin index one, absolute convergence is ordinary integrability on the unit interval. -/
theorem mellinDisConvergent_one_iff_intervalIntegrable :
    MellinDisConvergent f 1 ↔ IntervalIntegrable f volume 0 1 := by
  simp only [mellinDisConvergent_iff_integrableOn_rpow_mul, Complex.one_re, sub_self,
    Real.rpow_zero, one_mul, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]

/-- At the Mellin index `n + 1`, `n : ℕ`, absolute convergence is integrability of the `n`-th
moment integrand `x ^ n * f x` on the unit interval. -/
theorem mellinDisConvergent_natCast_add_one_iff {n : ℕ} :
    MellinDisConvergent f ((n : ℂ) + 1) ↔ IntegrableOn (fun x => x ^ n * f x) (Ioc 0 1) := by
  simp only [mellinDisConvergent_iff_integrableOn_rpow_mul, Complex.add_re, Complex.natCast_re,
    Complex.one_re, add_sub_cancel_right, Real.rpow_natCast]

/-- At the Mellin index `n + 1`, `n : ℕ`, absolute convergence is interval integrability of the
`n`-th moment integrand `x ^ n * f x` from `0` to `1`. -/
theorem mellinDisConvergent_natCast_add_one_iff_intervalIntegrable {n : ℕ} :
    MellinDisConvergent f ((n : ℂ) + 1) ↔
      IntervalIntegrable (fun x => x ^ n * f x) volume 0 1 := by
  rw [mellinDisConvergent_natCast_add_one_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]

/-- At the Mellin index `n + 1`, `n : ℕ`, the Mellin integrand of `f` is almost everywhere strongly
measurable exactly when the `n`-th moment integrand `x ^ n * f x` is. -/
theorem aestronglyMeasurable_cpow_natCast_add_one_mul_iff {n : ℕ} {μ : Measure ℝ} :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ ((n : ℂ) + 1 - 1) * (f x : ℂ)) μ ↔
      AEStronglyMeasurable (fun x => x ^ n * f x) μ := by
  rw [← Complex.isometry_ofReal.isEmbedding.aestronglyMeasurable_comp_iff]
  simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow]

/-- At the Mellin index `n + 1`, `n : ℕ`, a bound on the weighted absolute values
`x ^ (Re N - 1) * |g x s|` for almost every `x ∈ (0, 1]`, uniform in a parameter `s ∈ S`, is a bound
on the absolute values of the `n`-th moment integrand `x ^ n * g x s`. -/
theorem ae_rpow_natCast_add_one_mul_abs_le_iff {σ : Type*} {n : ℕ} {g : ℝ → σ → ℝ} {S : Set σ}
    {bound : ℝ → ℝ} :
    (∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ S,
        x ^ (((n : ℂ) + 1).re - 1) * |g x s| ≤ bound x) ↔
      ∀ᵐ x ∂volume.restrict (Ioc 0 1), ∀ s ∈ S, |x ^ n * g x s| ≤ bound x := by
  refine Filter.eventually_congr <| (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, add_sub_cancel_right,
    Real.rpow_natCast, abs_mul, abs_pow, abs_of_pos hx.1]

/-- The absolute value of a density with a convergent Mellin transform also converges. -/
theorem MellinDisConvergent.abs {N : ℂ} (hf : MellinDisConvergent f N) :
    MellinDisConvergent (fun x => |f x|) N := by
  rw [mellinDisConvergent_iff_integrableOn_rpow_mul] at hf ⊢
  refine hf.norm.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]

/-- Convergence of the Mellin transform depends only on the real part of the index. -/
theorem mellinDisConvergent_iff_re {N : ℂ} :
    MellinDisConvergent f N ↔ MellinDisConvergent f N.re := by
  rw [mellinDisConvergent_iff_integrableOn_rpow_mul, mellinDisConvergent_iff_integrableOn_rpow_mul,
    Complex.ofReal_re]

/-!
## The domain of convergence is a right half-plane
-/

/-- Convergence propagates to larger real parts. -/
theorem MellinDisConvergent.of_re_le_re {N M : ℂ} (h : MellinDisConvergent f N)
    (hNM : N.re ≤ M.re) : MellinDisConvergent f M := by
  rw [mellinDisConvergent_iff_integrableOn_rpow_mul] at h ⊢
  simp only [← smul_eq_mul] at h ⊢
  exact h.rpow_smul_Ioc_of_le (by linarith)

/-- The real indices at which the Mellin transform on the unit interval converges form an upper
set. -/
theorem isUpperSet_setOfPred_mellinDisConvergent (f : ℝ → ℝ) :
    IsUpperSet {σ : ℝ | MellinDisConvergent f σ} := fun σ τ hστ hσ =>
  MellinDisConvergent.of_re_le_re hσ (by simpa using hστ)

/-- The real indices at which the Mellin transform on the unit interval converges form an
interval. -/
theorem ordConnected_setOfPred_mellinDisConvergent (f : ℝ → ℝ) :
    {σ : ℝ | MellinDisConvergent f σ}.OrdConnected :=
  (isUpperSet_setOfPred_mellinDisConvergent f).ordConnected

/-!
## The bridge to Mathlib's Mellin transform
-/

/-- The Mellin transform on the unit interval is Mathlib's Mellin transform on the half-line of
the restriction of `f` to `(0, 1]`, extended by zero. -/
theorem mellinDis_eq_mellin_indicator (f : ℝ → ℝ) (N : ℂ) :
    mellinDis f N = mellin ((Ioc 0 1).indicator fun x => (f x : ℂ)) N := by
  rw [mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self, mellinDis_def]
  · exact setIntegral_congr_fun measurableSet_Ioc (eqOn_indicator_smul f N)
  · intro x hx
    rw [indicator_of_notMem hx.2, smul_zero]

/-- The Mellin transform on the unit interval converges at `N` exactly when Mathlib's Mellin
transform of the extension of `f` by zero converges at `N`. -/
theorem mellinDisConvergent_iff_mellinConvergent_indicator {N : ℂ} :
    MellinDisConvergent f N ↔ MellinConvergent ((Ioc 0 1).indicator fun x => (f x : ℂ)) N := by
  rw [mellinDisConvergent_def, MellinConvergent,
    integrableOn_congr_fun (eqOn_indicator_smul f N) measurableSet_Ioc]
  refine ⟨fun h => h.of_forall_sdiff_eq_zero measurableSet_Ioi fun x hx => ?_,
    fun h => h.mono_set Ioc_subset_Ioi_self⟩
  rw [indicator_of_notMem hx.2, smul_zero]

/-- For a function vanishing on `(1, ∞)`, in particular for a density supported in `[0, 1]`, the
Mellin transform on the unit interval is Mathlib's Mellin transform on the half-line. -/
theorem mellinDis_eq_mellin_of_support_subset (hf : Function.support f ⊆ Iic 1) (N : ℂ) :
    mellinDis f N = mellin (fun x => (f x : ℂ)) N := by
  rw [mellinDis_eq_mellin_indicator, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    rw [eqOn_indicator_Ioc_Ioi_of_support_subset (g := fun x => (f x : ℂ))
      ((Function.support_comp_subset Complex.ofReal_zero f).trans hf) hx]

/-- For a function vanishing on `(1, ∞)`, in particular for a density supported in `[0, 1]`, the
Mellin transform on the unit interval converges at `N` exactly when Mathlib's Mellin transform on
the half-line does. -/
theorem mellinDisConvergent_iff_mellinConvergent_of_support_subset
    (hf : Function.support f ⊆ Iic 1) {N : ℂ} :
    MellinDisConvergent f N ↔ MellinConvergent (fun x => (f x : ℂ)) N := by
  rw [mellinDisConvergent_iff_mellinConvergent_indicator, MellinConvergent, MellinConvergent]
  exact integrableOn_congr_fun (fun x hx => by
    rw [eqOn_indicator_Ioc_Ioi_of_support_subset (g := fun x => (f x : ℂ))
      ((Function.support_comp_subset Complex.ofReal_zero f).trans hf) hx]) measurableSet_Ioi

/-!
## Convergence and holomorphy from the small-`x` behaviour
-/

/-- The extension by zero of `f` from `(0, 1]`, as a complex function, is locally integrable on
`(0, ∞)` when `f` is locally integrable on `(0, 1]`. -/
private theorem locallyIntegrableOn_indicator_ofReal (hf : LocallyIntegrableOn f (Ioc 0 1)) :
    LocallyIntegrableOn ((Ioc 0 1).indicator fun x => (f x : ℂ)) (Ioi 0) :=
  (Complex.ofRealCLM.locallyIntegrableOn_comp hf).indicator_Ioc_Ioi

/-- **Convergence from the small-`x` bound.** If `f` is locally integrable on `(0, 1]` and
`f x = O(x ^ (-b))` as `x → 0⁺`, the Mellin transform on the unit interval converges on the
half-plane `b < Re N`. For a density behaving like `x ^ (-1 - λ)` at small `x` this is the
half-plane `1 + λ < Re N`. -/
theorem mellinDisConvergent_of_isBigO_rpow (hf : LocallyIntegrableOn f (Ioc 0 1)) {b : ℝ}
    (hb : f =O[𝓝[>] 0] fun x => x ^ (-b)) {N : ℂ} (hN : b < N.re) :
    MellinDisConvergent f N :=
  mellinDisConvergent_iff_mellinConvergent_indicator.mpr <|
    mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_indicator_ofReal hf)
      (indicator_Ioc_isBigO_atTop 0 1 _ _) (lt_add_one N.re)
      ((Complex.isBigO_ofReal_left.mpr hb).indicator_Ioc_nhdsGT one_pos) hN

/-- The Mellin transform of a density `f x = x ^ (-α) g x` on `(0, 1]`, with `g` measurable and
bounded on `(0, 1]`, converges for `α < Re N`. -/
theorem mellinDisConvergent_of_rpow_neg_mul_of_isBounded {g : ℝ → ℝ} {α : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 1)))
    (hgb : Bornology.IsBounded (g '' Ioc 0 1))
    (hfg : EqOn f (fun x => x ^ (-α) * g x) (Ioc 0 1)) {N : ℂ} (hN : α < N.re) :
    MellinDisConvergent f N := by
  obtain ⟨C, hC⟩ := hgb.exists_norm_le
  have hpow : IntegrableOn (fun x : ℝ => x ^ (N.re - 1 - α)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hf : EqOn (fun x => x ^ (N.re - 1 - α) * g x) (fun x => x ^ (N.re - 1) * f x) (Ioc 0 1) :=
    fun x hx => by simp only [hfg hx, sub_eq_add_neg _ α, Real.rpow_add hx.1, mul_assoc]
  refine mellinDisConvergent_iff_integrableOn_rpow_mul.2
    (IntegrableOn.congr_fun ?_ hf measurableSet_Ioc)
  refine hpow.mul_bdd (c := C) hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC _ (mem_image_of_mem g hx)

/-- The Mellin transform of a density `f x = x ^ (-α) g x` on `(0, 1]`, with `g` Lipschitz on
`(0, 1]`, converges for `α < Re N`. -/
theorem mellinDisConvergent_of_rpow_neg_mul_lipschitzOnWith {g : ℝ → ℝ} {α : ℝ} {L : NNReal}
    (hg : LipschitzOnWith L g (Ioc 0 1)) (hfg : EqOn f (fun x => x ^ (-α) * g x) (Ioc 0 1)) {N : ℂ}
    (hN : α < N.re) : MellinDisConvergent f N := by
  obtain ⟨G, hG, hgG⟩ := hg.extend_real
  exact mellinDisConvergent_of_rpow_neg_mul_of_isBounded
    (hg.continuousOn.aestronglyMeasurable measurableSet_Ioc)
    (hgG.image_eq ▸ hG.isBounded_image (Metric.isBounded_Ioc 0 1)) hfg hN

/-- **Holomorphy from the small-`x` bound.** Under the hypotheses of
`mellinDisConvergent_of_isBigO_rpow`, `mellinDis f` is complex differentiable at every `N` with
`b < Re N`. -/
theorem mellinDis_differentiableAt_of_isBigO_rpow (hf : LocallyIntegrableOn f (Ioc 0 1)) {b : ℝ}
    (hb : f =O[𝓝[>] 0] fun x => x ^ (-b)) {N : ℂ} (hN : b < N.re) :
    DifferentiableAt ℂ (mellinDis f) N := by
  rw [funext (mellinDis_eq_mellin_indicator f)]
  exact mellin_differentiableAt_of_isBigO_rpow (locallyIntegrableOn_indicator_ofReal hf)
    (indicator_Ioc_isBigO_atTop 0 1 _ _) (lt_add_one N.re)
    ((Complex.isBigO_ofReal_left.mpr hb).indicator_Ioc_nhdsGT one_pos) hN

/-- Holomorphy on the half-plane: `mellinDis f` is differentiable on `{N | b < N.re}`. -/
theorem mellinDis_differentiableOn_of_isBigO_rpow (hf : LocallyIntegrableOn f (Ioc 0 1)) {b : ℝ}
    (hb : f =O[𝓝[>] 0] fun x => x ^ (-b)) :
    DifferentiableOn ℂ (mellinDis f) {N | b < N.re} := fun _ hN =>
  (mellinDis_differentiableAt_of_isBigO_rpow hf hb hN).differentiableWithinAt

/-!
## The endpoint `x = 1`
-/

/-- **Convergence from the bounds at the two endpoints.** If `f` is locally integrable on the open
interval `(0, 1)`, `f x = O(x ^ (-b))` as `x → 0⁺` and `f x = O((1 - x) ^ β)` as `x → 1⁻` with
`-1 < β`, the Mellin transform on the unit interval converges on the half-plane `b < Re N`. -/
theorem mellinDisConvergent_of_isBigO_rpow_of_isBigO_one_sub_rpow
    (hf : LocallyIntegrableOn f (Ioo 0 1)) {b β : ℝ} (h0 : f =O[𝓝[>] 0] fun x => x ^ (-b))
    (hβ : -1 < β) (h1 : f =O[𝓝[<] 1] fun x => (1 - x) ^ β) {N : ℂ} (hN : b < N.re) :
    MellinDisConvergent f N :=
  mellinDisConvergent_of_isBigO_rpow (hf.Ioc_of_isBigO_sub_rpow hβ h1) h0 hN

/-- **Holomorphy from the bounds at the two endpoints.** Under the hypotheses of
`mellinDisConvergent_of_isBigO_rpow_of_isBigO_one_sub_rpow`, `mellinDis f` is differentiable on
`{N | b < N.re}`. -/
theorem mellinDis_differentiableOn_of_isBigO_rpow_of_isBigO_one_sub_rpow
    (hf : LocallyIntegrableOn f (Ioo 0 1)) {b β : ℝ} (h0 : f =O[𝓝[>] 0] fun x => x ^ (-b))
    (hβ : -1 < β) (h1 : f =O[𝓝[<] 1] fun x => (1 - x) ^ β) :
    DifferentiableOn ℂ (mellinDis f) {N | b < N.re} :=
  mellinDis_differentiableOn_of_isBigO_rpow (hf.Ioc_of_isBigO_sub_rpow hβ h1) h0

/-- Convergence of the Mellin transform at any index forces `f` to be integrable near `1` from the
left, since the weight `x ^ (N - 1)` tends to `1` there. -/
theorem MellinDisConvergent.integrableAtFilter_nhdsLT_one {N : ℂ} (h : MellinDisConvergent f N) :
    IntegrableAtFilter f (𝓝[<] 1) := by
  have hO : f =O[𝓝[<] 1] fun x => x ^ (N.re - 1) * f x := by
    have hw : Tendsto (fun x : ℝ => x ^ (-(N.re - 1))) (𝓝[<] 1) (𝓝 1) := by
      simpa only [Real.one_rpow] using ((Real.continuousAt_rpow_const 1 (-(N.re - 1))
        (Or.inl one_ne_zero)).tendsto).mono_left nhdsWithin_le_nhds
    refine ((hw.isBigO_one ℝ).mul (isBigO_refl (fun x => x ^ (N.re - 1) * f x) _)).congr' ?_
      (.of_forall fun x => one_mul _)
    filter_upwards [Ioo_mem_nhdsLT one_pos] with x hx
    rw [← mul_assoc, ← Real.rpow_add hx.1, neg_add_cancel, Real.rpow_zero, one_mul]
  have hmem : Ioc (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioc_mem_nhdsLT one_pos
  exact hO.integrableAtFilter ⟨_, hmem, h.aestronglyMeasurable⟩
    ⟨_, hmem, mellinDisConvergent_iff_integrableOn_rpow_mul.1 h⟩

/-- On the half-plane `b < Re N` of the small-`x` bound `f x = O(x ^ (-b))`, the Mellin transform of
a function locally integrable on `(0, 1)` converges exactly when the function is integrable near `1`
from the left. -/
theorem mellinDisConvergent_iff_integrableAtFilter_nhdsLT_one
    (hf : LocallyIntegrableOn f (Ioo 0 1)) {b : ℝ} (h0 : f =O[𝓝[>] 0] fun x => x ^ (-b)) {N : ℂ}
    (hN : b < N.re) : MellinDisConvergent f N ↔ IntegrableAtFilter f (𝓝[<] 1) :=
  ⟨fun h => h.integrableAtFilter_nhdsLT_one, fun h =>
    mellinDisConvergent_of_isBigO_rpow ((locallyIntegrableOn_Ioc_iff one_pos).2 ⟨hf, h⟩) h0 hN⟩

/-!
## Powers
-/

/-- The extension by zero of the real power `x ^ a` from `(0, 1]` is the complex one of Mathlib's
`hasMellin_cpow_Ioc`. -/
private theorem indicator_rpow_eq_indicator_cpow (a : ℝ) :
    ((Ioc 0 1).indicator fun x : ℝ => ((x ^ a : ℝ) : ℂ)) =
      (Ioc 0 1).indicator fun x : ℝ => (x : ℂ) ^ (a : ℂ) :=
  indicator_congr fun _ hx => Complex.ofReal_cpow hx.1.le a

/-- The Mellin transform of `x ^ a` on the unit interval is `1 / (N + a)` for `0 < Re N + a`;
this is Mathlib's `hasMellin_cpow_Ioc`. -/
theorem mellinDis_rpow {a : ℝ} {N : ℂ} (hN : 0 < N.re + a) :
    mellinDis (fun x => x ^ a) N = 1 / (N + a) := by
  rw [mellinDis_eq_mellin_indicator, indicator_rpow_eq_indicator_cpow]
  exact (hasMellin_cpow_Ioc a (by simpa using hN)).2

/-- The function `x ^ a` has a convergent Mellin transform on `(0, 1]` exactly when
`0 < Re N + a`. With `a = -b`, this shows that for the bound `f x = O(x ^ (-b))` the half-plane of
`mellinDisConvergent_of_isBigO_rpow` cannot be enlarged. -/
@[simp]
theorem mellinDisConvergent_rpow_iff {a : ℝ} {N : ℂ} :
    MellinDisConvergent (fun x => x ^ a) N ↔ 0 < N.re + a := by
  refine ⟨fun h => ?_, fun hN => ?_⟩
  · -- Necessity: `x ^ (Re N - 1 + a)` is integrable near `0` only for `-1 < Re N - 1 + a`.
    rw [mellinDisConvergent_iff_integrableOn_rpow_mul, integrableOn_Ioc_iff_integrableOn_Ioo,
      integrableOn_congr_fun (g := fun x => x ^ (N.re - 1 + a)) (fun x hx => by
        dsimp only; rw [← Real.rpow_add hx.1]) measurableSet_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h
    linarith
  · -- Sufficiency: Mathlib's `hasMellin_cpow_Ioc`.
    rw [mellinDisConvergent_iff_mellinConvergent_indicator, indicator_rpow_eq_indicator_cpow]
    exact (hasMellin_cpow_Ioc a (by simpa using hN)).1

/-- A finite linear combination of real powers has a convergent Mellin transform on the common
half-plane of the powers. -/
theorem mellinDisConvergent_finsetSum_const_mul_rpow {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    {N : ℂ} (hN : ∀ i ∈ s, 0 < N.re + a i) :
    MellinDisConvergent (fun x => ∑ i ∈ s, c i * x ^ a i) N :=
  mellinDisConvergent_finsetSum s fun i hi =>
    (mellinDisConvergent_rpow_iff.mpr (hN i hi)).const_mul _

/-- On the common half-plane of the powers, the Mellin transform of a finite linear combination
of real powers is the same linear combination of their transforms. -/
theorem mellinDis_finsetSum_const_mul_rpow {ι : Type*} (s : Finset ι) (c a : ι → ℝ) {N : ℂ}
    (hN : ∀ i ∈ s, 0 < N.re + a i) :
    mellinDis (fun x => ∑ i ∈ s, c i * x ^ a i) N = ∑ i ∈ s, (c i : ℂ) / (N + a i) := by
  rw [mellinDis_finsetSum s _ N fun i hi =>
    (mellinDisConvergent_rpow_iff.mpr (hN i hi)).const_mul _]
  exact Finset.sum_congr rfl fun i hi => by
    rw [mellinDis_const_mul, mellinDis_rpow (hN i hi), mul_one_div]

end Convolution
end Factorization
end QFT
end EpsilonEridani

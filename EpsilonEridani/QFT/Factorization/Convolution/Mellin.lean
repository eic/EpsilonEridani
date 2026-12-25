/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Fragmentation.Basic
public import EpsilonEridani.Particles.Parton.PDF.Basic
/-!

# The Mellin transform on the momentum-fraction interval

By the convolution theorem in `EpsilonEridani.QFT.Factorization.Convolution.Algebra`, the
Mellin transform turns collinear convolution into a pointwise product. This makes moment space
the natural home of evolution: the integro-differential DGLAP equation becomes, for each value
of the Mellin index, an ordinary differential equation in `Q ^ 2` whose coefficients are the
anomalous dimensions.

## Conventions

- **The transform.** `mellinDis f N = ∫_{(0,1]} x ^ (N - 1) * f x dx`. This is the DIS/literature
  convention: the momentum sum rule sits at `N = 2` and the number sum rule at `N = 1`.
- **Relation to `mellinMoment`.** The repository's
  `EpsilonEridani.Particles.Parton.PDF.mellinMoment f n` is `∫_{[0,1]} x ^ n * f x dx`, i.e. the
  *shifted* index: `mellinMoment f n = mellinDis f (n + 1)`
  (`mellinDis_eq_mellinMoment`). In particular the momentum sum rule is `mellinMoment f 1`, which
  is `mellinDis f 2`. Both conventions are in use in the literature and mixing them is a standing
  source of off-by-one errors; every statement below is in terms of `N`, with the `n + 1` bridge
  proved once.
- **The domain is `(0,1]`, not `[0,1]`.** The weight `x ^ (N - 1)` is singular at `0`, so the
  transform must be an integral over `Set.Ioc 0 1`; `mellinMoment` uses `Set.Icc 0 1`, which is
  harmless there (the integrand is bounded near `0` for `n : ℕ`) but not here. The two agree
  whenever both are defined, because `{0}` is a null set.
- **Complex powers.** `(x : ℂ) ^ (N - 1)` is `Complex.cpow`, which has a branch cut on the
  negative reals; on the domain `(0,1]` it is well behaved, which is why the domain is kept
  visible in every statement.

## Which transform

Mathlib's `mellin` (`Mathlib/Analysis/MellinTransform.lean`) integrates over `Set.Ioi 0`, at the
cost of extending each distribution by zero to `(0, ∞)`. The transform here is defined directly on
the DIS domain. `EpsilonEridani.QFT.Factorization.Convolution.Strip` supplies the bridge
`mellinDis f N = mellin (Set.indicator (Set.Ioc 0 1) fun x => (f x : ℂ)) N`. It also
characterises convergence at `N` as `f ∈ L¹((0, 1], x ^ (Re N - 1) dx)` and shows that it
propagates to larger `Re N`, so that the real points of convergence form an upper set. For `f`
locally integrable on `(0, 1]` with `f x = O(x ^ (-b))` as `x → 0⁺`, it proves convergence and
holomorphy on the half-plane `b < Re N`.

## Scope

The convolution theorem in `EpsilonEridani.QFT.Factorization.Convolution.Algebra` is for
*integrable* coefficient functions. Physical splitting
kernels have `1 / (1 - z)` endpoint singularities regulated by plus-distributions; those are not
functions `ℝ → ℝ`, and their convolution theorem is proved for coefficient functionals in
`EpsilonEridani.QFT.Factorization.Convolution.Functional`
(`CoefficientFunctional.mellinDis_convolve_plusOneMinus`).

## Table of contents

- A. The transform and its convergence strip
- B. Linearity
- C. Real and natural indices and the bridges to `mellinMoment` and `zMoment`

-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Convolution

/-!

## A. The transform and its convergence strip

-/

/-- The DIS Mellin transform of a real distribution supported on `(0,1]`:
`mellinDis f N = ∫_{(0,1]} x ^ (N - 1) * f x dx`, with the index convention in which the momentum
sum rule sits at `N = 2`. The value is complex because the index is; the argument is real because
parton distributions are. -/
def mellinDis (f : ℝ → ℝ) (N : ℂ) : ℂ :=
  ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (N - 1) * (f x : ℂ)

/-- `f` has an absolutely convergent Mellin transform at index `N`. For a distribution behaving
like `x ^ (-lam)` as `x → 0` this holds exactly on the half plane `lam < Re N`, so the "strip" of
the convolution theorem is a genuine constraint and not a formality. -/
def MellinDisConvergent (f : ℝ → ℝ) (N : ℂ) : Prop :=
  MeasureTheory.IntegrableOn
    (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f x : ℂ)) (Set.Ioc (0 : ℝ) 1)

/-- `MellinDisConvergent` unfolded: integrability of the complex integrand on `(0, 1]`. -/
theorem mellinDisConvergent_def {f : ℝ → ℝ} {N : ℂ} :
    MellinDisConvergent f N ↔
      MeasureTheory.IntegrableOn (fun x : ℝ => (x : ℂ) ^ (N - 1) * (f x : ℂ)) (Set.Ioc (0 : ℝ) 1) :=
  (Iff.rfl)

/-- `mellinDis` unfolded: the integral of the complex integrand over `(0, 1]`. -/
theorem mellinDis_def {f : ℝ → ℝ} {N : ℂ} :
    mellinDis f N = ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (N - 1) * (f x : ℂ) :=
  (rfl)

/-- The Mellin transform of the zero distribution vanishes. -/
lemma mellinDis_zero (N : ℂ) : mellinDis (fun _ => 0) N = 0 := by
  simp [mellinDis]

/-- Absolute convergence on the unit interval depends only on the almost-everywhere class
of the density. -/
theorem mellinDisConvergent_congr_ae {f g : ℝ → ℝ} {N : ℂ}
    (h : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 1)] g) :
    MellinDisConvergent f N ↔ MellinDisConvergent g N := by
  rw [mellinDisConvergent_def, mellinDisConvergent_def]
  exact MeasureTheory.integrableOn_congr_fun_ae (h.mono fun x hx => by simp only [hx])

/-- The Mellin transform on the unit interval depends only on the almost-everywhere class
of the density, at every index. -/
theorem mellinDis_congr_ae {f g : ℝ → ℝ}
    (h : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 1)] g) (N : ℂ) :
    mellinDis f N = mellinDis g N := by
  rw [mellinDis_def, mellinDis_def]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [h] with x hx using by rw [hx]

/-!

## B. Linearity

-/

/-- The Mellin transform is homogeneous. No convergence hypothesis is needed: both sides are the
same Bochner integral. -/
lemma mellinDis_const_mul (c : ℝ) (f : ℝ → ℝ) (N : ℂ) :
    mellinDis (fun x => c * f x) N = (c : ℂ) * mellinDis f N := by
  have h : (fun x : ℝ => (x : ℂ) ^ (N - 1) * ((c * f x : ℝ) : ℂ))
      = fun x : ℝ => (c : ℂ) • ((x : ℂ) ^ (N - 1) * (f x : ℂ)) := by
    funext x
    simp only [Complex.ofReal_mul, smul_eq_mul]
    ring
  rw [mellinDis, h, MeasureTheory.integral_smul, mellinDis, smul_eq_mul]

/-- The zero density has a convergent Mellin transform at every index. -/
@[simp]
theorem mellinDisConvergent_zero (N : ℂ) : MellinDisConvergent (fun _ => 0) N := by
  simp [mellinDisConvergent_def]

/-- Multiplication by a real constant preserves absolute convergence. -/
theorem MellinDisConvergent.const_mul {f : ℝ → ℝ} {N : ℂ} (hf : MellinDisConvergent f N)
    (c : ℝ) : MellinDisConvergent (fun x => c * f x) N := by
  rw [mellinDisConvergent_def] at hf ⊢
  refine (hf.const_mul (c : ℂ)).congr ?_
  exact Filter.Eventually.of_forall fun x => by simp only [Complex.ofReal_mul, mul_left_comm]

/-- The convergence strip of a sum contains the intersection of the individual strips. -/
lemma MellinDisConvergent.add {f g : ℝ → ℝ} {N : ℂ}
    (hf : MellinDisConvergent f N) (hg : MellinDisConvergent g N) :
    MellinDisConvergent (fun x => f x + g x) N := by
  rw [mellinDisConvergent_def] at hf hg ⊢
  refine (hf.add hg).congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add]

/-- Negating a density preserves absolute Mellin convergence. -/
lemma MellinDisConvergent.neg {f : ℝ → ℝ} {N : ℂ} (hf : MellinDisConvergent f N) :
    MellinDisConvergent (-f) N := by
  rw [mellinDisConvergent_def] at hf ⊢
  refine hf.neg.congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg]

/-- The convergence strip of a difference contains the intersection of the individual strips. -/
lemma MellinDisConvergent.sub {f g : ℝ → ℝ} {N : ℂ}
    (hf : MellinDisConvergent f N) (hg : MellinDisConvergent g N) :
    MellinDisConvergent (fun x => f x - g x) N := by
  rw [mellinDisConvergent_def] at hf hg ⊢
  refine (hf.sub hg).congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub]

/-- The Mellin transform is additive on the convergence strip. -/
lemma mellinDis_add (f g : ℝ → ℝ) (N : ℂ)
    (hf : MellinDisConvergent f N) (hg : MellinDisConvergent g N) :
    mellinDis (fun x => f x + g x) N = mellinDis f N + mellinDis g N := by
  have h : (fun x : ℝ => (x : ℂ) ^ (N - 1) * ((f x + g x : ℝ) : ℂ))
      = fun x : ℝ => (x : ℂ) ^ (N - 1) * (f x : ℂ) + (x : ℂ) ^ (N - 1) * (g x : ℂ) := by
    funext x
    push_cast
    ring
  rw [mellinDis, h, MeasureTheory.integral_add hf hg, mellinDis, mellinDis]

/-- **Adding a function with vanishing transform.** If `g` has a convergent Mellin transform that
vanishes at `N`, adding `g` does not change the transform of any `f` at `N`. No convergence
hypothesis on `f` is needed: if the transform of `f` diverges, so does that of `f + g`, and both
sides are `0`. -/
lemma mellinDis_add_of_mellinDis_eq_zero {f g : ℝ → ℝ} {N : ℂ} (hg : MellinDisConvergent g N)
    (hg0 : mellinDis g N = 0) : mellinDis (fun x => f x + g x) N = mellinDis f N := by
  by_cases hf : MellinDisConvergent f N
  · rw [mellinDis_add f g N hf hg, hg0, add_zero]
  · have hfg : ¬ MellinDisConvergent (fun x => f x + g x) N := by
      intro hfg
      rw [mellinDisConvergent_def] at hf hfg hg
      exact hf <| MeasureTheory.IntegrableOn.congr_fun (MeasureTheory.IntegrableOn.sub hfg hg)
        (fun x _ => by simp only [Pi.sub_apply]; push_cast; ring) measurableSet_Ioc
    rw [mellinDisConvergent_def] at hf hfg
    rw [mellinDis_def, mellinDis_def, MeasureTheory.integral_undef hf,
      MeasureTheory.integral_undef hfg]

/-- The convergence strip of a finite sum contains the intersection of the individual strips. -/
lemma mellinDisConvergent_finsetSum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {N : ℂ}
    (h : ∀ i ∈ s, MellinDisConvergent (g i) N) :
    MellinDisConvergent (fun x => ∑ i ∈ s, g i x) N := by
  simp only [mellinDisConvergent_def] at h ⊢
  refine (MeasureTheory.integrable_finsetSum s h).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_sum, Finset.mul_sum]

/-- The Mellin transform commutes with finite sums on the convergence strip. This is the form
needed by flavor sums, in particular by the DGLAP operator. -/
lemma mellinDis_finsetSum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (N : ℂ)
    (h : ∀ i ∈ s, MellinDisConvergent (g i) N) :
    mellinDis (fun x => ∑ i ∈ s, g i x) N = ∑ i ∈ s, mellinDis (g i) N := by
  have hfun : (fun x : ℝ => (x : ℂ) ^ (N - 1) * ((∑ i ∈ s, g i x : ℝ) : ℂ))
      = fun x : ℝ => ∑ i ∈ s, (x : ℂ) ^ (N - 1) * (g i x : ℂ) := by
    funext x
    rw [Complex.ofReal_sum, Finset.mul_sum]
  simp only [mellinDis]
  rw [hfun, MeasureTheory.integral_finsetSum s h]

/-!

## C. Real and natural indices and the bridges to `mellinMoment` and `zMoment`

-/

/-- At every real index, the Mellin transform is a real weighted integral. -/
lemma mellinDis_ofReal_eq_ofReal (f : ℝ → ℝ) (σ : ℝ) :
    mellinDis f σ = ((∫ x in Set.Ioc (0 : ℝ) 1, x ^ (σ - 1) * f x : ℝ) : ℂ) := by
  rw [mellinDis_def, ← integral_complex_ofReal]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_sub, Complex.ofReal_one]

/-- At natural indices the Mellin transform is the complexification of a real integral. -/
lemma mellinDis_natCast_add_one_eq_ofReal (f : ℝ → ℝ) (n : ℕ) :
    mellinDis f ((n : ℂ) + 1)
      = ((∫ x in Set.Ioc (0 : ℝ) 1, x ^ n * f x : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    add_sub_cancel_right, Real.rpow_natCast] using mellinDis_ofReal_eq_ofReal f ((n : ℝ) + 1)

/-- At index `n + 1` with `n : ℕ` the complex weight collapses to the real monomial `x ^ n`;
this is the identity that makes the natural-moment corollaries free of complex analysis. -/
lemma mellinDis_natCast_add_one (f : ℝ → ℝ) (n : ℕ) :
    mellinDis f ((n : ℂ) + 1) = ∫ x in Set.Ioc (0 : ℝ) 1, ((x ^ n * f x : ℝ) : ℂ) := by
  rw [mellinDis_natCast_add_one_eq_ofReal]
  exact integral_ofReal.symm

/-- **Bridge to the repository's integer moments.** `mellinMoment f n` is
`∫_{[0,1]} x ^ n * f x dx`, so it is the Mellin transform at index `n + 1`, *not* at index `n`.
Note that no assumption on the PDF is needed: the two domains `[0,1]` and `(0,1]` differ by a
null set, whether or not the integrand is integrable. -/
lemma mellinDis_eq_mellinMoment {Flavor : Type}
    (f : EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinDis (fun x => f i x Q2) ((n : ℂ) + 1)
      = ((EpsilonEridani.Particles.Parton.PDF.mellinMoment f n i Q2 : ℝ) : ℂ) := by
  rw [mellinDis_natCast_add_one_eq_ofReal]
  simp only [EpsilonEridani.Particles.Parton.PDF.mellinMoment]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- **Bridge to the `z`-moments of a fragmentation family.** `zMoment D n h i Q2` is
`∫_{[0,1]} z ^ n * D h i z Q2 dz`, so it is the Mellin transform at index `n + 1` of
`z ↦ D h i z Q2`. As for `mellinDis_eq_mellinMoment`, no assumption on the family is needed. -/
lemma mellinDis_eq_zMoment {Hadron Flavor : Type}
    (D : EpsilonEridani.Particles.Fragmentation.Frag Hadron Flavor) (n : ℕ) (h : Hadron)
    (i : Flavor) (Q2 : ℝ) :
    mellinDis (fun z => D h i z Q2) ((n : ℂ) + 1)
      = ((EpsilonEridani.Particles.Fragmentation.zMoment D n h i Q2 : ℝ) : ℂ) := by
  rw [mellinDis_natCast_add_one_eq_ofReal,
    EpsilonEridani.Particles.Fragmentation.zMoment_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one]

end Convolution
end Factorization
end QFT
end EpsilonEridani

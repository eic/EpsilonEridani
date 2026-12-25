/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.PolynomialMemLp
public import TauCeti.Probability.Moments.VanishingMoments

/-!
# The moment problem on a compact interval

An integrable function on a compact interval `[a, b]` is determined almost everywhere by the
numbers `∫_a^b x^n f(x) dμ(x)`, `n ∈ ℕ`: this is the uniqueness half of the Hausdorff moment
problem, and `ae_eq_of_forall_setIntegral_Icc_pow_mul_eq` is the form proved here, against an
arbitrary measure `μ` on `ℝ` (Lebesgue measure, or a weight such as Chebyshev's on `[-1, 1]`).
The analytic work is done by TauCeti's `TauCeti.ae_eq_zero_of_forall_moment_eq_zero`, which
kills a function with vanishing moments against an arbitrary measure on `ℝ` provided some
exponential weight `e^{a|x|}` keeps it integrable. On a compact interval that weight is free: a
continuous factor against a function integrable on a compact set stays integrable, so the only
hypothesis left here is integrability on `[a, b]`.

Determinacy is sharp in the number of moments used: **no finite set of moments determines the
function.** For every measure `μ` finite on compacts and every `N`, the polynomials of degree
at most `N + 1` annihilated by the moments of order `0, …, N` against `μ` form a nonzero
subspace of the `(N + 2)`-dimensional space `Polynomial.degreeLT ℝ (N + 2)`, namely the kernel
there of the moment map `polynomialMomentsIcc a b N μ`, because `N + 2` coefficients have only
`N + 1` moments to match (`ker_polynomialMomentsIcc_inf_degreeLT_ne_bot`). For Lebesgue measure on a
nondegenerate interval each nonzero member is a counterexample that is not almost everywhere zero
(`exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero`).

The two statements together are what separates a moment *constraint* from moment *knowledge*: a
function on a bounded interval is determined by all of its moments and by no finite part of
them.

## Main results

- `ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero` and
  `ae_eq_of_forall_setIntegral_Icc_pow_mul_eq`: **moment determinacy.**
- `integral_eval_mul_eq_zero_of_mem_span`: integrals against polynomials that vanish on a set
  vanish on its span.
- `integral_eval_mul_eq_zero_of_degree_lt`: a member of a `Polynomial.Sequence` orthogonal to its
  predecessors is orthogonal to every polynomial of lower degree.
- `map_eq_C_mul_of_integral_eval_mul_eval_map_comm`: such a member is an eigenvector of every
  linear map of polynomials that does not raise the degree and is symmetric for a definite pairing.
- `ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero` and
  `ae_eq_of_forall_setIntegral_Icc_eval_mul_eq`: the same from the integrals against any family of
  polynomials spanning all polynomials, such as a `Polynomial.Sequence`.
- `polynomialMomentsIcc`: the moments of order `0, …, N` of a polynomial against a measure `μ`,
  as a linear map.
- `mem_ker_polynomialMomentsIcc_iff`: membership in its kernel, as vanishing of the moments.
- `ker_polynomialMomentsIcc_inf_degreeLT_ne_bot`: the counterexamples of degree at most `N + 1`
  form a nonzero subspace.
- `exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero`: **failure of
  determinacy from finitely many moments.**
- `not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero`: a nonzero polynomial is not almost
  everywhere zero for Lebesgue measure on a nondegenerate interval.
- `polynomialEvalLp_restrict_Ioc_injective` and
  `linearIndependent_polynomialEvalLp_restrict_Ioc_X_pow`: consequently TauCeti's
  `TauCeti.polynomialEvalLp` embeds the real polynomials into `Lᵖ((a, b])` for every exponent `p`
  (in particular `L²`), and the monomials are linearly independent there. The monomials lie in
  every such `Lᵖ` by TauCeti's `Continuous.memLp_restrict_Ioc`.

## References

* N. I. Akhiezer, *The Classical Moment Problem*, Hafner (1965), Chapter 2, for the Hausdorff
  moment problem. The analytic input here is instead TauCeti's complex moment-generating-function
  argument, not an approximation by polynomials.
* `TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness`, whose weighted-`L²` completeness
  argument (`TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot`: a spanning family, the
  vanishing integrals transferred along the span, then moment determinacy) is the plan of
  `ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero`, transposed to `L¹` on a compact
  interval.

Nothing in this file is physics-specific.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani

variable {a b : ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ}

/-- Every moment of a function integrable on a compact interval is finite: `x ^ n * f x` is
integrable on `[a, b]` whenever `f` is, because `x ^ n` is continuous. -/
theorem integrableOn_Icc_pow_mul (hf : IntegrableOn f (Icc a b) μ) (n : ℕ) :
    IntegrableOn (fun x => x ^ n * f x) (Icc a b) μ :=
  IntegrableOn.continuousOn_mul (by fun_prop) hf isCompact_Icc

/-- **Determinacy of the Hausdorff moment problem.** An integrable function on a compact
interval all of whose moments vanish is almost everywhere zero.

This is `TauCeti.ae_eq_zero_of_forall_moment_eq_zero` at `μ.restrict (Icc a b)`: the
exponential weight it asks for costs nothing on a compact interval, since multiplying an
integrable function there by a continuous one preserves integrability. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero (hf : IntegrableOn f (Icc a b) μ)
    (hmom : ∀ n : ℕ, ∫ x in Icc a b, x ^ n * f x ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc a b)] 0 :=
  TauCeti.ae_eq_zero_of_forall_moment_eq_zero f
    ⟨1, one_pos, IntegrableOn.continuousOn_mul (by fun_prop) hf isCompact_Icc⟩ hmom

/-- **Vanishing integrals against polynomials extend along their span.** The integral
`∫ q(x) f(x) dμ(x)` is linear in the polynomial `q`, so if it vanishes for every member of a set `s`
of polynomials it vanishes on the span of `s`. -/
theorem integral_eval_mul_eq_zero_of_mem_span {s : Set (Polynomial ℝ)}
    (hint : ∀ q : Polynomial ℝ, Integrable (fun x => q.eval x * f x) μ)
    (h : ∀ q ∈ s, ∫ x, q.eval x * f x ∂μ = 0) {q : Polynomial ℝ}
    (hq : q ∈ Submodule.span ℝ s) : ∫ x, q.eval x * f x ∂μ = 0 := by
  induction hq using Submodule.span_induction with
  | mem p hp => exact h p hp
  | zero => simp
  | add p r _ _ hp hr =>
    simp only [Polynomial.eval_add, add_mul]
    rw [integral_add (hint p) (hint r), hp, hr, add_zero]
  | smul c p _ hp =>
    simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hp, mul_zero]

/-- **A member of a polynomial sequence orthogonal to its predecessors is orthogonal to every
polynomial of lower degree.** If `∫ Sᵢ Sₙ dμ = 0` for every `i < n`, then `∫ Sₙ q dμ = 0` for every
polynomial `q` of degree less than `n`: such a `q` is a combination of `S₀, …, Sₙ₋₁`, the sequence
having exact degrees (`Polynomial.Sequence.span_degreeLT`). -/
theorem integral_eval_mul_eq_zero_of_degree_lt {S : Polynomial.Sequence ℝ} {n : ℕ}
    (hint : ∀ q : Polynomial ℝ, Integrable (fun x => q.eval x * (S n).eval x) μ)
    (horth : ∀ i < n, ∫ x, (S i).eval x * (S n).eval x ∂μ = 0) {q : Polynomial ℝ}
    (hq : q.degree < n) : ∫ x, (S n).eval x * q.eval x ∂μ = 0 := by
  have hmem : q ∈ Submodule.span ℝ (S '' Iio n) := by
    rw [S.span_degreeLT fun i _ => (Polynomial.leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit]
    exact Polynomial.mem_degreeLT.2 hq
  have h := integral_eval_mul_eq_zero_of_mem_span hint
    (by rintro _ ⟨i, hi, rfl⟩; exact horth i hi) hmem
  simpa only [mul_comm] using h

open Polynomial in
/-- **A symmetric operator that does not raise the degree has the orthogonal polynomials as
eigenvectors.** Let `T` be a linear map of real polynomials that does not raise the degree and is
symmetric for the pairing `∫ p q dμ`, definite on polynomials, and let `Sₙ` be orthogonal to
`S₀, …, Sₙ₋₁`. Then `T Sₙ = e Sₙ`, the eigenvalue `e` being the diagonal entry of `T` on degree `n`:
`T Sₙ - e Sₙ` has degree below `n`, so it is orthogonal to `Sₙ` and, by symmetry, to `T Sₙ`, hence
to itself. -/
theorem map_eq_C_mul_of_integral_eval_mul_eval_map_comm {S : Polynomial.Sequence ℝ} {n : ℕ}
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {e : ℝ}
    (hint : ∀ p q : ℝ[X], Integrable (fun x => p.eval x * q.eval x) μ)
    (hdef : ∀ r : ℝ[X], ∫ x, r.eval x * r.eval x ∂μ = 0 → r = 0)
    (horth : ∀ i < n, ∫ x, (S i).eval x * (S n).eval x ∂μ = 0)
    (hdeg : ∀ p, (T p).natDegree ≤ p.natDegree)
    (hcomm : ∀ p q, ∫ x, q.eval x * (T p).eval x ∂μ = ∫ x, p.eval x * (T q).eval x ∂μ)
    (he : (T (S n)).coeff n = e * (S n).coeff n) :
    T (S n) = C e * S n := by
  have hdeg_lt : ∀ {q : ℝ[X]}, q.degree < n → (T q).degree < n := fun {q} hq => by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · exact coeff_eq_zero_of_natDegree_lt
        (((hdeg q).trans_lt ((natDegree_lt_iff_degree_lt hq0).2 hq)).trans_le hm)
  set r := T (S n) - C e * S n
  -- The difference `r` has degree below `n`: its `n`-th coefficient is the diagonal entry.
  have hr : r.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · rw [coeff_sub, coeff_C_mul, he, sub_self]
    · have hm' : (S n).natDegree < m := by rwa [S.natDegree_eq]
      rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt hm'),
        coeff_eq_zero_of_natDegree_lt hm', mul_zero, sub_zero]
  have hint' : ∀ q : ℝ[X], Integrable (fun x => q.eval x * (S n).eval x) μ := fun q => hint _ _
  have h1 : ∫ x, r.eval x * (S n).eval x ∂μ = 0 := by
    simpa only [mul_comm] using integral_eval_mul_eq_zero_of_degree_lt hint' horth hr
  have h2 : ∫ x, r.eval x * (T (S n)).eval x ∂μ = 0 := by
    rw [hcomm (S n) r]
    simpa only [mul_comm] using integral_eval_mul_eq_zero_of_degree_lt hint' horth (hdeg_lt hr)
  refine sub_eq_zero.1 (hdef r ?_)
  calc ∫ x, r.eval x * r.eval x ∂μ =
      ∫ x, (r.eval x * (T (S n)).eval x - e * (r.eval x * (S n).eval x)) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [r, eval_sub, eval_mul, eval_C]
        ring
    _ = 0 := by
      rw [integral_sub (hint _ _) ((hint _ _).const_mul e), integral_const_mul, h1, h2, mul_zero,
        sub_zero]

/-- **Determinacy from the integrals against a spanning family of polynomials.** An integrable
function on a compact interval whose integral against every member of a family of polynomials
spanning all polynomials vanishes is almost everywhere zero: the family spans every monomial `xᵏ`,
so all moments of the function vanish. No orthogonality and no weight enter. A
`Polynomial.Sequence` `S` spans all polynomials by `S.span`. -/
theorem ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero {ι : Type*}
    (p : ι → Polynomial ℝ) (hp : Submodule.span ℝ (range p) = ⊤)
    (hf : IntegrableOn f (Icc a b) μ) (h : ∀ i, ∫ x in Icc a b, (p i).eval x * f x ∂μ = 0) :
    f =ᵐ[μ.restrict (Icc a b)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_Icc_pow_mul_eq_zero hf fun k => ?_
  have hk := integral_eval_mul_eq_zero_of_mem_span
    (fun q => hf.continuousOn_mul q.continuous.continuousOn isCompact_Icc)
    (forall_mem_range.2 h) (hp ▸ Submodule.mem_top : Polynomial.X ^ k ∈ _)
  simpa using hk

/-- **An integrable function on a compact interval is determined by its integrals against a
spanning family of polynomials.** Two integrable functions on `[a, b]` with equal integrals against
every member of a family of polynomials spanning all polynomials agree almost everywhere there. -/
theorem ae_eq_of_forall_setIntegral_Icc_eval_mul_eq {ι : Type*}
    (p : ι → Polynomial ℝ) (hp : Submodule.span ℝ (range p) = ⊤)
    (hf : IntegrableOn f (Icc a b) μ) (hg : IntegrableOn g (Icc a b) μ)
    (h : ∀ i, ∫ x in Icc a b, (p i).eval x * f x ∂μ = ∫ x in Icc a b, (p i).eval x * g x ∂μ) :
    f =ᵐ[μ.restrict (Icc a b)] g := by
  have hdiff : (fun x => f x - g x) =ᵐ[μ.restrict (Icc a b)] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_Icc_eval_mul_eq_zero p hp (hf.sub hg) fun i => ?_
    simp_rw [mul_sub]
    rw [integral_sub (hf.continuousOn_mul (p i).continuous.continuousOn isCompact_Icc)
      (hg.continuousOn_mul (p i).continuous.continuousOn isCompact_Icc), h i, sub_self]
  filter_upwards [hdiff] with x hx using by simpa [sub_eq_zero] using hx

/-- **An integrable function on a compact interval is determined by its moments.** This is
`ae_eq_of_forall_setIntegral_Icc_eval_mul_eq` for the monomials `xⁿ`. -/
theorem ae_eq_of_forall_setIntegral_Icc_pow_mul_eq (hf : IntegrableOn f (Icc a b) μ)
    (hg : IntegrableOn g (Icc a b) μ)
    (hmom : ∀ n : ℕ, ∫ x in Icc a b, x ^ n * f x ∂μ = ∫ x in Icc a b, x ^ n * g x ∂μ) :
    f =ᵐ[μ.restrict (Icc a b)] g :=
  ae_eq_of_forall_setIntegral_Icc_eval_mul_eq (fun n => Polynomial.X ^ n)
    (by simpa [Polynomial.coe_basisMonomials, ← Polynomial.X_pow_eq_monomial] using
      (Polynomial.basisMonomials ℝ).span_eq) hf hg (by simpa using hmom)

/-! ### Failure of determinacy from finitely many moments -/

/-- The moments `∫_a^b x^n p(x) dμ(x)` of order `0, …, N` of a polynomial `p` on `[a, b]` against
the measure `μ`, as a linear map to `ℝ^(N + 1)`. Its kernel consists of the polynomials that these
`N + 1` moments cannot tell apart from `0`. -/
def polynomialMomentsIcc (a b : ℝ) (N : ℕ) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    Polynomial ℝ →ₗ[ℝ] Fin (N + 1) → ℝ where
  toFun p n := ∫ x in Icc a b, x ^ (n : ℕ) * p.eval x ∂μ
  map_add' p q := by
    funext n
    simp only [Polynomial.eval_add, mul_add, Pi.add_apply]
    exact integral_add (integrableOn_Icc_pow_mul p.continuous.integrableOn_Icc n)
      (integrableOn_Icc_pow_mul q.continuous.integrableOn_Icc n)
  map_smul' c p := by
    funext n
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      ← integral_const_mul, mul_left_comm]

/-- Unfolding lemma for `polynomialMomentsIcc`, whose body is not exposed. -/
@[simp]
theorem polynomialMomentsIcc_apply [IsFiniteMeasureOnCompacts μ] (N : ℕ) (p : Polynomial ℝ)
    (n : Fin (N + 1)) :
    polynomialMomentsIcc a b N μ p n = ∫ x in Icc a b, x ^ (n : ℕ) * p.eval x ∂μ :=
  (rfl)

/-- A polynomial lies in the kernel of `polynomialMomentsIcc a b N μ` exactly when its moments of
order `0, …, N` on `[a, b]` against `μ` all vanish. -/
theorem mem_ker_polynomialMomentsIcc_iff [IsFiniteMeasureOnCompacts μ] {N : ℕ}
    {p : Polynomial ℝ} :
    p ∈ LinearMap.ker (polynomialMomentsIcc a b N μ) ↔
      ∀ n ≤ N, ∫ x in Icc a b, x ^ n * p.eval x ∂μ = 0 := by
  simp only [LinearMap.mem_ker, funext_iff, polynomialMomentsIcc_apply, Pi.zero_apply]
  exact ⟨fun h n hn => h ⟨n, Nat.lt_succ_of_le hn⟩, fun h n => h n (Nat.le_of_lt_succ n.isLt)⟩

/-- **The counterexamples to determinacy from `N + 1` moments form a nonzero subspace.** The
polynomials of degree at most `N + 1` whose moments of order `0, …, N` on `[a, b]` against `μ` all
vanish are the kernel of `polynomialMomentsIcc a b N μ` inside the `(N + 2)`-dimensional space
`Polynomial.degreeLT ℝ (N + 2)`, and that kernel is nonzero: `N + 2` coefficients are mapped to
only `N + 1` moments. The measure plays no role in this count. -/
theorem ker_polynomialMomentsIcc_inf_degreeLT_ne_bot [IsFiniteMeasureOnCompacts μ] (N : ℕ) :
    LinearMap.ker (polynomialMomentsIcc a b N μ) ⊓ Polynomial.degreeLT ℝ (N + 2) ≠ ⊥ := by
  let e := Polynomial.degreeLTEquiv ℝ (N + 2)
  have : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (N + 2)) := e.symm.finiteDimensional
  have hker : LinearMap.ker
      ((polynomialMomentsIcc a b N μ).comp (Polynomial.degreeLT ℝ (N + 2)).subtype) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [e.finrank_eq])
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact (Submodule.ne_bot_iff _).mpr ⟨q, ⟨hq, q.property⟩, fun h => hq0 (Subtype.ext h)⟩

/-- A nonzero polynomial is not almost everywhere zero for Lebesgue measure on a nondegenerate
interval: it has finitely many roots, a null set, while `[a, b]` has positive length. -/
theorem not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero (hab : a < b) {p : Polynomial ℝ}
    (hp : p ≠ 0) :
    ¬ (fun x => p.eval x) =ᵐ[volume.restrict (Icc a b)] 0 := by
  intro hp0
  have : (ae (volume.restrict (Icc a b))).NeBot :=
    ae_neBot.mpr (by simp [Measure.restrict_eq_zero, Real.volume_Icc, hab])
  have hroots : ∀ᵐ x ∂volume.restrict (Icc a b), p.eval x ≠ 0 := by
    rw [ae_iff]
    simpa using (Polynomial.finite_setOfPred_isRoot hp).measure_zero (volume.restrict (Icc a b))
  obtain ⟨x, hx, hxne⟩ := (hp0.and hroots).exists
  exact hxne hx

/-- **No finite set of moments determines a function on `[a, b]`.** For Lebesgue measure and every
`N` there is a nonzero polynomial of degree at most `N + 1`, *not* almost everywhere zero on
`[a, b]`, all of whose moments `∫_a^b x^n p(x) dx` of order `0, …, N` vanish. Negating the
almost-everywhere relation is what makes this sharp: the counterexample is not a null perturbation
of `0`, so it is one that `ae_eq_of_forall_setIntegral_Icc_pow_mul_eq` would have ruled out had all
the moments been known.

Any nonzero element of the subspace of `ker_polynomialMomentsIcc_inf_degreeLT_ne_bot` at
`μ = volume` will do. -/
theorem exists_polynomial_not_ae_eq_zero_forall_le_setIntegral_Icc_pow_mul_eq_zero (hab : a < b)
    (N : ℕ) :
    ∃ p : Polynomial ℝ, p ≠ 0 ∧ p.natDegree ≤ N + 1 ∧
      ¬ (fun x => p.eval x) =ᵐ[volume.restrict (Icc a b)] 0 ∧
      ∀ n ≤ N, ∫ x in Icc a b, x ^ n * p.eval x = 0 := by
  obtain ⟨p, ⟨hker, hdeg⟩, hp⟩ :=
    (Submodule.ne_bot_iff _).mp
      (ker_polynomialMomentsIcc_inf_degreeLT_ne_bot (a := a) (b := b) (μ := volume) N)
  refine ⟨p, hp, ?_, not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero hab hp,
    mem_ker_polynomialMomentsIcc_iff.mp hker⟩
  rw [SetLike.mem_coe, Polynomial.mem_degreeLT,
    ← Polynomial.natDegree_lt_iff_degree_lt hp] at hdeg
  omega

/-- A real polynomial is determined by its class in `Lᵖ((a, b])` for a nondegenerate interval
`a < b`, with values cast into any `RCLike` scalar field `𝕜`: `polynomialEvalLp 𝕜` is injective
there. -/
theorem polynomialEvalLp_restrict_Ioc_injective {𝕜 : Type*} [RCLike 𝕜] {p : ENNReal}
    (hab : a < b) :
    Function.Injective
      (TauCeti.polynomialEvalLp 𝕜 fun k =>
        (continuous_pow (M := ℝ) k).memLp_restrict_Ioc (μ := volume) (a := a) (b := b) p) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  by_contra hne
  refine not_polynomialEval_ae_eq_zero_restrict_Icc_of_ne_zero hab hne ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hcoe := TauCeti.coeFn_polynomialEvalLp 𝕜
    (fun k => (continuous_pow (M := ℝ) k).memLp_restrict_Ioc (μ := volume) (a := a) (b := b) p) q
  rw [hq] at hcoe
  filter_upwards [hcoe, Lp.coeFn_zero 𝕜 p (volume.restrict (Ioc a b))] with x hx h0
  rw [h0] at hx
  simpa using hx.symm

/-- The monomials `xⁿ` are linearly independent in `Lᵖ((a, b])` for a nondegenerate interval,
with values cast into any `RCLike` scalar field `𝕜`. -/
theorem linearIndependent_polynomialEvalLp_restrict_Ioc_X_pow {𝕜 : Type*} [RCLike 𝕜]
    {p : ENNReal} (hab : a < b) :
    LinearIndependent ℝ fun n : ℕ =>
      TauCeti.polynomialEvalLp 𝕜
        (fun k => (continuous_pow (M := ℝ) k).memLp_restrict_Ioc (μ := volume) (a := a) (b := b) p)
        (Polynomial.X ^ n) := by
  have h := (Polynomial.basisMonomials ℝ).linearIndependent.map'
    (TauCeti.polynomialEvalLp 𝕜
      fun k => (continuous_pow (M := ℝ) k).memLp_restrict_Ioc (μ := volume) (a := a) (b := b) p)
    (LinearMap.ker_eq_bot.mpr (polynomialEvalLp_restrict_Ioc_injective hab))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow] using h

end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import EpsilonEridani.Mathematics.Algebra.Polynomial.Comp.OneSubXExtensions
import TauCeti.NumberTheory.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Gegenbauer eigenfunctions of the leading-order ERBL operator

The weighted Gegenbauer polynomials `u (1 - u) C_n^{(3/2)}(2u - 1)` are eigenfunctions of the
leading-order ERBL operator `V = C_F [V₀]₊ ⊗` of
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Basic`, and the eigenvalue of the `n`-th
is the moment `γ_qq(n + 1) = ∫₀¹ zⁿ P_qq(z) dz` of the leading-order non-singlet splitting kernel:

  `V[u (1 - u) C_n^{(3/2)}(2u - 1)] = γ_qq(n + 1) u (1 - u) C_n^{(3/2)}(2u - 1)` on `[0, 1]`,
  `γ_qq(n + 1) = C_F [3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))]`.

Under the leading-order evolution, constructed in
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Semigroup`, the `n`-th Gegenbauer
moment of an amplitude therefore evolves with the same exponent as the `(n + 1)`-th Mellin moment
of a non-singlet parton density. The ERBL anomalous dimension of degree `n` is the
negated eigenvalue `γ_n = -γ_qq(n + 1)` (`erblAnomalousDimension`). It is `0` at `n = 0`, so the
asymptotic amplitude `6 u (1 - u)` is a zero mode of the operator, and for `C_F > 0` it is
strictly positive for `n ≥ 1` and strictly increasing in `n`.

The proof has three steps.

* **The operator acts on weighted polynomials.** By detailed balance,
  `V[v (1 - v) g(v)](u) = C_F u (1 - u) ∫₀¹ V₀(v, u) (g(v) - g(u)) dv`
  (`erbl_mul_mul_one_sub`). For a polynomial `p`, `p(v) - p(u)` is divisible by `v - u`, which
  cancels the singularity of `V₀`. On `v < u` the integrand is then a polynomial in `v`, and its
  integral over `[0, u]` is computed monomial by monomial,
  `∫₀ᵘ V₀(v, u) (vⁿ - uⁿ) dv = (1 / (n + 2) - 1 / 2) uⁿ⁺¹ - (S₁(n + 1) - 1) uⁿ`. The region
  `u < v` is its image under the reflection `u ↦ 1 - u`, under which `V₀` is invariant. The result
  is a linear map `erblPolynomial` of polynomials, with
  `V[v (1 - v) p(v)](u) = C_F u (1 - u) (erblPolynomial p)(u)` on `[0, 1]`
  (`erbl_mul_mul_one_sub_eval`).
* **It is triangular, and symmetric.** `erblPolynomial` does not raise the degree, and its
  diagonal entry on degree `n` is `3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))`
  (`natDegree_erblPolynomial_le`, `coeff_erblPolynomial_of_natDegree_le`): the leading terms of the
  two regions cancel, and the next ones are read off from the coefficients of `p(1 - X)`. It is the
  transpose of the plus-prescription convolution with `V₀`,
  `∫₀¹ q(u) ([V₀]₊ ⊗ φ)(u) du = ∫₀¹ φ(u) (erblPolynomial q)(u) du`
  (`setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel`, a case of
  `integral_mul_plusConvolveAt`), so that `C_F erblPolynomial` is the transpose of the ERBL
  operator. For `φ(u) = u (1 - u) p(u)` this makes it symmetric for the pairing
  `∫₀¹ p(u) q(u) u (1 - u) du` (`integral_eval_mul_eval_erblPolynomial_comm`).
* **Hence the orthogonal polynomials are eigenvectors.** The polynomials `C_n^{(3/2)}(2u - 1)` are
  orthogonal for that pairing, and a symmetric operator that does not raise the degree maps
  `C_n^{(3/2)}(2u - 1)` into the span of `C_0^{(3/2)}(2u - 1), …, C_n^{(3/2)}(2u - 1)` orthogonally
  to the first `n` of them. So it is a multiple of `C_n^{(3/2)}(2u - 1)`, the multiple being the
  diagonal entry. This general argument is
  `EpsilonEridani.map_eq_C_mul_of_integral_eval_mul_eval_map_comm`, and its ERBL case is
  `erblPolynomial_gegenbauerThreeHalves_comp`.

## Main definitions

* `EpsilonEridani.Particles.Meson.erblPolynomial`: the ERBL operator on weighted polynomials,
  `p ↦ q` with `V₀`-plus-convolution of `v (1 - v) p(v)` equal to `u (1 - u) q(u)`.
* `EpsilonEridani.Particles.Meson.erblAnomalousDimension`: the anomalous dimension
  `γ_n = -γ_qq(n + 1)` of the `n`-th Gegenbauer mode.

## Main statements

* `plusTranspose_erblKernel_eval`, `erbl_mul_mul_one_sub_eval`: the ERBL operator on
  `v (1 - v) p(v)` is `C_F u (1 - u) (erblPolynomial p)(u)`.
* `natDegree_erblPolynomial_le`, `coeff_erblPolynomial_of_natDegree_le`: `erblPolynomial` is
  triangular in the monomial basis, with diagonal `3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))`.
* `setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel`: `erblPolynomial` is the transpose of the
  plus-prescription convolution `[V₀]₊ ⊗`, the ERBL operator without its factor `C_F`;
  `setIntegral_Icc_eval_mul_erbl` rescales it by `C_F`, making `C_F erblPolynomial` the transpose
  of the ERBL operator itself.
* `integral_eval_mul_eval_erblPolynomial_comm`: `erblPolynomial` is symmetric for the weight
  `u (1 - u)`.
* `erblPolynomial_gegenbauerThreeHalves_comp`: the shifted Gegenbauer polynomials are eigenvectors
  of it.
* `erbl_mul_mul_one_sub_gegenbauerThreeHalves`: `u (1 - u) C_n^{(3/2)}(2u - 1)` is an eigenfunction
  of the ERBL operator on the unit interval, with eigenvalue `-γ_n = γ_qq(n + 1)`.
* `erblAnomalousDimension_eq`: the closed form
  `γ_n = C_F [2 S₁(n + 1) - 3/2 - 1 / ((n + 1) (n + 2))]`.
* `cF_smul_erblPolynomial_gegenbauerThreeHalves_comp`: the shifted Gegenbauer polynomials are
  eigenvectors of the transposed ERBL operator `C_F erblPolynomial`, with eigenvalue `-γ_n`;
  `cF_mul_eval_erblPolynomial_gegenbauerThreeHalves_comp` is the same for their values, and
  `cF_mul_integral_eval_erblPolynomial_gegenbauerThreeHalves_comp` integrates it against any
  function over any measure.
* `erblAnomalousDimension_zero`, `erblAnomalousDimension_add_one_pos`,
  `erblAnomalousDimension_strictMono`: the zeroth anomalous dimension vanishes, and for `C_F > 0`
  every later one is strictly positive and they increase strictly with the degree.
* `erblAnomalousDimension_one`, `erblAnomalousDimension_nonneg`, `erblAnomalousDimension_monotone`:
  `γ_1 = (4/3) C_F`, and for `C_F ≥ 0` the anomalous dimensions are nonnegative and monotone, so
  every one of positive degree is at least `γ_1`.

## References

* A. V. Efremov and A. V. Radyushkin, *Factorization and asymptotical behaviour of pion form
  factor in QCD*, Phys. Lett. B **94** (1980) 245.
* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D **22** (1980) 2157, for the eigenfunctions
  `u (1 - u) C_n^{(3/2)}(2u - 1)` and their anomalous dimensions.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open MeasureTheory Set Polynomial QFT.QCD QFT.Factorization.Convolution
  QFT.Factorization.Evolution

variable {u : ℝ}

/-! ### The lower region -/

/-- The integral `∫₀ᵘ V₀(v, u) (vⁿ - uⁿ) dv` over the region `v < u`, as a polynomial in `u`. -/
private def erblLowerMonomial (n : ℕ) : ℝ[X] :=
  C (1 / ((n : ℝ) + 2) - 1 / 2) * X ^ (n + 1) - C ((harmonic (n + 1) : ℝ) - 1) * X ^ n

/-- The integral `∫₀ᵘ V₀(v, u) (p(v) - p(u)) dv` over the region `v < u`, as a linear map of
polynomials. -/
private def erblLower : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  lsum fun n => LinearMap.toSpanSingleton ℝ ℝ[X] (erblLowerMonomial n)

private theorem erblLower_monomial (n : ℕ) (a : ℝ) :
    erblLower (monomial n a) = a • erblLowerMonomial n := by
  simp [erblLower]

/-- On `v < u`, the singularity of `V₀(v, u)` cancels against `vⁿ - uⁿ`. -/
private theorem erblKernel_mul_pow_sub_pow {v : ℝ} (n : ℕ) (hv : v < u) (hu : 0 < u) :
    erblKernel v u * (v ^ n - u ^ n) =
      (v ^ (n + 1) - v * u ^ n) / u -
        ∑ i ∈ Finset.range n, v ^ (i + 1) * (u ^ (n - 1 - i) / u) := by
  have hS := geom_sum₂_mul v u n
  have huv : u - v ≠ 0 := (sub_pos.2 hv).ne'
  have h : v ^ (n + 1) - v * u ^ n = v * (v ^ n - u ^ n) := by ring
  have h' : ∑ i ∈ Finset.range n, v ^ (i + 1) * (u ^ (n - 1 - i) / u) =
      v / u * ∑ i ∈ Finset.range n, v ^ i * u ^ (n - 1 - i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, h', erblKernel_of_lt hv, ← hS]
  field_simp
  ring

private theorem lower_monomial (n : ℕ) (hu : 0 ≤ u) :
    IntervalIntegrable (fun v => erblKernel v u * (v ^ n - u ^ n)) volume 0 u ∧
      ∫ v in (0 : ℝ)..u, erblKernel v u * (v ^ n - u ^ n) =
        (1 / ((n : ℝ) + 2) - 1 / 2) * u ^ (n + 1) - ((harmonic (n + 1) : ℝ) - 1) * u ^ n := by
  rcases hu.eq_or_lt with rfl | hu
  · -- At `u = 0` the region is empty, and the right-hand side vanishes.
    refine ⟨IntervalIntegrable.refl, ?_⟩
    cases n <;> simp
  set f : ℝ → ℝ := fun v =>
    (v ^ (n + 1) - v * u ^ n) / u - ∑ i ∈ Finset.range n, v ^ (i + 1) * (u ^ (n - 1 - i) / u)
  have hf : Continuous f := by fun_prop
  have heq : EqOn f (fun v => erblKernel v u * (v ^ n - u ^ n)) (uIoo 0 u) := by
    intro v hv
    rw [uIoo_of_le hu.le] at hv
    exact (erblKernel_mul_pow_sub_pow n hv.2 hu).symm
  refine ⟨(hf.intervalIntegrable 0 u).congr_uIoo heq, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo heq]
  simp only [f]
  have hc : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 u :=
    fun hg => hg.intervalIntegrable 0 u
  rw [intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_finsetSum fun i _ => hc (by fun_prop)]
  simp only [integral_pow, intervalIntegral.integral_mul_const, integral_id]
  have hsum : ∑ i ∈ Finset.range n, (u ^ (i + 1 + 1) - 0 ^ (i + 1 + 1)) / ((i + 1 : ℕ) + 1 : ℝ) *
      (u ^ (n - 1 - i) / u) = ((harmonic (n + 1) : ℝ) - 1) * u ^ n := by
    have hH : (harmonic (n + 1) : ℝ) - 1 = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) := by
      rw [TauCeti.cast_harmonic_eq_sum_range, Finset.sum_range_succ', Nat.zero_add, Nat.cast_one,
        inv_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hH, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by rw [Finset.mem_range] at hi; omega⟩
    rw [show i + 1 + k - 1 - i = k by omega]
    field_simp
    push_cast
    ring
  rw [hsum]
  push_cast
  field_simp
  ring

private theorem lower (p : ℝ[X]) (hu : 0 ≤ u) :
    IntervalIntegrable (fun v => erblKernel v u * (p.eval v - p.eval u)) volume 0 u ∧
      ∫ v in (0 : ℝ)..u, erblKernel v u * (p.eval v - p.eval u) = (erblLower p).eval u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun v => erblKernel v u * ((p + q).eval v - (p + q).eval u)) = fun v =>
        erblKernel v u * (p.eval v - p.eval u) + erblKernel v u * (q.eval v - q.eval u) := by
      funext v
      simp only [eval_add]
      ring
    rw [h, intervalIntegral.integral_add hp.1 hq.1, hp.2, hq.2, map_add, eval_add]
    exact ⟨hp.1.add hq.1, rfl⟩
  | monomial n a =>
    have h : (fun v => erblKernel v u * ((monomial n a).eval v - (monomial n a).eval u)) =
        fun v => a * (erblKernel v u * (v ^ n - u ^ n)) := by
      funext v
      simp only [eval_monomial]
      ring
    obtain ⟨hi, he⟩ := lower_monomial n hu
    rw [h, intervalIntegral.integral_const_mul, he, erblLower_monomial]
    refine ⟨hi.const_mul a, ?_⟩
    simp only [erblLowerMonomial, eval_smul, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
      smul_eq_mul]

/-- The region `u < v` is the reflection of the region `v < u` under `u ↦ 1 - u`. -/
private theorem upper (p : ℝ[X]) (hu : u ≤ 1) :
    IntervalIntegrable (fun v => erblKernel v u * (p.eval v - p.eval u)) volume u 1 ∧
      ∫ v in u..1, erblKernel v u * (p.eval v - p.eval u) =
        (erblLower (p.comp (1 - X))).eval (1 - u) := by
  obtain ⟨hi, he⟩ := lower (p.comp (1 - X)) (sub_nonneg.2 hu)
  set g : ℝ → ℝ := fun v =>
    erblKernel v (1 - u) * ((p.comp (1 - X)).eval v - (p.comp (1 - X)).eval (1 - u))
  have heq : EqOn (fun v => g (1 - v)) (fun v => erblKernel v u * (p.eval v - p.eval u))
      (uIoo u 1) := by
    intro v hv
    rw [uIoo_of_le hu] at hv
    simp only [g, eval_comp, eval_sub, eval_one, eval_X, sub_sub_cancel]
    rw [erblKernel_one_sub_one_sub_of_ne hv.1.ne']
  have hi' : IntervalIntegrable (fun v => g (1 - v)) volume u 1 := by
    simpa using (hi.comp_sub_left 1).symm
  refine ⟨hi'.congr_uIoo heq, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo heq, intervalIntegral.integral_comp_sub_left g 1]
  simpa using he

/-! ### The ERBL operator on weighted polynomials -/

/-- The **ERBL operator on weighted polynomials**: the linear map `p ↦ q` of real polynomials for
which the leading-order ERBL operator sends `v (1 - v) p(v)` to `C_F u (1 - u) q(u)` on the unit
interval (`erbl_mul_mul_one_sub_eval`). It is assembled from the region `v < u` of the integral and
its reflection under `u ↦ 1 - u`, and is characterised by `plusTranspose_erblKernel_eval`.
-/
def erblPolynomial : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  erblLower + (aeval (1 - X : ℝ[X])).toLinearMap ∘ₗ erblLower ∘ₗ (aeval (1 - X : ℝ[X])).toLinearMap

private theorem erblPolynomial_apply (p : ℝ[X]) :
    erblPolynomial p = erblLower p + (erblLower (p.comp (1 - X))).comp (1 - X) := by
  simp [erblPolynomial, comp_eq_aeval]

/-- For a polynomial `p` and `u ∈ [0, 1]`,
`∫₀¹ V₀(v, u) (p(v) - p(u)) dv = (erblPolynomial p)(u)`. -/
theorem plusTranspose_erblKernel_eval (p : ℝ[X]) (hu : u ∈ Icc (0 : ℝ) 1) :
    plusTranspose (volume.restrict (Icc 0 1)) erblKernel (p.eval ·) u =
      (erblPolynomial p).eval u := by
  obtain ⟨hl, hl'⟩ := lower p hu.1
  obtain ⟨hr, hr'⟩ := upper p hu.2
  rw [plusTranspose_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, hl', hr', erblPolynomial_apply,
    eval_add, eval_comp]
  simp

/-- On the unit interval, the ERBL operator applied to `v (1 - v) p(v)` is
`C_F u (1 - u) (erblPolynomial p)(u)`. -/
theorem erbl_mul_mul_one_sub_eval (c : ColorFactors) (p : ℝ[X]) (hu : u ∈ Icc (0 : ℝ) 1) :
    erbl c (fun v => v * (1 - v) * p.eval v) u =
      c.cF * (u * (1 - u) * (erblPolynomial p).eval u) := by
  rw [erbl_mul_mul_one_sub c _ hu, plusTranspose_erblKernel_eval p hu]

/-! ### Degree and diagonal coefficient -/

/-- The region `v < u` contributes no constant term. -/
private theorem coeff_erblLower_zero (p : ℝ[X]) : (erblLower p).coeff 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [erblLower.map_add, coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [erblLower_monomial]
    rcases n with _ | n <;> simp [erblLowerMonomial, coeff_X_pow]

/-- The coefficients of the region `v < u`, which raises the degree by at most one. -/
private theorem coeff_erblLower_succ (p : ℝ[X]) (m : ℕ) :
    (erblLower p).coeff (m + 1) = (1 / ((m : ℝ) + 2) - 1 / 2) * p.coeff m -
      ((harmonic (m + 1 + 1) : ℝ) - 1) * p.coeff (m + 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [erblLower.map_add, coeff_add, hp, hq, coeff_add, coeff_add]
    ring
  | monomial n a =>
    rw [erblLower_monomial]
    simp only [erblLowerMonomial, smul_eq_C_mul, coeff_C_mul, coeff_sub, coeff_X_pow,
      coeff_monomial_apply]
    by_cases h1 : n = m
    · subst h1
      simp only [Nat.succ_ne_self, ↓reduceIte]
      ring
    · by_cases h2 : n = m + 1
      · subst h2
        simp only [Nat.ne_add_one, ↓reduceIte]
        push_cast
        ring
      · simp [Ne.symm h1, Ne.symm h2]

private theorem natDegree_erblLower_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (erblLower p).natDegree ≤ n + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [coeff_erblLower_succ, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 1)]
  ring

/-- For `p` of degree at most `n`, the coefficient of `Xⁿ⁺¹` in `erblPolynomial p` vanishes, the
leading terms of the two regions cancelling, and the coefficient of `Xⁿ` is the diagonal entry
times that of `p`. -/
private theorem coeff_erblPolynomial_aux {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (erblPolynomial p).coeff (n + 1) = 0 ∧ (erblPolynomial p).coeff n =
      (3 / 2 - 2 * (harmonic (n + 1) : ℝ) + 1 / ((n + 1) * (n + 2))) * p.coeff n := by
  rw [erblPolynomial_apply, coeff_add, coeff_add]
  set s := p.comp (1 - X)
  have hs : s.natDegree ≤ n := natDegree_comp_one_sub_X.trans_le hp
  have hq : (erblLower s).natDegree ≤ n + 1 := natDegree_erblLower_le hs
  have hp1 : p.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hs1 : s.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hsn : s.coeff n = (-1) ^ n * p.coeff n := coeff_comp_one_sub_X_self_of_natDegree_le hp
  constructor
  · simp only [coeff_comp_one_sub_X_self_of_natDegree_le hq, coeff_erblLower_succ, hp1, hs1, hsn,
      pow_succ]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> ring
  · cases n with
    | zero =>
      simp only [coeff_erblLower_zero, coeff_comp_one_sub_X_of_natDegree_le_succ hq,
        coeff_erblLower_succ, hs1]
      norm_num
    | succ m =>
      have hsm : s.coeff m = (-1) ^ m * (p.coeff m + (m + 1) * p.coeff (m + 1)) :=
        coeff_comp_one_sub_X_of_natDegree_le_succ hp
      simp only [coeff_erblLower_succ, coeff_comp_one_sub_X_of_natDegree_le_succ hq, hsm, hsn, hs1,
        harmonic_succ (m + 1 + 1), pow_succ]
      push_cast
      rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> field_simp <;> ring

/-- `erblPolynomial` does not raise the degree. -/
theorem natDegree_erblPolynomial_le (p : ℝ[X]) : (erblPolynomial p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact (coeff_erblPolynomial_aux (by omega : p.natDegree ≤ n)).1

/-- **The diagonal of `erblPolynomial`.** For `p` of degree at most `n`, the coefficient of `Xⁿ`
in `erblPolynomial p` is `3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))` times that of `p`. -/
theorem coeff_erblPolynomial_of_natDegree_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (erblPolynomial p).coeff n =
      (3 / 2 - 2 * (harmonic (n + 1) : ℝ) + 1 / ((n + 1) * (n + 2))) * p.coeff n :=
  (coeff_erblPolynomial_aux hp).2

/-! ### Symmetry -/

/-- For a polynomial `p`, the plus-prescription integrand of `v (1 - v) p(v)` is integrable on the
unit square, `v (1 - v) p(v)` being Lipschitz on `[0, 1]`. -/
private theorem integrable_erblKernel_mul_sub_erblKernel_mul_eval (p : ℝ[X]) :
    Integrable (fun z : ℝ × ℝ => erblKernel z.1 z.2 * (z.2 * (1 - z.2) * p.eval z.2) -
      erblKernel z.2 z.1 * (z.1 * (1 - z.1) * p.eval z.1))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  obtain ⟨C, hC⟩ := (((X * (1 - X) * p).contDiff_aeval (𝕜 := ℝ) 1).contDiffOn
    (s := Icc 0 1)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have h : (fun v : ℝ => aeval v (X * (1 - X) * p)) = fun v => v * (1 - v) * p.eval v := by
    funext v
    simp
  rw [h] at hC
  exact integrable_erblKernel_mul_sub_erblKernel_mul hC.holderOnWith one_pos

/-- For a polynomial `q`, the zero of `q(v) - q(u)` on the diagonal cancels the singularity of
`V₀(v, u)`: the product is bounded on the unit square. -/
private theorem exists_forall_abs_erblKernel_mul_eval_sub_eval_le (q : ℝ[X]) :
    ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |erblKernel v u * (q.eval v - q.eval u)| ≤ C := by
  obtain ⟨L, hL⟩ := ((q.contDiff_aeval (𝕜 := ℝ) 1).contDiffOn
    (s := Icc 0 1)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨L * 2, fun u hu v hv => ?_⟩
  have hq : |q.eval v - q.eval u| ≤ L * |v - u| := by
    simpa only [Real.dist_eq, coe_aeval_eq_eval] using hL.dist_le_mul v hv u hu
  calc |erblKernel v u * (q.eval v - q.eval u)|
      = |erblKernel v u| * |q.eval v - q.eval u| := abs_mul _ _
    _ ≤ |erblKernel v u| * (L * |v - u|) := by gcongr
    _ = L * (|erblKernel v u| * |v - u|) := by ring
    _ ≤ L * 2 := by gcongr; exact abs_erblKernel_mul_abs_sub_le hv hu

/-- **The transpose of `[V₀]₊ ⊗` on polynomials.** The polynomial operator `erblPolynomial` is the
transpose of the plus-prescription convolution with `V₀`, so `C_F erblPolynomial` is the transpose
of the ERBL operator `C_F [V₀]₊ ⊗`. For a polynomial `q` and a function `φ`
integrable on the unit interval whose plus-prescription integrand is integrable on the unit square,
`∫₀¹ q(u) ([V₀]₊ ⊗ φ)(u) du = ∫₀¹ φ(u) (erblPolynomial q)(u) du`. -/
theorem setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel (q : ℝ[X]) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Icc 0 1))
    (hint : Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 - erblKernel p.2 p.1 * φ p.1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    ∫ u in Icc (0 : ℝ) 1,
        q.eval u * plusConvolveAt (volume.restrict (Icc (0 : ℝ) 1)) erblKernel φ u =
      ∫ u in Icc (0 : ℝ) 1, φ u * (erblPolynomial q).eval u := by
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hfst : ∀ᵐ z ∂μ.prod μ, z.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hsnd : ∀ᵐ z ∂μ.prod μ, z.2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hF : Integrable (fun z : ℝ × ℝ => q.eval z.1 *
      (erblKernel z.1 z.2 * φ z.2 - erblKernel z.2 z.1 * φ z.1)) (μ.prod μ) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (q.continuous (R := ℝ)).continuousOn
    exact hint.bdd_mul (f := fun z => q.eval z.1)
      (q.continuous.comp continuous_fst).aestronglyMeasurable (hfst.mono fun z hz => hM z.1 hz)
  have hR : Integrable (fun z : ℝ × ℝ => φ z.1 *
      (erblKernel z.2 z.1 * (q.eval z.2 - q.eval z.1))) (μ.prod μ) := by
    obtain ⟨C, hC⟩ := exists_forall_abs_erblKernel_mul_eval_sub_eval_le q
    refine (hφ.comp_fst μ).mul_bdd (c := C) ?_ ?_
    · exact ((measurable_uncurry_erblKernel.comp measurable_swap).mul
        ((q.continuous.measurable.comp measurable_snd).sub
          (q.continuous.measurable.comp measurable_fst))).aestronglyMeasurable
    · filter_upwards [hfst, hsnd] with z h₁ h₂ using hC z.1 h₁ z.2 h₂
  rw [integral_mul_plusConvolveAt hF hR, hμ]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  simp only [plusTranspose_erblKernel_eval q hu]

/-- **The transpose of the ERBL operator on polynomials.** For a polynomial `q` and a function `φ`
integrable on the unit interval whose plus-prescription integrand is integrable on the unit square,
`∫₀¹ q(u) (V φ)(u) du = C_F ∫₀¹ (erblPolynomial q)(u) φ(u) du`: moving the ERBL operator onto the
polynomial multiplies the transpose `erblPolynomial q` by the colour factor `C_F`. This is the
identity of `setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel` with the normalisation of the
ERBL operator, `erbl_def`. -/
theorem setIntegral_Icc_eval_mul_erbl (c : ColorFactors) (q : ℝ[X]) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Icc 0 1))
    (hint : Integrable (fun p : ℝ × ℝ => erblKernel p.1 p.2 * φ p.2 - erblKernel p.2 p.1 * φ p.1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    ∫ u in Icc (0 : ℝ) 1, q.eval u * erbl c φ u =
      c.cF * ∫ u in Icc (0 : ℝ) 1, (erblPolynomial q).eval u * φ u := by
  simp_rw [erbl_def, mul_left_comm (q.eval _)]
  rw [integral_const_mul, setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel q hφ hint]
  exact congrArg (c.cF * ·) (integral_congr_ae (ae_of_all _ fun u => mul_comm _ _))

/-- **Symmetry.** `erblPolynomial` is symmetric for the pairing
`∫₀¹ p(u) q(u) u (1 - u) du` of `gegenbauerThreeHalvesUnitIntervalMeasure`; this is the symmetry
of the ERBL operator on the space weighted by `1 / (u (1 - u))`. -/
theorem integral_eval_mul_eval_erblPolynomial_comm (p q : ℝ[X]) :
    ∫ u, q.eval u * (erblPolynomial p).eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u, p.eval u * (erblPolynomial q).eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  simp_rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral, smul_eq_mul]
  have h := setIntegral_Icc_eval_mul_plusConvolveAt_erblKernel q
    (φ := fun v => v * (1 - v) * p.eval v) (by fun_prop : Continuous _).integrableOn_Icc
    (integrable_erblKernel_mul_sub_erblKernel_mul_eval p)
  calc _ = ∫ u in Icc (0 : ℝ) 1,
        q.eval u * plusConvolveAt (volume.restrict (Icc (0 : ℝ) 1)) erblKernel
          (fun v => v * (1 - v) * p.eval v) u := by
        refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        simp only [plusConvolveAt_erblKernel_mul_mul_one_sub _ hu,
          plusTranspose_erblKernel_eval p hu]
        ring
    _ = _ := h
    _ = _ := by simp_rw [mul_assoc]

/-! ### The Gegenbauer eigenfunctions -/

/-- **The shifted Gegenbauer polynomials are eigenvectors of `erblPolynomial`**: it maps
`C_n^{(3/2)}(2X - 1)` to `3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))` times itself. -/
theorem erblPolynomial_gegenbauerThreeHalves_comp (n : ℕ) :
    erblPolynomial ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) =
      C (3 / 2 - 2 * (harmonic (n + 1) : ℝ) + 1 / ((n + 1) * (n + 2))) *
        (gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1) := by
  have hg : ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)).natDegree = n := by
    simpa using (shiftedGegenbauerThreeHalvesSequence ℝ).natDegree_eq n
  simpa only [shiftedGegenbauerThreeHalvesSequence_apply] using
    map_eq_C_mul_of_integral_eval_mul_eval_map_comm
    (S := shiftedGegenbauerThreeHalvesSequence ℝ) (n := n)
    (fun p q => (p.continuous.mul q.continuous).continuousOn
      |>.integrable_gegenbauerThreeHalvesUnitIntervalMeasure)
    (fun _ => integral_eval_mul_self_gegenbauerThreeHalvesUnitIntervalMeasure_eq_zero_iff.1)
    (fun i hi => by simp [hi.ne]) natDegree_erblPolynomial_le
    integral_eval_mul_eval_erblPolynomial_comm
    (by rw [shiftedGegenbauerThreeHalvesSequence_apply]
        exact coeff_erblPolynomial_of_natDegree_le hg.le)

/-- The leading-order ERBL anomalous dimension of degree `n`,
`γ_n = -γ_qq(n + 1) = C_F [2 S₁(n + 1) - 3/2 - 1 / ((n + 1) (n + 2))]`: the negated moment of the
leading-order non-singlet splitting kernel `P_qq`. The ERBL operator has eigenvalue `-γ_n` on the
weighted Gegenbauer polynomial `u (1 - u) C_n^{(3/2)}(2u - 1)`
(`erbl_mul_mul_one_sub_gegenbauerThreeHalves`). -/
def erblAnomalousDimension (c : ColorFactors) (n : ℕ) : ℝ :=
  -(pqq c).moment ((n : ℝ) + 1)

/-- Unfolds `erblAnomalousDimension` to the negated moment of `P_qq`. -/
theorem erblAnomalousDimension_def (c : ColorFactors) (n : ℕ) :
    erblAnomalousDimension c n = -(pqq c).moment ((n : ℝ) + 1) :=
  (rfl)

/-- The closed form of the ERBL anomalous dimension,
`γ_n = C_F [2 S₁(n + 1) - 3/2 - 1 / ((n + 1) (n + 2))]`. -/
theorem erblAnomalousDimension_eq (c : ColorFactors) (n : ℕ) :
    erblAnomalousDimension c n =
      c.cF * (2 * (harmonic (n + 1) : ℝ) - 3 / 2 - 1 / (((n : ℝ) + 1) * (n + 2))) := by
  rw [erblAnomalousDimension_def, ← Nat.cast_add_one, moment_pqq c n.succ_ne_zero]
  push_cast
  ring

/-- **The shifted Gegenbauer polynomials are eigenvectors of the transposed ERBL operator**:
`C_F erblPolynomial` maps `C_n^{(3/2)}(2X - 1)` to `-γ_n` times itself, with `γ_n` the ERBL
anomalous dimension. As a simplification rule it is tried before the subterms are simplified, so
that it also applies in the explicit degrees `0` and `1`, where the Gegenbauer polynomial inside
`erblPolynomial` would otherwise be rewritten first. -/
@[simp↓]
theorem cF_smul_erblPolynomial_gegenbauerThreeHalves_comp (c : ColorFactors) (n : ℕ) :
    c.cF • erblPolynomial ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) =
      (-erblAnomalousDimension c n) • (gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1) := by
  rw [erblPolynomial_gegenbauerThreeHalves_comp, erblAnomalousDimension_eq, ← smul_eq_C_mul,
    smul_smul]
  congr 1
  ring

/-- `cF_smul_erblPolynomial_gegenbauerThreeHalves_comp` evaluated at a fraction `u`. Like the
polynomial rule, it is tried before the subterms are simplified, so that it also applies in the
explicit degrees `0` and `1`. -/
@[simp↓]
theorem cF_mul_eval_erblPolynomial_gegenbauerThreeHalves_comp (c : ColorFactors) (n : ℕ) (u : ℝ) :
    c.cF * (erblPolynomial ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1))).eval u =
      -erblAnomalousDimension c n * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1) := by
  have h := congrArg (eval u) (cF_smul_erblPolynomial_gegenbauerThreeHalves_comp c n)
  simp only [eval_smul, smul_eq_mul, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one] at h
  exact h

/-- `cF_mul_eval_erblPolynomial_gegenbauerThreeHalves_comp`, integrated: for any function `g`
and any measure `μ`, `C_F ∫ (erblPolynomial (C_n^{(3/2)}(2X - 1)))(u) g(u) ∂μ` is `-γ_n` times
the Gegenbauer moment `∫ C_n^{(3/2)}(2u - 1) g(u) ∂μ` of `g`. Like the polynomial rules, as a
simplification rule it is tried before the subterms are simplified, so that it also applies in
the explicit degrees `0` and `1`, where the Gegenbauer polynomial inside `erblPolynomial` would
otherwise be rewritten first. -/
@[simp↓]
theorem cF_mul_integral_eval_erblPolynomial_gegenbauerThreeHalves_comp (c : ColorFactors) (n : ℕ)
    {μ : Measure ℝ} {g : ℝ → ℝ} :
    c.cF * ∫ u, (erblPolynomial ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1))).eval u * g u ∂μ =
      -erblAnomalousDimension c n *
        ∫ u, ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)).eval u * g u ∂μ := by
  simp_rw [← integral_const_mul, ← mul_assoc, cF_mul_eval_erblPolynomial_gegenbauerThreeHalves_comp]
  simp [eval_comp]

/-- **Gegenbauer eigenfunctions of the ERBL operator.** On the unit interval, the weighted
Gegenbauer polynomial `u (1 - u) C_n^{(3/2)}(2u - 1)` is an eigenfunction of the leading-order
ERBL operator, with eigenvalue the negated anomalous dimension
`-γ_n = γ_qq(n + 1) = C_F [3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))]`, the moment of the
leading-order non-singlet splitting kernel `P_qq`. -/
theorem erbl_mul_mul_one_sub_gegenbauerThreeHalves (c : ColorFactors) (n : ℕ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    erbl c (fun v => v * (1 - v) * (gegenbauerThreeHalves ℝ n).eval (2 * v - 1)) u =
      -erblAnomalousDimension c n *
        (u * (1 - u) * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) := by
  have h := erbl_mul_mul_one_sub_eval c ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) hu
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one] at h
  rw [h]
  linear_combination u * (1 - u) * cF_mul_eval_erblPolynomial_gegenbauerThreeHalves_comp c n u

/-! ### Ordering of the anomalous dimensions -/

/-- The zeroth ERBL anomalous dimension vanishes: the asymptotic amplitude `6 u (1 - u)` is a zero
mode of the ERBL operator. -/
@[simp]
theorem erblAnomalousDimension_zero (c : ColorFactors) : erblAnomalousDimension c 0 = 0 := by
  rw [erblAnomalousDimension_def, Nat.cast_zero, zero_add, moment_pqq_one, neg_zero]

/-- The first ERBL anomalous dimension is `γ_1 = (4/3) C_F`. -/
@[simp]
theorem erblAnomalousDimension_one (c : ColorFactors) :
    erblAnomalousDimension c 1 = 4 / 3 * c.cF := by
  rw [erblAnomalousDimension_def, Nat.cast_one, one_add_one_eq_two, moment_pqq_two, neg_neg]

/-- The second ERBL anomalous dimension is `γ_2 = (25/12) C_F`. -/
@[simp]
theorem erblAnomalousDimension_two (c : ColorFactors) :
    erblAnomalousDimension c 2 = 25 / 12 * c.cF := by
  rw [erblAnomalousDimension_eq]
  norm_num [harmonic, Finset.sum_range_succ]
  ring

/-- For `C_F ≥ 0`, the ERBL anomalous dimensions are monotone in the degree. -/
theorem erblAnomalousDimension_monotone {c : ColorFactors} (hc : 0 ≤ c.cF) :
    Monotone (erblAnomalousDimension c) := fun _ _ h => by
  simpa only [erblAnomalousDimension_def, neg_le_neg_iff] using moment_pqq_antitone c hc h

/-- For `C_F ≥ 0`, the ERBL anomalous dimensions are nonnegative. -/
theorem erblAnomalousDimension_nonneg {c : ColorFactors} (hc : 0 ≤ c.cF) (n : ℕ) :
    0 ≤ erblAnomalousDimension c n :=
  (erblAnomalousDimension_zero c).ge.trans (erblAnomalousDimension_monotone hc n.zero_le)

/-- For `C_F > 0`, every ERBL anomalous dimension of positive degree is strictly positive. -/
theorem erblAnomalousDimension_add_one_pos {c : ColorFactors} (hc : 0 < c.cF) (n : ℕ) :
    0 < erblAnomalousDimension c (n + 1) := by
  rw [erblAnomalousDimension_def, ← Nat.cast_add_one, neg_pos]
  exact moment_pqq_neg c hc (by omega)

/-- For `C_F > 0`, the ERBL anomalous dimensions increase strictly with the degree. -/
theorem erblAnomalousDimension_strictMono {c : ColorFactors} (hc : 0 < c.cF) :
    StrictMono (erblAnomalousDimension c) := fun _ _ h => by
  simpa only [erblAnomalousDimension_def, neg_lt_neg_iff] using moment_pqq_strictAnti c hc h

end Meson
end Particles
end EpsilonEridani

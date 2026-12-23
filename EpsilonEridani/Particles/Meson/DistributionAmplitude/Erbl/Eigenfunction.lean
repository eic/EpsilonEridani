/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.LeadingOrder
import EpsilonEridani.Mathematics.Algebra.Polynomial.Comp.OneSubXExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Typeclasses.NullSingletonClassExtensions

/-!
# The eigenfunctions of the leading-order ERBL operator

The weighted Gegenbauer polynomials `u (1 - u) C_n^{(3/2)}(2u - 1)` are eigenfunctions of the
leading-order ERBL operator `V = C_F [V₀]₊ ⊗` of
`EpsilonEridani.Particles.Meson.DistributionAmplitude.Erbl.Basic`, and the eigenvalue of the `n`-th
is the moment `γ_qq(n + 1) = ∫₀¹ zⁿ P_qq(z) dz` of the leading-order non-singlet splitting kernel:

  `V[u (1 - u) C_n^{(3/2)}(2u - 1)] = γ_qq(n + 1) u (1 - u) C_n^{(3/2)}(2u - 1)` on `[0, 1]`,
  `γ_qq(n + 1) = C_F [3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))]`.

The `n`-th Gegenbauer coefficient of an amplitude therefore evolves at leading order with the
same exponent as the `(n + 1)`-th Mellin moment of a non-singlet parton density. The eigenvalue is
`0` at `n = 0`, so the asymptotic amplitude `6 u (1 - u)` is a zero mode.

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
  two regions cancel, and the next ones are read off from the coefficients of `p(1 - X)`. Detailed
  balance makes it symmetric for the pairing `∫₀¹ p(u) q(u) u (1 - u) du`
  (`integral_eval_mul_eval_erblPolynomial_comm`), by exchanging the two variables of the
  integrable integrand on the unit square.
* **Hence the orthogonal polynomials are eigenvectors.** The polynomials `C_n^{(3/2)}(2u - 1)` are
  orthogonal for that pairing, and a symmetric operator that does not raise the degree maps
  `C_n^{(3/2)}(2u - 1)` into the span of `C_0^{(3/2)}(2u - 1), …, C_n^{(3/2)}(2u - 1)` orthogonally
  to the first `n` of them. So it is a multiple of `C_n^{(3/2)}(2u - 1)`, the multiple being the
  diagonal entry (`erblPolynomial_gegenbauerThreeHalves_comp`).

## Main definitions

* `EpsilonEridani.Particles.Meson.erblPolynomial`: the ERBL operator on weighted polynomials,
  `p ↦ q` with `V₀`-plus-convolution of `v (1 - v) p(v)` equal to `u (1 - u) q(u)`.

## Main statements

* `setIntegral_erblKernel_mul_sub_eq_eval`, `erbl_mul_mul_one_sub_eval`: the ERBL operator on
  `v (1 - v) p(v)` is `C_F u (1 - u) (erblPolynomial p)(u)`.
* `natDegree_erblPolynomial_le`, `coeff_erblPolynomial_of_natDegree_le`: `erblPolynomial` is
  triangular in the monomial basis, with diagonal `3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))`.
* `integral_eval_mul_eval_erblPolynomial_comm`: `erblPolynomial` is symmetric for the weight
  `u (1 - u)`.
* `erblPolynomial_gegenbauerThreeHalves_comp`: the shifted Gegenbauer polynomials are its
  eigenvectors.
* `erbl_mul_mul_one_sub_gegenbauerThreeHalves`: `u (1 - u) C_n^{(3/2)}(2u - 1)` is an eigenfunction
  of the ERBL operator on the unit interval, with eigenvalue `γ_qq(n + 1)`.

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

open MeasureTheory Set Polynomial QFT.QCD QFT.Factorization.Evolution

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

private theorem lower_monomial (n : ℕ) (hu : 0 < u) :
    IntervalIntegrable (fun v => erblKernel v u * (v ^ n - u ^ n)) volume 0 u ∧
      ∫ v in (0 : ℝ)..u, erblKernel v u * (v ^ n - u ^ n) =
        (1 / ((n : ℝ) + 2) - 1 / 2) * u ^ (n + 1) - ((harmonic (n + 1) : ℝ) - 1) * u ^ n := by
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
    have hH : ∀ n : ℕ, (harmonic (n + 1) : ℝ) - 1 = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [harmonic_succ, Rat.cast_add, Finset.sum_range_succ, ← ih]
        push_cast
        ring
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

private theorem lower (p : ℝ[X]) (hu : 0 < u) :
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
private theorem upper (p : ℝ[X]) (hu : u < 1) :
    IntervalIntegrable (fun v => erblKernel v u * (p.eval v - p.eval u)) volume u 1 ∧
      ∫ v in u..1, erblKernel v u * (p.eval v - p.eval u) =
        (erblLower (p.comp (1 - X))).eval (1 - u) := by
  obtain ⟨hi, he⟩ := lower (p.comp (1 - X)) (sub_pos.2 hu)
  set g : ℝ → ℝ := fun v =>
    erblKernel v (1 - u) * ((p.comp (1 - X)).eval v - (p.comp (1 - X)).eval (1 - u))
  have heq : EqOn (fun v => g (1 - v)) (fun v => erblKernel v u * (p.eval v - p.eval u))
      (uIoo u 1) := by
    intro v hv
    rw [uIoo_of_le hu.le] at hv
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
its reflection under `u ↦ 1 - u`, and is characterised by `setIntegral_erblKernel_mul_sub_eq_eval`.
-/
def erblPolynomial : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  erblLower + (aeval (1 - X : ℝ[X])).toLinearMap ∘ₗ erblLower ∘ₗ (aeval (1 - X : ℝ[X])).toLinearMap

private theorem erblPolynomial_apply (p : ℝ[X]) :
    erblPolynomial p = erblLower p + (erblLower (p.comp (1 - X))).comp (1 - X) := by
  simp [erblPolynomial, comp_eq_aeval]

/-- For a polynomial `p` and `u ∈ (0, 1)`,
`∫₀¹ V₀(v, u) (p(v) - p(u)) dv = (erblPolynomial p)(u)`. -/
theorem setIntegral_erblKernel_mul_sub_eq_eval (p : ℝ[X]) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∫ v in Icc (0 : ℝ) 1, erblKernel v u * (p.eval v - p.eval u) = (erblPolynomial p).eval u := by
  obtain ⟨hl, hl'⟩ := lower p hu.1
  obtain ⟨hr, hr'⟩ := upper p hu.2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, hl', hr', erblPolynomial_apply,
    eval_add, eval_comp]
  simp

/-- On the unit interval, the ERBL operator applied to `v (1 - v) p(v)` is
`C_F u (1 - u) (erblPolynomial p)(u)`. -/
theorem erbl_mul_mul_one_sub_eval (c : ColorFactors) (p : ℝ[X]) (hu : u ∈ Icc (0 : ℝ) 1) :
    erbl c (fun v => v * (1 - v) * p.eval v) u =
      c.cF * (u * (1 - u) * (erblPolynomial p).eval u) := by
  rw [erbl_mul_mul_one_sub c _ hu]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
  · simp
  · simp
  · rw [setIntegral_erblKernel_mul_sub_eq_eval p hu']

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
      coeff_monomial]
    by_cases h1 : n = m
    · subst h1
      simp [-harmonic_succ]
      ring
    · by_cases h2 : n = m + 1
      · subst h2
        simp [-harmonic_succ]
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
  set s := p.comp (1 - X)
  have hs : s.natDegree ≤ n := natDegree_comp_one_sub_X.trans_le hp
  have hq : (erblLower s).natDegree ≤ n + 1 := natDegree_erblLower_le hs
  have hp1 : p.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hs1 : s.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hsn : s.coeff n = (-1) ^ n * p.coeff n := coeff_comp_one_sub_X_self_of_natDegree_le hp
  rw [erblPolynomial_apply, coeff_add, coeff_add]
  constructor
  · rw [coeff_comp_one_sub_X_self_of_natDegree_le hq, coeff_erblLower_succ, coeff_erblLower_succ,
      hp1, hs1, hsn,
      pow_succ]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> ring
  · cases n with
    | zero =>
      rw [coeff_erblLower_zero, coeff_comp_one_sub_X_of_natDegree_le_succ hq, coeff_erblLower_zero,
        coeff_erblLower_succ, hs1]
      norm_num
    | succ m =>
      have hsm : s.coeff m = (-1) ^ m * (p.coeff m + (m + 1) * p.coeff (m + 1)) :=
        coeff_comp_one_sub_X_of_natDegree_le_succ hp
      rw [coeff_erblLower_succ, coeff_comp_one_sub_X_of_natDegree_le_succ hq, coeff_erblLower_succ,
        coeff_erblLower_succ, hsm, hsn, hs1, harmonic_succ (m + 1 + 1), pow_succ]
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

private theorem degree_erblPolynomial_lt {p : ℝ[X]} {n : ℕ} (hp : p.degree < n) :
    (erblPolynomial p).degree < n := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (((natDegree_erblPolynomial_le p).trans_lt
      ((natDegree_lt_iff_degree_lt hp0).2 hp)).trans_le hm)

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

/-- The integrand of the previous lemma, multiplied by the bounded function `q(u)`. -/
private theorem integrable_eval_fst_mul_erblKernel_mul_sub_erblKernel_mul_eval (p q : ℝ[X]) :
    Integrable (fun z : ℝ × ℝ => q.eval z.1 * (erblKernel z.1 z.2 * (z.2 * (1 - z.2) * p.eval z.2) -
      erblKernel z.2 z.1 * (z.1 * (1 - z.1) * p.eval z.1)))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (q.continuous (R := ℝ)).continuousOn
  exact (integrable_erblKernel_mul_sub_erblKernel_mul_eval p).bdd_mul (f := fun z => q.eval z.1)
    (q.continuous.comp continuous_fst).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc) |>.mono
      fun z hz => hM z.1 hz)

/-- The pairing of `q` with `erblPolynomial p` as an integral over the unit square. -/
private theorem integral_eval_mul_eval_erblPolynomial_eq_integral_prod (p q : ℝ[X]) :
    ∫ u, q.eval u * (erblPolynomial p).eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ z, q.eval z.1 * (erblKernel z.1 z.2 * (z.2 * (1 - z.2) * p.eval z.2) -
        erblKernel z.2 z.1 * (z.1 * (1 - z.1) * p.eval z.1))
        ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [integral_gegenbauerThreeHalvesUnitIntervalMeasure_eq_setIntegral,
    ← integral_Icc_eq_integral_Ioc,
    integral_prod _ (integrable_eval_fst_mul_erblKernel_mul_sub_erblKernel_mul_eval p q)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_Icc_mem_Ioo] with u hu
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Icc fun v hv =>
    erblKernel_mul_sub_erblKernel_mul_eq (fun v => p.eval v) (Ioo_subset_Icc_self hu) hv,
    integral_const_mul, setIntegral_erblKernel_mul_sub_eq_eval p hu, smul_eq_mul]
  ring

/-- **Symmetry.** `erblPolynomial` is symmetric for the pairing
`∫₀¹ p(u) q(u) u (1 - u) du` of `gegenbauerThreeHalvesUnitIntervalMeasure`; this is the symmetry
of the ERBL operator on the space weighted by `1 / (u (1 - u))`. -/
theorem integral_eval_mul_eval_erblPolynomial_comm (p q : ℝ[X]) :
    ∫ u, q.eval u * (erblPolynomial p).eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
      ∫ u, p.eval u * (erblPolynomial q).eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
  rw [integral_eval_mul_eval_erblPolynomial_eq_integral_prod,
    integral_eval_mul_eval_erblPolynomial_eq_integral_prod, ← sub_eq_zero]
  set μ := volume.restrict (Icc (0 : ℝ) 1)
  set F : ℝ[X] → ℝ × ℝ → ℝ := fun p z => erblKernel z.1 z.2 * (z.2 * (1 - z.2) * p.eval z.2) -
    erblKernel z.2 z.1 * (z.1 * (1 - z.1) * p.eval z.1)
  set G : ℝ × ℝ → ℝ := fun z => q.eval z.1 * F p z - p.eval z.1 * F q z
  have hint : ∀ p q : ℝ[X], Integrable (fun z => q.eval z.1 * F p z) (μ.prod μ) := fun p q =>
    integrable_eval_fst_mul_erblKernel_mul_sub_erblKernel_mul_eval p q
  rw [← integral_sub (hint p q) (hint q p)]
  -- Exchanging the two variables preserves the product measure and negates `G` on the square.
  have hswap : ∫ z, G z ∂μ.prod μ = -∫ z, G z ∂μ.prod μ :=
    calc ∫ z, G z ∂μ.prod μ = ∫ z, G z.swap ∂μ.prod μ := (integral_prod_swap G).symm
      _ = ∫ z, -G z ∂μ.prod μ := integral_congr_ae <| by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
            with z h1 h2
          simp only [G, F, Prod.fst_swap, Prod.snd_swap]
          linear_combination (q.eval z.1 * p.eval z.2 - p.eval z.1 * q.eval z.2) *
            erblKernel_mul_mul_one_sub_comm h1 h2
      _ = -∫ z, G z ∂μ.prod μ := integral_neg G
  linarith

/-! ### The Gegenbauer eigenfunctions -/

/-- **The shifted Gegenbauer polynomials are the eigenvectors of `erblPolynomial`**: it maps
`C_n^{(3/2)}(2X - 1)` to `3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))` times itself. -/
theorem erblPolynomial_gegenbauerThreeHalves_comp (n : ℕ) :
    erblPolynomial ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) =
      C (3 / 2 - 2 * (harmonic (n + 1) : ℝ) + 1 / ((n + 1) * (n + 2))) *
        (gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1) := by
  set g := (gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)
  set e : ℝ := 3 / 2 - 2 * (harmonic (n + 1) : ℝ) + 1 / ((n + 1) * (n + 2))
  have hg : g.natDegree = n := by
    simpa using (shiftedGegenbauerThreeHalvesSequence ℝ).natDegree_eq n
  set r := erblPolynomial g - C e * g
  -- The difference `r` has degree below `n`: its `n`-th coefficient is the diagonal entry.
  have hr : r.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rcases hm.eq_or_lt with rfl | hm
    · simp only [r, coeff_sub, coeff_C_mul, coeff_erblPolynomial_of_natDegree_le hg.le, e, sub_self]
    · simp only [r, coeff_sub, coeff_C_mul]
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_erblPolynomial_le g).trans_lt (hg ▸ hm)),
        coeff_eq_zero_of_natDegree_lt (hg ▸ hm), mul_zero, sub_zero]
  have hint : ∀ p q : ℝ[X], Integrable (fun u => p.eval u * q.eval u)
      gegenbauerThreeHalvesUnitIntervalMeasure := fun p q =>
    (p.continuous.mul q.continuous).continuousOn.integrable_gegenbauerThreeHalvesUnitIntervalMeasure
  -- `r` is orthogonal to `g`, and, by symmetry, to `erblPolynomial g`; hence to itself.
  have horth : ∀ q : ℝ[X], q.degree < n →
      ∫ u, g.eval u * q.eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := fun q hq => by
    simpa [g] using integral_gegenbauerThreeHalves_two_mul_sub_one_mul_eval_of_degree_lt hq
  have h1 : ∫ u, r.eval u * g.eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := by
    simp_rw [mul_comm (r.eval _)]
    exact horth r hr
  have h2 : ∫ u, r.eval u * (erblPolynomial g).eval u
      ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := by
    rw [integral_eval_mul_eval_erblPolynomial_comm g r]
    exact horth _ (degree_erblPolynomial_lt hr)
  have h3 : ∫ u, r.eval u * r.eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure = 0 := by
    calc ∫ u, r.eval u * r.eval u ∂gegenbauerThreeHalvesUnitIntervalMeasure =
        ∫ u, (r.eval u * (erblPolynomial g).eval u - e * (r.eval u * g.eval u))
          ∂gegenbauerThreeHalvesUnitIntervalMeasure := by
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          simp only [r, eval_sub, eval_mul, eval_C]
          ring
      _ = 0 := by
        rw [integral_sub (hint _ _) ((hint _ _).const_mul e), integral_const_mul, h1, h2]
        ring
  exact sub_eq_zero.1
    (integral_eval_mul_self_gegenbauerThreeHalvesUnitIntervalMeasure_eq_zero_iff.1 h3)

/-- **The ERBL eigenfunctions.** On the unit interval, the weighted Gegenbauer polynomial
`u (1 - u) C_n^{(3/2)}(2u - 1)` is an eigenfunction of the leading-order ERBL operator, with
eigenvalue the moment `γ_qq(n + 1) = C_F [3/2 - 2 S₁(n + 1) + 1 / ((n + 1) (n + 2))]` of the
leading-order non-singlet splitting kernel `P_qq`. -/
theorem erbl_mul_mul_one_sub_gegenbauerThreeHalves (c : ColorFactors) (n : ℕ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    erbl c (fun v => v * (1 - v) * (gegenbauerThreeHalves ℝ n).eval (2 * v - 1)) u =
      (pqq c).moment (n + 1) * (u * (1 - u) * (gegenbauerThreeHalves ℝ n).eval (2 * u - 1)) := by
  have h := erbl_mul_mul_one_sub_eval c ((gegenbauerThreeHalves ℝ n).comp (C 2 * X - 1)) hu
  simp only [erblPolynomial_gegenbauerThreeHalves_comp, eval_mul, eval_C, eval_comp, eval_sub,
    eval_X, eval_one] at h
  rw [h, ← Nat.cast_succ, moment_pqq c n.succ_ne_zero]
  push_cast
  ring

end Meson
end Particles
end EpsilonEridani

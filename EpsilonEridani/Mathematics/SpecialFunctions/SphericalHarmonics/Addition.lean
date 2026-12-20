/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.ReproducingKernel
public import EpsilonEridani.Mathematics.SpecialFunctions.Legendre.Zonal
import EpsilonEridani.Mathematics.Analysis.MvPolynomial.FischerSphere
import TauCeti.Analysis.SpecialFunctions.Zonal.Fischer

/-!
# The spherical harmonic addition theorem

The degree-`l` reproducing kernel of spherical harmonics on the two-sphere is a multiple of
`P_l(⟪x,y⟫)`, where `P_l` is the Legendre polynomial. The normalization is determined by
integrating the diagonal of the kernel, which gives the dimension `2l+1`.
The proof uses TauCeti's `zonalHarmonic`, `fischerRe_zonalHarmonic` and `zonalPolynomial_three`.

See Stein and Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter IV, §2.
-/

public section

open MeasureTheory MvPolynomial TauCeti Finset
open scoped InnerProductSpace

namespace EpsilonEridani

open EpsilonEridani.Polynomial

local notation "𝕊" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

/-- The Fischer pairing evaluation formula makes the Legendre polynomial a fixed multiple
of the reproducing kernel, with a proportionality factor independent of the two directions. -/
private theorem exists_legendre_eval_inner_eq_mul_kernel (l : ℕ) :
    ∃ c : ℝ, ∀ x y : 𝕊,
      (legendre l).eval ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        c * sphericalHarmonicKernel μ l x y := by
  let D : ℝ := ∏ j ∈ range l, (2 * (j + 1) * (3 + 2 * j) : ℝ)
  have hD : 0 < D := Finset.prod_pos fun _ _ ↦ by positivity
  refine ⟨μ.toSphere.real Set.univ * (2 ^ l * l.factorial *
    ((zonalPolynomial 3 l).coeff l * l.factorial)) / D, fun x y ↦ ?_⟩
  apply mul_left_cancel₀ hD.ne'
  rw [← mul_assoc, mul_div_cancel₀ _ hD.ne']
  let p := zonalHarmonic 3 l x.val
  have hp : p ∈ harmonicSubmodule (Fin 3) ℝ l :=
    zonalHarmonic_mem_harmonicSubmodule (by decide) l (norm_eq_of_mem_sphere x)
  obtain ⟨q, hq, hqLp⟩ := mem_sphericalHarmonicSubmodule_iff.mp
    (toLp_sphericalHarmonicKernel_mem_sphericalHarmonicSubmodule μ l y)
  have hqeq : sphereEval q = sphericalHarmonicKernel μ l y :=
    (ContinuousMap.toLp_injective μ.toSphere) hqLp
  have hrep := integral_sphericalHarmonicKernel_mul_of_mem
    (toLp_sphereEval_mem_sphericalHarmonicSubmodule (μ := μ) hp) y
  have hpair := prod_mul_integral_sphereEval_mul_eq_mul_fischerRe μ hp hq
  have hfish := fischerRe_zonalHarmonic hq x.val
  have hval : sphereEval p y = (legendre l).eval
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    simpa only [p, sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply,
      zonalPolynomial_three_eq_legendre] using
      eval_zonalHarmonic (by decide) l x.val (norm_eq_of_mem_sphere y)
  rw [hqeq] at hpair
  simp_rw [mul_comm (sphereEval p _)] at hpair
  rw [hrep, hval] at hpair
  have hqx : eval (fun i ↦ x.val i) q = sphericalHarmonicKernel μ l x y := by
    have h := congrArg (fun f : C(𝕊, ℝ) ↦ f x) hqeq
    simpa only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply,
      sphericalHarmonicKernel_comm μ l y x] using h
  rw [hfish, hqx] at hpair
  simpa only [D, Fintype.card_fin, Nat.cast_ofNat, mul_assoc] using hpair

/-- **Spherical harmonic addition theorem, kernel form.** The Legendre polynomial of the
inner product of two unit directions equals the degree-`l` reproducing kernel times the
surface measure of the sphere divided by `2l+1`. -/
theorem legendre_eval_inner_eq_sphereMeasure_div_mul_sphericalHarmonicKernel (l : ℕ) (x y : 𝕊) :
    (legendre l).eval ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      (μ.toSphere.real Set.univ / (2 * l + 1)) * sphericalHarmonicKernel μ l x y := by
  obtain ⟨c, hc⟩ := exists_legendre_eval_inner_eq_mul_kernel μ l
  have hdiag : (fun _ : 𝕊 ↦ (1 : ℝ)) = fun x ↦ c * sphericalHarmonicKernel μ l x x := by
    funext x
    simpa only [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, legendre_eval_one]
      using hc x x
  have hdim : μ.toSphere.real Set.univ = c * (2 * l + 1) := by
    have h := congrArg (fun f : 𝕊 → ℝ ↦ ∫ x, f x ∂μ.toSphere) hdiag
    simpa only [integral_const_mul, integral_const, smul_eq_mul, mul_one,
      integral_sphericalHarmonicKernel_diag] using h
  have hc' : c = μ.toSphere.real Set.univ / (2 * l + 1) :=
    (eq_div_iff (by positivity)).2 hdim.symm
  rw [hc, hc']

/-- **Spherical harmonic addition theorem.** For any two unit directions, the Legendre
polynomial of their inner product is the sum of products of the degree-`l` orthonormal
spherical harmonics, multiplied by the area of the sphere divided by `2l+1`. -/
theorem legendre_eval_inner_eq_sphereMeasure_div_mul_sum_sphericalHarmonic_mul (l : ℕ) (x y : 𝕊) :
    (legendre l).eval ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      (μ.toSphere.real Set.univ / (2 * l + 1)) * ∑ m : Fin (2 * l + 1),
        sphericalHarmonic μ ⟨l, m⟩ x * sphericalHarmonic μ ⟨l, m⟩ y := by
  rw [legendre_eval_inner_eq_sphereMeasure_div_mul_sphericalHarmonicKernel μ l x y,
    sphericalHarmonicKernel_apply]

end EpsilonEridani

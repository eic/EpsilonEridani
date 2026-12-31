/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Strip
public import EpsilonEridani.QFT.Scattering.DIS.CrossSection
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Basic

/-!
# Weighted moments of a structure function

The sum rules of inclusive DIS are statements about weighted integrals over the Bjorken variable,

  `momentF F w Q² = ∫₀¹ dx w(x) F(x, Q²)`,

of a structure function `F`. The weights that occur are `x^(N-2)` for the moments of `F₂` that
the operator-product expansion organises, `x^(N-1)` for those of `F₃`, and `1/x` for the Adler
and the Gottfried sum rules. No integrability is built into `momentF`: it is the interval
integral, and a statement that needs the integrand to be integrable says so as a hypothesis.

In the parton model, `F₂ = x Σᵢ eᵢ² qᵢ` (`DIS.f2LO`), so the `x^n`-weighted moment of `F₂` is the
charge-weighted sum of the `(n + 1)`-th Mellin moments of the densities (`momentF_f2LO_pow`):
each power-weighted sum rule has a structure-function form and a density form, and they are the
same statement. The `1/x`-weighted sum rules are bridged separately, for instance the Gottfried
sum by `Inclusive.gottfriedSum_eq_mul_integral_sub`.

The weighted moment is the common form of the other unit-interval moments of the library: the
polarized first moments `DIS.Polarized.firstMomentG1` and `DIS.Polarized.firstMomentG2` are its
weight-`1` case (`firstMomentG1_eq_momentF`, `firstMomentG2_eq_momentF`), and at a natural power
weight `xⁿ` it is the DIS Mellin transform `Factorization.Convolution.mellinDis` at the index
`n + 1`, in that transform's convention (`mellinDis_eq_momentF`).

## Main definitions

* `momentF`: the weighted moment `∫₀¹ w F` of a structure function at a scale.

## Main statements

* `momentF_congr`, `momentF_const_mul`, `momentF_add`, `momentF_sub`: the weighted moment is
  determined by its integrand on `(0, 1]` and is linear under integrability;
  `momentF_weight_one`: with weight `1` it is the integral over `[0, 1]`.
* `intervalIntegrable_div_of_isBigO_rpow`: a positive small-`x` power bound on a locally
  integrable numerator suffices for convergence of its `1/x` moment.
* `momentF_f2LO_pow`: for integrable moment integrands, `∫₀¹ xⁿ F₂ = Σᵢ eᵢ² ∫₀¹ x^(n+1) qᵢ`, the
  structure-function moment as a charge-weighted sum of `PDF.mellinMoment`s, and
  `momentF_f2LO_pow_of_regularity`: the same for a regular density.
* `firstMomentG1_eq_momentF`, `firstMomentG2_eq_momentF`, `mellinDis_eq_momentF`: the bridges
  to the polarized first moments and to the DIS Mellin transform.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Inclusive

open Particles.Parton.PDF (Pdf Regularity mellinMoment mellinMoment_eq_intervalIntegral)
open Factorization.Convolution (mellinDis mellinDis_natCast_add_one_eq_ofReal
  mellinDisConvergent_of_isBigO_rpow mellinDisConvergent_iff_integrableOn_rpow_mul)
open scoped Asymptotics Topology

/-- **The weighted moment of a structure function**, `∫₀¹ dx w(x) F(x, Q²)`, at the scale `Q2`.
It is the interval integral, so it is `0` when the integrand is not integrable; the statements
using it carry the integrability they need as hypotheses. -/
def momentF (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (Q2 : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, w x * F x Q2

theorem momentF_def (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (Q2 : ℝ) :
    momentF F w Q2 = ∫ x in (0 : ℝ)..1, w x * F x Q2 :=
  (rfl)

/-- The weighted moment is `0` when its weighted integrand is not integrable on the unit
interval. -/
theorem momentF_eq_zero_of_not_intervalIntegrable {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {Q2 : ℝ}
    (h : ¬ IntervalIntegrable (fun x => w x * F x Q2) MeasureTheory.volume 0 1) :
    momentF F w Q2 = 0 :=
  intervalIntegral.integral_undef h

/-- The `1/x` moment on the unit interval converges when its numerator is locally integrable on
`(0, 1]` and is `O(x ^ δ)` as `x → 0⁺` for `δ > 0`. In the Adler and Gottfried sum rules the
numerator is the difference of the structure functions. -/
theorem intervalIntegrable_div_of_isBigO_rpow {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hloc : MeasureTheory.LocallyIntegrableOn f (Set.Ioc 0 1) MeasureTheory.volume)
    (h : f =O[𝓝[>] 0] fun x => x ^ δ) :
    IntervalIntegrable (fun x => f x / x) MeasureTheory.volume 0 1 := by
  have hmoment := mellinDisConvergent_iff_integrableOn_rpow_mul.mp
    (mellinDisConvergent_of_isBigO_rpow (b := -δ) (N := 0) hloc
      (by simpa only [neg_neg] using h) (by simpa using hδ))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (by
    simpa only [Complex.zero_re, zero_sub, Real.rpow_neg_one, div_eq_inv_mul] using hmoment)

/-- Two weighted moments agree when their weighted integrands agree on `(0, 1]`: the point `0`,
where a `1/x` weight is singular, does not matter. -/
theorem momentF_congr {F G : ℝ → ℝ → ℝ} {w v : ℝ → ℝ} {Q2 : ℝ}
    (h : ∀ x ∈ Set.Ioc (0 : ℝ) 1, w x * F x Q2 = v x * G x Q2) :
    momentF F w Q2 = momentF G v Q2 :=
  intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx =>
    h x (by rwa [Set.uIoc_of_le zero_le_one] at hx))

/-- A constant factor of the structure function comes out of its weighted moment. -/
theorem momentF_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (Q2 : ℝ) :
    momentF (fun x Q2 => c * F x Q2) w Q2 = c * momentF F w Q2 := by
  rw [momentF_def, momentF_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- The weighted moment of a sum is the sum of the weighted moments, when both weighted
integrands are integrable on the unit interval. -/
theorem momentF_add {F G : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {Q2 : ℝ}
    (hF : IntervalIntegrable (fun x => w x * F x Q2) MeasureTheory.volume 0 1)
    (hG : IntervalIntegrable (fun x => w x * G x Q2) MeasureTheory.volume 0 1) :
    momentF (fun x Q2 => F x Q2 + G x Q2) w Q2 = momentF F w Q2 + momentF G w Q2 := by
  simp only [momentF_def, mul_add]
  exact intervalIntegral.integral_add hF hG

/-- The weighted moment of a difference is the difference of the weighted moments, when both
weighted integrands are integrable on the unit interval. -/
theorem momentF_sub {F G : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {Q2 : ℝ}
    (hF : IntervalIntegrable (fun x => w x * F x Q2) MeasureTheory.volume 0 1)
    (hG : IntervalIntegrable (fun x => w x * G x Q2) MeasureTheory.volume 0 1) :
    momentF (fun x Q2 => F x Q2 - G x Q2) w Q2 = momentF F w Q2 - momentF G w Q2 := by
  simp only [momentF_def, mul_sub]
  exact intervalIntegral.integral_sub hF hG

private theorem pow_mul_f2LO {ι : Type} [Fintype ι] (e : ι → ℝ) (q : Pdf ι)
    (n : ℕ) (x Q2 : ℝ) :
    x ^ n * f2LO e q x Q2 = ∑ i, e i ^ 2 * (x ^ (n + 1) * q i x Q2) := by
  simp only [f2LO_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The `xⁿ`-weighted leading-order `F₂` integrand is interval integrable on `[0, 1]` when the
`x^(n+1)`-weighted density integrands are. -/
theorem intervalIntegrable_pow_mul_f2LO {ι : Type} [Fintype ι] {q : Pdf ι} {n : ℕ} {Q2 : ℝ}
    (h : ∀ i, IntervalIntegrable (fun x => x ^ (n + 1) * q i x Q2) MeasureTheory.volume 0 1)
    (e : ι → ℝ) :
    IntervalIntegrable (fun x => x ^ n * f2LO e q x Q2) MeasureTheory.volume 0 1 := by
  refine (IntervalIntegrable.sum (s := Finset.univ) fun i _ => (h i).const_mul (e i ^ 2)).congr ?_
  intro x _
  simpa only [Finset.sum_apply] using (pow_mul_f2LO e q n x Q2).symm

/-- **The moments of `F₂` are the Mellin moments of the densities.** For the quark charges `e`
and a density `q` whose `(n + 1)`-th moment integrands are integrable on the unit interval (every
regular density, by `PDF.Regularity.momentIntegrable`), the `xⁿ`-weighted moment of the
leading-order `F₂ = x Σᵢ eᵢ² qᵢ` is `Σᵢ eᵢ² ∫₀¹ x^(n+1) qᵢ`. -/
theorem momentF_f2LO_pow {ι : Type} [Fintype ι] {q : Pdf ι} {n : ℕ} {Q2 : ℝ}
    (h : ∀ i, IntervalIntegrable (fun x => x ^ (n + 1) * q i x Q2) MeasureTheory.volume 0 1)
    (e : ι → ℝ) :
    momentF (f2LO e q) (fun x => x ^ n) Q2 = ∑ i, e i ^ 2 * mellinMoment q (n + 1) i Q2 := by
  simp only [momentF_def, mellinMoment_eq_intervalIntegral, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i _ => (h i).const_mul _]
  exact intervalIntegral.integral_congr fun x _ => pow_mul_f2LO e q n x Q2

/-- `momentF_f2LO_pow` for a regular density, whose moment integrands are all integrable. -/
theorem momentF_f2LO_pow_of_regularity {ι : Type} [Fintype ι] {q : Pdf ι} (h : Regularity q)
    (e : ι → ℝ) (n : ℕ) (Q2 : ℝ) :
    momentF (f2LO e q) (fun x => x ^ n) Q2 = ∑ i, e i ^ 2 * mellinMoment q (n + 1) i Q2 :=
  momentF_f2LO_pow (fun i => h.momentIntervalIntegrable (n + 1) i Q2 0 1) e

/-- The weighted moment with weight `1` is the integral of the structure function over the closed
unit interval: the half-open interval of the interval integral differs from it by the null set
`{0}`. -/
theorem momentF_weight_one (F : ℝ → ℝ → ℝ) (Q2 : ℝ) :
    momentF F (fun _ => 1) Q2 = ∫ x in Set.Icc (0 : ℝ) 1, F x Q2 := by
  rw [momentF_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp only [one_mul]

/-- The polarized first moment `Γ₁ = ∫₀¹ g₁` is the weighted moment of `g₁` with weight `1`. -/
theorem firstMomentG1_eq_momentF (G : Polarized.StructureFunctions) (Q2 : ℝ) :
    Polarized.firstMomentG1 G Q2 = momentF G.g1 (fun _ => 1) Q2 :=
  (momentF_weight_one G.g1 Q2).symm

/-- The polarized first moment `Γ₂ = ∫₀¹ g₂` is the weighted moment of `g₂` with weight `1`. -/
theorem firstMomentG2_eq_momentF (G : Polarized.StructureFunctions) (Q2 : ℝ) :
    Polarized.firstMomentG2 G Q2 = momentF G.g2 (fun _ => 1) Q2 :=
  (momentF_weight_one G.g2 Q2).symm

/-- **The power-weighted moments are the DIS Mellin transform.** The `xⁿ`-weighted moment of `F`
is the DIS Mellin transform of `F(·, Q²)` at the index `n + 1`: `mellinDis` puts the weight
`x^(N-1)` on the integrand. -/
theorem mellinDis_eq_momentF (F : ℝ → ℝ → ℝ) (n : ℕ) (Q2 : ℝ) :
    mellinDis (fun x => F x Q2) ((n : ℂ) + 1) = ((momentF F (fun x => x ^ n) Q2 : ℝ) : ℂ) := by
  rw [mellinDis_natCast_add_one_eq_ofReal, momentF_def, intervalIntegral.integral_of_le zero_le_one]

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani

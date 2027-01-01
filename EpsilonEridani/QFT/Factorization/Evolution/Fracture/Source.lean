/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Fracture.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.PartonPair

/-!
# The source of target-region hadrons in the evolution of fracture functions

As the scale rises, a hadron `h` of momentum fraction `ζ` that accompanies a parton `i` of momentum
fraction `x` can also come from the evolution itself: a parton `j` of the target splits as
`j → i + k`, and the emitted parton `k`, of momentum fraction `w`, fragments into `h`. With
`G_ik(x, w)` the density of the pairs of partons (`splittingPairDensity`) this is the source term of
Trentadue and Veneziano,

`S_h^i(x, ζ) = ∑_k ∫_ζ^{1-x} (dw / w) G_ik(x, w) D_h^k(ζ / w)`,

the collinear convolution of `G_ik(x, ·)` with the fragmentation function of `k`. The limit `1 - x`
comes from the support of the densities, `f_j(y) = 0` for `y > 1`.

## Main definitions

* `fractureSource c f D`: the source term `S_h^i(x, ζ, Q²)`.
* `IsLOFractureEvolutionLogScaleEquation c αs T f D M`: `M` solves the leading-order evolution
  equation with this source, all integrals of which converge.

## Main results

* `fractureSource_eq_sum_setIntegral`, `fractureSource_eq_sum_setIntegral_loSplittingFunction`: the
  source as an integral over the momentum of the emitted parton, and over the splitting variable.
* `sum_integral_mul_fractureSource`: the momentum of all hadrons in the source is that of the
  emitted partons.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive
  hard processes in QCD*, Phys. Lett. B323 (1994) 201.
* D. Graudenz, *One-particle inclusive processes in deeply inelastic lepton-nucleon scattering*,
  Nucl. Phys. B432 (1994) 351.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species Particles.Fragmentation
open EpsilonEridani.QFT.Factorization.Convolution

variable (c : ColorFactors) {Hadron Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]

/-! ### The source term -/

/-- The source term of the evolution of fracture functions,
`S_h^i(x, ζ, Q²) = ∑_k (G_ik(x, ·) ⊗ D_h^k)(ζ)`: the density of hadrons `h` of momentum fraction `ζ`
from the partons emitted together with a parton `i` of momentum fraction `x`, per unit of log scale
and per `α_s / 2π`, for parton densities `f` and fragmentation functions `D`. -/
noncomputable def fractureSource (f : PDF.Pdf (Species Flavor)) (D : Frag Hadron (Species Flavor)) :
    Fracture Hadron (Species Flavor) :=
  fun h i x ζ Q2 => ∑ k, mellinConv (splittingPairDensity c (fun j y => f j y Q2) i k x)
    (fun z => D h k z Q2) ζ

/-- Unfolding lemma for `fractureSource`. -/
theorem fractureSource_apply (f : PDF.Pdf (Species Flavor)) (D : Frag Hadron (Species Flavor))
    (h : Hadron) (i : Species Flavor) (x ζ Q2 : ℝ) :
    fractureSource c f D h i x ζ Q2 =
      ∑ k, mellinConv (splittingPairDensity c (fun j y => f j y Q2) i k x)
        (fun z => D h k z Q2) ζ :=
  (rfl)

/-- The source respects the support of the fracture functions: it vanishes for `ζ > 1 - x`, when the
densities vanish above `1`. -/
theorem fractureSource_eq_zero_of_one_sub_lt {f : PDF.Pdf (Species Flavor)}
    (D : Frag Hadron (Species Flavor)) (h : Hadron) (i : Species Flavor) {x ζ Q2 : ℝ}
    (hf : ∀ j y, 1 < y → f j y Q2 = 0) (hxζ : 1 - x < ζ) :
    fractureSource c f D h i x ζ Q2 = 0 := by
  rw [fractureSource_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hζ : ζ ∈ Ioc (0 : ℝ) 1
  · rw [mellinConv_apply_of_mem _ _ hζ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf i k (hxζ.trans_le hw.1), zero_mul, zero_div]
  · exact mellinConv_apply_eq_zero_of_notMem _ _ hζ

/-- **The source over the momentum of the emitted parton.** The emitted parton `k` carries
`ζ ≤ w ≤ 1 - x` and the hadron the fraction `ζ / w` of it:
`S_h^i(x, ζ) = ∑_k ∫_ζ^{1-x} (dw / w) G_ik(x, w) D_h^k(ζ / w)`, for `x, ζ > 0`, when the densities
vanish above `1`. For `x + ζ > 1` both sides are zero. -/
theorem fractureSource_eq_sum_setIntegral {f : PDF.Pdf (Species Flavor)}
    (D : Frag Hadron (Species Flavor)) (h : Hadron) (i : Species Flavor) {x ζ Q2 : ℝ}
    (hf : ∀ j y, 1 < y → f j y Q2 = 0) (hx : 0 < x) (hζ : 0 < ζ) :
    fractureSource c f D h i x ζ Q2 =
      ∑ k, ∫ w in Icc ζ (1 - x), splittingPairDensity c (fun j y => f j y Q2) i k x w *
        D h k (ζ / w) Q2 / w := by
  rcases lt_or_ge 1 (x + ζ) with hxζ | hxζ
  · simp [fractureSource_eq_zero_of_one_sub_lt c D h i hf (sub_lt_iff_lt_add'.2 hxζ),
      Icc_eq_empty_of_lt (sub_lt_iff_lt_add'.2 hxζ)]
  rw [fractureSource_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mellinConv_apply_of_mem _ _ ⟨hζ, by linarith⟩]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc_right (by linarith)) fun w hw => ?_
  rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf i k (not_le.1 fun h => hw.2 ⟨hw.1.1, h⟩),
    zero_mul, zero_div]

/-- **The source over the splitting variable**, the form of Trentadue and Veneziano. The parton `i`
keeps the fraction `z` of the momentum `x / z` of its parent, the emitted parton carries
`x (1 - z) / z`, and `z` runs from `x` to `x / (x + ζ)`. This holds for `x, ζ > 0`, when
the densities vanish above `1`. -/
theorem fractureSource_eq_sum_setIntegral_loSplittingFunction {f : PDF.Pdf (Species Flavor)}
    (D : Frag Hadron (Species Flavor)) (h : Hadron) (i : Species Flavor) {x ζ Q2 : ℝ}
    (hf : ∀ j y, 1 < y → f j y Q2 = 0) (hx : 0 < x) (hζ : 0 < ζ) :
    fractureSource c f D h i x ζ Q2 =
      ∑ k, ∫ z in Icc x (x / (x + ζ)), (∑ j, loSplittingFunction c i j k z * f j (x / z) Q2) / z *
        (D h k (ζ / (x * (1 - z) / z)) Q2 / (x * (1 - z) / z)) := by
  rw [fractureSource_eq_sum_setIntegral c D h i hf hx hζ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_Icc_eq_setIntegral_div_sq_smul_comp_div_sub _ hx hζ.le]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have hz0 : z ≠ 0 := (hx.trans_le hz.1).ne'
  have hw : x / z - x = x * (1 - z) / z := by field_simp
  simp only [smul_eq_mul, splittingPairDensity_apply, add_sub_cancel, div_div_cancel₀ hx.ne', ← hw]
  field_simp

/-- The momentum integrand of one summand of the source, from the emitted parton `k`. -/
private theorem integrableOn_mul_mellinConv_splittingPairDensity {f : Species Flavor → ℝ → ℝ}
    {D : Frag Hadron (Species Flavor)} {h : Hadron} (i : Species Flavor) {k : Species Flavor}
    {x Q2 : ℝ} (hx : 0 < x) (hf1 : ∀ j y, 1 < y → f j y = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (hD : IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1)) :
    IntegrableOn (fun ζ => ζ * mellinConv (splittingPairDensity c f i k x)
      (fun z => D h k z Q2) ζ) (Ioc 0 1) := by
  simpa only [pow_one] using mellinDisConvergent_natCast_add_one_iff.1
    ((mellinDisConvergent_splittingPairDensity c hf1 i k hx hf).mellinConv
      (mellinDisConvergent_natCast_add_one_iff.2
        (by simpa only [pow_one] using hD.mono_set Ioc_subset_Icc_self)))

/-- The momentum integrand `ζ S_h^i(x, ζ)` of the source is integrable on `(0, 1]` at `0 < x`,
when the densities vanish above `1`, the test function of each density at `x` is integrable, and
`z D_h^k(z)` is integrable on `[0, 1]` for every parton `k`. -/
theorem integrableOn_mul_fractureSource {f : PDF.Pdf (Species Flavor)}
    {D : Frag Hadron (Species Flavor)} (h : Hadron) (i : Species Flavor) {x Q2 : ℝ}
    (hx : 0 < x) (hf1 : ∀ j y, 1 < y → f j y Q2 = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (fun y => f j y Q2) x) volume 0 1)
    (hD : ∀ k, IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1)) :
    IntegrableOn (fun ζ => ζ * fractureSource c f D h i x ζ Q2) (Ioc 0 1) := by
  simp only [fractureSource_apply, Finset.mul_sum]
  exact integrable_finsetSum _ fun k _ =>
    integrableOn_mul_mellinConv_splittingPairDensity c i hx hf1 hf (hD k)

/-- **The momentum of one hadron species in the source** is that of the emitted partons `k` times
the momentum fraction `∫₀¹ z D_h^k(z) dz` they pass to `h`:
`∫₀^{1-x} ζ S_h^i(x, ζ) dζ = ∑_k (∫₀^{1-x} w G_ik(x, w) dw) (∫₀¹ z D_h^k(z) dz)`. Here `0 < x ≤ 1`,
the densities vanish above `1`, the test function of each density at `x` is integrable, and
`z D_h^k(z)` is integrable on `[0, 1]` for every parton `k`. -/
theorem integral_mul_fractureSource {f : PDF.Pdf (Species Flavor)}
    {D : Frag Hadron (Species Flavor)} (h : Hadron) (i : Species Flavor) {x Q2 : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf1 : ∀ j y, 1 < y → f j y Q2 = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (fun y => f j y Q2) x) volume 0 1)
    (hD : ∀ k, IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1)) :
    ∫ ζ in 0..1 - x, ζ * fractureSource c f D h i x ζ Q2 =
      ∑ k, (∫ w in 0..1 - x, w * splittingPairDensity c (fun j y => f j y Q2) i k x w) *
        zMoment D 1 h k Q2 := by
  have hsupp {g : ℝ → ℝ} (hg : ∀ ζ ∈ Ioc (1 - x) 1, g ζ = 0) :
      ∫ ζ in 0..1 - x, g ζ = ∫ ζ in Ioc 0 1, g ζ := by
    rw [intervalIntegral_eq_of_forall_mem_Ioc_eq_zero (sub_nonneg.2 hx.2)
      (by linarith [hx.1]) hg, intervalIntegral.integral_of_le zero_le_one]
  rw [hsupp fun ζ hζ => by rw [fractureSource_eq_zero_of_one_sub_lt c D h i hf1 hζ.1, mul_zero]]
  simp only [fractureSource_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ =>
    integrableOn_mul_mellinConv_splittingPairDensity c i hx.1 hf1 hf (hD k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := moment_mellinConv _ _ 1 (mellinDisConvergent_splittingPairDensity c hf1 i k hx.1 hf)
    (mellinDisConvergent_natCast_add_one_iff.2
      (by simpa only [pow_one] using (hD k).mono_set Ioc_subset_Icc_self))
  simp only [pow_one] at h1
  rw [h1, hsupp fun w hw => by
    rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf1 i k hw.1, mul_zero]]
  simp only [zMoment, integral_Icc_eq_integral_Ioc, pow_one]

/-- **The momentum of the source is that of the emitted partons**, under the hypotheses of
`integral_mul_fractureSource` for every hadron, when the fragmentation functions satisfy their
momentum sum rule at the scale: `∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ = ∑_k ∫₀^{1-x} w G_ik(x, w) dw`. -/
theorem sum_integral_mul_fractureSource [Fintype Hadron] {f : PDF.Pdf (Species Flavor)}
    {D : Frag Hadron (Species Flavor)} (i : Species Flavor) {x Q2 : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf1 : ∀ j y, 1 < y → f j y Q2 = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (fun y => f j y Q2) x) volume 0 1)
    (hD : ∀ h k, IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1))
    (hD1 : ∀ k, ∑ h, zMoment D 1 h k Q2 = 1) :
    ∑ h, ∫ ζ in 0..1 - x, ζ * fractureSource c f D h i x ζ Q2 =
      splittingMomentum c (fun j y => f j y Q2) i x := by
  rw [Finset.sum_congr rfl fun h _ => integral_mul_fractureSource c h i hx hf1 hf (hD h),
    Finset.sum_comm, splittingMomentum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, hD1 k, mul_one]

/-! ### The leading-order evolution equation -/

/-- The fracture functions `M` solve the **leading-order evolution equation**, with the source from
the parton densities `f` and the fragmentation functions `D`, at the log scales in `T`. The
densities vanish above `1`, and at every interior point of the unit triangle the integrals on the
right-hand side converge, so that none of them is zero by default. For the regular parts of the
kernels, which are bounded by a multiple of `1 / z`, this follows from `intervalIntegrable_plus`. -/
structure IsLOFractureEvolutionLogScaleEquation (αs : RunningCoupling) (T : Set ℝ)
    (f : PDF.Pdf (Species Flavor)) (D : Frag Hadron (Species Flavor))
    (M : Fracture Hadron (Species Flavor)) : Prop extends
    IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M where
  /-- No parent parton carries more than the momentum of the target. -/
  pdf_support : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0
  /-- The integral of `[1 / (1 - z)]₊` in the convolution with `M_h^j(·, ζ)` converges. -/
  intervalIntegrable_plus : ∀ h j x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (mellinTestFunction
      (fun y => M h j y ζ (Real.exp τ)) x z - M h j x ζ (Real.exp τ))) volume 0 1
  /-- The integral over the momentum `w` of the emitted parton `k` in the source converges. -/
  integrableOn_source : ∀ h i k x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    IntegrableOn (fun w => splittingPairDensity c (fun j y => f j y (Real.exp τ)) i k x w *
      D h k (ζ / w) (Real.exp τ) / w) (Icc ζ 1)

end EpsilonEridani.QFT.Factorization.Evolution

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Functional
import EpsilonEridani.Mathematics.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurableExtensions

/-!
# Coefficient functionals and integrals over families of test functions

A parton density is often itself an integral, `f = ∫ gₐ dν(a)`: over the virtuality and the
transverse momentum of the parton, over the states of a spectator system, or over the momentum
of a nucleon in a nucleus. The factorised expression for the whole is the integral of the
factorised expressions for the parts exactly when the coefficient functional commutes with that
integral, `C ⊗ ∫ gₐ dν(a) = ∫ C ⊗ gₐ dν(a)`. For a regular kernel this is Fubini's theorem. For
the Born term `c δ(1 - z)` it is trivial, and for a plus distribution it is Fubini's theorem for the
subtracted integrand, which needs control of the test functions at `z = 1`.

A `CoefficientFunctional` is an arbitrary function on test functions, so the exchange is a
property of a functional together with a family of test functions, `CommutesWithIntegral`. This
module proves it for the three generators and shows that it is preserved by the linear operations.

## Main definitions

* `CoefficientFunctional.CommutesWithIntegral C ν φ`: the values `C (φ a)` are integrable in `a`
  and `C` applied to `z ↦ ∫ φ a z dν(a)` is `∫ C (φ a) dν(a)`.

## Main results

* `CoefficientFunctional.commutesWithIntegral_deltaAtOne`: the exchange for `c δ(1 - z)`, when
  `φ a 1` is integrable in `a`.
* `CoefficientFunctional.commutesWithIntegral_ofRegular`: the exchange for a regular kernel `K`,
  when `K z φ a z` is integrable in `(a, z)`.
* `CoefficientFunctional.integral_const_mul_sub`: the integral of a weighted difference, when the
  weight times the difference is integrable, as is the function subtracted.
* `CoefficientFunctional.commutesWithIntegral_plusFunctional`: the exchange for the plus
  distribution `[K]₊`, when `φ a 1` is integrable in `a` and the subtracted integrand
  `K z (φ a z - φ a 1)` is integrable in `(a, z)`.
* `CoefficientFunctional.commutesWithIntegral_plusFunctional_of_abs_sub_le`: for the plus
  distribution `[K]₊` with `K z (1 - z)` integrable, it suffices that the family `φ` is jointly
  a.e. strongly measurable, that `φ a 1` is integrable in `a`, and that almost every test function
  satisfies a one-sided Lipschitz condition at `z = 1` with a constant integrable in `a`.
* `CoefficientFunctional.CommutesWithIntegral.convolve_integral_right`: the convolution with an
  integral of densities is the integral of the convolutions.
* `Convolution.intervalIntegrable_plusOneMinus_integrand_integral`: joint integrability of the
  integrand of `[1 / (1 - z)]₊` for a family of densities gives convergence for their integral.
* `Convolution.integrable_mul_mellinTestFunction_of_continuousOn`: joint integrability of the test
  functions is preserved by a kernel that is continuous on `[x, 1]`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani.QFT.Factorization

variable {κ : Type*} [MeasurableSpace κ] {ν : Measure κ}

namespace CoefficientFunctional

open EpsilonEridani.QFT.Factorization.Convolution

/-- The coefficient functional `C` commutes with the integral over `ν` of the family `φ` of test
functions: `C (φ a)` is integrable in `a`, and `C (z ↦ ∫ φ a z dν(a)) = ∫ C (φ a) dν(a)`. -/
structure CommutesWithIntegral (C : CoefficientFunctional) (ν : Measure κ) (φ : κ → ℝ → ℝ) :
    Prop where
  /-- The values of the functional on the family are integrable. -/
  integrable : Integrable (fun a => C (φ a)) ν
  /-- The functional of the integral is the integral of the functional. -/
  apply_integral : C (fun z => ∫ a, φ a z ∂ν) = ∫ a, C (φ a) ∂ν

variable {C D : CoefficientFunctional} {φ : κ → ℝ → ℝ} {K : ℝ → ℝ}

/-! ## Linear operations -/

/-- The zero functional commutes with every integral. -/
@[simp]
theorem commutesWithIntegral_zero : CommutesWithIntegral 0 ν φ :=
  ⟨by simp, by simp⟩

/-- The exchange is preserved by sums of functionals. -/
theorem CommutesWithIntegral.add (hC : CommutesWithIntegral C ν φ)
    (hD : CommutesWithIntegral D ν φ) : CommutesWithIntegral (C + D) ν φ where
  integrable := hC.integrable.add hD.integrable
  apply_integral := by
    simp only [Pi.add_apply, hC.apply_integral, hD.apply_integral,
      integral_add hC.integrable hD.integrable]

/-- The exchange is preserved by scalar multiples of the functional. -/
theorem CommutesWithIntegral.smul (hC : CommutesWithIntegral C ν φ) (c : ℝ) :
    CommutesWithIntegral (c • C) ν φ where
  integrable := hC.integrable.smul c
  apply_integral := by
    simp only [Pi.smul_apply, hC.apply_integral, integral_smul]

/-- The exchange is preserved by negation of the functional. -/
theorem CommutesWithIntegral.neg (hC : CommutesWithIntegral C ν φ) :
    CommutesWithIntegral (-C) ν φ := by
  simpa only [neg_one_smul] using hC.smul (-1)

/-- The exchange is preserved by differences of functionals. -/
theorem CommutesWithIntegral.sub (hC : CommutesWithIntegral C ν φ)
    (hD : CommutesWithIntegral D ν φ) : CommutesWithIntegral (C - D) ν φ := by
  simpa only [sub_eq_add_neg] using hC.add hD.neg

/-! ## The generators -/

/-- The Born term `c δ(1 - z)` commutes with the integral of a family of test functions whose
values at `z = 1` are integrable. -/
theorem commutesWithIntegral_deltaAtOne (c : ℝ) (h : Integrable (fun a => φ a 1) ν) :
    CommutesWithIntegral (deltaAtOne c) ν φ where
  integrable := by simpa only [deltaAtOne_apply] using h.const_mul c
  apply_integral := by simp only [deltaAtOne_apply, integral_const_mul]

variable [SFinite ν]

/-- A regular kernel `K` commutes with the integral of a family of test functions for which
`K z φ a z` is integrable in `(a, z)`. -/
theorem commutesWithIntegral_ofRegular
    (h : Integrable (fun p : κ × ℝ => K p.2 * φ p.1 p.2)
      (ν.prod (volume.restrict (Icc 0 1)))) :
    CommutesWithIntegral (ofRegular K) ν φ where
  integrable := by simpa only [ofRegular_apply] using h.integral_prod_left
  apply_integral := by
    simp only [ofRegular_apply, ← integral_const_mul]
    exact (integral_integral_swap h).symm

omit [SFinite ν] in
/-- The integral of a weighted difference `k (u a - v a)`, when it and `v` are integrable: for
`k ≠ 0` these control `u`. -/
theorem integral_const_mul_sub (k : ℝ) {u v : κ → ℝ} (hv : Integrable v ν)
    (h : Integrable (fun a => k * (u a - v a)) ν) :
    ∫ a, k * (u a - v a) ∂ν = k * (∫ a, u a ∂ν - ∫ a, v a ∂ν) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_mul, integral_zero]
  have hu : Integrable u ν := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((integrable_const_mul_iff (IsUnit.mk0 _ hk) _).mp h).add hv
  rw [integral_const_mul, integral_sub hu hv]

/-- The plus distribution `[K]₊` commutes with the integral of a family of test functions whose
subtracted integrand `K z (φ a z - φ a 1)` is integrable in `(a, z)`, when the values `φ a 1` are
integrable in `a`. -/
theorem commutesWithIntegral_plusFunctional (h1 : Integrable (fun a => φ a 1) ν)
    (h : Integrable (fun p : κ × ℝ => K p.2 * (φ p.1 p.2 - φ p.1 1))
      (ν.prod (volume.restrict (Ioc 0 1)))) :
    CommutesWithIntegral (plusFunctional K) ν φ where
  integrable := by
    simpa only [plusFunctional_def, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one]
      using h.integral_prod_left
  apply_integral := by
    simp only [plusFunctional_def, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap h]
    exact integral_congr_ae (h.prod_left_ae.mono fun z hz =>
      (integral_const_mul_sub (K z) h1 hz).symm)

/-- **The exchange for a plus distribution under a Lipschitz condition at the endpoint.** Let
`K z (1 - z)` be integrable on `(0, 1]`. The plus distribution `[K]₊` commutes with the integral of
a jointly a.e. strongly measurable family of test functions with
`|φ a z - φ a 1| ≤ L a (1 - z)` on `(0, 1]` for almost every `a`, when `φ a 1` and the constants
`L a` are integrable in `a`. -/
theorem commutesWithIntegral_plusFunctional_of_abs_sub_le {L : κ → ℝ}
    (hK : IntegrableOn (fun z => K z * (1 - z)) (Ioc 0 1))
    (hφm : AEStronglyMeasurable (fun p : κ × ℝ => φ p.1 p.2)
      (ν.prod (volume.restrict (Ioc 0 1))))
    (h1 : Integrable (fun a => φ a 1) ν) (hL : Integrable L ν)
    (hφ : ∀ᵐ a ∂ν, ∀ z ∈ Ioc (0 : ℝ) 1, |φ a z - φ a 1| ≤ L a * (1 - z)) :
    CommutesWithIntegral (plusFunctional K) ν φ := by
  have hKm : AEStronglyMeasurable K (volume.restrict (Ioc 0 1)) :=
    AEStronglyMeasurable.of_mul_const_sub hK.aestronglyMeasurable
  have hmem : ∀ᵐ p ∂ν.prod (volume.restrict (Ioc (0 : ℝ) 1)), p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine commutesWithIntegral_plusFunctional h1 ((hL.mul_prod hK.norm).mono'
    (hKm.comp_snd.mul (hφm.sub h1.aestronglyMeasurable.comp_fst)) ?_)
  filter_upwards [hmem, Measure.quasiMeasurePreserving_fst.ae hφ] with p hp hφp
  have hz : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hφp p.2 hp) (norm_nonneg _)

/-! ## The convolution with an integral of densities -/

omit [SFinite ν] in
/-- The convolutions with the members of a family of densities are integrable, when the functional
commutes with the integral of their test functions. -/
theorem CommutesWithIntegral.integrable_convolve {g : κ → ℝ → ℝ} {x : ℝ}
    (h : CommutesWithIntegral C ν fun a => mellinTestFunction (g a) x) :
    Integrable (fun a => convolve C (g a) x) ν := by
  simpa only [convolve_def] using h.integrable

omit [SFinite ν] in
/-- The convolution with an integral of densities is the integral of the convolutions, when the
functional commutes with the integral of the test functions of the densities. -/
theorem CommutesWithIntegral.convolve_integral_right {g : κ → ℝ → ℝ} {x : ℝ}
    (h : CommutesWithIntegral C ν fun a => mellinTestFunction (g a) x) :
    convolve C (fun y => ∫ a, g a y ∂ν) x = ∫ a, convolve C (g a) x ∂ν := by
  simp only [convolve_def, mellinTestFunction_integral]
  exact h.apply_integral

end CoefficientFunctional

namespace Convolution

/-- The integral of `[1 / (1 - z)]₊` in the convolution with `∫ gₐ dν(a)` at `x` converges when
its integrand for `gₐ` is integrable in `(a, z)` and `gₐ x` is integrable in `a`. -/
theorem intervalIntegrable_plusOneMinus_integrand_integral [SFinite ν] {g : κ → ℝ → ℝ} {x : ℝ}
    (h1 : Integrable (fun a => g a x) ν)
    (h : Integrable (fun p : κ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction (g p.1) x p.2 - g p.1 x))
      (ν.prod (volume.restrict (Ioc 0 1)))) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => ∫ a, g a y ∂ν) x z - ∫ a, g a x ∂ν)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine h.integral_prod_right.congr (h.prod_left_ae.mono fun z hz => ?_)
  simpa only [mellinTestFunction_integral] using
    CoefficientFunctional.integral_const_mul_sub _ h1 hz

/-- If the test functions at `x ≤ 1` of a family of densities are jointly integrable, then so are
their products with a kernel that is continuous on `[x, 1]`: the test functions vanish below `x`. -/
theorem integrable_mul_mellinTestFunction_of_continuousOn {K : ℝ → ℝ}
    {g : κ → ℝ → ℝ} {x : ℝ} (hx : x ≤ 1) (hK : ContinuousOn K (Icc x 1))
    (hφ : Integrable (fun p : κ × ℝ => mellinTestFunction (g p.1) x p.2)
      (ν.prod (volume.restrict (Ioc 0 1)))) :
    Integrable (fun p : κ × ℝ => K p.2 * mellinTestFunction (g p.1) x p.2)
      (ν.prod (volume.restrict (Ioc 0 1))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  refine (hφ.bdd_mul (c := C) (f := fun p => IccExtend hx ((Icc x 1).domRestrict K) p.2)
    ((continuous_IccExtend_iff.2 hK.domRestrict).measurable.comp
      measurable_snd).aestronglyMeasurable
    (.of_forall fun p => hC _ (projIcc x 1 hx p.2).property)).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)))] with p hp
  rcases le_or_gt x p.2 with hxz | hzx
  · rw [IccExtend_of_mem _ _ ⟨hxz, hp.2⟩, domRestrict_apply]
  · simp only [mellinTestFunction_of_lt _ hzx, mul_zero]

end Convolution

end EpsilonEridani.QFT.Factorization

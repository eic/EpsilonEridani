/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Functional
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Positive coefficient functionals are measures

A coefficient functional `C`, a functional on test functions of the momentum fraction, is
*positive* (`CoefficientFunctional.IsPositive`) if on the test functions continuous on `[0, 1]`
it is linear and nonnegative on those nonnegative on `[0, 1]`. Such a functional is of order
zero, bounded by `C 1` times the supremum of `|φ|` on `[0, 1]`, and by the
Riesz–Markov–Kakutani theorem it agrees, on the test functions continuous on `[0, 1]`,
with integration against a finite measure carried by `[0, 1]`, unique among such measures.
This is the sense in which the nonnegative coefficient functionals without plus distributions
(`c ≥ 0`, `K ≥ 0`) are measures in the momentum fraction: `c δ(1 - z)` with `c ≥ 0` is the
Dirac measure at `1` scaled by `c`, and the functional `ofRegular K` of a nonnegative integrable
kernel is the measure with density `K` on `[0, 1]`.
The positive functionals form a convex cone, so the Born term plus a nonnegative regular kernel
is again a measure.

The plus distribution `[1 / (1 - z)]₊` is not a measure. It is not integration against any
measure on `ℝ`, finite or not, as its value `-1` at the test function `max z 0`, which is
nonnegative everywhere, shows. It is not of order zero either: on the test functions
`(1 - z) ^ t`, bounded by `1` on `[0, 1]`, it takes the value `1 / t`. Hence it is not a signed
measure, the difference of the integrals against two finite measures carried by `[0, 1]`.

## Main definitions

* `CoefficientFunctional.IsPositive C`: `C` is linear on the test functions continuous on
  `[0, 1]` and nonnegative on those nonnegative on `[0, 1]`.

## Main results

* `CoefficientFunctional.IsPositive.mono`,
  `CoefficientFunctional.IsPositive.apply_congr_of_eqOn`: a positive functional is monotone, and
  depends only on the values of a continuous test function on `[0, 1]`.
* `CoefficientFunctional.isPositive_zero`, `CoefficientFunctional.IsPositive.add`,
  `CoefficientFunctional.IsPositive.smul`: the positive functionals form a convex cone.
* `CoefficientFunctional.IsPositive.abs_apply_le`: a positive functional has order zero,
  `|C φ| ≤ B * C 1` when `|φ| ≤ B` on `[0, 1]`.
* `CoefficientFunctional.isPositive_integral`: integration against a finite measure carried by
  `[0, 1]` is positive.
* `CoefficientFunctional.IsPositive.existsUnique_measure`: on the test functions continuous on
  `[0, 1]`, a positive functional is integration against a unique finite measure carried by
  `[0, 1]`;
  `CoefficientFunctional.isPositive_iff_exists_measure` is the resulting characterisation.
* `CoefficientFunctional.deltaAtOne_apply_eq_integral_smul_dirac`,
  `CoefficientFunctional.isPositive_deltaAtOne`: for `c ≥ 0`, `c δ(1 - z)` is the measure
  `c • dirac 1`.
* `CoefficientFunctional.ofRegular_apply_eq_integral_withDensity`,
  `CoefficientFunctional.isPositive_ofRegular`: for `K ≥ 0` integrable on `[0, 1]`, `ofRegular K`
  is the measure with density `K` on `[0, 1]`.
* `CoefficientFunctional.not_exists_measure_plusOneMinus`: no measure on `ℝ` represents
  `[1 / (1 - z)]₊` on the test functions continuous on `[0, 1]`; in particular
  `CoefficientFunctional.not_isPositive_plusOneMinus`, it is not a positive functional.
* `CoefficientFunctional.not_exists_forall_plusOneMinus_le`: `[1 / (1 - z)]₊` is unbounded on the
  test functions continuous on `[0, 1]` and bounded by `1` there, so it is not of order zero.
* `CoefficientFunctional.not_exists_measure_sub_measure_plusOneMinus`: no difference of two
  finite measures carried by `[0, 1]` represents `[1 / (1 - z)]₊`.

## Implementation notes

The measures live on `ℝ` and are carried by `[0, 1]`, in the sense `μ (Icc 0 1)ᶜ = 0`, rather
than on the subtype `[0, 1]`, so that they integrate the same functions `φ : ℝ → ℝ` the
coefficient functionals act on. They may charge `0`: the positive functional `φ ↦ φ 0` is the
Dirac measure at `0`. Linearity is imposed only on the test functions continuous on `[0, 1]`:
for a kernel `K` integrable on `[0, 1]`, `ofRegular K` is additive on those, while on arbitrary
test functions its Bochner integral takes junk values.

The representing measure comes from the Riesz–Markov–Kakutani theorem on the compact space
`[0, 1]` in the form of TauCeti's `LinearMap.exists_regular_integral_eq`, applied to the functional
induced on `C([0, 1], ℝ)`; its uniqueness is Mathlib's
`MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Theorem 2.14.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace CoefficientFunctional

/-- A coefficient functional is *positive* if, on the test functions continuous on `[0, 1]`, it
is linear and is nonnegative on those nonnegative on `[0, 1]`. A positive functional has order
zero (`IsPositive.abs_apply_le`) and agrees, on the test functions continuous on `[0, 1]`, with
integration against a unique finite measure carried by `[0, 1]`
(`IsPositive.existsUnique_measure`). -/
structure IsPositive (C : CoefficientFunctional) : Prop where
  /-- Additivity on test functions continuous on `[0, 1]`. -/
  map_add {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (hψ : ContinuousOn ψ (Icc 0 1)) :
    C (φ + ψ) = C φ + C ψ
  /-- Homogeneity on test functions continuous on `[0, 1]`. -/
  map_smul (c : ℝ) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) : C (c • φ) = c * C φ
  /-- Nonnegativity on test functions continuous and nonnegative on `[0, 1]`. -/
  nonneg {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (h : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ φ z) :
    0 ≤ C φ

variable {C : CoefficientFunctional} {φ ψ : ℝ → ℝ}

namespace IsPositive

/-- A positive functional is subtractive on test functions continuous on `[0, 1]`. -/
theorem map_sub (hC : IsPositive C) (hφ : ContinuousOn φ (Icc 0 1))
    (hψ : ContinuousOn ψ (Icc 0 1)) : C (φ - ψ) = C φ - C ψ := by
  rw [eq_sub_iff_add_eq, ← hC.map_add (hφ.sub hψ) hψ, sub_add_cancel]

/-- A positive functional is monotone on test functions continuous on `[0, 1]`, for the order
of their values on `[0, 1]`. -/
theorem mono (hC : IsPositive C) (hφ : ContinuousOn φ (Icc 0 1))
    (hψ : ContinuousOn ψ (Icc 0 1)) (h : ∀ z ∈ Icc (0 : ℝ) 1, φ z ≤ ψ z) : C φ ≤ C ψ := by
  have := hC.nonneg (hψ.sub hφ) fun z hz => sub_nonneg.mpr (h z hz)
  rwa [hC.map_sub hψ hφ, sub_nonneg] at this

/-- A positive functional depends only on the values of a continuous test function on
`[0, 1]`. -/
theorem apply_congr_of_eqOn (hC : IsPositive C) (hφ : ContinuousOn φ (Icc 0 1))
    (hψ : ContinuousOn ψ (Icc 0 1)) (h : EqOn φ ψ (Icc 0 1)) : C φ = C ψ :=
  le_antisymm (hC.mono hφ hψ fun _ hz => (h hz).le) (hC.mono hψ hφ fun _ hz => (h hz).ge)

/-- **A positive functional has order zero.** On a test function continuous on `[0, 1]` and
bounded by `B` in absolute value there, it is bounded by `B` times its value at the constant
`1`. -/
theorem abs_apply_le (hC : IsPositive C) (hφ : ContinuousOn φ (Icc 0 1)) {B : ℝ}
    (h : ∀ z ∈ Icc (0 : ℝ) 1, |φ z| ≤ B) : |C φ| ≤ B * C fun _ => 1 := by
  have hconst (b : ℝ) : C (fun _ => b) = b * C fun _ => 1 := by
    have := hC.map_smul b (φ := fun _ => 1) continuousOn_const
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using this
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := hC.mono continuousOn_const hφ fun z hz => (abs_le.mp (h z hz)).1
    rwa [hconst, neg_mul] at this
  · have := hC.mono hφ continuousOn_const fun z hz => (abs_le.mp (h z hz)).2
    rwa [hconst] at this

/-- The sum of two positive functionals is positive. -/
theorem add {D : CoefficientFunctional} (hC : IsPositive C) (hD : IsPositive D) :
    IsPositive (C + D) where
  map_add hφ hψ := by
    simp only [Pi.add_apply, hC.map_add hφ hψ, hD.map_add hφ hψ]
    ring
  map_smul c _ hφ := by
    simp only [Pi.add_apply, hC.map_smul c hφ, hD.map_smul c hφ, mul_add]
  nonneg hφ h := add_nonneg (hC.nonneg hφ h) (hD.nonneg hφ h)

/-- A nonnegative multiple of a positive functional is positive. -/
theorem smul {a : ℝ} (ha : 0 ≤ a) (hC : IsPositive C) : IsPositive (a • C) where
  map_add hφ hψ := by
    simp only [Pi.smul_apply, smul_eq_mul, hC.map_add hφ hψ, mul_add]
  map_smul c _ hφ := by
    simp only [Pi.smul_apply, smul_eq_mul, hC.map_smul c hφ]
    ring
  nonneg hφ h := mul_nonneg ha (hC.nonneg hφ h)

end IsPositive

/-- The zero functional is positive. -/
theorem isPositive_zero : IsPositive 0 where
  map_add _ _ := (add_zero 0).symm
  map_smul c _ _ := (mul_zero c).symm
  nonneg _ _ := le_rfl

/-- **Integration against a finite measure carried by `[0, 1]` is positive.** -/
theorem isPositive_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0) :
    IsPositive fun φ => ∫ z, φ z ∂μ := by
  have hae : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1 := mem_ae_iff.mpr hμ
  have hint {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) : Integrable φ μ := by
    simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] using
      hφ.integrableOn_compact (μ := μ) isCompact_Icc
  exact
    { map_add := fun hφ hψ => integral_add (hint hφ) (hint hψ)
      map_smul := fun c φ _ => integral_const_mul c φ
      nonneg := fun _ h => integral_nonneg_of_ae (hae.mono h) }

/-- **Riesz–Markov–Kakutani for coefficient functionals.** A positive coefficient functional is
integration against a unique finite measure carried by `[0, 1]`, on the test functions continuous
on `[0, 1]`. -/
theorem IsPositive.existsUnique_measure (hC : IsPositive C) :
    ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      ∀ φ, ContinuousOn φ (Icc 0 1) → C φ = ∫ z, φ z ∂μ := by
  obtain ⟨μ, hμfin, hμ, hCμ⟩ : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      ∀ φ, ContinuousOn φ (Icc 0 1) → C φ = ∫ z, φ z ∂μ := by
    -- The functional induced on `C([0, 1], ℝ)` by extending functions constantly outside
    -- `[0, 1]` is represented by a measure on `[0, 1]`, which is then pushed forward to `ℝ`.
    have hext (h : C(Icc (0 : ℝ) 1, ℝ)) : ContinuousOn (IccExtend zero_le_one h) (Icc 0 1) :=
      h.continuous.Icc_extend'.continuousOn
    let L : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ :=
      { toFun h := C (IccExtend zero_le_one h)
        map_add' h₁ h₂ := hC.map_add (hext h₁) (hext h₂)
        map_smul' c h := hC.map_smul c (hext h) }
    obtain ⟨μ₀, hμ₀reg, hμ₀⟩ := L.exists_regular_integral_eq fun h hh =>
      hC.nonneg (hext h) fun z _ => by
        rw [IccExtend_apply]
        exact ContinuousMap.le_def.mp hh _
    refine ⟨μ₀.map Subtype.val, inferInstance, ?_, fun φ hφ => ?_⟩
    · rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
      simp
    · rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).integral_map]
      let h : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc 0 1).domRestrict φ, hφ.domRestrict⟩
      -- Definitionally, `h x` is `φ x` and `L h` is `C (IccExtend zero_le_one h)`, by the
      -- construction of `h` and `L`.
      have hμ₀h : ∫ x, φ x ∂μ₀ = C (IccExtend zero_le_one h) := hμ₀ h
      refine (hC.apply_congr_of_eqOn hφ (hext h) fun z hz => ?_).trans hμ₀h.symm
      simp [h, IccExtend_of_mem zero_le_one _ hz, Set.domRestrict_apply]
  refine ⟨μ, ⟨hμfin, hμ, hCμ⟩, fun ν ⟨hνfin, _, hν⟩ => ?_⟩
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    rw [← hν f f.continuous.continuousOn, hCμ f f.continuous.continuousOn]

/-- **Positive functionals are the finite measures carried by `[0, 1]`.** A coefficient
functional is positive exactly when, on the test functions continuous on `[0, 1]`, it is
integration against a finite measure carried by `[0, 1]`. -/
theorem isPositive_iff_exists_measure :
    IsPositive C ↔ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      ∀ φ, ContinuousOn φ (Icc 0 1) → C φ = ∫ z, φ z ∂μ := by
  refine ⟨fun hC => hC.existsUnique_measure.exists, ?_⟩
  rintro ⟨μ, _, hμ, hCμ⟩
  have hI := isPositive_integral μ hμ
  exact
    { map_add := fun hφ hψ => by
        rw [hCμ _ (hφ.add hψ), hCμ _ hφ, hCμ _ hψ, hI.map_add hφ hψ]
      map_smul := fun c φ hφ => by
        rw [hCμ _ (hφ.const_smul c), hCμ _ hφ, hI.map_smul c hφ]
      nonneg := fun hφ h => by
        rw [hCμ _ hφ]
        exact hI.nonneg hφ h }

/-! ## The Born term and regular kernels as measures -/

/-- **`c δ(1 - z)` is the Dirac measure at `1` scaled by `c`**, for `c ≥ 0`, on every test
function. -/
theorem deltaAtOne_apply_eq_integral_smul_dirac {c : ℝ} (hc : 0 ≤ c) (φ : ℝ → ℝ) :
    deltaAtOne c φ = ∫ z, φ z ∂(ENNReal.ofReal c • Measure.dirac (1 : ℝ)) := by
  simp [integral_smul_measure, hc, deltaAtOne_apply]

/-- For `c ≥ 0`, the Born term `c δ(1 - z)` is a positive coefficient functional. -/
theorem isPositive_deltaAtOne {c : ℝ} (hc : 0 ≤ c) : IsPositive (deltaAtOne c) :=
  isPositive_iff_exists_measure.mpr ⟨_, Measure.smul_finite _ ENNReal.ofReal_ne_top, by simp,
    fun φ _ => deltaAtOne_apply_eq_integral_smul_dirac hc φ⟩

/-- **`ofRegular K` is the measure with density `K` on `[0, 1]`**, for a kernel `K`
a.e.-measurable and a.e. nonnegative on `[0, 1]`, on every test function. -/
theorem ofRegular_apply_eq_integral_withDensity {K : ℝ → ℝ}
    (hK : AEMeasurable K (volume.restrict (Icc 0 1)))
    (hK0 : 0 ≤ᵐ[volume.restrict (Icc 0 1)] K) (φ : ℝ → ℝ) :
    ofRegular K φ =
      ∫ z, φ z ∂(volume.restrict (Icc (0 : ℝ) 1)).withDensity fun z => ENNReal.ofReal (K z) := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hK.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ofRegular_apply]
  refine integral_congr_ae ?_
  filter_upwards [hK0] with z hz
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]

/-- For a kernel `K` integrable and a.e. nonnegative on `[0, 1]`, `ofRegular K` is a positive
coefficient functional. -/
theorem isPositive_ofRegular {K : ℝ → ℝ} (hK : IntegrableOn K (Icc 0 1))
    (hK0 : 0 ≤ᵐ[volume.restrict (Icc 0 1)] K) : IsPositive (ofRegular K) := by
  have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      fun z => ENNReal.ofReal (K z)) :=
    isFiniteMeasure_withDensity_ofReal hK.hasFiniteIntegral
  refine isPositive_iff_exists_measure.mpr ⟨_, this, ?_,
    fun φ _ => ofRegular_apply_eq_integral_withDensity hK.aemeasurable hK0 φ⟩
  exact withDensity_absolutelyContinuous _ _ (by simp)

/-! ## The plus distribution is not a measure -/

/-- **`[1 / (1 - z)]₊` is not a measure.** No measure on `ℝ`, finite or not, represents the plus
distribution on the test functions continuous on `[0, 1]`: its value at `max z 0`, which is
nonnegative everywhere, is `-1`. -/
theorem not_exists_measure_plusOneMinus :
    ¬ ∃ μ : Measure ℝ, ∀ φ, ContinuousOn φ (Icc 0 1) → plusOneMinus φ = ∫ z, φ z ∂μ := by
  rintro ⟨μ, hμ⟩
  have hval : plusOneMinus (fun z => max z 0) = -1 := by
    have h : plusOneMinus (fun z => max z 0) = plusOneMinus fun z => z ^ 1 :=
      plusOneMinus_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => by
        simp [max_eq_left hz.1.le]) (by simp)
    rw [h, plusOneMinus_pow]
    norm_num [harmonic_succ]
  have hnonneg : 0 ≤ ∫ z, max z 0 ∂μ := integral_nonneg fun z => le_max_right z 0
  linarith [hμ (fun z => max z 0) (continuous_id.max continuous_const).continuousOn]

/-- **`[1 / (1 - z)]₊` is not of order zero.** It is unbounded above on the test functions
continuous on `[0, 1]` and bounded by `1` in absolute value there, taking the value `1 / t` at
`(1 - z) ^ t` for every `t > 0`, whereas a positive functional is bounded on these test
functions (`IsPositive.abs_apply_le`). -/
theorem not_exists_forall_plusOneMinus_le :
    ¬ ∃ M : ℝ, ∀ φ, ContinuousOn φ (Icc 0 1) → (∀ z ∈ Icc (0 : ℝ) 1, |φ z| ≤ 1) →
      plusOneMinus φ ≤ M := by
  rintro ⟨M, hM⟩
  have ht : 0 < 1 / (max M 0 + 1) := by positivity
  have hle := hM (fun z => (1 - z) ^ (1 / (max M 0 + 1)))
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr ht.le)
    fun z hz => by
      rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)]
      exact Real.rpow_le_one (sub_nonneg.mpr hz.2) (by linarith [hz.1]) ht.le
  rw [plusOneMinus_one_sub_rpow ht, one_div_one_div] at hle
  linarith [le_max_left M 0]

/-- **`[1 / (1 - z)]₊` is not a signed measure.** No difference of two finite measures carried by
`[0, 1]` represents the plus distribution on the test functions continuous on `[0, 1]`: such a
difference is bounded on the test functions bounded by `1` on `[0, 1]`, and the plus
distribution is not (`not_exists_forall_plusOneMinus_le`). -/
theorem not_exists_measure_sub_measure_plusOneMinus :
    ¬ ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ (Icc 0 1)ᶜ = 0 ∧
      ν (Icc 0 1)ᶜ = 0 ∧
      ∀ φ, ContinuousOn φ (Icc 0 1) → plusOneMinus φ = ∫ z, φ z ∂μ - ∫ z, φ z ∂ν := by
  rintro ⟨μ, ν, _, _, hμ, hν, h⟩
  refine not_exists_forall_plusOneMinus_le ⟨μ.real univ + ν.real univ, fun φ hφ hφ1 => ?_⟩
  have hbound {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) :
      |∫ z, φ z ∂ρ| ≤ ρ.real univ := by
    simpa using (isPositive_integral ρ hρ).abs_apply_le hφ hφ1
  rw [h φ hφ]
  linarith [abs_le.mp (hbound hμ), abs_le.mp (hbound hν)]

/-- **`[1 / (1 - z)]₊` is not a positive functional**: by `isPositive_iff_exists_measure`, a
positive functional is a measure, and the plus distribution is not
(`not_exists_measure_plusOneMinus`). -/
theorem not_isPositive_plusOneMinus : ¬ IsPositive plusOneMinus := fun h =>
  let ⟨μ, _, _, hμ⟩ := isPositive_iff_exists_measure.mp h
  not_exists_measure_plusOneMinus ⟨μ, hμ⟩

end CoefficientFunctional
end Factorization
end QFT
end EpsilonEridani

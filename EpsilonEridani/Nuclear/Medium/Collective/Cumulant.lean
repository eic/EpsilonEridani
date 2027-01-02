/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Collective.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Four-particle correlations and the cumulants `vₙ{2}` and `vₙ{4}`

The two-particle correlation `⟨2⟩` of
`EpsilonEridani.Nuclear.Medium.Collective.Basic` measures `|V_n|²` without bias at finite
multiplicity. This file adds its four-particle analogue and builds the two cumulant estimates of
the anisotropy from them.

The single-event four-particle correlation `⟨4⟩` (`fourParticleCorrelation`) is the average of
`Re e^{i n (φₐ + φ_b - φ_c - φ_d)}`, the cosine of `n (φₐ + φ_b - φ_c - φ_d)` at `T = 2π`, over the
`M (M - 1) (M - 2) (M - 3)` ordered quadruples of distinct particles. For particles drawn
independently from a distribution `μ` on the circle its expectation is exactly `|V_n|⁴` at every
multiplicity `M ≥ 4` (`integral_fourParticleCorrelation`).

Averaging over an ensemble `Q` of events gives the cumulants `c_n{2} = ⟨⟨2⟩⟩`
(`twoParticleCumulant`) and `c_n{4} = ⟨⟨4⟩⟩ - 2 ⟨⟨2⟩⟩²` (`fourParticleCumulant`), and from them the
two estimates of the anisotropy `vₙ{2} = √(c_n{2})` (`vnCumulantTwo`) and
`vₙ{4} = (-c_n{4})^{1/4}` (`vnCumulantFour`). The fourth root is only meaningful for
`c_n{4} ≤ 0`; for `c_n{4} > 0` the estimate `vₙ{4}` does not exist and the definition takes the
junk value `0`. Likewise `vₙ{2}` is only meaningful for `c_n{2} ≥ 0`; for
`c_n{2} < 0` it takes the junk value `0`.

The single-particle distribution fluctuates from event to event. An ensemble with such
fluctuations is modelled by a probability measure `P` on a space `Θ` of event classes, a
single-particle distribution `μ θ` for each class, and a Markov kernel `κ` whose value at `θ` is the
law `Measure.pi fun _ => μ θ` of `M` independent draws from `μ θ`, for `P`-almost every `θ`. The
kernel carries the measurability in `θ` that the mixture needs, and the measured ensemble is the
mixture `κ ∘ₘ P`. For it the cumulants are moments of the event-by-event distribution of
`vₙ = |V_n|`, with no dynamical input (`twoParticleCumulant_comp`, `fourParticleCumulant_comp`):

`vₙ{2}² = ⟨vₙ²⟩` and `vₙ{4}⁴ = 2 ⟨vₙ²⟩² - ⟨vₙ⁴⟩`,

the averages being over `P`, the second whenever its right side is nonnegative so that `vₙ{4}`
exists (`vnCumulantTwo_sq_comp`, `vnCumulantFour_pow_four_comp`). Since `⟨vₙ²⟩² ≤ ⟨vₙ⁴⟩`, it
follows that `vₙ{4} ≤ vₙ{2}` (`vnCumulantFour_le_vnCumulantTwo_comp`), with equality exactly when
`vₙ` does not fluctuate, that is, when it is `P`-almost everywhere constant
(`vnCumulantFour_eq_vnCumulantTwo_comp_iff`). The
two estimates are therefore distinct observables, which agree only for an ensemble without
event-by-event fluctuations of the anisotropy.

## Main definitions

* `fourParticleCorrelation n φ`: the single-event four-particle correlation `⟨4⟩`.
* `twoParticleCumulant Q n`, `fourParticleCumulant Q n`: the cumulants `c_n{2}` and `c_n{4}` of an
  ensemble `Q` of events.
* `vnCumulantTwo Q n`, `vnCumulantFour Q n`: the estimates `vₙ{2}` and `vₙ{4}`.

## Main statements

* `integral_fourParticleCorrelation`: `E ⟨4⟩ = |V_n|⁴` for independent draws and `M ≥ 4`.
* `vnCumulantTwo_pi`, `vnCumulantFour_pi`: for independent draws from one distribution `μ`, both
  estimates equal `|V_n|`.
* `twoParticleCumulant_comp`, `fourParticleCumulant_comp`: the cumulants of a fluctuating
  ensemble are `⟨vₙ²⟩` and `⟨vₙ⁴⟩ - 2 ⟨vₙ²⟩²`.
* `vnCumulantTwo_sq_comp`, `vnCumulantFour_pow_four_comp`: the moment identities
  `vₙ{2}² = ⟨vₙ²⟩` and `vₙ{4}⁴ = 2 ⟨vₙ²⟩² - ⟨vₙ⁴⟩`.
* `vnCumulantFour_le_vnCumulantTwo_comp`, `vnCumulantFour_eq_vnCumulantTwo_comp_iff`:
  `vₙ{4} ≤ vₙ{2}`, with equality if and only if `vₙ` does not fluctuate.

## References

* N. Borghini, P. M. Dinh and J.-Y. Ollitrault, *Flow analysis from multiparticle azimuthal
  correlations*, Phys. Rev. C 64 (2001) 054901, arXiv:nucl-th/0105040, §II–III.
* A. Bilandzic, R. Snellings and S. Voloshin, *Flow analysis with cumulants: direct
  calculations*, Phys. Rev. C 83 (2011) 044913, arXiv:1010.0233, §II.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset AddCircle
open scoped ComplexConjugate

namespace EpsilonEridani.Nuclear.Medium.Collective

variable {T : ℝ} {ι : Type*} [Fintype ι]

/-! ### The four-particle correlation of one event -/

/-- The single-event four-particle correlation `⟨4⟩`: the average of
`Re e^{i n (φₐ + φ_b - φ_c - φ_d)}` over the `M (M - 1) (M - 2) (M - 3)` ordered quadruples
`(a, b, c, d)` of distinct particles, indexed by the embeddings `Fin 4 ↪ ι`. When `M ≤ 3` there are
no such quadruples, the denominator vanishes and the value is `0` (Lean junk); the meaningful values
are for `M ≥ 4`. -/
def fourParticleCorrelation (n : ℤ) (φ : ι → AddCircle T) : ℝ :=
  (∑ e : Fin 4 ↪ ι, (AddCircle.fourier n (φ (e 0) + φ (e 1) - φ (e 2) - φ (e 3))).re) /
    (Fintype.card ι).descFactorial 4

theorem fourParticleCorrelation_def (n : ℤ) (φ : ι → AddCircle T) :
    fourParticleCorrelation n φ =
      (∑ e : Fin 4 ↪ ι, (AddCircle.fourier n (φ (e 0) + φ (e 1) - φ (e 2) - φ (e 3))).re) /
        (Fintype.card ι).descFactorial 4 :=
  (rfl)

/-- At multiplicity `M ≤ 3` there are no ordered quadruples of distinct particles, the
denominator `M (M - 1) (M - 2) (M - 3)` vanishes and the four-particle correlation takes the junk
value `0`. -/
theorem fourParticleCorrelation_eq_zero_of_card_lt_four (h : Fintype.card ι < 4) (n : ℤ)
    (φ : ι → AddCircle T) : fourParticleCorrelation n φ = 0 := by
  rw [fourParticleCorrelation_def, Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.cast_zero, div_zero]

/-- For `M ≥ 4` the four-particle correlation of the zeroth harmonic is `1`: every ordered
quadruple of distinct particles contributes `e^0 = 1`. -/
@[simp]
theorem fourParticleCorrelation_zero (h : 4 ≤ Fintype.card ι) (φ : ι → AddCircle T) :
    fourParticleCorrelation 0 φ = 1 := by
  simp [fourParticleCorrelation_def, Fintype.card_embedding_eq]
  omega

/-- The four-particle correlations of harmonics `n` and `-n` coincide. -/
@[simp]
theorem fourParticleCorrelation_neg (n : ℤ) (φ : ι → AddCircle T) :
    fourParticleCorrelation (-n) φ = fourParticleCorrelation n φ := by
  simp [fourParticleCorrelation_def]

/-- The four-particle correlation is invariant under a common rotation of all angles. -/
@[simp]
theorem fourParticleCorrelation_add_const (n : ℤ) (φ : ι → AddCircle T) (ψ : AddCircle T) :
    fourParticleCorrelation n (fun j => φ j + ψ) = fourParticleCorrelation n φ := by
  simp only [fourParticleCorrelation_def]
  congr 2 with e
  abel_nf

/-- The four-particle correlation has absolute value at most `1`, at every multiplicity. -/
theorem abs_fourParticleCorrelation_le_one (n : ℤ) (φ : ι → AddCircle T) :
    |fourParticleCorrelation n φ| ≤ 1 := by
  -- for M ≤ 3 the denominator vanishes and ⟨4⟩ takes the junk value 0
  rcases lt_or_ge (Fintype.card ι) 4 with h | h
  · simp [fourParticleCorrelation_eq_zero_of_card_lt_four h]
  have hD : (0 : ℝ) < (Fintype.card ι).descFactorial 4 := Nat.cast_pos.2 (Nat.descFactorial_pos.2 h)
  rw [fourParticleCorrelation_def, abs_div, abs_of_pos hD, div_le_one hD]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun e _ => (Complex.abs_re_le_norm _).trans_eq
    (norm_fourier_eval n _)).trans_eq ?_
  simp [Fintype.card_embedding_eq]

/-- The four-particle correlation depends continuously on the angles. -/
@[fun_prop]
theorem continuous_fourParticleCorrelation (n : ℤ) :
    Continuous (fourParticleCorrelation (T := T) (ι := ι) n) := by
  simp_rw [funext (fourParticleCorrelation_def n)]
  refine (continuous_finsetSum _ fun e _ => Complex.continuous_re.comp <|
    (AddCircle.fourier n).continuous.comp ?_).div_const _
  fun_prop

/-! ### The expectation of the four-particle correlation -/

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (AddCircle T)}
  {φ : ι → Ω → AddCircle T}

/-- The four-particle correlation of an event whose angles are almost everywhere measurable is
almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_fourParticleCorrelation (hφ : ∀ j, AEMeasurable (φ j) P) (n : ℤ) :
    AEMeasurable (fun ω => fourParticleCorrelation n fun j => φ j ω) P :=
  (continuous_fourParticleCorrelation n).measurable.comp_aemeasurable (AEMeasurable.of_eval hφ)

/-- The four-particle correlation of an event whose angles are almost everywhere measurable is
integrable. -/
@[fun_prop]
theorem integrable_fourParticleCorrelation [IsFiniteMeasure P] (hφ : ∀ j, AEMeasurable (φ j) P)
    (n : ℤ) : Integrable (fun ω => fourParticleCorrelation n fun j => φ j ω) P :=
  .of_bound (aemeasurable_fourParticleCorrelation hφ n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => abs_fourParticleCorrelation_le_one n _)

omit [Fintype ι] in
/-- For independent particles with distribution `μ`, each ordered quadruple `e` of distinct
particles contributes `E e^{i n (φₐ + φ_b - φ_c - φ_d)} = V_n V_n conj V_n conj V_n = |V_n|⁴`. -/
private theorem integral_fourier_embedding (hφ : ∀ j, HasLaw (φ j) μ P) (hind : iIndepFun φ P)
    (e : Fin 4 ↪ ι) (n : ℤ) :
    ∫ ω, AddCircle.fourier n (φ (e 0) ω + φ (e 1) ω - φ (e 2) ω - φ (e 3) ω) ∂P =
      (‖anisotropyCoeff μ n‖ : ℂ) ^ 4 := by
  -- the harmonic factorises over the four particles, with sign `![1, 1, -1, -1]` on `n`
  have hprod : ∀ ω, AddCircle.fourier n (φ (e 0) ω + φ (e 1) ω - φ (e 2) ω - φ (e 3) ω) =
      ∏ i : Fin 4, AddCircle.fourier (![n, n, -n, -n] i) (φ (e i) ω) := fun ω => by
    simp only [Fin.prod_univ_four, Matrix.cons_val, fourier_eval_sub, fourier_eval_add,
      AddCircle.fourier_neg]
  have hV : ∀ (i : Fin 4) (k : ℤ),
      ∫ ω, AddCircle.fourier k (φ (e i) ω) ∂P = anisotropyCoeff μ k := fun i k => by
    rw [anisotropyCoeff_def]
    exact (hφ (e i)).integral_comp (AddCircle.fourier k).continuous.aestronglyMeasurable
  simp_rw [hprod]
  rw [(hind.precomp e.injective).integral_fun_prod_comp (fun i => (hφ (e i)).aemeasurable)
    (fun i => (AddCircle.fourier _).continuous.aestronglyMeasurable)]
  simp only [Fin.prod_univ_four, Matrix.cons_val, hV, anisotropyCoeff_neg]
  rw [show (‖anisotropyCoeff μ n‖ : ℂ) ^ 4 = ((‖anisotropyCoeff μ n‖ : ℂ) ^ 2) ^ 2 by ring,
    ← Complex.mul_conj']
  ring

/-- **The four-particle correlation is unbiased.** For `M ≥ 4` independent particles with
distribution `μ`, the expectation of `⟨4⟩` is exactly `|V_n|⁴`. -/
theorem integral_fourParticleCorrelation (hφ : ∀ j, HasLaw (φ j) μ P) (hind : iIndepFun φ P)
    (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    ∫ ω, fourParticleCorrelation n (fun j => φ j ω) ∂P = ‖anisotropyCoeff μ n‖ ^ 4 := by
  have := hind.isProbabilityMeasure
  have hD : ((Fintype.card ι).descFactorial 4 : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hM)).ne'
  have hint : ∀ e : Fin 4 ↪ ι, Integrable (fun ω =>
      AddCircle.fourier n (φ (e 0) ω + φ (e 1) ω - φ (e 2) ω - φ (e 3) ω)) P := fun e =>
    integrable_fourier_comp (((((hφ _).aemeasurable.add (hφ _).aemeasurable).sub
      (hφ _).aemeasurable).sub (hφ _).aemeasurable)) n
  -- each of the `M (M - 1) (M - 2) (M - 3)` ordered quadruples contributes `|V_n|⁴`
  have hterm : ∀ e : Fin 4 ↪ ι, ∫ ω,
      (AddCircle.fourier n (φ (e 0) ω + φ (e 1) ω - φ (e 2) ω - φ (e 3) ω)).re ∂P =
        ‖anisotropyCoeff μ n‖ ^ 4 := fun e => (integral_re (hint e)).trans <| by
    rw [RCLike.re_to_complex, integral_fourier_embedding hφ hind e n, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [fourParticleCorrelation_def]
  rw [integral_div, integral_finsetSum]
  · simp only [hterm, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · exact fun e _ => (hint e).re

end Expectation

/-- **Independent draws.** For `M ≥ 4` particles drawn independently from a probability
distribution `μ` on the circle, the expectation of `⟨4⟩` is `|V_n|⁴`. -/
theorem integral_fourParticleCorrelation_pi (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ]
    (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    ∫ φ, fourParticleCorrelation n φ ∂(Measure.pi fun _ : ι => μ) = ‖anisotropyCoeff μ n‖ ^ 4 :=
  integral_fourParticleCorrelation (P := Measure.pi fun _ : ι => μ)
    (φ := fun j (x : ι → AddCircle T) => x j)
    (fun j => (measurePreserving_eval (fun _ : ι => μ) j).hasLaw)
    (iIndepFun_pi (X := fun (_ : ι) (x : AddCircle T) => x) fun _ => aemeasurable_id) hM n

/-! ### Cumulants of an ensemble of events -/

section Cumulant

/-- `√√x` is a fourth root of a nonnegative `x`. -/
private theorem pow_four_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) : √√x ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hx]

/-- `√√(x ^ 4) = x` for a nonnegative `x`. -/
private theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √√(x ^ 4) = x := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x), Real.sqrt_sq hx]

variable (Q : Measure (ι → AddCircle T)) (n : ℤ)

/-- The two-particle cumulant `c_n{2} = ⟨⟨2⟩⟩` of an ensemble `Q` of events: the average of the
single-event two-particle correlation over the ensemble. -/
def twoParticleCumulant : ℝ :=
  ∫ φ, twoParticleCorrelation n φ ∂Q

theorem twoParticleCumulant_def : twoParticleCumulant Q n = ∫ φ, twoParticleCorrelation n φ ∂Q :=
  (rfl)

/-- The four-particle cumulant `c_n{4} = ⟨⟨4⟩⟩ - 2 ⟨⟨2⟩⟩²` of an ensemble `Q` of events. -/
def fourParticleCumulant : ℝ :=
  ∫ φ, fourParticleCorrelation n φ ∂Q - 2 * twoParticleCumulant Q n ^ 2

theorem fourParticleCumulant_def :
    fourParticleCumulant Q n =
      ∫ φ, fourParticleCorrelation n φ ∂Q - 2 * twoParticleCumulant Q n ^ 2 :=
  (rfl)

/-- The two-particle cumulant estimate `vₙ{2} = √(c_n{2})` of the anisotropy. It is only meaningful
for `c_n{2} ≥ 0`; for `c_n{2} < 0` it takes the junk value `0`
(`vnCumulantTwo_eq_zero_of_twoParticleCumulant_nonpos`, cf. the hypothesis of
`vnCumulantTwo_sq`). -/
def vnCumulantTwo : ℝ :=
  √(twoParticleCumulant Q n)

theorem vnCumulantTwo_def : vnCumulantTwo Q n = √(twoParticleCumulant Q n) :=
  (rfl)

/-- The four-particle cumulant estimate `vₙ{4} = (-c_n{4})^{1/4}` of the anisotropy. It is only
meaningful for `c_n{4} ≤ 0`; for `c_n{4} > 0` it takes the junk value `0`
(`vnCumulantFour_eq_zero_of_fourParticleCumulant_nonneg`). -/
def vnCumulantFour : ℝ :=
  √√(-fourParticleCumulant Q n)

theorem vnCumulantFour_def : vnCumulantFour Q n = √√(-fourParticleCumulant Q n) :=
  (rfl)

/-- The two-particle cumulants of harmonics `n` and `-n` coincide. -/
@[simp]
theorem twoParticleCumulant_neg : twoParticleCumulant Q (-n) = twoParticleCumulant Q n := by
  simp [twoParticleCumulant_def]

/-- The four-particle cumulants of harmonics `n` and `-n` coincide. -/
@[simp]
theorem fourParticleCumulant_neg : fourParticleCumulant Q (-n) = fourParticleCumulant Q n := by
  simp [fourParticleCumulant_def]

/-- The estimates `vₙ{2}` of harmonics `n` and `-n` coincide. -/
@[simp]
theorem vnCumulantTwo_neg : vnCumulantTwo Q (-n) = vnCumulantTwo Q n := by
  simp [vnCumulantTwo_def]

/-- The estimates `vₙ{4}` of harmonics `n` and `-n` coincide. -/
@[simp]
theorem vnCumulantFour_neg : vnCumulantFour Q (-n) = vnCumulantFour Q n := by
  simp [vnCumulantFour_def]

theorem vnCumulantTwo_nonneg : 0 ≤ vnCumulantTwo Q n :=
  Real.sqrt_nonneg _

theorem vnCumulantFour_nonneg : 0 ≤ vnCumulantFour Q n :=
  Real.sqrt_nonneg _

variable {Q n}

/-- For a nonnegative two-particle cumulant, `vₙ{2}² = c_n{2}`. -/
theorem vnCumulantTwo_sq (h : 0 ≤ twoParticleCumulant Q n) :
    vnCumulantTwo Q n ^ 2 = twoParticleCumulant Q n :=
  Real.sq_sqrt h

/-- For a nonpositive four-particle cumulant, `vₙ{4}⁴ = -c_n{4}`. -/
theorem vnCumulantFour_pow_four (h : fourParticleCumulant Q n ≤ 0) :
    vnCumulantFour Q n ^ 4 = -fourParticleCumulant Q n := by
  rw [vnCumulantFour_def, pow_four_sqrt_sqrt (neg_nonneg.2 h)]

/-- For a negative two-particle cumulant the estimate `vₙ{2}` does not exist and takes the junk
value `0`; at `c_n{2} = 0` the value `0` is genuine. -/
theorem vnCumulantTwo_eq_zero_of_twoParticleCumulant_nonpos (h : twoParticleCumulant Q n ≤ 0) :
    vnCumulantTwo Q n = 0 :=
  Real.sqrt_eq_zero_of_nonpos h

/-- For `c_n{4} > 0` the estimate `vₙ{4}` does not exist and takes the junk value `0`; at
`c_n{4} = 0` the value `0` is genuine. -/
theorem vnCumulantFour_eq_zero_of_fourParticleCumulant_nonneg (h : 0 ≤ fourParticleCumulant Q n) :
    vnCumulantFour Q n = 0 := by
  simp [vnCumulantFour_def, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]

/-- The estimate `vₙ{2}` is positive exactly when the two-particle cumulant is. -/
theorem vnCumulantTwo_pos_iff : 0 < vnCumulantTwo Q n ↔ 0 < twoParticleCumulant Q n :=
  Real.sqrt_pos

/-- The estimate `vₙ{4}` is positive exactly when the four-particle cumulant is negative. -/
theorem vnCumulantFour_pos_iff : 0 < vnCumulantFour Q n ↔ fourParticleCumulant Q n < 0 := by
  rw [vnCumulantFour_def, Real.sqrt_pos, Real.sqrt_pos, neg_pos]

end Cumulant

/-! ### Cumulants of independent draws -/

section Pi

variable (μ : Measure (AddCircle T)) [IsProbabilityMeasure μ]

/-- For `M ≥ 2` particles drawn independently from `μ`, `c_n{2} = |V_n|²`. -/
theorem twoParticleCumulant_pi (hM : 1 < Fintype.card ι) (n : ℤ) :
    twoParticleCumulant (Measure.pi fun _ : ι => μ) n = ‖anisotropyCoeff μ n‖ ^ 2 :=
  integral_twoParticleCorrelation_pi μ hM n

/-- For `M ≥ 4` particles drawn independently from `μ`, `c_n{4} = -|V_n|⁴`. -/
theorem fourParticleCumulant_pi (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    fourParticleCumulant (Measure.pi fun _ : ι => μ) n = -‖anisotropyCoeff μ n‖ ^ 4 := by
  rw [fourParticleCumulant_def, integral_fourParticleCorrelation_pi μ hM,
    twoParticleCumulant_pi μ (by omega)]
  ring

/-- For `M ≥ 2` particles drawn independently from `μ`, `vₙ{2} = |V_n|`. -/
theorem vnCumulantTwo_pi (hM : 1 < Fintype.card ι) (n : ℤ) :
    vnCumulantTwo (Measure.pi fun _ : ι => μ) n = ‖anisotropyCoeff μ n‖ := by
  rw [vnCumulantTwo_def, twoParticleCumulant_pi μ hM, Real.sqrt_sq (norm_nonneg _)]

/-- For `M ≥ 4` particles drawn independently from `μ`, `vₙ{4} = |V_n|`. -/
theorem vnCumulantFour_pi (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    vnCumulantFour (Measure.pi fun _ : ι => μ) n = ‖anisotropyCoeff μ n‖ := by
  rw [vnCumulantFour_def, fourParticleCumulant_pi μ hM, neg_neg, sqrt_sqrt_pow_four (norm_nonneg _)]

end Pi

/-! ### Cumulants of an ensemble with event-by-event fluctuations -/

section Mixture

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]
  {κ : Kernel Θ (ι → AddCircle T)} [IsMarkovKernel κ] {μ : Θ → Measure (AddCircle T)}
  [∀ θ, IsProbabilityMeasure (μ θ)]

variable (hκ : ∀ᵐ θ ∂P, κ θ = Measure.pi fun _ => μ θ)
include hκ

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] [∀ θ, IsProbabilityMeasure (μ θ)] in
/-- The average of `f` over the events of class `θ` is, for `P`-almost every `θ`, its average over
`M` independent draws from `μ θ`. -/
theorem integral_kernel_ae_eq_integral_pi (f : (ι → AddCircle T) → ℝ) :
    (fun θ => ∫ φ, f φ ∂κ θ) =ᵐ[P] fun θ => ∫ φ, f φ ∂Measure.pi fun _ => μ θ := by
  filter_upwards [hκ] with θ hθ
  rw [hθ]

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] [∀ θ, IsProbabilityMeasure (μ θ)] in
/-- The ensemble average over the mixture `κ ∘ₘ P` is the average over the event classes `θ` of
the average over `M` independent draws from `μ θ`. -/
theorem integral_comp_eq_integral_pi {f : (ι → AddCircle T) → ℝ}
    (hf : Integrable f (κ ∘ₘ P)) :
    ∫ φ, f φ ∂(κ ∘ₘ P) = ∫ θ, ∫ φ, f φ ∂(Measure.pi fun _ => μ θ) ∂P := by
  rw [Measure.integral_bind κ.aemeasurable hf]
  exact integral_congr_ae (integral_kernel_ae_eq_integral_pi hκ f)

/-- **The two-particle cumulant of a fluctuating ensemble.** For `M ≥ 2` particles drawn, in each
event class `θ`, independently from `μ θ`, the two-particle cumulant is the mean square
`⟨vₙ²⟩` of the event-by-event anisotropy. -/
theorem twoParticleCumulant_comp (hM : 1 < Fintype.card ι) (n : ℤ) :
    twoParticleCumulant (κ ∘ₘ P) n = ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P := by
  rw [twoParticleCumulant_def, integral_comp_eq_integral_pi hκ
    (integrable_twoParticleCorrelation (fun j => (measurable_pi_apply j).aemeasurable) n)]
  simp only [integral_twoParticleCorrelation_pi _ hM]

/-- For `M ≥ 4` particles drawn, in each event class `θ`, independently from `μ θ`, the ensemble
average of the four-particle correlation is the fourth moment `⟨vₙ⁴⟩` of the event-by-event
anisotropy. -/
theorem integral_fourParticleCorrelation_comp (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    ∫ φ, fourParticleCorrelation n φ ∂(κ ∘ₘ P) = ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P := by
  rw [integral_comp_eq_integral_pi hκ
    (integrable_fourParticleCorrelation (fun j => (measurable_pi_apply j).aemeasurable) n)]
  simp only [integral_fourParticleCorrelation_pi _ hM]

/-- **The four-particle cumulant of a fluctuating ensemble.** For `M ≥ 4` particles drawn, in each
event class `θ`, independently from `μ θ`, `c_n{4} = ⟨vₙ⁴⟩ - 2 ⟨vₙ²⟩²`. -/
theorem fourParticleCumulant_comp (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    fourParticleCumulant (κ ∘ₘ P) n =
      ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P - 2 * (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) ^ 2 := by
  rw [fourParticleCumulant_def, integral_fourParticleCorrelation_comp hκ hM,
    twoParticleCumulant_comp hκ (by omega)]

/-- **The moment identity for `vₙ{2}`.** For a fluctuating ensemble with `M ≥ 2`,
`vₙ{2}² = ⟨vₙ²⟩`. -/
theorem vnCumulantTwo_sq_comp (hM : 1 < Fintype.card ι) (n : ℤ) :
    vnCumulantTwo (κ ∘ₘ P) n ^ 2 = ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P := by
  rw [vnCumulantTwo_sq (by rw [twoParticleCumulant_comp hκ hM]; positivity),
    twoParticleCumulant_comp hκ hM]

/-- **The moment identity for `vₙ{4}`.** For a fluctuating ensemble with `M ≥ 4` and
`⟨vₙ⁴⟩ ≤ 2 ⟨vₙ²⟩²`, so that `vₙ{4}` exists, `vₙ{4}⁴ = 2 ⟨vₙ²⟩² - ⟨vₙ⁴⟩`. -/
theorem vnCumulantFour_pow_four_comp (hM : 4 ≤ Fintype.card ι) (n : ℤ)
    (h : ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P ≤
      2 * (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) ^ 2) :
    vnCumulantFour (κ ∘ₘ P) n ^ 4 =
      2 * (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) ^ 2 - ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P := by
  rw [vnCumulantFour_pow_four (by rw [fourParticleCumulant_comp hκ hM]; linarith),
    fourParticleCumulant_comp hκ hM]
  ring

/-- For a fluctuating ensemble with `M ≥ 2`, `vₙ{2} = √⟨vₙ²⟩`. -/
theorem vnCumulantTwo_comp (hM : 1 < Fintype.card ι) (n : ℤ) :
    vnCumulantTwo (κ ∘ₘ P) n = √(∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) := by
  rw [vnCumulantTwo_def, twoParticleCumulant_comp hκ hM]

/-- For a fluctuating ensemble with `M ≥ 4`, `vₙ{4} = (2 ⟨vₙ²⟩² - ⟨vₙ⁴⟩)^{1/4}`. -/
theorem vnCumulantFour_comp (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    vnCumulantFour (κ ∘ₘ P) n =
      √√(2 * (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) ^ 2 -
        ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P) := by
  rw [vnCumulantFour_def, fourParticleCumulant_comp hκ hM, neg_sub]

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] in
/-- The squared event-by-event anisotropy `vₙ² = |V_n(μ θ)|²` is `P`-almost everywhere equal to
the average of `⟨2⟩` over the events of class `θ`, which is measurable in `θ`. -/
theorem aestronglyMeasurable_norm_anisotropyCoeff_sq (hM : 1 < Fintype.card ι) (n : ℤ) :
    AEStronglyMeasurable (fun θ => ‖anisotropyCoeff (μ θ) n‖ ^ 2) P :=
  ((continuous_twoParticleCorrelation n).stronglyMeasurable.integral_kernel
    (κ := κ)).aestronglyMeasurable.congr ((integral_kernel_ae_eq_integral_pi hκ _).mono
      fun _ hθ => hθ.trans (integral_twoParticleCorrelation_pi _ hM n))

omit [IsMarkovKernel κ] in
/-- The moments `a = ⟨vₙ²⟩` and `b = ⟨vₙ⁴⟩` of the event-by-event anisotropy satisfy
`0 ≤ a`, `a² ≤ b` (the variance of `vₙ²` is nonnegative) and `b ≤ a` (since `vₙ ≤ 1`), and
`b = a²` exactly when `vₙ` is almost everywhere constant. -/
private theorem moments_norm_anisotropyCoeff (hM : 1 < Fintype.card ι) (n : ℤ) :
    0 ≤ ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P ∧
      (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) ^ 2 ≤ ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P ∧
      ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P ≤ ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P ∧
      (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P = (∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P) ^ 2 ↔
        ∃ c, ∀ᵐ θ ∂P, ‖anisotropyCoeff (μ θ) n‖ = c) := by
  set X : Θ → ℝ := fun θ => ‖anisotropyCoeff (μ θ) n‖ ^ 2 with hX
  have hmeas : AEStronglyMeasurable X P := aestronglyMeasurable_norm_anisotropyCoeff_sq hκ hM n
  have h0 : ∀ θ, 0 ≤ X θ := fun θ => by positivity
  have h1 : ∀ θ, X θ ≤ 1 := fun θ =>
    pow_le_one₀ (norm_nonneg _) (norm_anisotropyCoeff_le_one _ n)
  have hbd : ∀ θ, ‖X θ‖ ≤ 1 := fun θ => by rw [Real.norm_of_nonneg (h0 θ)]; exact h1 θ
  have hL2 : MemLp X 2 P := .of_bound hmeas 1 (Filter.Eventually.of_forall hbd)
  have hint : Integrable X P := hL2.integrable one_le_two
  have hint2 : Integrable (fun θ => X θ ^ 2) P := hL2.integrable_sq
  have h4 : ∀ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 = X θ ^ 2 := fun θ => by rw [hX]; ring
  simp_rw [h4]
  have hvar : Var[X; P] = ∫ θ, X θ ^ 2 ∂P - (∫ θ, X θ ∂P) ^ 2 := by
    rw [variance_eq_sub hL2]
    simp only [Pi.pow_apply]
  refine ⟨integral_nonneg h0, ?_, ?_, ?_⟩
  · linarith [variance_nonneg X P]
  · exact integral_mono hint2 hint fun θ => by nlinarith [h0 θ, h1 θ]
  constructor
  · -- zero variance: `vₙ²`, hence `vₙ ≥ 0`, is almost everywhere constant
    intro heq
    refine ⟨√(∫ θ, X θ ∂P), ?_⟩
    filter_upwards [ae_eq_integral_of_variance_eq_zero hL2 (by rw [hvar, heq, sub_self])]
      with θ hθ
    rw [← hθ, hX, Real.sqrt_sq (norm_nonneg _)]
  · rintro ⟨c, hc⟩
    have hXc : ∀ᵐ θ ∂P, X θ = c ^ 2 := by filter_upwards [hc] with θ hθ; simp only [X, hθ]
    rw [integral_congr_ae hXc, integral_congr_ae (hXc.mono fun θ hθ => by rw [hθ])]
    simp

/-- **`vₙ{4} ≤ vₙ{2}`.** For a fluctuating ensemble with `M ≥ 4`, the four-particle estimate of the
anisotropy never exceeds the two-particle one. -/
theorem vnCumulantFour_le_vnCumulantTwo_comp (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    vnCumulantFour (κ ∘ₘ P) n ≤ vnCumulantTwo (κ ∘ₘ P) n := by
  obtain ⟨ha, hab, -, -⟩ := moments_norm_anisotropyCoeff hκ (by omega) n
  rw [vnCumulantFour_comp hκ hM, vnCumulantTwo_comp hκ (by omega)]
  set a := ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P
  set b := ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P
  exact Real.sqrt_le_sqrt ((Real.sqrt_le_sqrt (by linarith : 2 * a ^ 2 - b ≤ a ^ 2)).trans_eq
    (Real.sqrt_sq ha))

/-- **`vₙ{4} = vₙ{2}` exactly without fluctuations.** For a fluctuating ensemble with `M ≥ 4`, the
two- and four-particle estimates of the anisotropy agree if and only if the event-by-event
anisotropy `vₙ = |V_n(μ θ)|` is `P`-almost everywhere constant. -/
theorem vnCumulantFour_eq_vnCumulantTwo_comp_iff (hM : 4 ≤ Fintype.card ι) (n : ℤ) :
    vnCumulantFour (κ ∘ₘ P) n = vnCumulantTwo (κ ∘ₘ P) n ↔
      ∃ c, ∀ᵐ θ ∂P, ‖anisotropyCoeff (μ θ) n‖ = c := by
  obtain ⟨ha, hab, hba, hiff⟩ := moments_norm_anisotropyCoeff hκ (by omega) n
  rw [← hiff, vnCumulantFour_comp hκ hM, vnCumulantTwo_comp hκ (by omega)]
  set a := ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 2 ∂P
  set b := ∫ θ, ‖anisotropyCoeff (μ θ) n‖ ^ 4 ∂P
  constructor
  · intro h
    -- square twice: `√(2a² - b) = a`, so `2a² - b = a²` unless `a = 0`, and then `b ≤ a`
    -- forces `b = 0`
    have h2 : √(2 * a ^ 2 - b) = a := (Real.sqrt_inj (Real.sqrt_nonneg _) ha).1 h
    rcases Real.sqrt_eq_cases.1 h2 with hsq | ⟨hneg, ha0⟩ <;> nlinarith
  · intro h
    rw [h, show 2 * a ^ 2 - a ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha]

end Mixture

end EpsilonEridani.Nuclear.Medium.Collective

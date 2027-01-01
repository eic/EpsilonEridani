/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Nuclear.Medium.Broadening.Basic
public import TauCeti.Analysis.Bochner.CharFun.Bochner
public import TauCeti.Analysis.PositiveDefinite.CondNegDef
import EpsilonEridani.Mathematics.Analysis.PositiveDefinite.CondNegDefExtensions

/-!
# Admissible dipole cross sections, and one that is not admissible

In the dipole picture of transverse-momentum broadening, a parton crossing a path length `t` of a
medium with dipole cross section `σDip` has the transverse-momentum law whose characteristic
function, the *dipole S-matrix*, is `r ↦ exp (-t σDip r)` at transverse size `r`; the dipole
amplitude, in the sense of `SmallX`, is then `N = 1 - exp (-t σDip r)`. A dipole cross section
is *admissible* (`IsAdmissibleDipoleCrossSection`) when this prescription defines a probability
measure at every nonnegative path length. Admissibility is a condition to be checked: it does not
follow from vanishing at zero size, monotonicity in `‖r‖` and saturation alone.

By Bochner's theorem in characteristic-function form and Schoenberg's theorem, on a
finite-dimensional real inner product space (such as the transverse plane) a continuous even
dipole cross section vanishing at zero size is admissible exactly when it is conditionally
negative definite (`isAdmissibleDipoleCrossSection_iff_isCondNegDef`). Continuity, evenness and
vanishing at zero size are themselves forced by admissibility, which gives the characterisation in
finite dimensions `isAdmissibleDipoleCrossSection_iff`: there a dipole cross section is admissible
if and only if it is continuous, even, vanishes at zero size and is conditionally negative
definite. The laws of an admissible dipole cross section form a convolution semigroup in path
length (`IsAdmissibleDipoleCrossSection.exists_isPathLengthSemigroup`): the broadening kernel it
defines is consistent with independent scatterings along the path.

The function `quarticSaturatingDipoleCrossSection r = ‖r‖⁴ / (1 + ‖r‖⁴)` vanishes at zero size, is
monotone in `‖r‖`, and saturates at one for large dipoles, yet it is not conditionally negative
definite: an even conditionally negative definite function vanishing at zero grows at most
fourfold when its argument doubles (`TauCeti.IsCondNegDef.apply_nsmul_le`), whereas
`quarticSaturatingDipoleCrossSection` grows more than eightfold from `‖r‖ = 1/2` to `‖r‖ = 1`.
Hence it is not admissible: at some path length no probability measure on transverse momentum has
the dipole S-matrix `exp (-t σDip)`. Vanishing at zero, monotonicity and saturation therefore do
not imply admissibility. The example is not a realistic model dipole cross section: it vanishes as
`‖r‖⁴` at small size rather than quadratically up to a logarithm, and this fast small-size growth
is exactly what violates the fourfold bound. It says nothing about dipole cross sections with
quadratic small-size behaviour.

The characteristic function is Mathlib's `MeasureTheory.charFun`, `∫ p, exp (i ⟪p, r⟫) ∂μ`.
Admissibility does not depend on the Fourier convention, since rescaling the momentum variable
maps probability measures to probability measures.

## Main definitions

* `IsAdmissibleDipoleCrossSection σDip`: for every path length `t ≥ 0`, `exp (-t σDip)` is the
  characteristic function of a probability measure.
* `quarticSaturatingDipoleCrossSection`: the function `‖r‖⁴ / (1 + ‖r‖⁴)`, which vanishes at
  zero size, is monotone and saturates, but vanishes quartically rather than quadratically.

## Main results

* `IsAdmissibleDipoleCrossSection.isCondNegDef`, `IsAdmissibleDipoleCrossSection.even`,
  `IsAdmissibleDipoleCrossSection.apply_zero`, `IsAdmissibleDipoleCrossSection.nonneg`,
  `IsAdmissibleDipoleCrossSection.continuous`: the properties an admissible dipole cross section
  must have.
* `forall_isProbabilityMeasure_iff_apply_zero_eq_zero`: measures with characteristic function
  `exp (-t σDip)` at every path length `t ≥ 0` are all probability measures if and only if
  `σDip 0 = 0`. In general they are finite (`isFiniteMeasure_of_charFun_eq`), with total mass
  `exp (-t σDip 0)` (`measureReal_univ_of_charFun_eq`).
* `isAdmissibleDipoleCrossSection_iff_isCondNegDef`: on a finite-dimensional space, a continuous
  even dipole cross section vanishing at zero size is admissible if and only if it is
  conditionally negative definite.
* `isAdmissibleDipoleCrossSection_iff`: the characterisation in finite dimensions, admissible if
  and only if continuous, even, vanishing at zero size and conditionally negative definite.
* `forall_charFun_harmonicOscillatorKernel`,
  `isAdmissibleDipoleCrossSection_qhat_mul_norm_sq_div_four`: the quadratic dipole cross section
  of the harmonic-oscillator approximation is admissible; by `charFun_harmonicOscillatorKernel`
  its laws are the Gaussians `harmonicOscillatorKernel qhat t`.
* `isPathLengthSemigroup_of_forall_charFun_eq`,
  `IsAdmissibleDipoleCrossSection.exists_isPathLengthSemigroup`: laws with dipole S-matrix
  `exp (-t σDip)` form a convolution semigroup in path length.
* `not_isCondNegDef_quarticSaturatingDipoleCrossSection`,
  `not_isAdmissibleDipoleCrossSection_quarticSaturatingDipoleCrossSection`: the monotone
  saturating `quarticSaturatingDipoleCrossSection` is neither conditionally negative definite nor
  admissible.

## References

* B. G. Zakharov, *Fully quantum treatment of the Landau–Pomeranchuk–Migdal effect in QED and
  QCD*, JETP Lett. 63 (1996) 952.
* I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. 44
  (1938) 522.
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, chapters 1–2.
-/

public section

open MeasureTheory Filter TauCeti
open scoped Topology

namespace EpsilonEridani.Nuclear.Medium

section Admissible

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  {σDip : V → ℝ}

/-- A dipole cross section `σDip` is *admissible* if at every nonnegative path length `t` the
dipole S-matrix `r ↦ exp (-t σDip r)` is the characteristic function of a probability measure,
the transverse-momentum law after the path length `t`. -/
def IsAdmissibleDipoleCrossSection (σDip : V → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ μ : Measure V, IsProbabilityMeasure μ ∧
    charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)

/-- The defining property of an admissible dipole cross section. -/
theorem isAdmissibleDipoleCrossSection_def :
    IsAdmissibleDipoleCrossSection σDip ↔
      ∀ t : ℝ, 0 ≤ t → ∃ μ : Measure V, IsProbabilityMeasure μ ∧
        charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ) :=
  Iff.rfl

/-- The total mass of a measure with characteristic function `exp (-t σDip)` is
`exp (-t σDip 0)`, the dipole S-matrix at zero size. -/
theorem measureReal_univ_of_charFun_eq {t : ℝ} {μ : Measure V}
    (hμ : charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)) :
    μ.real Set.univ = Real.exp (-t * σDip 0) := by
  have h0 := congrFun hμ 0
  rw [charFun_zero] at h0
  exact_mod_cast h0

/-- A measure with characteristic function `exp (-t σDip)` is finite: its total mass, as a real
number, is not zero, whereas an infinite measure has real mass zero by convention. -/
theorem isFiniteMeasure_of_charFun_eq {t : ℝ} {μ : Measure V}
    (hμ : charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)) :
    IsFiniteMeasure μ := by
  have hne : μ.real Set.univ ≠ 0 := measureReal_univ_of_charFun_eq hμ ▸ (Real.exp_pos _).ne'
  exact ⟨(ENNReal.toReal_ne_zero.1 hne).2.lt_top⟩

/-- An admissible dipole cross section vanishes at zero size: the total probability
`exp (-t σDip 0)` of the transverse-momentum law is one. -/
theorem IsAdmissibleDipoleCrossSection.apply_zero (h : IsAdmissibleDipoleCrossSection σDip) :
    σDip 0 = 0 := by
  obtain ⟨μ, hμ, hchar⟩ := h 1 zero_le_one
  have h1 := measureReal_univ_of_charFun_eq hchar
  rwa [probReal_univ, eq_comm, Real.exp_eq_one_iff, neg_one_mul, neg_eq_zero] at h1

/-- **Broadening conserves probability if and only if the dipole cross section vanishes at zero
size.** Here `law t` is a measure with characteristic function `exp (-t σDip)` at every path length
`t ≥ 0`. -/
theorem forall_isProbabilityMeasure_iff_apply_zero_eq_zero {law : ℝ → Measure V}
    (hlaw : ∀ t : ℝ, 0 ≤ t →
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)) :
    (∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t)) ↔ σDip 0 = 0 := by
  refine ⟨fun h => ?_, fun h t ht => ?_⟩
  · exact (isAdmissibleDipoleCrossSection_def.2 fun t ht =>
      ⟨law t, h t ht, hlaw t ht⟩).apply_zero
  · rw [isProbabilityMeasure_iff_real, measureReal_univ_of_charFun_eq (hlaw t ht), h]
    simp

/-- An admissible dipole cross section is even: a real characteristic function is even. -/
theorem IsAdmissibleDipoleCrossSection.even (h : IsAdmissibleDipoleCrossSection σDip) :
    Function.Even σDip := by
  intro r
  obtain ⟨μ, hμ, hchar⟩ := h 1 zero_le_one
  have hneg := charFun_neg (μ := μ) r
  simp only [hchar, Complex.conj_ofReal, Complex.ofReal_inj, Real.exp_eq_exp] at hneg
  linarith

section OpensMeasurable

variable [OpensMeasurableSpace V]

/-- An admissible dipole cross section is continuous, since a characteristic function is. -/
theorem IsAdmissibleDipoleCrossSection.continuous (h : IsAdmissibleDipoleCrossSection σDip) :
    Continuous σDip := by
  obtain ⟨μ, hμ, hchar⟩ := h 1 zero_le_one
  have hexp : Continuous fun r => Real.exp (-1 * σDip r) := by
    have hc := Complex.continuous_re.comp (continuous_charFun_of_opensMeasurableSpace (μ := μ))
    rw [hchar] at hc
    simpa only [Function.comp_def, Complex.ofReal_re] using hc
  convert (hexp.log fun r => (Real.exp_pos _).ne').neg using 1
  funext r
  simp

/-- An admissible dipole cross section is conditionally negative definite: each dipole S-matrix
`exp (-t σDip)` is positive definite, as a characteristic function, and Schoenberg's theorem
applies. -/
theorem IsAdmissibleDipoleCrossSection.isCondNegDef (h : IsAdmissibleDipoleCrossSection σDip) :
    IsCondNegDef σDip := by
  refine (isCondNegDef_iff_forall_isPositiveDefiniteSub_exp h.even).2 fun t ht => ?_
  obtain ⟨μ, -, hchar⟩ := h t ht.le
  exact hchar ▸ isPositiveDefiniteSub_charFun

/-- An admissible dipole cross section is nonnegative, as an even conditionally negative definite
function vanishing at zero. Equivalently, the dipole S-matrix `exp (-t σDip)` is at most one. -/
theorem IsAdmissibleDipoleCrossSection.nonneg (h : IsAdmissibleDipoleCrossSection σDip) (r : V) :
    0 ≤ σDip r :=
  h.isCondNegDef.nonneg h.even h.apply_zero r

/-- The vanishing dipole cross section of the vacuum is admissible: at every path length the
transverse-momentum law is the point mass at zero. -/
@[simp]
theorem isAdmissibleDipoleCrossSection_zero :
    IsAdmissibleDipoleCrossSection (0 : V → ℝ) := fun _ _ =>
  ⟨Measure.dirac 0, inferInstance, by ext; simp⟩

end OpensMeasurable

variable [BorelSpace V]

/-- **Admissibility of a dipole cross section.** On a finite-dimensional real inner product space
(such as the transverse plane), a continuous even dipole cross section vanishing at zero size is
admissible, that is, `exp (-t σDip)` is the characteristic function of a
probability measure at every path length `t ≥ 0`, if and only if it is conditionally negative
definite. -/
theorem isAdmissibleDipoleCrossSection_iff_isCondNegDef [FiniteDimensional ℝ V]
    (hc : Continuous σDip) (heven : Function.Even σDip) (hzero : σDip 0 = 0) :
    IsAdmissibleDipoleCrossSection σDip ↔ IsCondNegDef σDip := by
  refine ⟨IsAdmissibleDipoleCrossSection.isCondNegDef, fun hψ t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · -- no path length: the point mass at zero transverse momentum
    refine ⟨Measure.dirac 0, inferInstance, ?_⟩
    funext r
    simp
  · refine ((bochner_charFun_probabilityMeasure _).1 ⟨?_, ?_, ?_⟩).exists
    · fun_prop
    · exact (isCondNegDef_iff_forall_isPositiveDefiniteSub_exp heven).1 hψ t ht
    · simp [hzero]

/-- **Characterisation of admissible dipole cross sections in finite dimensions.** On a
finite-dimensional real inner product space (such as the transverse plane), a dipole cross section
is admissible, that is, `exp (-t σDip)` is the characteristic function of a probability measure at
every path length `t ≥ 0`, if and only if it is continuous, even, vanishes at zero size and is
conditionally negative definite. -/
theorem isAdmissibleDipoleCrossSection_iff [FiniteDimensional ℝ V] :
    IsAdmissibleDipoleCrossSection σDip ↔
      Continuous σDip ∧ Function.Even σDip ∧ σDip 0 = 0 ∧ IsCondNegDef σDip :=
  ⟨fun h => ⟨h.continuous, h.even, h.apply_zero, h.isCondNegDef⟩,
    fun ⟨hc, heven, hzero, hψ⟩ =>
      (isAdmissibleDipoleCrossSection_iff_isCondNegDef hc heven hzero).2 hψ⟩

variable [CompleteSpace V] [SecondCountableTopology V]

/-- Laws whose characteristic functions are `exp (-t σDip)` at every path length `t ≥ 0` form a
convolution semigroup in path length: the dipole S-matrices multiply as the path lengths add. -/
theorem isPathLengthSemigroup_of_forall_charFun_eq {law : ℝ → Measure V}
    (hlaw : ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (law t) ∧
      charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)) :
    IsPathLengthSemigroup law := by
  refine isPathLengthSemigroup_iff.2 ⟨?_, fun s t hs ht => ?_⟩
  · have := (hlaw 0 le_rfl).1
    refine Measure.ext_of_charFun ?_
    rw [(hlaw 0 le_rfl).2]
    funext r
    simp
  · have := (hlaw s hs).1
    have := (hlaw t ht).1
    have := (hlaw (s + t) (add_nonneg hs ht)).1
    refine Measure.ext_of_charFun ?_
    funext r
    rw [charFun_conv, (hlaw (s + t) (add_nonneg hs ht)).2, (hlaw s hs).2, (hlaw t ht).2]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring

/-- An admissible dipole cross section defines a broadening kernel: a family of probability
measures on transverse momentum with dipole S-matrix `exp (-t σDip)` at every path length
`t ≥ 0`, which is a convolution semigroup in path length. -/
theorem IsAdmissibleDipoleCrossSection.exists_isPathLengthSemigroup
    (h : IsAdmissibleDipoleCrossSection σDip) :
    ∃ law : ℝ → Measure V, IsPathLengthSemigroup law ∧ ∀ t : ℝ, 0 ≤ t →
      IsProbabilityMeasure (law t) ∧
        charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ) := by
  choose! law hlaw using h
  exact ⟨law, isPathLengthSemigroup_of_forall_charFun_eq hlaw, hlaw⟩

end Admissible

/-- The harmonic-oscillator kernel is a probability measure with dipole S-matrix
`exp (-t (qhat ‖r‖² / 4))` at every path length `t ≥ 0`, for `qhat ≥ 0`. -/
theorem forall_charFun_harmonicOscillatorKernel {qhat : ℝ} (hq : 0 ≤ qhat) :
    ∀ t : ℝ, 0 ≤ t → IsProbabilityMeasure (harmonicOscillatorKernel qhat t) ∧
      charFun (harmonicOscillatorKernel qhat t) =
        fun r => ((Real.exp (-t * (qhat * ‖r‖ ^ 2 / 4)) : ℝ) : ℂ) := fun t ht =>
  ⟨inferInstance, funext fun r => by
    rw [charFun_harmonicOscillatorKernel (mul_nonneg hq ht)]
    congr 2
    ring⟩

/-- The quadratic dipole cross section `qhat ‖r‖² / 4` of the harmonic-oscillator approximation is
admissible for `qhat ≥ 0`. By `charFun_harmonicOscillatorKernel`, at path length `t` its dipole
S-matrix is the characteristic function of the Gaussian `harmonicOscillatorKernel qhat t`. -/
theorem isAdmissibleDipoleCrossSection_qhat_mul_norm_sq_div_four {qhat : ℝ} (hq : 0 ≤ qhat) :
    IsAdmissibleDipoleCrossSection fun r : EuclideanSpace ℝ (Fin 2) => qhat * ‖r‖ ^ 2 / 4 :=
  isAdmissibleDipoleCrossSection_def.2 fun t ht =>
    ⟨_, forall_charFun_harmonicOscillatorKernel hq t ht⟩

/-! ### A monotone saturating dipole cross section that is not admissible -/

section Quartic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The function `‖r‖⁴ / (1 + ‖r‖⁴)`, a candidate dipole cross section: it vanishes at zero size,
is monotone in `‖r‖`, and tends to one for large dipoles, but on a nontrivial real normed space
(such as the transverse plane) it is not conditionally negative definite, hence not admissible. It
is not a realistic model dipole cross section: at small size it vanishes as `‖r‖⁴`, not
quadratically up to a logarithm, and this is why it grows too fast when the dipole doubles: by
`TauCeti.IsCondNegDef.apply_nsmul_le` an even conditionally negative definite function `ψ`
vanishing at zero satisfies `ψ (2 • x) ≤ 4 ψ x`, whereas from `‖r‖ = 1/2` to `‖2 • r‖ = 1` this
one grows from `1/17` to `1/2`. -/
noncomputable def quarticSaturatingDipoleCrossSection (r : E) : ℝ :=
  ‖r‖ ^ 4 / (1 + ‖r‖ ^ 4)

theorem quarticSaturatingDipoleCrossSection_def (r : E) :
    quarticSaturatingDipoleCrossSection r = ‖r‖ ^ 4 / (1 + ‖r‖ ^ 4) :=
  (rfl)

/-- The quartic saturating dipole cross section vanishes at zero size. -/
@[simp]
theorem quarticSaturatingDipoleCrossSection_zero :
    quarticSaturatingDipoleCrossSection (0 : E) = 0 := by
  simp [quarticSaturatingDipoleCrossSection_def]

/-- The quartic saturating dipole cross section is unchanged when the dipole is reversed. -/
@[simp]
theorem quarticSaturatingDipoleCrossSection_neg (r : E) :
    quarticSaturatingDipoleCrossSection (-r) = quarticSaturatingDipoleCrossSection r := by
  simp only [quarticSaturatingDipoleCrossSection_def, norm_neg]

/-- The quartic saturating dipole cross section is even. -/
theorem quarticSaturatingDipoleCrossSection_even :
    Function.Even (quarticSaturatingDipoleCrossSection (E := E)) :=
  quarticSaturatingDipoleCrossSection_neg

/-- The quartic saturating dipole cross section is continuous. -/
@[fun_prop]
theorem continuous_quarticSaturatingDipoleCrossSection :
    Continuous (quarticSaturatingDipoleCrossSection (E := E)) := by
  unfold quarticSaturatingDipoleCrossSection
  exact (continuous_norm.pow 4).div (continuous_const.add (continuous_norm.pow 4))
    fun r => by positivity

/-- The quartic saturating dipole cross section is monotone in the dipole size `‖r‖`. -/
theorem quarticSaturatingDipoleCrossSection_le_of_norm_le {r r' : E} (h : ‖r‖ ≤ ‖r'‖) :
    quarticSaturatingDipoleCrossSection r ≤ quarticSaturatingDipoleCrossSection r' := by
  rw [quarticSaturatingDipoleCrossSection_def, quarticSaturatingDipoleCrossSection_def,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ‖r‖ ^ 4 ≤ ‖r'‖ ^ 4 := by gcongr
  nlinarith

/-- The quartic saturating dipole cross section saturates at one for large dipoles. -/
theorem tendsto_quarticSaturatingDipoleCrossSection_cobounded :
    Tendsto (quarticSaturatingDipoleCrossSection (E := E)) (Bornology.cobounded E) (𝓝 1) := by
  have hfun : quarticSaturatingDipoleCrossSection (E := E) = fun r => 1 - (1 + ‖r‖ ^ 4)⁻¹ := by
    funext r
    rw [quarticSaturatingDipoleCrossSection_def]
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun r : E => 1 + ‖r‖ ^ 4) (Bornology.cobounded E) atTop :=
    tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop)
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hden)

/-- The quartic saturating dipole cross section is not conditionally negative definite: because it
vanishes as `‖r‖⁴` rather than quadratically at small size, from `‖r‖ = 1/2` to `‖2 • r‖ = 1` it
grows from `1/17` to `1/2`, more than the factor `4` that conditional negative definiteness
allows. -/
theorem not_isCondNegDef_quarticSaturatingDipoleCrossSection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsCondNegDef (quarticSaturatingDipoleCrossSection (E := E)) := by
  intro hψ
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h := hψ.apply_nsmul_le quarticSaturatingDipoleCrossSection_even
    quarticSaturatingDipoleCrossSection_zero 2 x
  rw [quarticSaturatingDipoleCrossSection_def, quarticSaturatingDipoleCrossSection_def,
    RCLike.norm_nsmul ℝ, hx] at h
  norm_num at h

/-- The quartic saturating dipole cross section is not admissible: although it vanishes at zero
size, is monotone and saturates, at some path length `t ≥ 0` the dipole S-matrix
`exp (-t σDip)` is not the characteristic function of any probability measure on transverse
momentum. Its quartic, rather than quadratic, small-size behaviour is what rules out conditional
negative definiteness. -/
theorem not_isAdmissibleDipoleCrossSection_quarticSaturatingDipoleCrossSection {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [Nontrivial V] :
    ¬ IsAdmissibleDipoleCrossSection (quarticSaturatingDipoleCrossSection (E := V)) :=
  fun h => not_isCondNegDef_quarticSaturatingDipoleCrossSection h.isCondNegDef

end Quartic

end EpsilonEridani.Nuclear.Medium

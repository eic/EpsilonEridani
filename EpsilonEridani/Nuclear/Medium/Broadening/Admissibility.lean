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
function, the *dipole amplitude*, is `r ↦ exp (-t σDip r)` at transverse size `r`. A model dipole
cross section is *admissible* (`IsAdmissibleDipole`) when this prescription defines a
probability measure at every nonnegative path length. Admissibility is a condition to be
checked, not a consequence of the qualitative properties a model dipole cross section usually
has.

By Bochner's theorem in characteristic-function form and Schoenberg's theorem, a continuous even
dipole cross section vanishing at zero size is admissible exactly when it is conditionally
negative definite (`isAdmissibleDipole_iff_isCondNegDef`). Continuity, evenness and vanishing at
zero size are themselves forced by admissibility, which gives the complete characterisation
`isAdmissibleDipole_iff`: a dipole cross section is admissible if and only if it is continuous,
even, vanishes at zero size and is conditionally negative definite. The
laws of an admissible dipole cross section form a convolution semigroup in path length
(`IsAdmissibleDipole.exists_isPathLengthSemigroup`): the broadening kernel it defines is
consistent with independent scatterings along the path.

The function `quarticSaturatingDipole r = ‖r‖⁴ / (1 + ‖r‖⁴)` vanishes at zero size, is monotone in
`‖r‖`, and saturates at one for large dipoles, yet it is not conditionally negative definite: an
even conditionally negative definite function vanishing at zero grows at most fourfold when its
argument doubles (`TauCeti.IsCondNegDef.apply_nsmul_le`), whereas `quarticSaturatingDipole` grows
more than eightfold from `‖r‖ = 1/2` to `‖r‖ = 1`. Hence it is not admissible: at some path
length no probability measure on transverse momentum has the dipole amplitude `exp (-t σDip)`.
Vanishing at zero, monotonicity and saturation therefore do not imply admissibility.

The characteristic function is Mathlib's `MeasureTheory.charFun`, `∫ p, exp (i ⟪p, r⟫) ∂μ`.
Admissibility does not depend on the Fourier convention, since rescaling the momentum variable
maps probability measures to probability measures.

## Main definitions

* `IsAdmissibleDipole σDip`: for every path length `t ≥ 0`, `exp (-t σDip)` is the characteristic
  function of a probability measure.
* `quarticSaturatingDipole`: the saturating dipole cross section `‖r‖⁴ / (1 + ‖r‖⁴)`.

## Main results

* `IsAdmissibleDipole.isCondNegDef`, `IsAdmissibleDipole.even`, `IsAdmissibleDipole.apply_zero`,
  `IsAdmissibleDipole.continuous`: the properties an admissible dipole cross section must have.
* `isAdmissibleDipole_iff_isCondNegDef`: a continuous even dipole cross section vanishing at zero
  size is admissible if and only if it is conditionally negative definite.
* `isAdmissibleDipole_iff`: the complete characterisation, admissible if and only if continuous,
  even, vanishing at zero size and conditionally negative definite.
* `isAdmissibleDipole_qhat_mul_norm_sq_div_four`: the quadratic dipole cross section of the
  harmonic-oscillator approximation is admissible, with the Gaussian `harmonicOscillatorKernel` as
  its broadening kernel.
* `isPathLengthSemigroup_of_forall_charFun_eq`,
  `IsAdmissibleDipole.exists_isPathLengthSemigroup`: laws with dipole amplitude
  `exp (-t σDip)` form a convolution semigroup in path length.
* `not_isCondNegDef_quarticSaturatingDipole`, `not_isAdmissibleDipole_quarticSaturatingDipole`:
  the monotone saturating `quarticSaturatingDipole` is neither conditionally negative definite
  nor admissible.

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
dipole amplitude `r ↦ exp (-t σDip r)` is the characteristic function of a probability measure,
the transverse-momentum law after the path length `t`. -/
def IsAdmissibleDipole (σDip : V → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ μ : Measure V, IsProbabilityMeasure μ ∧
    charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ)

/-- The defining property of an admissible dipole cross section. -/
theorem isAdmissibleDipole_def :
    IsAdmissibleDipole σDip ↔ ∀ t : ℝ, 0 ≤ t → ∃ μ : Measure V, IsProbabilityMeasure μ ∧
      charFun μ = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ) :=
  Iff.rfl

/-- An admissible dipole cross section vanishes at zero size: the total probability
`exp (-t σDip 0)` of the transverse-momentum law is one. -/
theorem IsAdmissibleDipole.apply_zero (h : IsAdmissibleDipole σDip) : σDip 0 = 0 := by
  obtain ⟨μ, hμ, hchar⟩ := h 1 zero_le_one
  have h0 := congrFun hchar 0
  rw [charFun_zero, probReal_univ] at h0
  have h1 : Real.exp (-1 * σDip 0) = 1 := by exact_mod_cast h0.symm
  simpa using h1

/-- An admissible dipole cross section is even: a real characteristic function is even. -/
theorem IsAdmissibleDipole.even (h : IsAdmissibleDipole σDip) : Function.Even σDip := by
  intro r
  obtain ⟨μ, hμ, hchar⟩ := h 1 zero_le_one
  have hneg := charFun_neg (μ := μ) r
  simp only [hchar, Complex.conj_ofReal, Complex.ofReal_inj, Real.exp_eq_exp] at hneg
  linarith

section OpensMeasurable

variable [OpensMeasurableSpace V]

/-- An admissible dipole cross section is continuous, since a characteristic function is. -/
theorem IsAdmissibleDipole.continuous (h : IsAdmissibleDipole σDip) : Continuous σDip := by
  obtain ⟨μ, hμ, hchar⟩ := h 1 zero_le_one
  have hexp : Continuous fun r => Real.exp (-1 * σDip r) := by
    have hc := Complex.continuous_re.comp (continuous_charFun_of_opensMeasurableSpace (μ := μ))
    rw [hchar] at hc
    simpa only [Function.comp_def, Complex.ofReal_re] using hc
  convert (hexp.log fun r => (Real.exp_pos _).ne').neg using 1
  funext r
  simp

/-- An admissible dipole cross section is conditionally negative definite: each dipole amplitude
`exp (-t σDip)` is positive definite, as a characteristic function, and Schoenberg's theorem
applies. -/
theorem IsAdmissibleDipole.isCondNegDef (h : IsAdmissibleDipole σDip) : IsCondNegDef σDip := by
  refine (isCondNegDef_iff_forall_isPositiveDefiniteSub_exp h.even).2 fun t ht => ?_
  obtain ⟨μ, -, hchar⟩ := h t ht.le
  exact hchar ▸ isPositiveDefiniteSub_charFun

end OpensMeasurable

variable [BorelSpace V]

/-- **Admissibility of a dipole cross section.** A continuous even dipole cross section vanishing
at zero size is admissible, that is, `exp (-t σDip)` is the characteristic function of a
probability measure at every path length `t ≥ 0`, if and only if it is conditionally negative
definite. -/
theorem isAdmissibleDipole_iff_isCondNegDef [FiniteDimensional ℝ V]
    (hc : Continuous σDip) (heven : Function.Even σDip) (hzero : σDip 0 = 0) :
    IsAdmissibleDipole σDip ↔ IsCondNegDef σDip := by
  refine ⟨IsAdmissibleDipole.isCondNegDef, fun hψ t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · -- no path length: the point mass at zero transverse momentum
    refine ⟨Measure.dirac 0, inferInstance, ?_⟩
    funext r
    simp
  · refine ((bochner_charFun_probabilityMeasure _).1 ⟨?_, ?_, ?_⟩).exists
    · fun_prop
    · exact (isCondNegDef_iff_forall_isPositiveDefiniteSub_exp heven).1 hψ t ht
    · simp [hzero]

/-- **Characterisation of admissible dipole cross sections.** A dipole cross section is
admissible, that is, `exp (-t σDip)` is the characteristic function of a probability measure at
every path length `t ≥ 0`, if and only if it is continuous, even, vanishes at zero size and is
conditionally negative definite. -/
theorem isAdmissibleDipole_iff [FiniteDimensional ℝ V] :
    IsAdmissibleDipole σDip ↔
      Continuous σDip ∧ Function.Even σDip ∧ σDip 0 = 0 ∧ IsCondNegDef σDip :=
  ⟨fun h => ⟨h.continuous, h.even, h.apply_zero, h.isCondNegDef⟩,
    fun ⟨hc, heven, hzero, hψ⟩ => (isAdmissibleDipole_iff_isCondNegDef hc heven hzero).2 hψ⟩

variable [CompleteSpace V] [SecondCountableTopology V]

/-- Laws whose characteristic functions are `exp (-t σDip)` at every path length `t ≥ 0` form a
convolution semigroup in path length: the dipole amplitudes multiply as the path lengths add. -/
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
measures on transverse momentum with dipole amplitude `exp (-t σDip)` at every path length
`t ≥ 0`, which is a convolution semigroup in path length. -/
theorem IsAdmissibleDipole.exists_isPathLengthSemigroup (h : IsAdmissibleDipole σDip) :
    ∃ law : ℝ → Measure V, IsPathLengthSemigroup law ∧ ∀ t : ℝ, 0 ≤ t →
      IsProbabilityMeasure (law t) ∧
        charFun (law t) = fun r => ((Real.exp (-t * σDip r) : ℝ) : ℂ) := by
  choose! law hlaw using h
  exact ⟨law, isPathLengthSemigroup_of_forall_charFun_eq hlaw, hlaw⟩

end Admissible

/-- The quadratic dipole cross section `qhat ‖r‖² / 4` of the harmonic-oscillator approximation is
admissible for `qhat ≥ 0`: at path length `t` its dipole amplitude is the characteristic function of
the Gaussian `harmonicOscillatorKernel qhat t`. -/
theorem isAdmissibleDipole_qhat_mul_norm_sq_div_four {qhat : ℝ} (hq : 0 ≤ qhat) :
    IsAdmissibleDipole fun r : EuclideanSpace ℝ (Fin 2) => qhat * ‖r‖ ^ 2 / 4 := by
  refine isAdmissibleDipole_def.2 fun t ht =>
    ⟨harmonicOscillatorKernel qhat t, inferInstance, ?_⟩
  funext r
  rw [charFun_harmonicOscillatorKernel (mul_nonneg hq ht)]
  congr 2
  ring

/-! ### A monotone saturating dipole cross section that is not admissible -/

section Quartic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The saturating dipole cross section `‖r‖⁴ / (1 + ‖r‖⁴)`: it vanishes at zero size, is
monotone in `‖r‖`, and tends to one for large dipoles, but it is not conditionally negative
definite, hence not admissible. At small size it vanishes as `‖r‖⁴`, so it grows too fast when
the dipole doubles: by `TauCeti.IsCondNegDef.apply_nsmul_le` an even conditionally negative
definite function `ψ` vanishing at zero satisfies `ψ (2 • x) ≤ 4 ψ x`, whereas from `‖r‖ = 1/2` to
`‖2 • r‖ = 1` this one grows from `1/17` to `1/2`. -/
noncomputable def quarticSaturatingDipole (r : E) : ℝ :=
  ‖r‖ ^ 4 / (1 + ‖r‖ ^ 4)

theorem quarticSaturatingDipole_def (r : E) :
    quarticSaturatingDipole r = ‖r‖ ^ 4 / (1 + ‖r‖ ^ 4) :=
  (rfl)

/-- The quartic saturating dipole cross section vanishes at zero size. -/
@[simp]
theorem quarticSaturatingDipole_zero : quarticSaturatingDipole (0 : E) = 0 := by
  simp [quarticSaturatingDipole_def]

/-- The quartic saturating dipole cross section is unchanged when the dipole is reversed. -/
@[simp]
theorem quarticSaturatingDipole_neg (r : E) :
    quarticSaturatingDipole (-r) = quarticSaturatingDipole r := by
  simp only [quarticSaturatingDipole_def, norm_neg]

/-- The quartic saturating dipole cross section is even. -/
theorem even_quarticSaturatingDipole : Function.Even (quarticSaturatingDipole (E := E)) :=
  quarticSaturatingDipole_neg

/-- The quartic saturating dipole cross section is continuous. -/
@[fun_prop]
theorem continuous_quarticSaturatingDipole :
    Continuous (quarticSaturatingDipole (E := E)) := by
  unfold quarticSaturatingDipole
  exact (continuous_norm.pow 4).div (continuous_const.add (continuous_norm.pow 4))
    fun r => by positivity

/-- The quartic saturating dipole cross section is monotone in the dipole size `‖r‖`. -/
theorem quarticSaturatingDipole_le_of_norm_le {r r' : E} (h : ‖r‖ ≤ ‖r'‖) :
    quarticSaturatingDipole r ≤ quarticSaturatingDipole r' := by
  rw [quarticSaturatingDipole_def, quarticSaturatingDipole_def,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ‖r‖ ^ 4 ≤ ‖r'‖ ^ 4 := by gcongr
  nlinarith

/-- The quartic saturating dipole cross section saturates at one for large dipoles. -/
theorem tendsto_quarticSaturatingDipole_cobounded :
    Tendsto (quarticSaturatingDipole (E := E)) (Bornology.cobounded E) (𝓝 1) := by
  have hfun : quarticSaturatingDipole (E := E) = fun r => 1 - (1 + ‖r‖ ^ 4)⁻¹ := by
    funext r
    rw [quarticSaturatingDipole_def]
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun r : E => 1 + ‖r‖ ^ 4) (Bornology.cobounded E) atTop :=
    tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_norm_cobounded_atTop)
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hden)

/-- The quartic saturating dipole cross section is not conditionally negative definite: from
`‖r‖ = 1/2` to `‖2 • r‖ = 1` it grows from `1/17` to `1/2`, more than the factor `4` that
conditional negative definiteness allows. -/
theorem not_isCondNegDef_quarticSaturatingDipole {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ¬ IsCondNegDef (quarticSaturatingDipole (E := E)) := by
  intro hψ
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h := hψ.apply_nsmul_le even_quarticSaturatingDipole quarticSaturatingDipole_zero 2 x
  rw [quarticSaturatingDipole_def, quarticSaturatingDipole_def, RCLike.norm_nsmul ℝ, hx] at h
  norm_num at h

/-- The quartic saturating dipole cross section is not admissible: although it vanishes at zero
size, is monotone and saturates, at some path length `t ≥ 0` the dipole amplitude
`exp (-t σDip)` is not the characteristic function of any probability measure on transverse
momentum. -/
theorem not_isAdmissibleDipole_quarticSaturatingDipole {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V] [Nontrivial V] :
    ¬ IsAdmissibleDipole (quarticSaturatingDipole (E := V)) :=
  fun h => not_isCondNegDef_quarticSaturatingDipole h.isCondNegDef

end Quartic

end EpsilonEridani.Nuclear.Medium

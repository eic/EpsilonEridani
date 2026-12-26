/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.Unitarity
public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.TwoBody
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The optical theorem

Conservation of probability relates the imaginary part of the forward elastic amplitude to the total
cross section. Fix the total four-momentum. The states with that momentum form a measurable space
`X`, and the sum over them is integration against the invariant phase-space measure `Φ`, which
includes the factor `(2π)⁴ δ⁴` of momentum conservation. Write `T i x` for the transition amplitude
from the state `i` to the state `x`: the matrix element of the operator `T` in `S = 1 + i T`, with
that same factor removed. Between states `i` and `f`, the unitarity `S† S = 1` reads

`T i f - conj (T f i) = i ∫ T i x conj (T f x) dΦ(x)`.

This is the hypothesis `IsUnitaryOn Φ T s`, for `i` and `f` in a set `s` of states. It is an
assumption on the amplitude and is not derived here.

* **The optical theorem.** At `f = i` the relation says `2 Im T i i = ∫ |T i x|² dΦ(x)`
  (`IsUnitaryOn.two_mul_im_self`). The right-hand side is the flux factor `F` times the total cross
  section (`IsUnitaryOn.two_mul_im_self_eq_mul_crossSection`), so `Im T i i ≥ 0`.
* **The elastic amplitude.** For two distinguishable spinless particles of masses `m₁`, `m₂` the
  elastic matrix element is a function `A(s, t)` of the squared energy and the squared momentum
  transfer (`elasticMatrixElement`), and the forward direction is `t = 0`. With `F = 4 p √s`
  (`Kinematics.invariantFlux`), the optical theorem is `Im A(s, 0) = 2 p √s σ_tot`
  (`IsUnitaryOn.im_forward_eq_mul_crossSection`).
* **The elastic bound.** If the sum over states contains the elastic two-body channel, then
  `σ_el ≤ σ_tot` (`crossSection_elasticMatrixElement_le`), and with unitarity
  `2 p √s σ_el ≤ Im A(s, 0)` (`IsUnitaryOn.mul_crossSection_elasticMatrixElement_le_im_forward`).

## The two normalisations

The amplitude `f = A / (8π √s)` (`centreOfMassAmplitude`) is the scattering amplitude of
non-relativistic quantum mechanics, whose squared modulus is the elastic cross section per unit
solid angle in the centre-of-mass frame (`crossSection_twoBodyRestMeasure`). For it the optical
theorem is `Im f = p σ_tot / 4π` (`im_centreOfMassAmplitude_eq_iff`).

## Scattering in the S-wave

At fixed total momentum, an amplitude `a` that does not depend on the scattering angle is unitary,
with the two-body states as the only intermediate states, exactly when it satisfies single-channel
partial-wave unitarity with phase-space factor `ρ = p / (8π √s)`
(`isUnitaryOn_twoBodyMeasure_const_iff`), that is, when `a = e^{iδ} sin δ / ρ`
for a real phase shift `δ` (`isUnitaryOn_twoBodyMeasure_phaseShiftAmplitude`).
Its cross section is `4π sin² δ / p²` (`crossSection_twoBodyMeasure_phaseShiftAmplitude`).

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
  Cambridge University Press (1966), ch. 1.
* V. Barone and E. Predazzi, *High-Energy Particle Diffraction*, Springer (2002).
* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, Addison-Wesley
  (1995), §7.3, for the normalisation of the amplitude.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Amplitude

open Complex ComplexConjugate MeasureTheory Kinematics Kinematics.PhaseSpace
open scoped Lorentz.Vector

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {Φ : Measure X} {T : X → X → ℂ} {s : Set X} {F : ℝ}

/-! ### Cross sections -/

/-- The cross section `F⁻¹ ∫ |T x|² dΦ(x)` for the transition from a fixed initial state, with flux
factor `F`, into the final states `x` summed over by the phase-space measure `Φ`. Here `T x` is the
transition amplitude to `x`. The measure selects the channel: the measure of all states gives the
total cross section, and that of the elastic channel the elastic one. -/
def crossSection (F : ℝ) (Φ : Measure X) (T : X → ℂ) : ℝ := F⁻¹ * ∫ x, ‖T x‖ ^ 2 ∂Φ

theorem crossSection_def (F : ℝ) (Φ : Measure X) (T : X → ℂ) :
    crossSection F Φ T = F⁻¹ * ∫ x, ‖T x‖ ^ 2 ∂Φ := (rfl)

@[simp]
theorem crossSection_zero_measure (F : ℝ) (T : X → ℂ) : crossSection F 0 T = 0 := by
  simp [crossSection_def]

@[simp]
theorem crossSection_zero (F : ℝ) (Φ : Measure X) : crossSection F Φ 0 = 0 := by
  simp [crossSection_def]

theorem crossSection_nonneg (hF : 0 ≤ F) (Φ : Measure X) (T : X → ℂ) :
    0 ≤ crossSection F Φ T := by
  rw [crossSection_def]
  positivity

/-- Rescaling the amplitude by `c` multiplies the cross section by `|c|²`. -/
theorem crossSection_const_mul (F : ℝ) (Φ : Measure X) (c : ℂ) (T : X → ℂ) :
    crossSection F Φ (fun x => c * T x) = ‖c‖ ^ 2 * crossSection F Φ T := by
  simp only [crossSection_def, norm_mul, mul_pow, integral_const_mul]
  ring

/-- Cross sections add over channels: the total cross section is the sum of the elastic and the
inelastic one. -/
theorem crossSection_add_measure {Φ' : Measure X} {T : X → ℂ} (h : MemLp T 2 Φ)
    (h' : MemLp T 2 Φ') : crossSection F (Φ + Φ') T = crossSection F Φ T + crossSection F Φ' T := by
  rw [crossSection_def, integral_add_measure (h.integrable_norm_pow two_ne_zero)
    (h'.integrable_norm_pow two_ne_zero), mul_add, ← crossSection_def, ← crossSection_def]

/-- The cross section into a channel, given by a phase-space measure `Ψ` on the states `Y` of the
channel and their inclusion `e` among all states, is at most the total cross section when the sum
over all states contains the channel. -/
theorem crossSection_comp_le {Ψ : Measure Y} {e : Y → X} {T : X → ℂ} (hF : 0 ≤ F)
    (he : AEMeasurable e Ψ) (hle : Ψ.map e ≤ Φ) (hT : MemLp T 2 Φ) :
    crossSection F Ψ (T ∘ e) ≤ crossSection F Φ T := by
  have hint := hT.integrable_norm_pow two_ne_zero
  rw [crossSection_def, crossSection_def]
  simp only [Function.comp_apply]
  rw [← integral_map (f := fun x => ‖T x‖ ^ 2) he (hint.mono_measure hle).aestronglyMeasurable]
  gcongr
  exact .of_forall fun x => by positivity

/-! ### Unitarity and the optical theorem -/

/-- **The unitarity relation.** For the states `i` and `f` in `s`, the anti-Hermitian part of the
transition amplitude is the sum over all intermediate states,
`T i f - conj (T f i) = i ∫ T i x conj (T f x) dΦ(x)`. The amplitudes out of the states of `s` are
required to be square-integrable, so that the sum converges and the total cross sections are
finite. This is a hypothesis on the amplitude `T` and the phase-space measure `Φ`. -/
structure IsUnitaryOn (Φ : Measure X) (T : X → X → ℂ) (s : Set X) : Prop where
  /-- The amplitude out of a state of `s` is square-integrable over the final states. -/
  memLp : ∀ i ∈ s, MemLp (T i) 2 Φ
  /-- The anti-Hermitian part of the amplitude is the sum over intermediate states. -/
  sub_conj : ∀ i ∈ s, ∀ f ∈ s, T i f - conj (T f i) = I * ∫ x, T i x * conj (T f x) ∂Φ

namespace IsUnitaryOn

variable {i : X}

/-- Unitarity between the states of a set restricts to a smaller set. -/
theorem mono {s' : Set X} (h : IsUnitaryOn Φ T s) (hs : s' ⊆ s) : IsUnitaryOn Φ T s' :=
  ⟨fun i hi => h.memLp i (hs hi), fun i hi f hf => h.sub_conj i (hs hi) f (hs hf)⟩

/-- **The optical theorem**, before division by the flux: twice the imaginary part of the forward
amplitude is the total transition probability `∫ |T i x|² dΦ(x)`. -/
theorem two_mul_im_self (h : IsUnitaryOn Φ T s) (hi : i ∈ s) :
    2 * (T i i).im = ∫ x, ‖T i x‖ ^ 2 ∂Φ := by
  have key := h.sub_conj i hi i hi
  simp only [Complex.sub_conj, Complex.mul_conj', ← Complex.ofReal_pow, mul_comm I] at key
  rw [integral_complex_ofReal] at key
  exact_mod_cast mul_right_cancel₀ I_ne_zero key

/-- **Positivity.** The imaginary part of the forward amplitude is non-negative. -/
theorem im_self_nonneg (h : IsUnitaryOn Φ T s) (hi : i ∈ s) : 0 ≤ (T i i).im := by
  have := h.two_mul_im_self hi
  have : 0 ≤ ∫ x, ‖T i x‖ ^ 2 ∂Φ := by positivity
  linarith

/-- **The optical theorem.** Twice the imaginary part of the forward amplitude is the flux factor
times the total cross section. -/
theorem two_mul_im_self_eq_mul_crossSection (h : IsUnitaryOn Φ T s) (hi : i ∈ s) (hF : F ≠ 0) :
    2 * (T i i).im = F * crossSection F Φ (T i) := by
  rw [h.two_mul_im_self hi, crossSection_def, mul_inv_cancel_left₀ hF]

end IsUnitaryOn

/-! ### The elastic amplitude of two spinless particles -/

/-- The elastic matrix element of two spinless particles between the pairs of four-momenta `i` and
`f`, for the invariant amplitude `A(s, t)`: its value at `s = (i₁ + i₂)²` and `t = (i₁ - f₁)²`. -/
def elasticMatrixElement (A : ℝ → ℝ → ℂ) (i f : Lorentz.Vector 3 × Lorentz.Vector 3) : ℂ :=
  A ⟪i.1 + i.2, i.1 + i.2⟫ₘ ⟪i.1 - f.1, i.1 - f.1⟫ₘ

theorem elasticMatrixElement_def (A : ℝ → ℝ → ℂ) (i f : Lorentz.Vector 3 × Lorentz.Vector 3) :
    elasticMatrixElement A i f = A ⟪i.1 + i.2, i.1 + i.2⟫ₘ ⟪i.1 - f.1, i.1 - f.1⟫ₘ := (rfl)

/-- The forward matrix element is the amplitude at `t = 0`. -/
@[simp]
theorem elasticMatrixElement_self (A : ℝ → ℝ → ℂ) (i : Lorentz.Vector 3 × Lorentz.Vector 3) :
    elasticMatrixElement A i i = A ⟪i.1 + i.2, i.1 + i.2⟫ₘ 0 := by
  simp [elasticMatrixElement_def]

/-- An invariant amplitude that is constant in `s` and `t` has a constant matrix element. -/
@[simp]
theorem elasticMatrixElement_const (a : ℂ) (i f : Lorentz.Vector 3 × Lorentz.Vector 3) :
    elasticMatrixElement (fun _ _ => a) i f = a := (rfl)

variable {e : Lorentz.Vector 3 × Lorentz.Vector 3 → X} {A : ℝ → ℝ → ℂ}
  {i : Lorentz.Vector 3 × Lorentz.Vector 3} {P : Lorentz.Vector 3} {M m₁ m₂ : ℝ}

/-- **The elastic bound.** If the sum over final states contains the two-body states of masses `m₁`,
`m₂` with total momentum `P`, and the amplitude `T` into them is the elastic amplitude `A`, then the
elastic cross section is at most the total one. The map `e` includes the pairs of momenta among all
states. -/
theorem crossSection_elasticMatrixElement_le {T : X → ℂ} (hT : MemLp T 2 Φ) (hF : 0 ≤ F)
    (he : AEMeasurable e (twoBodyMeasure P m₁ m₂)) (hle : (twoBodyMeasure P m₁ m₂).map e ≤ Φ)
    (hA : T ∘ e =ᵐ[twoBodyMeasure P m₁ m₂] elasticMatrixElement A i) :
    crossSection F (twoBodyMeasure P m₁ m₂) (elasticMatrixElement A i) ≤ crossSection F Φ T := by
  refine le_of_eq_of_le ?_ (crossSection_comp_le hF he hle hT)
  rw [crossSection_def, crossSection_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hA] with x hx
  rw [hx]

namespace IsUnitaryOn

/-- **Positivity of the elastic amplitude.** The imaginary part of the elastic amplitude at `t = 0`
is non-negative at the squared energy `s = (i₁ + i₂)²` of a state `i` with unitary scattering. -/
theorem im_forward_nonneg (h : IsUnitaryOn Φ T s) (hi : e i ∈ s)
    (hA : T (e i) (e i) = elasticMatrixElement A i i) :
    0 ≤ (A ⟪i.1 + i.2, i.1 + i.2⟫ₘ 0).im := by
  simpa only [hA, elasticMatrixElement_self] using h.im_self_nonneg hi

/-- **The optical theorem for the elastic amplitude.** For two particles of masses `m₁`, `m₂` and
total centre-of-mass energy `M` above threshold, `Im A(s, 0) = 2 p M σ_tot`, where `s = M²`, `p` is
the centre-of-mass momentum and `σ_tot` the total cross section with the invariant flux factor
`4 p M`. The map `e` includes the pairs of momenta among all states. -/
theorem im_forward_eq_mul_crossSection (h : IsUnitaryOn Φ T s) (hi : e i ∈ s)
    (hA : T (e i) (e i) = elasticMatrixElement A i i) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (hs : ⟪i.1 + i.2, i.1 + i.2⟫ₘ = M ^ 2) :
    (A (M ^ 2) 0).im = 2 * twoBodyMomentum M m₁ m₂ * M *
      crossSection (invariantFlux (M ^ 2) m₁ m₂) Φ (T (e i)) := by
  have key := h.two_mul_im_self_eq_mul_crossSection hi (invariantFlux_sq_pos h₁ h₂ hM).ne'
  rw [hA, elasticMatrixElement_self, hs] at key
  have hflux := invariantFlux_sq ((add_nonneg h₁ h₂).trans_lt hM).ne' m₁ m₂
  linear_combination key / 2 + crossSection (invariantFlux (M ^ 2) m₁ m₂) Φ (T (e i)) / 2 * hflux

/-- **The elastic bound on the forward amplitude.** If the sum over intermediate states contains the
elastic two-body channel, unitarity gives `2 p M σ_el ≤ Im A(s, 0)`, with `s = M²`. -/
theorem mul_crossSection_elasticMatrixElement_le_im_forward (h : IsUnitaryOn Φ T s) (hi : e i ∈ s)
    (hAi : T (e i) (e i) = elasticMatrixElement A i i) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (hs : ⟪i.1 + i.2, i.1 + i.2⟫ₘ = M ^ 2)
    (he : AEMeasurable e (twoBodyMeasure P m₁ m₂)) (hle : (twoBodyMeasure P m₁ m₂).map e ≤ Φ)
    (hA : T (e i) ∘ e =ᵐ[twoBodyMeasure P m₁ m₂] elasticMatrixElement A i) :
    2 * twoBodyMomentum M m₁ m₂ * M * crossSection (invariantFlux (M ^ 2) m₁ m₂)
      (twoBodyMeasure P m₁ m₂) (elasticMatrixElement A i) ≤ (A (M ^ 2) 0).im := by
  have hM₀ := (add_nonneg h₁ h₂).trans_lt hM
  have hp := twoBodyMomentum_nonneg hM₀.le m₁ m₂
  rw [h.im_forward_eq_mul_crossSection hi hAi h₁ h₂ hM hs]
  gcongr
  exact crossSection_elasticMatrixElement_le (h.memLp _ hi) (invariantFlux_nonneg _ _ _) he hle hA

end IsUnitaryOn

/-! ### The normalisation of non-relativistic scattering theory -/

/-- The centre-of-mass scattering amplitude `f = a / (8π M)` of an invariant amplitude `a` at total
centre-of-mass energy `M`. Its squared modulus is the elastic cross section per unit solid angle. -/
def centreOfMassAmplitude (M : ℝ) (a : ℂ) : ℂ := a / (8 * Real.pi * M : ℝ)

theorem centreOfMassAmplitude_def (M : ℝ) (a : ℂ) :
    centreOfMassAmplitude M a = a / (8 * Real.pi * M : ℝ) := (rfl)

@[simp]
theorem centreOfMassAmplitude_zero (M : ℝ) : centreOfMassAmplitude M 0 = 0 := by
  simp [centreOfMassAmplitude_def]

theorem im_centreOfMassAmplitude (M : ℝ) (a : ℂ) :
    (centreOfMassAmplitude M a).im = a.im / (8 * Real.pi * M) := by
  rw [centreOfMassAmplitude_def, Complex.div_ofReal_im]

theorem norm_centreOfMassAmplitude {M : ℝ} (hM : 0 ≤ M) (a : ℂ) :
    ‖centreOfMassAmplitude M a‖ = ‖a‖ / (8 * Real.pi * M) := by
  rw [centreOfMassAmplitude_def, norm_div, Complex.norm_of_nonneg (by positivity)]

/-- **The two normalisations of the optical theorem.** The statement `Im A = 2 p M σ` for the
invariant amplitude `A` is the statement `Im f = p σ / 4π` for the centre-of-mass amplitude
`f = A / (8π M)`. -/
theorem im_centreOfMassAmplitude_eq_iff {M : ℝ} (hM : M ≠ 0) (a : ℂ) (p σ : ℝ) :
    (centreOfMassAmplitude M a).im = p / (4 * Real.pi) * σ ↔ a.im = 2 * p * M * σ := by
  rw [im_centreOfMassAmplitude, div_eq_iff (by positivity)]
  have : p / (4 * Real.pi) * σ * (8 * Real.pi * M) = 2 * p * M * σ := by
    field_simp
    ring
  rw [this]

/-- **The elastic cross section per unit solid angle.** In the centre-of-mass frame, at total energy
`M` above threshold, the two-body cross section with the invariant flux factor is the integral over
directions of the squared modulus of the centre-of-mass amplitude. -/
theorem crossSection_twoBodyRestMeasure {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) {T : Lorentz.Vector 3 × Lorentz.Vector 3 → ℂ}
    (hT : AEStronglyMeasurable T (twoBodyRestMeasure M m₁ m₂)) :
    crossSection (invariantFlux (M ^ 2) m₁ m₂) (twoBodyRestMeasure M m₁ m₂) T =
      ∫ u, ‖centreOfMassAmplitude M (T (twoBodyRestMomenta M m₁ m₂ u))‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have hM₀ : 0 < M := (add_nonneg h₁ h₂).trans_lt hM
  have hp : 0 < twoBodyMomentum M m₁ m₂ := twoBodyMomentum_pos hM₀ (kallen_sq_sq_pos h₁ h₂ hM)
  have hc : 0 < twoBodyMomentum M m₁ m₂ / (16 * Real.pi ^ 2 * M) := by positivity
  rw [twoBodyRestMeasure_eq_smul_map hM] at hT ⊢
  replace hT := hT.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hc).ne')
  simp only [crossSection_def, norm_centreOfMassAmplitude hM₀.le, div_pow, integral_div]
  rw [integral_smul_measure, integral_map (f := fun q => ‖T q‖ ^ 2)
    (measurable_twoBodyRestMomenta_left M m₁ m₂).aemeasurable (hT.norm.pow 2),
    ENNReal.toReal_ofReal hc.le, invariantFlux_sq hM₀.ne', smul_eq_mul]
  field_simp
  ring

/-! ### Scattering in the S-wave -/

/-- A constant amplitude `a` is unitary for a finite phase-space measure exactly when
`2 Im a = Φ(X) |a|²`. -/
theorem isUnitaryOn_const_iff [IsFiniteMeasure Φ] (hs : s.Nonempty) (a : ℂ) :
    IsUnitaryOn Φ (fun _ _ => a) s ↔ 2 * a.im = Φ.real Set.univ * ‖a‖ ^ 2 := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨fun h => by simpa using h.two_mul_im_self hi, fun h =>
    ⟨fun _ _ => memLp_const a, fun _ _ _ _ => ?_⟩⟩
  rw [Complex.sub_conj, h, integral_const, Complex.mul_conj', Complex.real_smul]
  push_cast
  ring

/-- **Unitarity in the S-wave.** With the two-body states of total momentum `P` as the only
intermediate states, a constant amplitude is unitary exactly when it satisfies single-channel
partial-wave unitarity `|S| = 1` with phase-space factor `p / (8π √(P²))`. -/
theorem isUnitaryOn_twoBodyMeasure_const_iff (hP0 : 0 < P.timeComponent) (h₁ : 0 ≤ m₁)
    (h₂ : 0 ≤ m₂) (hP : m₁ + m₂ < √⟪P, P⟫ₘ)
    {s : Set (Lorentz.Vector 3 × Lorentz.Vector 3)} (hs : s.Nonempty) (a : ℂ) :
    IsUnitaryOn (twoBodyMeasure P m₁ m₂) (elasticMatrixElement fun _ _ => a) s ↔
      ‖elasticSMatrix (twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ / (8 * Real.pi * √⟪P, P⟫ₘ)) a‖ = 1 := by
  have hM := (add_nonneg h₁ h₂).trans_lt hP
  have hp := twoBodyMomentum_pos hM (kallen_sq_sq_pos h₁ h₂ hP)
  rw [norm_elasticSMatrix_eq_one_iff_im_eq_mul_normSq (by positivity), Complex.normSq_eq_norm_sq]
  refine (isUnitaryOn_const_iff hs a).trans ?_
  rw [measureReal_twoBodyMeasure_univ hP0 hP, ← mul_right_inj' (two_ne_zero (α := ℝ)) (b := a.im)]
  congr! 1
  field_simp
  ring

/-- The S-wave amplitude `e^{iδ} sin δ / ρ` of a real phase shift `δ`, with `ρ = p / (8π √(P²))`, is
unitary with the two-body states of total momentum `P` as the only intermediate states. -/
theorem isUnitaryOn_twoBodyMeasure_phaseShiftAmplitude (hP0 : 0 < P.timeComponent) (h₁ : 0 ≤ m₁)
    (h₂ : 0 ≤ m₂) (hP : m₁ + m₂ < √⟪P, P⟫ₘ) (δ : ℝ)
    (s : Set (Lorentz.Vector 3 × Lorentz.Vector 3)) :
    IsUnitaryOn (twoBodyMeasure P m₁ m₂) (elasticMatrixElement fun _ _ => phaseShiftAmplitude
      (twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ / (8 * Real.pi * √⟪P, P⟫ₘ)) δ) s := by
  have hM := (add_nonneg h₁ h₂).trans_lt hP
  have hp := twoBodyMomentum_pos hM (kallen_sq_sq_pos h₁ h₂ hP)
  exact ((isUnitaryOn_twoBodyMeasure_const_iff hP0 h₁ h₂ hP Set.univ_nonempty _).2
    ((norm_elasticSMatrix_eq_one_iff_exists_real_phaseShiftAmplitude (by positivity) _).2
      ⟨δ, rfl⟩)).mono (Set.subset_univ s)

/-- The cross section of S-wave scattering with phase shift `δ` is `4π sin² δ / p²`. -/
theorem crossSection_twoBodyMeasure_phaseShiftAmplitude (hP0 : 0 < P.timeComponent) (h₁ : 0 ≤ m₁)
    (h₂ : 0 ≤ m₂) (hP : m₁ + m₂ < √⟪P, P⟫ₘ) (δ : ℝ) (i : Lorentz.Vector 3 × Lorentz.Vector 3) :
    crossSection (invariantFlux ⟪P, P⟫ₘ m₁ m₂) (twoBodyMeasure P m₁ m₂)
        (elasticMatrixElement (fun _ _ => phaseShiftAmplitude
          (twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ / (8 * Real.pi * √⟪P, P⟫ₘ)) δ) i) =
      4 * Real.pi * Real.sin δ ^ 2 / twoBodyMomentum √⟪P, P⟫ₘ m₁ m₂ ^ 2 := by
  have hM := (add_nonneg h₁ h₂).trans_lt hP
  have hp := twoBodyMomentum_pos hM (kallen_sq_sq_pos h₁ h₂ hP)
  have hflux := invariantFlux_sq hM.ne' m₁ m₂
  rw [Real.sq_sqrt (Real.sqrt_pos.1 hM).le] at hflux
  simp only [crossSection_def, elasticMatrixElement_const, integral_const, smul_eq_mul, hflux,
    measureReal_twoBodyMeasure_univ hP0 hP, phaseShiftAmplitude_def, norm_div, norm_mul,
    Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_sin, Complex.norm_real, one_mul, div_pow,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

end EpsilonEridani.QFT.Scattering.Amplitude

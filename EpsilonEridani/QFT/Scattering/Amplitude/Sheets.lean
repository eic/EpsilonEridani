/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Amplitude.KMatrix
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import EpsilonEridani.Mathematics.Analysis.Complex.SqrtExtensions
import EpsilonEridani.Mathematics.Analysis.Matrix.Analytic
import EpsilonEridani.Mathematics.Analysis.Matrix.DetOneSub
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.SchurComplementExtensions
import EpsilonEridani.QFT.Scattering.Amplitude.Analyticity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Meromorphic.Conj

/-!
# The sheets of a multichannel partial-wave amplitude

Fix a partial wave and finitely many two-body channels `n`, the channel `i` opening at the real
threshold `s₀ i` of the variable `s`. In the parametrisation of this file the amplitude depends on
`s` through the K-matrix `K(s)`, which has no branch point at a threshold, and through the
phase-space factors `kᵢ = √(s - s₀ i)`, called the channel momenta, each of which has two branches.
Choosing a branch in every channel gives one of the `2ⁿ` sheets of the amplitude. This file defines
the amplitude on each sheet and proves how the sheets are joined. The conventions below state for
which kinematics `kᵢ` is the momentum of the channel.

## Conventions

The physical-sheet momentum `channelMomentum s₀ s` is the square root of `s - s₀` with
`Im k > 0` for `s` off the cut `[s₀, ∞)`. On the cut it is the limit from the upper half-plane, the
non-negative root. A sheet is labelled by a sign for each channel (`SheetLabel`). The channel
momentum on the sheet `σ` is `σᵢ kᵢ`, and the physical sheet is the label `1`.

The phase-space factor of a channel is taken to be `kᵢ = √(s - s₀ i)`. A normalisation `ρᵢ = hᵢ kᵢ`
with `hᵢ > 0` constant is the same parametrisation for the K-matrix `√h K √h` and the amplitude
`√h T √h`. Up to such a constant, `kᵢ` is the centre-of-mass momentum of either particle in two
cases:

* two relativistic particles of equal mass `m`, with `s` the squared energy and `s₀ = 4 m²`, where
  `kᵢ` is twice the momentum;
* two non-relativistic particles of any masses, with `s` the energy.

For unequal masses `m₁` and `m₂` the relativistic momentum has the further factor
`√((s - (m₁ - m₂)²) / (4 s))`, which depends on `s` and has branch points of its own. The
normalisation `2 p / √s` of the phase-space factor by the energy also depends on `s`, even for equal
masses.

A weight `h(s)` that depends on `s`, with phase-space factors `hᵢ(s) kᵢ`, is absorbed into the
K-matrix in the same way (`mul_kMatrixAmplitude_mul`): for the amplitude `T` of `K` with the weight
and a choice of the roots `√hᵢ(s)`, `√h T √h` is the amplitude of this file for the K-matrix
`√h K √h`. The results of this file then apply to `√h T √h` as follows.

* The results on regularity and continuation allow any K-matrix as a function of `s`, and apply
  wherever `√h` is analytic. They also apply to `h T`, with the K-matrix `h K`, wherever `h` is
  analytic.
* Complex conjugation (`sheetAmplitude_conj`) applies where `√h(s*) = (√h(s))*`, for a K-matrix with
  `K(s*) = K(s)ᴴ`, and unitarity (`sMatrix_sheetAmplitude_one_mem_unitaryGroup`) at the real points
  where `√h` is real and `K` is Hermitian, since `√h K √h` then has the same property as `K`.
* The absence of poles on the physical sheet off the real axis
  (`analyticAt_sheetAmplitude_one_apply`) needs a condition on the imaginary part of the K-matrix
  that `√h K √h` need not satisfy when `K` does. It is proved for the phase-space factors `kᵢ` only,
  and does not cover the relativistic momenta of unequal masses or `2 p / √s`; its proof uses that
  the real part of `kᵢ` has the sign of `Im s`.

## Main definitions

* `channelMomentum s₀ s`: the physical-sheet momentum `√(s - s₀)` of a channel with threshold `s₀`.
* `SheetLabel n`: a sign for each channel.
* `sheetMomentumMatrix s₀ σ s`: the diagonal matrix of the momenta `σᵢ kᵢ(s)` on the sheet `σ`.
* `sheetAmplitude s₀ K σ s`: the amplitude `K (1 - i k K)⁻¹` on the sheet `σ`.
* `openChannelSign s₀ x`: the sheet label with `-1` in the channels open at the real point `x`.
* `continuedSheet s₀ σ x s`: the sheet reached at `s` on leaving the upper half-plane of the sheet
  `σ` through the real axis at `x`, namely `σ` for `0 ≤ Im s` and `σ * openChannelSign s₀ x` below.

## Main results

* `card_sheetLabel`: there are `2ⁿ` sheet labels, and `injOn_sheetAmplitude`: for an invertible
  K-matrix and away from the thresholds, the amplitudes on different sheets are different, among the
  sheets without a pole there.
* `sheetAmplitude_eq_mul_nonsing_inv`: the amplitude on the sheet `τ` in terms of the amplitude on
  the sheet `σ`, without the K-matrix, wherever `1 - i k_σ K` is invertible.
* `sMatrix_sheetAmplitude_one_mem_unitaryGroup`: for a Hermitian K-matrix, the S-matrix of the
  physical-sheet amplitude is unitary at every real point, also between thresholds.
* `meromorphicAt_sheetAmplitude_apply`: off the cuts the amplitude on each sheet is meromorphic
  wherever the K-matrix is, with no condition on `1 - i k K`.
* `analyticAt_sheetMomentumMatrix_continuedSheet_apply`: the entries of the momentum matrix on the
  sheet reached through the real axis at `x` are analytic off the real axis and across the interval
  between thresholds that contains `x`.
* `analyticAt_sheetAmplitude_continuedSheet_apply`: the amplitude on the sheet `σ` above the real
  axis and the amplitude on `σ * openChannelSign s₀ x` below it form one analytic function across
  the interval between thresholds that contains `x`, wherever the K-matrix is analytic and
  `1 - i k K` is invertible.
* `meromorphicAt_sheetAmplitude_continuedSheet_apply`: the amplitude on those sheets is meromorphic
  off the real axis and across that interval wherever the K-matrix is, with no condition on
  `1 - i k K`.
* `eventuallyEq_sheetAmplitude_mul_openChannelSign_apply`: every analytic continuation of the
  amplitude on the sheet `σ` along a path from the upper to the lower half-plane through that
  interval ends on the sheet `σ * openChannelSign s₀ x`, if the K-matrix is analytic and `1 - i k K`
  is invertible along the path. Continuation reverses the momenta of the open channels.
  `eventuallyEq_sheetAmplitude_continuedSheet_apply` is the statement for arbitrary endpoints.
* `sheetAmplitude_conj` and `meromorphicOrderAt_sheetAmplitude_conj_apply`: for `K(s*) = K(s)ᴴ` the
  amplitude on each sheet satisfies `T(s*) = T(s)ᴴ`, so its poles off the cuts come in complex
  conjugate pairs on the same sheet.
* `analyticAt_sheetAmplitude_one_apply`: the amplitude on the physical sheet has no pole at a point
  `s` off the real axis where `K` is analytic and its imaginary part, as a quadratic form, is zero
  or has the sign of `Im s`. `analyticAt_sheetAmplitude_one_poleKMatrix_apply` is the case of a
  K-matrix with a Hermitian background and any finite number of bare poles.

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
  Cambridge University Press (1966).
* R. H. Dalitz and S. F. Tuan, "The phenomenological description of K-nucleon reaction processes",
  *Ann. Phys.* 10 (1960) 307.
* S. U. Chung, J. Brose, R. Hackmann, E. Klempt, S. Spanier and C. Strassburger, "Partial wave
  analysis in K-matrix formalism", *Ann. Phys. (Leipzig)* 4 (1995) 404.
-/

public section

namespace EpsilonEridani.QFT.Scattering.Amplitude

open Complex ComplexConjugate Filter Matrix Topology

/-! ### The momentum of a channel on the physical sheet -/

/-- The physical-sheet momentum `k = √(s - s₀)` of a channel with threshold `s₀`: the branch with
`Im k > 0` off the cut `[s₀, ∞)` (`channelMomentum_im_pos_iff`), and on the cut its limit from the
upper half-plane (`continuousWithinAt_channelMomentum`), the non-negative root
(`channelMomentum_ofReal_of_le`). Up to a positive constant
this is the relativistic centre-of-mass momentum for two particles of equal mass, with `s` the
squared energy, and not for unequal masses. -/
noncomputable def channelMomentum (s₀ : ℝ) (s : ℂ) : ℂ :=
  if 0 ≤ s.im then sqrt (s - s₀) else -sqrt (s - s₀)

variable {s₀ x : ℝ} {s : ℂ}

theorem channelMomentum_of_im_nonneg (s₀ : ℝ) (hs : 0 ≤ s.im) :
    channelMomentum s₀ s = sqrt (s - s₀) :=
  ite_eq_left hs

theorem channelMomentum_of_im_neg (s₀ : ℝ) (hs : s.im < 0) :
    channelMomentum s₀ s = -sqrt (s - s₀) :=
  ite_eq_right hs.not_ge

@[simp]
theorem channelMomentum_sq (s₀ : ℝ) (s : ℂ) : channelMomentum s₀ s ^ 2 = s - s₀ := by
  rcases le_or_gt 0 s.im with hs | hs
  · rw [channelMomentum_of_im_nonneg s₀ hs, sq_sqrt]
  · rw [channelMomentum_of_im_neg s₀ hs, neg_sq, sq_sqrt]

/-- The channel momentum vanishes only at the threshold. -/
@[simp]
theorem channelMomentum_eq_zero_iff : channelMomentum s₀ s = 0 ↔ s = s₀ := by
  rw [← sq_eq_zero_iff, channelMomentum_sq, sub_eq_zero]

/-- At a real point at or above the threshold the channel momentum is the non-negative root. -/
theorem channelMomentum_ofReal_of_le (hx : s₀ ≤ x) : channelMomentum s₀ x = √(x - s₀) := by
  rw [channelMomentum_of_im_nonneg s₀ (by simp), ← ofReal_sub,
    sqrt_ofReal_of_nonneg (sub_nonneg.2 hx)]

/-- At a real point at or below the threshold the channel momentum is `i` times the non-negative
root `√(s₀ - x)`. -/
theorem channelMomentum_ofReal_of_ge (hx : x ≤ s₀) : channelMomentum s₀ x = √(s₀ - x) * I := by
  rw [channelMomentum_of_im_nonneg s₀ (by simp), ← ofReal_sub,
    sqrt_ofReal_of_nonpos (sub_nonpos.2 hx), neg_sub]

/-- Off the cut `[s₀, ∞)` the physical-sheet momentum is `i √(s₀ - s)`, for the principal root. -/
theorem channelMomentum_eq_I_mul_sqrt (hs : (s₀ : ℂ) - s ∈ slitPlane) :
    channelMomentum s₀ s = I * sqrt (s₀ - s) := by
  have hI (z : ℂ) : I * (I * z) = -z := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [mem_slitPlane_iff] at hs
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, ne_eq, neg_eq_zero] at hs
  rw [← neg_sub s, sqrt_neg]
  simp only [sub_im, ofReal_im, sub_zero, sub_re, ofReal_re]
  rcases lt_trichotomy s.im 0 with h | h | h
  · rw [channelMomentum_of_im_neg s₀ h, ite_eq_right (by grind), hI]
  · rw [channelMomentum_of_im_nonneg s₀ h.ge, ite_eq_left (by grind), neg_mul, mul_neg, hI, neg_neg]
  · rw [channelMomentum_of_im_nonneg s₀ h.le, ite_eq_left (.inl h), neg_mul, mul_neg, hI, neg_neg]

/-- **The physical sheet.** The channel momentum has positive imaginary part exactly off the cut
`[s₀, ∞)`. -/
theorem channelMomentum_im_pos_iff :
    0 < (channelMomentum s₀ s).im ↔ (s₀ : ℂ) - s ∈ slitPlane := by
  by_cases hs : (s₀ : ℂ) - s ∈ slitPlane
  · simp [channelMomentum_eq_I_mul_sqrt hs, sqrt_re_pos_iff, hs]
  · -- On the cut the momentum is real.
    have h := hs
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = s := ⟨s.re, Complex.ext rfl (by simpa [eq_comm] using h.2)⟩
    rw [channelMomentum_ofReal_of_le (by simpa using h.1)]
    simpa using hs

/-- In the open upper half-plane the physical-sheet momentum has positive real part. -/
theorem channelMomentum_re_pos (s₀ : ℝ) (hs : 0 < s.im) : 0 < (channelMomentum s₀ s).re := by
  rw [channelMomentum_of_im_nonneg s₀ hs.le, sqrt_re_pos_iff, mem_slitPlane_iff]
  exact .inr (by simpa using hs.ne')

/-- In the open lower half-plane the physical-sheet momentum has negative real part. -/
theorem channelMomentum_re_neg (s₀ : ℝ) (hs : s.im < 0) : (channelMomentum s₀ s).re < 0 := by
  rw [channelMomentum_of_im_neg s₀ hs, neg_re, neg_lt_zero, sqrt_re_pos_iff, mem_slitPlane_iff]
  exact .inr (by simpa using hs.ne)

/-- Off the cut `[s₀, ∞)`, `k(s*) = -k(s)*` on the physical sheet. -/
theorem channelMomentum_conj (hs : (s₀ : ℂ) - s ∈ slitPlane) :
    channelMomentum s₀ (conj s) = -conj (channelMomentum s₀ s) := by
  have hs' : (s₀ : ℂ) - conj s = conj (s₀ - s) := by simp
  have hmem : conj ((s₀ : ℂ) - s) ∈ slitPlane := conj_mem_slitPlane.2 hs
  rw [channelMomentum_eq_I_mul_sqrt hs, channelMomentum_eq_I_mul_sqrt (hs' ▸ hmem),
    hs', sqrt_conj (mem_slitPlane_iff_arg.1 hs).1, map_mul, conj_I, neg_mul, neg_neg]

/-- The physical-sheet momentum is analytic off the cut `[s₀, ∞)`. -/
theorem analyticAt_channelMomentum (hs : (s₀ : ℂ) - s ∈ slitPlane) :
    AnalyticAt ℂ (channelMomentum s₀) s := by
  refine (analyticAt_const.mul
    ((analyticAt_sqrt hs).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl)).congr
    (f := fun z ↦ I * sqrt (s₀ - z)) ?_
  filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_mem
    (isOpen_slitPlane.mem_nhds hs)] with z hz using (channelMomentum_eq_I_mul_sqrt hz).symm

/-- The physical-sheet momentum is continuous on the closed upper half-plane, the threshold and the
cut included: on the cut it is the limit from the upper half-plane. -/
theorem continuousWithinAt_channelMomentum (s₀ : ℝ) (hs : 0 ≤ s.im) :
    ContinuousWithinAt (channelMomentum s₀) {z | 0 ≤ z.im} s := by
  by_cases h : (s₀ : ℂ) - s ∈ slitPlane
  · exact (analyticAt_channelMomentum h).continuousAt.continuousWithinAt
  · -- On the cut `s - s₀` is a non-negative real number, where the principal root is continuous.
    rw [mem_slitPlane_iff, not_or, not_lt] at h
    have hre : 0 ≤ (s - s₀).re := by simpa using h.1
    have hsqrt : ContinuousAt (fun z ↦ sqrt (z - s₀)) s :=
      (continuousAt_sqrt (.inl hre)).comp_of_eq (f := fun z ↦ z - (s₀ : ℂ))
        (continuous_id.sub continuous_const).continuousAt rfl
    exact hsqrt.continuousWithinAt.congr (fun z hz ↦ channelMomentum_of_im_nonneg s₀ hz)
      (channelMomentum_of_im_nonneg s₀ hs)

/-! ### Sheet labels -/

/-- The label of a sheet of an amplitude with the channels `n`: a sign for each channel momentum.
The physical sheet is `1`, and the product of labels multiplies the signs channel by channel. -/
abbrev SheetLabel (n : Type*) := n → ℤˣ

variable {n : Type*}

/-- There are `2ⁿ` sheet labels for `n` two-body channels. `injOn_sheetAmplitude` gives conditions
under which the amplitudes on the labelled sheets differ. -/
theorem card_sheetLabel [Fintype n] [DecidableEq n] :
    Fintype.card (SheetLabel n) = 2 ^ Fintype.card n := by
  simp

/-- The sheet label with the sign `-1` in the channels open at the real point `x`, those with
threshold below `x`, and `1` in the closed channels. -/
noncomputable def openChannelSign (s₀ : n → ℝ) (x : ℝ) : SheetLabel n :=
  fun i ↦ if s₀ i < x then -1 else 1

theorem openChannelSign_apply (s₀ : n → ℝ) (x : ℝ) (i : n) :
    openChannelSign s₀ x i = if s₀ i < x then -1 else 1 :=
  (rfl)

/-- Below every threshold no momentum changes sign. -/
theorem openChannelSign_eq_one {s₀ : n → ℝ} {x : ℝ} (hx : ∀ i, x ≤ s₀ i) :
    openChannelSign s₀ x = 1 :=
  funext fun i ↦ by simp [openChannelSign_apply, (hx i).not_gt]

/-- The sign flip on crossing the real axis at `x` is an involution, so that crossing twice through
the same interval between thresholds returns to the same sheet
(`eventuallyEq_sheetAmplitude_mul_openChannelSign_apply` and
`eventuallyEq_sheetAmplitude_mul_openChannelSign_apply_of_im_neg`). -/
@[simp]
theorem openChannelSign_mul_self (s₀ : n → ℝ) (x : ℝ) :
    openChannelSign s₀ x * openChannelSign s₀ x = 1 :=
  funext fun _ ↦ Int.units_mul_self _

/-- The sheet reached at the point `s` on leaving the upper half-plane of the sheet `σ` through the
real axis at `x`: it is `σ` for `0 ≤ Im s`, and `σ * openChannelSign s₀ x` for `Im s < 0`. -/
noncomputable def continuedSheet (s₀ : n → ℝ) (σ : SheetLabel n) (x : ℝ) (s : ℂ) : SheetLabel n :=
  if 0 ≤ s.im then σ else σ * openChannelSign s₀ x

theorem continuedSheet_of_im_nonneg (s₀ : n → ℝ) (σ : SheetLabel n) (x : ℝ) (hs : 0 ≤ s.im) :
    continuedSheet s₀ σ x s = σ :=
  ite_eq_left hs

theorem continuedSheet_of_im_neg (s₀ : n → ℝ) (σ : SheetLabel n) (x : ℝ) (hs : s.im < 0) :
    continuedSheet s₀ σ x s = σ * openChannelSign s₀ x :=
  ite_eq_right hs.not_ge

/-! ### The amplitude on a sheet -/

variable [DecidableEq n]

/-- The diagonal matrix of the channel momenta `σᵢ kᵢ(s)` on the sheet `σ`, for the thresholds
`s₀`. -/
noncomputable def sheetMomentumMatrix (s₀ : n → ℝ) (σ : SheetLabel n) (s : ℂ) : Matrix n n ℂ :=
  diagonal fun i ↦ ((σ i : ℤ) : ℂ) * channelMomentum (s₀ i) s

theorem sheetMomentumMatrix_def (s₀ : n → ℝ) (σ : SheetLabel n) (s : ℂ) :
    sheetMomentumMatrix s₀ σ s = diagonal fun i ↦ ((σ i : ℤ) : ℂ) * channelMomentum (s₀ i) s :=
  (rfl)

theorem sheetMomentumMatrix_apply (s₀ : n → ℝ) (σ : SheetLabel n) (s : ℂ) (i j : n) :
    sheetMomentumMatrix s₀ σ s i j =
      if i = j then ((σ i : ℤ) : ℂ) * channelMomentum (s₀ i) s else 0 := by
  rw [sheetMomentumMatrix_def, diagonal_apply]

@[simp]
theorem sheetMomentumMatrix_apply_self (s₀ : n → ℝ) (σ : SheetLabel n) (s : ℂ) (i : n) :
    sheetMomentumMatrix s₀ σ s i i = ((σ i : ℤ) : ℂ) * channelMomentum (s₀ i) s := by
  rw [sheetMomentumMatrix_apply, ite_eq_left rfl]

@[simp]
theorem sheetMomentumMatrix_apply_of_ne (s₀ : n → ℝ) (σ : SheetLabel n) (s : ℂ) {i j : n}
    (h : i ≠ j) : sheetMomentumMatrix s₀ σ s i j = 0 := by
  rw [sheetMomentumMatrix_apply, ite_eq_right h]

/-- On the physical sheet, at a real point where every channel is open, the momentum matrix is the
phase-space matrix of the real momenta `√(x - s₀ i)`. -/
theorem sheetMomentumMatrix_one_ofReal {s₀ : n → ℝ} (hx : ∀ i, s₀ i ≤ x) :
    sheetMomentumMatrix s₀ 1 x = phaseSpaceMatrix fun i ↦ √(x - s₀ i) := by
  simp [sheetMomentumMatrix_def, phaseSpaceMatrix_def, channelMomentum_ofReal_of_le (hx _)]

/-- On the physical sheet, at any real point `x`, the momentum matrix satisfies `k + kᴴ = 2 ρ` for
the phase-space factors `ρᵢ = √(x - s₀ i)`, which are zero in the closed channels, where `kᵢ` is
imaginary. -/
theorem sheetMomentumMatrix_one_ofReal_add_conjTranspose (s₀ : n → ℝ) (x : ℝ) :
    sheetMomentumMatrix s₀ 1 x + (sheetMomentumMatrix s₀ 1 x)ᴴ =
      (2 : ℂ) • phaseSpaceMatrix fun i ↦ √(x - s₀ i) := by
  rw [sheetMomentumMatrix_def, phaseSpaceMatrix_def, diagonal_conjTranspose, diagonal_add,
    ← diagonal_smul]
  congr 1
  funext i
  rcases le_total (s₀ i) x with h | h
  · simp [channelMomentum_ofReal_of_le h, two_mul]
  · simp [channelMomentum_ofReal_of_ge h, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)]

/-- Away from the thresholds, different sheets have different momentum matrices. -/
theorem sheetMomentumMatrix_injective {s₀ : n → ℝ} (hs : ∀ i, s ≠ s₀ i) :
    Function.Injective fun σ ↦ sheetMomentumMatrix s₀ σ s := by
  intro σ τ h
  funext i
  have hi := congrFun (diagonal_injective h) i
  have hk : channelMomentum (s₀ i) s ≠ 0 := channelMomentum_eq_zero_iff.not.2 (hs i)
  exact Units.ext (Int.cast_injective (mul_right_cancel₀ hk hi))

/-- Off the cuts, the momentum matrix of a sheet satisfies `k(s*) = -k(s)ᴴ`. -/
theorem sheetMomentumMatrix_conj {s₀ : n → ℝ} (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (σ : SheetLabel n) :
    sheetMomentumMatrix s₀ σ (conj s) = -(sheetMomentumMatrix s₀ σ s)ᴴ := by
  rw [sheetMomentumMatrix_def, sheetMomentumMatrix_def, diagonal_conjTranspose, diagonal_neg]
  congr 1
  funext i
  simp [channelMomentum_conj (hs i)]

variable [Fintype n]

/-- The partial-wave amplitude `K (1 - i k K)⁻¹` on the sheet `σ`, for the thresholds `s₀` and the
K-matrix `K` as a function of `s`. Here `k` is the diagonal matrix of the channel momenta
`σᵢ kᵢ(s)`. -/
noncomputable def sheetAmplitude (s₀ : n → ℝ) (K : ℂ → Matrix n n ℂ) (σ : SheetLabel n) (s : ℂ) :
    Matrix n n ℂ :=
  kMatrixAmplitude (sheetMomentumMatrix s₀ σ s) (K s)

variable {s₀ : n → ℝ} {K : ℂ → Matrix n n ℂ} {σ : SheetLabel n}

theorem sheetAmplitude_def (s₀ : n → ℝ) (K : ℂ → Matrix n n ℂ) (σ : SheetLabel n) (s : ℂ) :
    sheetAmplitude s₀ K σ s = kMatrixAmplitude (sheetMomentumMatrix s₀ σ s) (K s) :=
  (rfl)

/-- **Unitarity at real energies.** At every real point `x`, the physical-sheet amplitude of a
Hermitian K-matrix has a unitary S-matrix for the phase-space factors `√(x - s₀ i)`. These are zero
in the closed channels, where the S-matrix is the identity, so for `x` between thresholds this is
the unitarity of the S-matrix of the open channels. At a point where `1 - i k K` is singular the
amplitude is zero by the convention for the inverse, and the S-matrix is `1`. -/
theorem sMatrix_sheetAmplitude_one_mem_unitaryGroup (hK : (K x).IsHermitian) :
    sMatrix (fun i ↦ √(x - s₀ i)) (sheetAmplitude s₀ K 1 x) ∈ unitaryGroup n ℂ := by
  refine sMatrix_mem_unitaryGroup_of_sub_conjTranspose_eq (fun i ↦ Real.sqrt_nonneg _) ?_
  rw [sheetAmplitude_def, kMatrixAmplitude_sub_conjTranspose _ hK,
    sheetMomentumMatrix_one_ofReal_add_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm I]

/-- **The amplitude on one sheet from another.** Wherever `1 - i k_σ K` is invertible, the amplitude
on the sheet `τ` is `T (1 + i (k_σ - k_τ) T)⁻¹` for the amplitude `T` on the sheet `σ`, with the
difference of the channel momenta of the two sheets. In the channels where `σ` and `τ` agree the
difference is zero, and where they differ it is twice the momentum on `σ`. -/
theorem sheetAmplitude_eq_mul_nonsing_inv (τ : SheetLabel n)
    (hdet : IsUnit (1 - I • (sheetMomentumMatrix s₀ σ s * K s)).det) :
    sheetAmplitude s₀ K τ s = sheetAmplitude s₀ K σ s *
      (1 + I • ((sheetMomentumMatrix s₀ σ s - sheetMomentumMatrix s₀ τ s) *
        sheetAmplitude s₀ K σ s))⁻¹ :=
  kMatrixAmplitude_eq_mul_nonsing_inv hdet _

/-- **The sheets are distinct.** At a point other than a threshold where the K-matrix is invertible,
the amplitudes on different sheets are different, among the sheets without a pole there. -/
theorem injOn_sheetAmplitude (hs : ∀ i, s ≠ s₀ i) (hK : IsUnit (K s).det) :
    Set.InjOn (fun σ ↦ sheetAmplitude s₀ K σ s)
      {σ | IsUnit (1 - I • (sheetMomentumMatrix s₀ σ s * K s)).det} := by
  intro σ hσ τ hτ h
  have hinv := congrArg (·⁻¹) h
  simp only [sheetAmplitude_def, inv_kMatrixAmplitude hK hσ, inv_kMatrixAmplitude hK hτ,
    sub_right_inj] at hinv
  exact sheetMomentumMatrix_injective hs (smul_right_injective _ I_ne_zero hinv)

/-! ### Analytic continuation between sheets -/

omit [Fintype n] in
/-- On every sheet the entries of the momentum matrix are analytic off the cuts. -/
theorem analyticAt_sheetMomentumMatrix_apply (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (σ : SheetLabel n) (i j : n) : AnalyticAt ℂ (fun z ↦ sheetMomentumMatrix s₀ σ z i j) s := by
  simp only [sheetMomentumMatrix_def]
  exact AnalyticAt.matrix_diagonal_apply
    (fun i ↦ analyticAt_const.mul (analyticAt_channelMomentum (hs i))) i j

/-- On every sheet the amplitude is analytic off the cuts, wherever the K-matrix is analytic and
`1 - i k K` is invertible. -/
theorem analyticAt_sheetAmplitude_apply (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (hdet : IsUnit (1 - I • (sheetMomentumMatrix s₀ σ s * K s)).det) (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ K σ z i j) s :=
  analyticAt_kMatrixAmplitude_apply (analyticAt_sheetMomentumMatrix_apply hs σ) hK hdet i j

/-- On every sheet the amplitude is meromorphic off the cuts, wherever the K-matrix is meromorphic.
The matrix `1 - i k K` may be singular at `s`, as it is at a pole of the amplitude where the
K-matrix is analytic. -/
theorem meromorphicAt_sheetAmplitude_apply (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (hK : ∀ i j, MeromorphicAt (fun z ↦ K z i j) s) (σ : SheetLabel n) (i j : n) :
    MeromorphicAt (fun z ↦ sheetAmplitude s₀ K σ z i j) s :=
  meromorphicAt_kMatrixAmplitude_apply
    (fun k l ↦ (analyticAt_sheetMomentumMatrix_apply hs σ k l).meromorphicAt) hK i j

omit [DecidableEq n] [Fintype n] in
/-- The momentum on the sheet reached through the real axis at `x`: in an open channel it is the
principal root `√(s - s₀)`, which has no cut at `x`, and a closed channel keeps its momentum. -/
private theorem continuedSheet_mul_channelMomentum (σ : SheetLabel n) (x : ℝ) (s : ℂ) (i : n) :
    ((continuedSheet s₀ σ x s i : ℤ) : ℂ) * channelMomentum (s₀ i) s =
      ((σ i : ℤ) : ℂ) * if s₀ i < x then sqrt (s - s₀ i) else channelMomentum (s₀ i) s := by
  rcases le_or_gt 0 s.im with hs | hs
  · rw [continuedSheet_of_im_nonneg s₀ σ x hs, channelMomentum_of_im_nonneg _ hs, ite_self]
  · rw [continuedSheet_of_im_neg s₀ σ x hs, Pi.mul_apply, openChannelSign_apply]
    split_ifs <;> simp [channelMomentum_of_im_neg _ hs]

omit [Fintype n] in
/-- The entries of the momentum matrix on the sheet reached through the real axis at `x` are
analytic off the real axis and across the interval between thresholds that contains `x`: in an
open channel the momentum is the principal root `√(s - s₀)`, which has no cut at `x`, and a closed
channel keeps its momentum. -/
theorem analyticAt_sheetMomentumMatrix_continuedSheet_apply
    (hs : s.im ≠ 0 ∨ ∀ i, s₀ i ≠ s.re ∧ (s₀ i < x ↔ s₀ i < s.re))
    (σ : SheetLabel n) (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetMomentumMatrix s₀ (continuedSheet s₀ σ x z) z i j) s := by
  simp only [sheetMomentumMatrix_def, continuedSheet_mul_channelMomentum]
  refine AnalyticAt.matrix_diagonal_apply (fun k ↦ analyticAt_const.mul ?_) i j
  by_cases hk : s₀ k < x
  · simp only [hk, ite_true]
    have hmem : s - s₀ k ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      exact hs.symm.imp (fun h ↦ by simpa using (h k).2.1 hk) fun h ↦ by simpa using h
    exact (analyticAt_sqrt hmem).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  · simp only [hk, ite_false]
    refine analyticAt_channelMomentum ?_
    rw [mem_slitPlane_iff]
    refine hs.symm.imp (fun h ↦ ?_) fun h ↦ by simpa using h
    simpa using ((h k).1.lt_or_gt.resolve_left ((h k).2.not.1 hk))

/-- **Continuation across the real axis.** The amplitude on the sheet `σ` in the closed upper
half-plane, and on the sheet `σ * openChannelSign s₀ x` in the open lower half-plane, is a single
analytic function off the real axis and across the interval between thresholds that contains `x`,
wherever the K-matrix is analytic and `1 - i k K` is invertible. -/
theorem analyticAt_sheetAmplitude_continuedSheet_apply
    (hs : s.im ≠ 0 ∨ ∀ i, s₀ i ≠ s.re ∧ (s₀ i < x ↔ s₀ i < s.re))
    (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (hdet : IsUnit (1 - I • (sheetMomentumMatrix s₀ (continuedSheet s₀ σ x s) s * K s)).det)
    (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ K (continuedSheet s₀ σ x z) z i j) s :=
  analyticAt_kMatrixAmplitude_apply
    (D := fun z ↦ sheetMomentumMatrix s₀ (continuedSheet s₀ σ x z) z)
    (fun k l ↦ analyticAt_sheetMomentumMatrix_continuedSheet_apply hs σ k l) hK hdet i j

/-- The amplitude on the sheet `σ` in the closed upper half-plane, and on the sheet
`σ * openChannelSign s₀ x` in the open lower half-plane, is meromorphic off the real axis and across
the interval between thresholds that contains `x`, wherever the K-matrix is meromorphic. The
matrix `1 - i k K` may be singular at `s`, as it is at a pole of the amplitude where the K-matrix
is analytic. -/
theorem meromorphicAt_sheetAmplitude_continuedSheet_apply
    (hs : s.im ≠ 0 ∨ ∀ i, s₀ i ≠ s.re ∧ (s₀ i < x ↔ s₀ i < s.re))
    (hK : ∀ i j, MeromorphicAt (fun z ↦ K z i j) s) (i j : n) :
    MeromorphicAt (fun z ↦ sheetAmplitude s₀ K (continuedSheet s₀ σ x z) z i j) s :=
  meromorphicAt_kMatrixAmplitude_apply
    (D := fun z ↦ sheetMomentumMatrix s₀ (continuedSheet s₀ σ x z) z)
    (fun k l ↦ (analyticAt_sheetMomentumMatrix_continuedSheet_apply hs σ k l).meromorphicAt) hK i j

/-- **Continuation through an interval between thresholds.** Let `γ` be a path that meets the real
axis only in the interval between thresholds that contains `x`. Every analytic continuation along
`γ` that starts with the amplitude on the sheet `continuedSheet s₀ σ x` ends with it: it is the
amplitude on `σ` in the upper half-plane and on `σ * openChannelSign s₀ x` in the lower half-plane.
The endpoints are arbitrary points of the path. The K-matrix is assumed analytic along `γ`, with
`1 - i k K` invertible there. -/
theorem eventuallyEq_sheetAmplitude_continuedSheet_apply {X : Type*} [TopologicalSpace X]
    {t : Set X} {γ : X → ℂ} {f : X → ℂ → ℂ} {i j : n}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ t) (ht : IsPreconnected t)
    (hγ : ∀ u ∈ t, (γ u).im ≠ 0 ∨ ∀ i, s₀ i ≠ (γ u).re ∧ (s₀ i < x ↔ s₀ i < (γ u).re))
    (hK : ∀ u ∈ t, ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) (γ u))
    (hdet : ∀ u ∈ t, IsUnit
      (1 - I • (sheetMomentumMatrix s₀ (continuedSheet s₀ σ x (γ u)) (γ u) * K (γ u))).det)
    {a b : X} (ha : a ∈ t) (hb : b ∈ t)
    (hfa : f a =ᶠ[𝓝 (γ a)] fun z ↦ sheetAmplitude s₀ K (continuedSheet s₀ σ x z) z i j) :
    f b =ᶠ[𝓝 (γ b)] fun z ↦ sheetAmplitude s₀ K (continuedSheet s₀ σ x z) z i j :=
  hf.eventuallyEq (TauCeti.IsAnalyticContinuationAlong.const hf.continuousOn fun u hu ↦
    analyticAt_sheetAmplitude_continuedSheet_apply (hγ u hu) (hK u hu) (hdet u hu) i j) ht ha hb hfa

omit [DecidableEq n] [Fintype n] in
private theorem eventually_continuedSheet_eq_of_im_pos (σ : SheetLabel n) (x : ℝ) (hs : 0 < s.im) :
    ∀ᶠ z in 𝓝 s, continuedSheet s₀ σ x z = σ := by
  filter_upwards [continuous_im.continuousAt.eventually_const_lt hs] with z hz using
    continuedSheet_of_im_nonneg s₀ σ x hz.le

omit [DecidableEq n] [Fintype n] in
private theorem eventually_continuedSheet_eq_of_im_neg (σ : SheetLabel n) (x : ℝ) (hs : s.im < 0) :
    ∀ᶠ z in 𝓝 s, continuedSheet s₀ σ x z = σ * openChannelSign s₀ x := by
  filter_upwards [continuous_im.continuousAt.eventually_lt_const hs] with z hz using
    continuedSheet_of_im_neg s₀ σ x hz

/-- **The sheet adjacent to an interval between thresholds.** Let `γ` be a path that starts in the
upper half-plane, ends in the lower half-plane and meets the real axis only in the interval between
thresholds that contains `x`. Every analytic continuation along `γ` of the amplitude on the sheet
`σ` ends with the amplitude on the sheet `σ * openChannelSign s₀ x`: the momenta of the channels
open at `x` have changed sign and those of the closed channels have not. The K-matrix is assumed
analytic along `γ`, with `1 - i k K` invertible there. -/
theorem eventuallyEq_sheetAmplitude_mul_openChannelSign_apply {X : Type*} [TopologicalSpace X]
    {t : Set X} {γ : X → ℂ} {f : X → ℂ → ℂ} {i j : n}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ t) (ht : IsPreconnected t)
    (hγ : ∀ u ∈ t, (γ u).im ≠ 0 ∨ ∀ i, s₀ i ≠ (γ u).re ∧ (s₀ i < x ↔ s₀ i < (γ u).re))
    (hK : ∀ u ∈ t, ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) (γ u))
    (hdet : ∀ u ∈ t, IsUnit
      (1 - I • (sheetMomentumMatrix s₀ (continuedSheet s₀ σ x (γ u)) (γ u) * K (γ u))).det)
    {a b : X} (ha : a ∈ t) (hb : b ∈ t) (hγa : 0 < (γ a).im) (hγb : (γ b).im < 0)
    (hfa : f a =ᶠ[𝓝 (γ a)] fun z ↦ sheetAmplitude s₀ K σ z i j) :
    f b =ᶠ[𝓝 (γ b)] fun z ↦ sheetAmplitude s₀ K (σ * openChannelSign s₀ x) z i j := by
  refine (eventuallyEq_sheetAmplitude_continuedSheet_apply (i := i) (j := j) hf ht hγ hK hdet
    ha hb (hfa.trans ?_)).trans ?_
  · filter_upwards [eventually_continuedSheet_eq_of_im_pos σ x hγa] with z hz using by rw [hz]
  · filter_upwards [eventually_continuedSheet_eq_of_im_neg σ x hγb] with z hz using by rw [hz]

/-- The sheet adjacent to an interval between thresholds, for a path from the lower to the upper
half-plane. Continuation of the amplitude on the sheet `σ` ends on the sheet
`σ * openChannelSign s₀ x`, as in the opposite direction
(`eventuallyEq_sheetAmplitude_mul_openChannelSign_apply`). -/
theorem eventuallyEq_sheetAmplitude_mul_openChannelSign_apply_of_im_neg {X : Type*}
    [TopologicalSpace X] {t : Set X} {γ : X → ℂ} {f : X → ℂ → ℂ} {i j : n}
    (hf : TauCeti.IsAnalyticContinuationAlong f γ t) (ht : IsPreconnected t)
    (hγ : ∀ u ∈ t, (γ u).im ≠ 0 ∨ ∀ i, s₀ i ≠ (γ u).re ∧ (s₀ i < x ↔ s₀ i < (γ u).re))
    (hK : ∀ u ∈ t, ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) (γ u))
    (hdet : ∀ u ∈ t, IsUnit (1 - I • (sheetMomentumMatrix s₀
      (continuedSheet s₀ (σ * openChannelSign s₀ x) x (γ u)) (γ u) * K (γ u))).det)
    {a b : X} (ha : a ∈ t) (hb : b ∈ t) (hγa : (γ a).im < 0) (hγb : 0 < (γ b).im)
    (hfa : f a =ᶠ[𝓝 (γ a)] fun z ↦ sheetAmplitude s₀ K σ z i j) :
    f b =ᶠ[𝓝 (γ b)] fun z ↦ sheetAmplitude s₀ K (σ * openChannelSign s₀ x) z i j := by
  refine (eventuallyEq_sheetAmplitude_continuedSheet_apply (i := i) (j := j) hf ht hγ hK hdet
    ha hb (hfa.trans ?_)).trans ?_
  · filter_upwards [eventually_continuedSheet_eq_of_im_neg (σ * openChannelSign s₀ x) x hγa]
      with z hz
    rw [hz, mul_assoc, openChannelSign_mul_self, mul_one]
  · filter_upwards [eventually_continuedSheet_eq_of_im_pos (σ * openChannelSign s₀ x) x hγb]
      with z hz
    rw [hz]

/-! ### Complex conjugation, and the poles on each sheet -/

/-- Off the cuts, `1 - i k K` at `s*` has the complex conjugate determinant of `1 - i k K` at `s`,
on every sheet, if `K(s*) = K(s)ᴴ`. -/
theorem det_one_sub_I_smul_sheetMomentumMatrix_mul_conj (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (hK : K (conj s) = (K s)ᴴ) (σ : SheetLabel n) :
    (1 - I • (sheetMomentumMatrix s₀ σ (conj s) * K (conj s))).det =
      conj (1 - I • (sheetMomentumMatrix s₀ σ s * K s)).det := by
  have hsmul : I • (-(sheetMomentumMatrix s₀ σ s)ᴴ * (K s)ᴴ) =
      (I • sheetMomentumMatrix s₀ σ s)ᴴ * (K s)ᴴ := by
    simp [conjTranspose_smul]
  rw [sheetMomentumMatrix_conj hs, hK, hsmul, det_one_sub_conjTranspose_mul_conjTranspose,
    Matrix.smul_mul, star_def]

/-- **Hermitian analyticity on every sheet.** Off the cuts the amplitude on each sheet satisfies
`T(s*) = T(s)ᴴ`, if `K(s*) = K(s)ᴴ`. -/
theorem sheetAmplitude_conj (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane) (hK : K (conj s) = (K s)ᴴ)
    (σ : SheetLabel n) :
    sheetAmplitude s₀ K σ (conj s) = (sheetAmplitude s₀ K σ s)ᴴ := by
  rw [sheetAmplitude_def, sheetAmplitude_def, sheetMomentumMatrix_conj hs, hK,
    conjTranspose_kMatrixAmplitude]

/-- **Poles come in complex conjugate pairs.** If `K(z*) = K(z)ᴴ` for `z ≠ s` near `s`, then off the
cuts the order of the entry `T i j` at `s*` is the order of `T j i` at `s`, on the same sheet. A
pole of the amplitude at `s` is accompanied by one of the same order at `s*`. -/
theorem meromorphicOrderAt_sheetAmplitude_conj_apply (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (hK : ∀ᶠ z in 𝓝[≠] s, K (conj z) = (K z)ᴴ) (σ : SheetLabel n) (i j : n) :
    meromorphicOrderAt (fun z ↦ sheetAmplitude s₀ K σ z i j) (conj s) =
      meromorphicOrderAt (fun z ↦ sheetAmplitude s₀ K σ z j i) s := by
  rw [← TauCeti.meromorphicOrderAt_conj_conj]
  have hcut : ∀ᶠ z in 𝓝 s, ∀ i, (s₀ i : ℂ) - z ∈ slitPlane := eventually_all.2 fun i ↦
    (continuous_const.sub continuous_id).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds (hs i))
  refine meromorphicOrderAt_congr ?_
  filter_upwards [hK, eventually_nhdsWithin_of_eventually_nhds hcut] with z hKz hz
  rw [Function.comp_apply, Function.comp_apply, sheetAmplitude_conj hz hKz, conjTranspose_apply,
    star_def, Complex.conj_conj]

/-- On the physical sheet `1 - i k K` is invertible at every point `s` off the real axis where the
imaginary part of the K-matrix, as a quadratic form, is zero or has the sign of `Im s`. -/
theorem isUnit_det_one_sub_I_smul_sheetMomentumMatrix_one_mul (hs : s.im ≠ 0)
    (hK : ∀ v : n → ℂ, 0 ≤ s.im * (star v ⬝ᵥ K s *ᵥ v).im) :
    IsUnit (1 - I • (sheetMomentumMatrix s₀ 1 s * K s)).det := by
  rw [sheetMomentumMatrix_def]
  rcases hs.lt_or_gt with h | h
  · -- In the lower half-plane `-k` and `-K` have the signs of the upper half-plane.
    rw [← neg_mul_neg, diagonal_neg]
    refine isUnit_det_one_sub_I_smul_diagonal_mul
      (fun i _ ↦ by simpa using channelMomentum_re_neg (s₀ i) h) fun v ↦ ?_
    rw [neg_mulVec, dotProduct_neg, neg_im]
    exact neg_nonneg.2 (nonpos_of_mul_nonneg_right (hK v) h)
  · exact isUnit_det_one_sub_I_smul_diagonal_mul
      (fun i _ ↦ by simpa using channelMomentum_re_pos (s₀ i) h)
      fun v ↦ nonneg_of_mul_nonneg_right (hK v) h

/-- **No pole on the physical sheet off the real axis.** Let the K-matrix be analytic at a point `s`
off the real axis, and let its imaginary part there, as a quadratic form, be zero or have the sign
of `Im s`. Then the amplitude on the physical sheet is analytic at `s`. For `K(s*) = K(s)ᴴ` the
condition at `s*` is the condition at `s`, so it is enough to know that the imaginary part is
non-negative in the upper half-plane.

This is a statement about the phase-space factors `√(s - s₀ i)`, whose real part has the sign of
`Im s`. It does not cover the relativistic momenta of channels with unequal masses. -/
theorem analyticAt_sheetAmplitude_one_apply (hs : s.im ≠ 0)
    (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (him : ∀ v : n → ℂ, 0 ≤ s.im * (star v ⬝ᵥ K s *ᵥ v).im) (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ K 1 z i j) s :=
  analyticAt_sheetAmplitude_apply
    (fun i ↦ ofReal_sub_mem_slitPlane (sL := s₀ i) (mem_cutPlane.2 (.inl hs))) hK
    (isUnit_det_one_sub_I_smul_sheetMomentumMatrix_one_mul hs him) i j

/-- For a K-matrix with a Hermitian background and finitely many bare poles, and the phase-space
factors `√(s - s₀ i)`, the amplitude on the physical sheet has no pole off the real axis. -/
theorem analyticAt_sheetAmplitude_one_poleKMatrix_apply {r : Type*} [Fintype r] {C : Matrix n n ℂ}
    (hC : C.IsHermitian) (sPole : r → ℝ) (g : r → n → ℂ) (hs : s.im ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ (poleKMatrix C sPole g) 1 z i j) s := by
  refine analyticAt_sheetAmplitude_one_apply hs (analyticAt_poleKMatrix_apply C g ?_)
    (im_mul_im_star_dotProduct_poleKMatrix_mulVec_nonneg hC sPole g s) i j
  rintro a rfl
  exact hs (ofReal_im _)

end EpsilonEridani.QFT.Scattering.Amplitude

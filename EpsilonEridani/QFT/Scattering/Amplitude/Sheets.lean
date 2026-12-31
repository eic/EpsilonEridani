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
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Meromorphic.Conj

/-!
# The sheets of a multichannel partial-wave amplitude

Fix a partial wave and finitely many two-body channels `n`, the channel `i` opening at the real
threshold `s₀ i` of the variable `s`. The amplitude depends on `s` through the K-matrix `K(s)`,
which has no branch point at a threshold, and through the channel momenta `kᵢ = √(s - s₀ i)`, each
of which has two branches. Choosing a branch in every channel gives one of the `2ⁿ` sheets of the
amplitude. This file defines the amplitude on each sheet and proves how the sheets are joined.

## Conventions

The physical-sheet momentum `channelMomentum s₀ s` is the square root of `s - s₀` with
`Im k > 0` for `s` off the cut `[s₀, ∞)`. On the cut it is the limit from the upper half-plane, the
non-negative root. A sheet is labelled by a sign for each channel (`SheetLabel`). The channel
momentum on the sheet `σ` is `σᵢ kᵢ`, and the physical sheet is the label `1`.

The phase-space factor of a channel is taken to be its momentum. A normalisation `ρᵢ = hᵢ kᵢ` with
`hᵢ > 0` constant is the same parametrisation for the K-matrix `√h K √h` and the amplitude
`√h T √h`. For two particles of equal mass `m`, with `s` the squared energy and `s₀ = 4 m²`,
`channelMomentum s₀ s` is twice the momentum of either particle in the centre-of-mass frame.

## Main definitions

* `channelMomentum s₀ s`: the physical-sheet momentum of a channel with threshold `s₀`.
* `SheetLabel n`: a sign for each channel.
* `sheetMomentumMatrix s₀ σ s`: the diagonal matrix of the momenta `σᵢ kᵢ(s)` on the sheet `σ`.
* `sheetAmplitude s₀ K σ s`: the amplitude `K (1 - i k K)⁻¹` on the sheet `σ`.
* `crossingSign s₀ x`: the sheet label with `-1` in the channels open at the real point `x`.
* `crossedSheet s₀ σ x s`: the sheet reached at `s` on leaving the upper half-plane of the sheet `σ`
  through the real axis at `x`, namely `σ` for `0 ≤ Im s` and `σ * crossingSign s₀ x` below.

## Main results

* `card_sheetLabel`: there are `2ⁿ` sheets, and `injOn_sheetAmplitude`: for an invertible K-matrix
  and away from the thresholds, the amplitudes on different sheets are different.
* `sheetAmplitude_eq_mul_nonsing_inv`: the amplitude on one sheet in terms of the amplitude on
  another, without the K-matrix.
* `analyticAt_sheetAmplitude_crossedSheet`: the amplitude on the sheet `σ` above the real axis and
  the amplitude on `σ * crossingSign s₀ x` below it form one analytic function across the interval
  between thresholds that contains `x`.
* `eventuallyEq_sheetAmplitude_mul_crossingSign`: every analytic continuation of the amplitude on
  the sheet `σ` along a path from the upper to the lower half-plane through that interval ends on
  the sheet `σ * crossingSign s₀ x`. Continuation reverses the momenta of the open channels.
* `sheetAmplitude_conj` and `meromorphicOrderAt_sheetAmplitude_conj`: for `K(s*) = K(s)ᴴ` the
  amplitude on each sheet satisfies `T(s*) = T(s)ᴴ`, so its poles off the real axis come in complex
  conjugate pairs on the same sheet.
* `analyticAt_sheetAmplitude_one`: if moreover `K` is analytic off the real axis with non-negative
  imaginary part in the upper half-plane, the amplitude on the physical sheet has no pole off the
  real axis. `analyticAt_sheetAmplitude_one_poleKMatrix` is the case of a K-matrix with a Hermitian
  background and any finite number of bare poles.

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
upper half-plane, the non-negative root (`channelMomentum_ofReal_of_le`). -/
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

/-- Off the cut `[s₀, ∞)`, `k(s*) = -k(s)*` on the physical sheet. -/
theorem channelMomentum_conj (hs : (s₀ : ℂ) - s ∈ slitPlane) :
    channelMomentum s₀ (conj s) = -conj (channelMomentum s₀ s) := by
  have hs' : (s₀ : ℂ) - conj s = conj (s₀ - s) := by simp
  have hmem : conj ((s₀ : ℂ) - s) ∈ slitPlane := conj_mem_slitPlane.2 hs
  have hsqrt : sqrt (conj ((s₀ : ℂ) - s)) = conj (sqrt (s₀ - s)) := by
    have h := cpow_conj (conj ((s₀ : ℂ) - s)) 2⁻¹ (mem_slitPlane_iff_arg.1 hmem).1
    rwa [map_inv₀, map_ofNat, Complex.conj_conj] at h
  rw [channelMomentum_eq_I_mul_sqrt hs, channelMomentum_eq_I_mul_sqrt (hs' ▸ hmem),
    hs', hsqrt, map_mul, conj_I, neg_mul, neg_neg]

/-- The physical-sheet momentum is analytic off the cut `[s₀, ∞)`. -/
theorem analyticAt_channelMomentum (hs : (s₀ : ℂ) - s ∈ slitPlane) :
    AnalyticAt ℂ (channelMomentum s₀) s := by
  have hsqrt : AnalyticAt ℂ sqrt ((s₀ : ℂ) - s) := analyticAt_id.cpow analyticAt_const hs
  refine (analyticAt_const.mul (hsqrt.comp_of_eq (analyticAt_const.sub analyticAt_id) rfl)).congr
    (f := fun z ↦ I * sqrt (s₀ - z)) ?_
  filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_mem
    (isOpen_slitPlane.mem_nhds hs)] with z hz using (channelMomentum_eq_I_mul_sqrt hz).symm

/-! ### Sheet labels -/

/-- The label of a sheet of an amplitude with the channels `n`: a sign for each channel momentum.
The physical sheet is `1`, and the product of labels multiplies the signs channel by channel. -/
abbrev SheetLabel (n : Type*) := n → ℤˣ

variable {n : Type*}

/-- An amplitude with `n` two-body channels has `2ⁿ` sheets. -/
theorem card_sheetLabel [Fintype n] [DecidableEq n] :
    Fintype.card (SheetLabel n) = 2 ^ Fintype.card n := by
  simp

/-- The sheet label with the sign `-1` in the channels open at the real point `x`, those with
threshold below `x`, and `1` in the closed channels. -/
noncomputable def crossingSign (s₀ : n → ℝ) (x : ℝ) : SheetLabel n :=
  fun i ↦ if s₀ i < x then -1 else 1

theorem crossingSign_apply (s₀ : n → ℝ) (x : ℝ) (i : n) :
    crossingSign s₀ x i = if s₀ i < x then -1 else 1 :=
  (rfl)

/-- Below every threshold no momentum changes sign. -/
theorem crossingSign_eq_one {s₀ : n → ℝ} {x : ℝ} (hx : ∀ i, x ≤ s₀ i) : crossingSign s₀ x = 1 :=
  funext fun i ↦ by simp [crossingSign_apply, (hx i).not_gt]

/-- Crossing the real axis twice at the same point returns to the same sheet. -/
@[simp]
theorem crossingSign_mul_self (s₀ : n → ℝ) (x : ℝ) : crossingSign s₀ x * crossingSign s₀ x = 1 :=
  funext fun _ ↦ Int.units_mul_self _

/-- The sheet reached at the point `s` on leaving the upper half-plane of the sheet `σ` through the
real axis at `x`: it is `σ` for `0 ≤ Im s`, and `σ * crossingSign s₀ x` for `Im s < 0`. -/
noncomputable def crossedSheet (s₀ : n → ℝ) (σ : SheetLabel n) (x : ℝ) (s : ℂ) : SheetLabel n :=
  if 0 ≤ s.im then σ else σ * crossingSign s₀ x

theorem crossedSheet_of_im_nonneg (s₀ : n → ℝ) (σ : SheetLabel n) (x : ℝ) (hs : 0 ≤ s.im) :
    crossedSheet s₀ σ x s = σ :=
  ite_eq_left hs

theorem crossedSheet_of_im_neg (s₀ : n → ℝ) (σ : SheetLabel n) (x : ℝ) (hs : s.im < 0) :
    crossedSheet s₀ σ x s = σ * crossingSign s₀ x :=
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

/-- On the physical sheet, at a real point where every channel is open, the momentum matrix is the
phase-space matrix of the real momenta `√(x - s₀ i)`. -/
theorem sheetMomentumMatrix_one_ofReal {s₀ : n → ℝ} (hx : ∀ i, s₀ i ≤ x) :
    sheetMomentumMatrix s₀ 1 x = phaseSpaceMatrix fun i ↦ √(x - s₀ i) := by
  simp [sheetMomentumMatrix_def, phaseSpaceMatrix_def, channelMomentum_ofReal_of_le (hx _)]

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

/-- **Unitarity on the physical region.** At a real point where every channel is open, the
physical-sheet amplitude of a Hermitian K-matrix has a unitary S-matrix. -/
theorem sMatrix_sheetAmplitude_one_mem_unitaryGroup (hx : ∀ i, s₀ i ≤ x)
    (hK : (K x).IsHermitian) :
    sMatrix (fun i ↦ √(x - s₀ i)) (sheetAmplitude s₀ K 1 x) ∈ unitaryGroup n ℂ := by
  rw [sheetAmplitude_def, sheetMomentumMatrix_one_ofReal hx]
  exact sMatrix_kMatrixAmplitude_mem_unitaryGroup (fun i ↦ Real.sqrt_nonneg _) hK

/-- **The amplitude on one sheet from another.** The amplitude on the sheet `τ` is
`T (1 + i (k_σ - k_τ) T)⁻¹` for the amplitude `T` on the sheet `σ`, with the difference of the
channel momenta of the two sheets. In the channels where `σ` and `τ` agree the difference is zero,
and where they differ it is twice the momentum on `σ`. -/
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

/-- If `D` and `K` have entries analytic at `s` and `1 - i D K` is invertible there, the amplitude
`K (1 - i D K)⁻¹` has entries analytic at `s`. -/
theorem analyticAt_kMatrixAmplitude_apply {D K : ℂ → Matrix n n ℂ}
    (hD : ∀ i j, AnalyticAt ℂ (fun z ↦ D z i j) s) (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (hdet : IsUnit (1 - I • (D s * K s)).det) (i j : n) :
    AnalyticAt ℂ (fun z ↦ kMatrixAmplitude (D z) (K z) i j) s := by
  simp only [kMatrixAmplitude_def]
  refine AnalyticAt.matrix_mul_apply hK
    (AnalyticAt.matrix_inv_apply (fun k l ↦ ?_) hdet.ne_zero) i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact analyticAt_const.sub (analyticAt_const.mul (AnalyticAt.matrix_mul_apply hD hK k l))

omit [Fintype n] in
private theorem analyticAt_diagonal_apply {d : n → ℂ → ℂ} (hd : ∀ i, AnalyticAt ℂ (d i) s)
    (i j : n) : AnalyticAt ℂ (fun z ↦ diagonal (fun k ↦ d k z) i j) s := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hd i
  · simpa [diagonal_apply_ne _ hij] using analyticAt_const

/-- On every sheet the amplitude is analytic off the cuts, wherever the K-matrix is analytic and
`1 - i k K` is invertible. -/
theorem analyticAt_sheetAmplitude (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (hdet : IsUnit (1 - I • (sheetMomentumMatrix s₀ σ s * K s)).det) (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ K σ z i j) s :=
  analyticAt_kMatrixAmplitude_apply (D := sheetMomentumMatrix s₀ σ)
    (analyticAt_diagonal_apply fun i ↦ analyticAt_const.mul (analyticAt_channelMomentum (hs i)))
    hK hdet i j

omit [DecidableEq n] [Fintype n] in
/-- The momentum on the sheet reached through the real axis at `x`: in an open channel it is the
principal root `√(s - s₀)`, which has no cut at `x`, and a closed channel keeps its momentum. -/
private theorem crossedSheet_mul_channelMomentum (σ : SheetLabel n) (x : ℝ) (s : ℂ) (i : n) :
    ((crossedSheet s₀ σ x s i : ℤ) : ℂ) * channelMomentum (s₀ i) s =
      ((σ i : ℤ) : ℂ) * if s₀ i < x then sqrt (s - s₀ i) else channelMomentum (s₀ i) s := by
  rcases le_or_gt 0 s.im with hs | hs
  · rw [crossedSheet_of_im_nonneg s₀ σ x hs, channelMomentum_of_im_nonneg _ hs, ite_self]
  · rw [crossedSheet_of_im_neg s₀ σ x hs, Pi.mul_apply, crossingSign_apply]
    split_ifs <;> simp [channelMomentum_of_im_neg _ hs]

/-- **Continuation across the real axis.** The amplitude on the sheet `σ` in the closed upper
half-plane, and on the sheet `σ * crossingSign s₀ x` in the open lower half-plane, is a single
analytic function off the real axis and across the interval between thresholds that contains `x`,
wherever the K-matrix is analytic and `1 - i k K` is invertible. -/
theorem analyticAt_sheetAmplitude_crossedSheet
    (hs : s.im ≠ 0 ∨ ∀ i, s₀ i ≠ s.re ∧ (s₀ i < x ↔ s₀ i < s.re))
    (hK : ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) s)
    (hdet : IsUnit (1 - I • (sheetMomentumMatrix s₀ (crossedSheet s₀ σ x s) s * K s)).det)
    (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ K (crossedSheet s₀ σ x z) z i j) s := by
  refine analyticAt_kMatrixAmplitude_apply
    (D := fun z ↦ sheetMomentumMatrix s₀ (crossedSheet s₀ σ x z) z) ?_ hK hdet i j
  simp only [sheetMomentumMatrix_def, crossedSheet_mul_channelMomentum]
  refine analyticAt_diagonal_apply fun i ↦ analyticAt_const.mul ?_
  by_cases hi : s₀ i < x
  · simp only [hi, ite_true]
    have hmem : s - s₀ i ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      exact hs.symm.imp (fun h ↦ by simpa using (h i).2.1 hi) fun h ↦ by simpa using h
    have hsqrt : AnalyticAt ℂ sqrt (s - s₀ i) := analyticAt_id.cpow analyticAt_const hmem
    exact hsqrt.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  · simp only [hi, ite_false]
    refine analyticAt_channelMomentum ?_
    rw [mem_slitPlane_iff]
    refine hs.symm.imp (fun h ↦ ?_) fun h ↦ by simpa using h
    simpa using ((h i).1.lt_or_gt.resolve_left ((h i).2.not.1 hi))

/-- **The sheet adjacent to an interval between thresholds.** Let `γ` be a path that starts in the
upper half-plane, ends in the lower half-plane and meets the real axis only in the interval between
thresholds that contains `x`. Every analytic continuation along `γ` of the amplitude on the sheet
`σ` ends with the amplitude on the sheet `σ * crossingSign s₀ x`: the momenta of the channels open
at `x` have changed sign and those of the closed channels have not. The K-matrix is assumed analytic
along `γ`, with `1 - i k K` invertible there. -/
theorem eventuallyEq_sheetAmplitude_mul_crossingSign {X : Type*} [TopologicalSpace X] {t : Set X}
    {γ : X → ℂ} {f : X → ℂ → ℂ} {i j : n} (hf : TauCeti.IsAnalyticContinuationAlong f γ t)
    (ht : IsPreconnected t)
    (hγ : ∀ u ∈ t, (γ u).im ≠ 0 ∨ ∀ i, s₀ i ≠ (γ u).re ∧ (s₀ i < x ↔ s₀ i < (γ u).re))
    (hK : ∀ u ∈ t, ∀ i j, AnalyticAt ℂ (fun z ↦ K z i j) (γ u))
    (hdet : ∀ u ∈ t, IsUnit
      (1 - I • (sheetMomentumMatrix s₀ (crossedSheet s₀ σ x (γ u)) (γ u) * K (γ u))).det)
    {a b : X} (ha : a ∈ t) (hb : b ∈ t) (hγa : 0 < (γ a).im) (hγb : (γ b).im < 0)
    (hfa : f a =ᶠ[𝓝 (γ a)] fun z ↦ sheetAmplitude s₀ K σ z i j) :
    f b =ᶠ[𝓝 (γ b)] fun z ↦ sheetAmplitude s₀ K (σ * crossingSign s₀ x) z i j := by
  have hF := TauCeti.IsAnalyticContinuationAlong.const hf.continuousOn fun u hu ↦
    analyticAt_sheetAmplitude_crossedSheet (hγ u hu) (hK u hu) (hdet u hu) i j
  refine (hf.eventuallyEq hF ht ha hb (hfa.trans ?_)).trans ?_
  · filter_upwards [continuous_im.continuousAt.eventually_const_lt hγa] with z hz
    rw [crossedSheet_of_im_nonneg s₀ σ x hz.le]
  · filter_upwards [continuous_im.continuousAt.eventually_lt_const hγb] with z hz
    rw [crossedSheet_of_im_neg s₀ σ x hz]

/-! ### Complex conjugation, and the poles on each sheet -/

/-- Off the cuts, `1 - i k K` at `s*` has the complex conjugate determinant of `1 - i k K` at `s`,
on every sheet, if `K(s*) = K(s)ᴴ`. -/
theorem det_one_sub_I_smul_sheetMomentumMatrix_mul_conj (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane)
    (hK : K (conj s) = (K s)ᴴ) (σ : SheetLabel n) :
    (1 - I • (sheetMomentumMatrix s₀ σ (conj s) * K (conj s))).det =
      conj (1 - I • (sheetMomentumMatrix s₀ σ s * K s)).det := by
  rw [sheetMomentumMatrix_conj hs, hK, det_one_sub_I_smul_neg_conjTranspose_mul, star_def]

/-- **Hermitian analyticity on every sheet.** Off the cuts the amplitude on each sheet satisfies
`T(s*) = T(s)ᴴ`, if `K(s*) = K(s)ᴴ`. -/
theorem sheetAmplitude_conj (hs : ∀ i, (s₀ i : ℂ) - s ∈ slitPlane) (hK : K (conj s) = (K s)ᴴ)
    (σ : SheetLabel n) :
    sheetAmplitude s₀ K σ (conj s) = (sheetAmplitude s₀ K σ s)ᴴ := by
  rw [sheetAmplitude_def, sheetAmplitude_def, sheetMomentumMatrix_conj hs, hK,
    conjTranspose_kMatrixAmplitude]

omit [Fintype n] [DecidableEq n] in
private theorem sub_mem_slitPlane_of_im_ne_zero (hs : s.im ≠ 0) (i : n) :
    (s₀ i : ℂ) - s ∈ slitPlane :=
  mem_slitPlane_iff.2 (.inr (by simpa using hs))

/-- **Poles come in complex conjugate pairs.** If `K(s*) = K(s)ᴴ`, then off the real axis the order
of the entry `T i j` at `s*` is the order of `T j i` at `s`, on the same sheet. A pole of the
amplitude at `s` is accompanied by one of the same order at `s*`. -/
theorem meromorphicOrderAt_sheetAmplitude_conj (hs : s.im ≠ 0) (hK : ∀ z, K (conj z) = (K z)ᴴ)
    (σ : SheetLabel n) (i j : n) :
    meromorphicOrderAt (fun z ↦ sheetAmplitude s₀ K σ z i j) (conj s) =
      meromorphicOrderAt (fun z ↦ sheetAmplitude s₀ K σ z j i) s := by
  rw [← TauCeti.meromorphicOrderAt_conj_conj]
  refine meromorphicOrderAt_congr (eventually_nhdsWithin_of_eventually_nhds ?_)
  filter_upwards [continuous_im.continuousAt.eventually_ne hs] with z hz
  rw [Function.comp_apply, Function.comp_apply,
    sheetAmplitude_conj (sub_mem_slitPlane_of_im_ne_zero hz) (hK z), conjTranspose_apply, star_def,
    Complex.conj_conj]

/-- On the physical sheet `1 - i k K` is invertible at every point of the upper half-plane where
the K-matrix has non-negative imaginary part as a quadratic form. -/
theorem isUnit_det_one_sub_I_smul_sheetMomentumMatrix_one_mul (hs : 0 < s.im)
    (hK : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ K s *ᵥ v).im) :
    IsUnit (1 - I • (sheetMomentumMatrix s₀ 1 s * K s)).det := by
  rw [sheetMomentumMatrix_def]
  exact isUnit_det_one_sub_I_smul_diagonal_mul
    (fun i _ ↦ by simpa using channelMomentum_re_pos (s₀ i) hs) hK

/-- **No pole on the physical sheet off the real axis.** Let the K-matrix be analytic off the real
axis with `K(s*) = K(s)ᴴ`, and let it have non-negative imaginary part, as a quadratic form, in the
upper half-plane. Then the amplitude on the physical sheet is analytic off the real axis. A pole at
complex `s` therefore lies on another sheet. -/
theorem analyticAt_sheetAmplitude_one (hK : ∀ z : ℂ, z.im ≠ 0 → ∀ i j, AnalyticAt ℂ (K · i j) z)
    (hconj : ∀ z, K (conj z) = (K z)ᴴ)
    (him : ∀ z : ℂ, 0 < z.im → ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ K z *ᵥ v).im) (hs : s.im ≠ 0)
    (i j : n) : AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ K 1 z i j) s := by
  refine analyticAt_sheetAmplitude (sub_mem_slitPlane_of_im_ne_zero hs) (hK s hs) ?_ i j
  rcases hs.lt_or_gt with h | h
  · -- In the lower half-plane the determinant is the conjugate of its value at `s*`.
    have h' : 0 < (conj s).im := by simpa using h
    have := det_one_sub_I_smul_sheetMomentumMatrix_mul_conj
      (sub_mem_slitPlane_of_im_ne_zero (s₀ := s₀) h'.ne') (hconj _) 1
    rw [Complex.conj_conj] at this
    rw [this]
    exact (isUnit_det_one_sub_I_smul_sheetMomentumMatrix_one_mul h' (him _ h')).map _
  · exact isUnit_det_one_sub_I_smul_sheetMomentumMatrix_one_mul h (him s h)

/-- For a K-matrix with a Hermitian background and finitely many bare poles, the amplitude on the
physical sheet has no pole off the real axis. -/
theorem analyticAt_sheetAmplitude_one_poleKMatrix {r : Type*} [Fintype r] {C : Matrix n n ℂ}
    (hC : C.IsHermitian) (m : r → ℝ) (g : r → n → ℂ) (hs : s.im ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun z ↦ sheetAmplitude s₀ (poleKMatrix C m g) 1 z i j) s := by
  refine analyticAt_sheetAmplitude_one (fun z hz i j ↦ ?_) (poleKMatrix_conj hC m g)
    (fun z hz ↦ im_star_dotProduct_poleKMatrix_mulVec_nonneg hC m g hz.le) hs i j
  simp only [poleKMatrix_apply]
  refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun a _ ↦
    ((analyticAt_const.sub analyticAt_id).inv fun h ↦ hz ?_).mul analyticAt_const)
  simpa using congrArg im h

end EpsilonEridani.QFT.Scattering.Amplitude

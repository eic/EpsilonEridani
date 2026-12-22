/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.HigherTwist.Basic
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.PowerSuppressed
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Power counting of light-cone operator contributions

For an operator of canonical mass dimension `d` and light-cone spin `s`, a forward matrix
element with relativistically normalised external states has mass dimension `d - 2`.
Under a longitudinal boost changing the plus momentum by a factor `b > 0`, a matrix element
of definite light-cone spin is multiplied by `b ^ s`. Consider a dimensionless term of a
current-product expansion along a frame choice `P⁺ = κ Q`, with `κ > 0` fixed and `Q` the hard
scale. Extracting the canonical factor `Q ^ (2 - d)` from the Wilson coefficient leaves a
dimensionless coefficient that may depend on `Q` (in particular logarithmically).

The mass scale `M` of the matrix element and its boost weight are independent inputs to the
power-counting argument. Multiplying the Wilson coefficient by the matrix element gives the
factor `(M / Q) ^ (d - s - 2)`. This is the exponent `twist - 2` of the field-content grading.
We derive the identity, the corresponding power bound in the presence of logarithms, and a
bound for an infinite family of such terms when their dimensionless coefficients times their
reference matrix elements admit a common summable majorant. In particular a sum of contributions
of twist at least three tends to zero under this majorant, and truncation to the twist-two
subseries has a remainder of order at most one power of `M / Q` up to logarithms.

The matrix-element scaling laws are hypotheses on the input functions. They describe the
canonical power counting with all dimensionless kinematic ratios fixed and logarithmic scale
dependence included in the coefficient. The existence of a current-product expansion for DIS,
its domain of validity, and the estimates on its Wilson coefficients and matrix elements are
separate field-theoretic questions.

## References

* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

open Filter Topology Asymptotics Real
open EpsilonEridani.QFT.Factorization

namespace EpsilonEridani.Particles.Parton.HigherTwist.FieldContent

section Scaling

variable {E : Type*} [MulAction ℝ E]

/-- A dimensionless term of a current-product expansion for field content `O`. The coefficient
`C Q` is dimensionless after extracting the canonical power of `Q`. The function `A M p` is
the forward matrix element at mass `M` and plus momentum `p`. The frame is chosen with `p = κ Q`.
The term's operator twist is `O.twist`. -/
def wilsonTerm (O : FieldContent) (C : ℝ → ℝ) (A : ℝ → ℝ → E) (M κ Q : ℝ) : E :=
  (C Q * Q ^ (2 - (O.massDimension : ℝ))) • A M (κ * Q)

/-- The coefficient and matrix-element factors of a Wilson term. -/
theorem wilsonTerm_def (O : FieldContent) (C : ℝ → ℝ) (A : ℝ → ℝ → E) (M κ Q : ℝ) :
    O.wilsonTerm C A M κ Q = (C Q * Q ^ (2 - (O.massDimension : ℝ))) • A M (κ * Q) := (rfl)

/-- The canonical powers from the hard coefficient, the mass dependence of the matrix element,
and the longitudinal boost combine into the relative power dictated by collinear twist. -/
theorem canonicalPowers_eq_rpow_twist (O : FieldContent) {M Q : ℝ} (hM : 0 < M) (hQ : 0 < Q) :
    Q ^ (2 - (O.massDimension : ℝ)) *
      (M ^ ((O.massDimension : ℝ) - 2) * (Q / M) ^ (O.lightConeSpin : ℝ)) =
        (M / Q) ^ ((O.twist : ℝ) - 2) := by
  have ht : (O.twist : ℝ) = (O.massDimension : ℝ) - (O.lightConeSpin : ℝ) := by
    exact_mod_cast O.twist_eq_massDimension_sub_lightConeSpin
  have hd : 2 - (O.massDimension : ℝ) = -((O.massDimension : ℝ) - 2) := by ring
  rw [ht, hd, rpow_neg hQ.le]
  calc
    _ = (M ^ ((O.massDimension : ℝ) - 2) / Q ^ ((O.massDimension : ℝ) - 2)) *
        (Q / M) ^ (O.lightConeSpin : ℝ) := by ring
    _ = _ := by
      rw [← div_rpow hM.le hQ.le, ← inv_div M Q, ← rpow_neg_eq_inv_rpow,
        ← rpow_add (div_pos hM hQ)]
      congr 1
      ring

/-- The canonical mass scaling and the boost law for a forward matrix element yield the
`(M / Q) ^ (twist - 2)` factor in the Wilson term in the frame with `κ > 0`, with the reduced
matrix element evaluated at unit mass and plus momentum `κ`. -/
theorem wilsonTerm_eq (O : FieldContent) (C : ℝ → ℝ) (A : ℝ → ℝ → E) {M κ Q : ℝ}
    (hM : 0 < M) (hκ : 0 < κ) (hQ : 0 < Q)
    (hMass : A M (κ * M) = M ^ ((O.massDimension : ℝ) - 2) • A 1 κ)
    (hBoost : ∀ b > 0, A M (b * (κ * M)) = b ^ (O.lightConeSpin : ℝ) • A M (κ * M)) :
    O.wilsonTerm C A M κ Q = ((M / Q) ^ ((O.twist : ℝ) - 2) * C Q) • A 1 κ := by
  have h := hBoost (κ * Q / (κ * M)) (div_pos (mul_pos hκ hQ) (mul_pos hκ hM))
  rw [div_mul_cancel₀ _ (mul_pos hκ hM).ne', mul_div_mul_left Q M hκ.ne', hMass] at h
  rw [wilsonTerm_def, h, smul_smul, smul_smul]
  rw [← O.canonicalPowers_eq_rpow_twist hM hQ]
  congr 1
  ring

end Scaling

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Wilson coefficient growing at most polynomially in logarithms gives a contribution
suppressed by `twist - 2` powers of the mass-to-hard-scale ratio, under the canonical mass and
boost laws. -/
theorem powerSuppressed_wilsonTerm (O : FieldContent) {C : ℝ → ℝ} (A : ℝ → ℝ → E)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hMass : A M (κ * M) = M ^ ((O.massDimension : ℝ) - 2) • A 1 κ)
    (hBoost : ∀ b > 0, A M (b * (κ * M)) = b ^ (O.lightConeSpin : ℝ) • A M (κ * M))
    (hC : PowerSuppressed C M 0) :
    PowerSuppressed (O.wilsonTerm C A M κ) M ((O.twist : ℝ) - 2) := by
  obtain ⟨m, hm⟩ := (powerSuppressed_iff_isBigO hM).1 hC
  simp only [rpow_zero, one_mul] at hm
  have hmul := (isBigO_refl (fun Q => (M / Q) ^ ((O.twist : ℝ) - 2)) atTop).mul hm
  refine (powerSuppressed_iff_isBigO hM).2 ⟨m, ?_⟩
  have he : O.wilsonTerm C A M κ =ᶠ[atTop]
      fun Q => ((M / Q) ^ ((O.twist : ℝ) - 2) * C Q) • A 1 κ := by
    filter_upwards [eventually_gt_atTop 0] with Q hQ using O.wilsonTerm_eq C A hM hκ hQ hMass hBoost
  have hA : (fun _ : ℝ => A 1 κ) =O[atTop] (fun _ => (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  simpa only [smul_eq_mul, mul_one] using (hmul.smul hA).congr' he.symm EventuallyEq.rfl

/-- If the dimensionless coefficient tends to a nonzero constant and the reference matrix
element is nonzero, the canonical power is sharp: the term has that asymptotic order. -/
theorem isTheta_wilsonTerm (O : FieldContent) {C : ℝ → ℝ} (A : ℝ → ℝ → E)
    {M κ c : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hMass : A M (κ * M) = M ^ ((O.massDimension : ℝ) - 2) • A 1 κ)
    (hBoost : ∀ b > 0, A M (b * (κ * M)) = b ^ (O.lightConeSpin : ℝ) • A M (κ * M))
    (hC : Tendsto C atTop (𝓝 c)) (hc : c ≠ 0) (hA : A 1 κ ≠ 0) :
    O.wilsonTerm C A M κ =Θ[atTop] fun Q => (M / Q) ^ ((O.twist : ℝ) - 2) := by
  have hC' : C =Θ[atTop] (fun _ => (1 : ℝ)) :=
    ((isEquivalent_const_iff_tendsto hc).2 hC).isTheta.trans (isTheta_const_const hc one_ne_zero)
  have hA' : (fun _ : ℝ => A 1 κ) =Θ[atTop] (fun _ => (1 : ℝ)) :=
    isTheta_const_const hA one_ne_zero
  have ht := ((isTheta_refl (fun Q => (M / Q) ^ ((O.twist : ℝ) - 2)) atTop).mul hC').smul hA'
  simp only [mul_one, smul_eq_mul] at ht
  refine Filter.EventuallyEq.trans_isTheta ?_ ht
  filter_upwards [eventually_gt_atTop 0] with Q hQ using O.wilsonTerm_eq C A hM hκ hQ hMass hBoost

/-- At a hard scale `Q ≥ M`, a summable majorant for the dimensionless coefficients times their
reference matrix elements gives a convergent expansion with the power bound for the smallest
allowed twist `k`. -/
theorem exists_hasSum_wilsonTerm_norm_le [CompleteSpace E] {ι : Type*} (O : ι → FieldContent)
    (C : ι → ℝ → ℝ) (A : ι → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {k : ℕ}
    (hk : ∀ i, k ≤ (O i).twist)
    (hMass : ∀ i, A i M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i 1 κ)
    (hBoost : ∀ i b, 0 < b →
      A i M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i M (κ * M))
    {Q : ℝ} (hQM : M ≤ Q) {w : ι → ℝ} (hw : Summable w) {m : ℕ}
    (hBound : ∀ i, ‖C i Q • A i 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    ∃ S, HasSum (fun i => (O i).wilsonTerm (C i) (A i) M κ Q) S ∧
      ‖S‖ ≤ (∑' i, w i) * (M / Q) ^ ((k : ℝ) - 2) * (1 + |log (Q / M)|) ^ m := by
  have hQpos : 0 < Q := hM.trans_le hQM
  let g := (M / Q) ^ ((k : ℝ) - 2) * (1 + |log (Q / M)|) ^ m
  have hb (i : ι) : ‖(O i).wilsonTerm (C i) (A i) M κ Q‖ ≤ w i * g := by
    rw [(O i).wilsonTerm_eq (C i) (A i) hM hκ hQpos (hMass i) (hBoost i), ← smul_smul, norm_smul,
      Real.norm_of_nonneg (rpow_nonneg (div_nonneg hM.le hQpos.le) _)]
    have hp : (M / Q) ^ (((O i).twist : ℝ) - 2) ≤ (M / Q) ^ ((k : ℝ) - 2) :=
      rpow_le_rpow_of_exponent_ge (div_pos hM hQpos) ((div_le_one hQpos).2 hQM)
        (sub_le_sub_right (by exact_mod_cast hk i) 2)
    calc
      _ ≤ (M / Q) ^ ((k : ℝ) - 2) * ‖C i Q • A i 1 κ‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ (M / Q) ^ ((k : ℝ) - 2) * (w i * (1 + |log (Q / M)|) ^ m) :=
        mul_le_mul_of_nonneg_left (hBound i) (by positivity)
      _ = w i * g := by
        dsimp [g]
        ring
  have hs := hw.mul_right g
  have hsum := (hs.of_norm_bounded hb).hasSum
  refine ⟨_, hsum, (hsum.norm_le_of_bounded hs.hasSum hb).trans_eq ?_⟩
  rw [tsum_mul_right]
  dsimp [g]
  ring

/-- A common summable majorant for the dimensionless coefficients times the reference matrix
elements controls an infinite family of Wilson terms of twist at least `k`, allowing a fixed
logarithmic power in the bound. -/
theorem powerSuppressed_tsum_wilsonTerm [CompleteSpace E] {ι : Type*} (O : ι → FieldContent)
    (C : ι → ℝ → ℝ) (A : ι → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {k : ℕ}
    (hk : ∀ i, k ≤ (O i).twist)
    (hMass : ∀ i, A i M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i 1 κ)
    (hBoost : ∀ i b, 0 < b →
      A i M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i M (κ * M))
    {w : ι → ℝ} (hw : Summable w) {m : ℕ} (Q₀ : ℝ)
    (hBound : ∀ Q ≥ Q₀, ∀ i, ‖C i Q • A i 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    PowerSuppressed (fun Q => ∑' i, (O i).wilsonTerm (C i) (A i) M κ Q) M ((k : ℝ) - 2) := by
  refine powerSuppressed_def.2 ⟨∑' i, w i, max Q₀ M, m, fun Q hQ => ?_⟩
  obtain ⟨S, hS, hle⟩ := exists_hasSum_wilsonTerm_norm_le O C A hM hκ hk hMass hBoost
    (le_of_max_le_right hQ) hw (hBound Q (le_of_max_le_left hQ))
  rw [hS.tsum_eq]
  exact hle

/-- At a hard scale `Q ≥ M`, removing the terms of twist `n` from a family of terms of twist at
least `n` leaves a remainder bounded by the power `(n : ℝ) - 1` of `M / Q`, up to the logarithmic
factor of a summable majorant for the dimensionless coefficients times their reference matrix
elements. -/
theorem norm_tsum_wilsonTerm_sub_twist_le [CompleteSpace E] {ι : Type*} (O : ι → FieldContent)
    (C : ι → ℝ → ℝ) (A : ι → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {n : ℕ}
    (hk : ∀ i, n ≤ (O i).twist)
    (hMass : ∀ i, A i M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i 1 κ)
    (hBoost : ∀ i b, 0 < b →
      A i M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i M (κ * M))
    {Q : ℝ} (hQM : M ≤ Q) {w : ι → ℝ} (hw : Summable w) {m : ℕ}
    (hBound : ∀ i, ‖C i Q • A i 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    ‖(∑' i, (O i).wilsonTerm (C i) (A i) M κ Q) -
      ∑' i : ↑({i | (O i).twist = n} : Set ι), (O i).wilsonTerm (C i) (A i) M κ Q‖ ≤
      (∑' i, w i) * (M / Q) ^ ((n : ℝ) - 1) * (1 + |log (Q / M)|) ^ m := by
  let s : Set ι := {i | (O i).twist = n}
  have hn (i : ↑(sᶜ : Set ι)) : n + 1 ≤ (O i).twist := by
    have hi : (O i).twist ≠ n := by
      simpa only [s, Set.mem_compl_iff, Set.mem_ofPred_eq] using i.property
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hk i) hi.symm)
  have hw0 (i : ι) : 0 ≤ w i :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hBound i)) (by positivity)
  obtain ⟨S, hS, hle⟩ := exists_hasSum_wilsonTerm_norm_le (fun i : ↑(sᶜ : Set ι) => O i)
    (fun i => C i) (fun i => A i) hM hκ hn (fun i => hMass i) (fun i => hBoost i) hQM
    (hw.subtype _) (fun i => hBound i)
  obtain ⟨T, hT, -⟩ := exists_hasSum_wilsonTerm_norm_le O C A hM hκ hk hMass hBoost hQM hw hBound
  rw [← hT.summable.tsum_subtype_add_tsum_subtype_compl s, add_sub_cancel_left, hS.tsum_eq]
  have hp : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by
    push_cast
    ring
  rw [hp] at hle
  have hQ : 0 < Q := hM.trans_le hQM
  refine hle.trans ?_
  gcongr ?_ * _ * _
  exact hw.tsum_subtype_le w _ hw0

/-- Removing the terms of twist `n` from a family of terms of twist at least `n` leaves a
remainder bounded by the power `(n : ℝ) - 1` of `M / Q`, up to logarithms. The common summable
majorant ensures convergence of the full expansion and its two subseries at sufficiently
large `Q`. -/
theorem powerSuppressed_tsum_wilsonTerm_sub_twist [CompleteSpace E] {ι : Type*}
    (O : ι → FieldContent) (C : ι → ℝ → ℝ) (A : ι → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M)
    (hκ : 0 < κ)
    {n : ℕ} (hk : ∀ i, n ≤ (O i).twist)
    (hMass : ∀ i, A i M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i 1 κ)
    (hBoost : ∀ i b, 0 < b →
      A i M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i M (κ * M))
    {w : ι → ℝ} (hw : Summable w) {m : ℕ} (Q₀ : ℝ)
    (hBound : ∀ Q ≥ Q₀, ∀ i, ‖C i Q • A i 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    PowerSuppressed (fun Q => (∑' i, (O i).wilsonTerm (C i) (A i) M κ Q) -
      ∑' i : ↑({i | (O i).twist = n} : Set ι), (O i).wilsonTerm (C i) (A i) M κ Q)
      M ((n : ℝ) - 1) :=
  powerSuppressed_def.2 ⟨∑' i, w i, max Q₀ M, m, fun Q hQ =>
    norm_tsum_wilsonTerm_sub_twist_le O C A hM hκ hk hMass hBoost (le_of_max_le_right hQ) hw
      (hBound Q (le_of_max_le_left hQ))⟩

/-- The twist-two truncation of a family of terms of twist at least two leaves a remainder
suppressed by at least one power of `M / Q`, up to logarithms, under a common summable majorant. -/
theorem powerSuppressed_tsum_wilsonTerm_sub_twistTwo [CompleteSpace E] {ι : Type*}
    (O : ι → FieldContent) (C : ι → ℝ → ℝ) (A : ι → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M)
    (hκ : 0 < κ)
    (hk : ∀ i, 2 ≤ (O i).twist)
    (hMass : ∀ i, A i M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i 1 κ)
    (hBoost : ∀ i b, 0 < b →
      A i M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i M (κ * M))
    {w : ι → ℝ} (hw : Summable w) {m : ℕ} (Q₀ : ℝ)
    (hBound : ∀ Q ≥ Q₀, ∀ i, ‖C i Q • A i 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    PowerSuppressed (fun Q => (∑' i, (O i).wilsonTerm (C i) (A i) M κ Q) -
      ∑' i : ↑({i | (O i).twist = 2} : Set ι), (O i).wilsonTerm (C i) (A i) M κ Q) M 1 := by
  have h := powerSuppressed_tsum_wilsonTerm_sub_twist O C A hM hκ (n := 2) hk hMass hBoost hw Q₀
    hBound
  norm_num at h
  exact h

end NormedSpace

end EpsilonEridani.Particles.Parton.HigherTwist.FieldContent

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import EpsilonEridani.QFT.Quarkonium.Production.MatrixElements
public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Group.ConstantGenerator
public import EpsilonEridani.Mathematics.Analysis.Asymptotics.ApproximatesToOrder.Basic
public import TauCeti.RingTheory.PowerSeries.Trunc
import EpsilonEridani.Mathematics.Analysis.Asymptotics.TruncatedExpansion
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Finset.Preimage

/-!
# NRQCD production factorization

`ProductionFactorization` bounds the difference between a cross section and a finite channel
pairing jointly in the relative velocity and hard coupling at a fixed process, kinematic point,
hadron and scale. The matrix elements depend on the reaction but are shared by all its
kinematic points. Full dual evolution preserves the full pairing. At a cutoff, the local
scale-transfer theorem bounds the leakage into omitted channels and the hard-coupling truncation.

`LocalNRQCDProductionFactorization` specializes the hypothesis to the spin-summed local
long-distance matrix elements of a graded Hermitian production basis. The channel degree is the
sum of the two bilinear degrees. The cutoff must lie within the basis's certified range
and is independent of the two error orders.
Each retained short-distance coefficient depends on the hard coupling independently of the
relative velocity. The pairing uses the specified hard-coupling polynomials. The insertion
projects onto the physical outgoing hadron sector. The matrix elements have no
spin or colour average.
The represented theory supplies a normalized rotation-invariant vacuum for each process,
and the contracted operators are invariant under rotations. Parity and singlet charge symmetry
allow the corresponding odd interference terms to be dropped. The octet matrix elements use
local bilinears and omit the Wilson lines needed for gauge invariance.

## Reference

G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive
annihilation and production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125,
Sections III and VI, arXiv:hep-ph/9407339.
-/

public section

open scoped Asymptotics ComplexOrder Matrix Topology
open Filter NormedSpace
open EpsilonEridani.QFT.PerturbationTheory.Renormalization

namespace EpsilonEridani.QFT.Quarkonium

private theorem dotProduct_mulVec_eq_of_transpose_mul_eq_one {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommSemiring R] {U V : Matrix ι ι R}
    (h : Uᵀ * V = 1) (c m : ι → R) :
    (U *ᵥ c) ⬝ᵥ (V *ᵥ m) = c ⬝ᵥ m := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    h, Matrix.one_mulVec]

section Factorization

variable {Process Kinematics State ι 𝕜 : Type*} [RCLike 𝕜]

/-- The finite-channel production hypothesis at reaction `p`, kinematic point `q`, state `H`, and
logarithmic factorisation scale `L = log μF`. The inputs to `σ`, `C`, and `M` include the
pair `(v, αs)`. The long-distance matrix elements are shared across kinematic points.
The error is uniformly of order `v^(n + 1) + αs^(k + 1)` as both parameters approach zero
from above, with the reaction, point, state and scale fixed. The channel prediction is the
real part of the bilinear pairing. -/
def ProductionFactorization
    (σ : Process → Kinematics → State → ℝ × ℝ → ℝ)
    (C : Process → Kinematics → ℝ → ℝ × ℝ → ι → 𝕜)
    (M : Process → State → ℝ → ℝ × ℝ → ι → 𝕜)
    (channels : Finset ι) (p : Process) (q : Kinematics) (H : State) (L : ℝ) (n k : ℕ) : Prop :=
  (fun x ↦ σ p q H x - RCLike.re (∑ i ∈ channels, C p q L x i * M p H L x i))
    =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1))

variable {σ : Process → Kinematics → State → ℝ × ℝ → ℝ}
  {C : Process → Kinematics → ℝ → ℝ × ℝ → ι → 𝕜}
  {M : Process → State → ℝ → ℝ × ℝ → ι → 𝕜}
  {channels : Finset ι} {p : Process} {q : Kinematics} {H : State} {L L₀ : ℝ} {n k : ℕ}

/-- Factorization is equivalent to an eventual absolute error bound on the predicted
cross section, with a single constant for the two expansion parameters. -/
theorem productionFactorization_iff :
    ProductionFactorization σ C M channels p q H L n k ↔
      ∃ K : ℝ, ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
        ‖σ p q H x - RCLike.re (∑ i ∈ channels, C p q L x i * M p H L x i)‖ ≤
          K * ‖x.1 ^ (n + 1) + x.2 ^ (k + 1)‖ :=
  Asymptotics.isBigO_iff

/-- A factorization bound at stronger orders gives the bound at any weaker orders. -/
theorem ProductionFactorization.mono
    (h : ProductionFactorization σ C M channels p q H L n k)
    {n' k' : ℕ} (hn : n' ≤ n) (hk : k' ≤ k) :
    ProductionFactorization σ C M channels p q H L n' k' := by
  refine Asymptotics.IsBigO.trans h ((Asymptotics.IsBigO.add_add
    (g₁ := fun x ↦ x.1 ^ (n' + 1)) (g₂ := fun x ↦ x.2 ^ (k' + 1)) ?_ ?_).congr' .rfl ?_)
  · exact (Asymptotics.isBigO_pow_pow (Nat.succ_le_succ hn)).comp_tendsto
      ((continuous_fst.tendsto (0 : ℝ × ℝ)).mono_left nhdsWithin_le_nhds)
  · exact (Asymptotics.isBigO_pow_pow (Nat.succ_le_succ hk)).comp_tendsto
      ((continuous_snd.tendsto (0 : ℝ × ℝ)).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hv, hα⟩ : 0 < x.1 ∧ 0 < x.2 := hx
    rw [Real.norm_of_nonneg (pow_nonneg hv.le _), Real.norm_of_nonneg (pow_nonneg hα.le _)]

/-- Given factorisation on the larger channel set, passing to a subset preserves the stated
accuracy exactly when the sum of omitted channel contributions satisfies the error bound. -/
theorem ProductionFactorization.iff_isBigO_sum_sdiff [DecidableEq ι] {retained : Finset ι}
    (h : ProductionFactorization σ C M channels p q H L n k) (hsub : retained ⊆ channels) :
    ProductionFactorization σ C M retained p q H L n k ↔
      (fun x ↦ RCLike.re (∑ i ∈ channels \ retained, C p q L x i * M p H L x i))
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
  unfold ProductionFactorization at h ⊢
  refine (Asymptotics.isBigO_congr ?_ .rfl).trans h.add_iff_right
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [← Finset.sum_sdiff hsub (f := fun i ↦ C p q L x i * M p H L x i), map_add]
    ring

/-- Dual evolution transfers factorization when the paired contributions of the two evolution
remainders obey the joint error bound. The coefficient remainder pairs with the actual
matrix elements at `L`, and the matrix-element remainder pairs with the evolved coefficients
from `L₀`. Thus the bound includes the product of the two remainders. -/
theorem productionFactorization_iff_of_dual_evolution_with_remainders [DecidableEq ι]
    (U V : ℝ × ℝ → Matrix channels channels 𝕜)
    (δC δM : ℝ × ℝ → channels → 𝕜)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (U x)ᵀ * V x = 1 ∧
      (fun i : channels ↦ C p q L x i) = U x *ᵥ (fun i : channels ↦ C p q L₀ x i) + δC x ∧
      (fun i : channels ↦ M p H L x i) = V x *ᵥ (fun i : channels ↦ M p H L₀ x i) + δM x)
    (hError : (fun x ↦ RCLike.re
        (δC x ⬝ᵥ (fun i : channels ↦ M p H L x i) +
          (U x *ᵥ (fun i : channels ↦ C p q L₀ x i)) ⬝ᵥ δM x))
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1))) :
    ProductionFactorization σ C M channels p q H L n k ↔
      ProductionFactorization σ C M channels p q H L₀ n k := by
  classical
  unfold ProductionFactorization
  refine (Asymptotics.isBigO_congr ?_ .rfl).trans hError.sub_iff_left
  filter_upwards [hRun] with x ⟨hDual, hC, hM⟩
  simp only [← Finset.sum_coe_sort channels]
  have hPair :
      (fun i : channels ↦ C p q L x i) ⬝ᵥ (fun i : channels ↦ M p H L x i) =
        (fun i : channels ↦ C p q L₀ x i) ⬝ᵥ (fun i : channels ↦ M p H L₀ x i) +
        δC x ⬝ᵥ (fun i : channels ↦ M p H L x i) +
        (U x *ᵥ (fun i : channels ↦ C p q L₀ x i)) ⬝ᵥ δM x := by
    rw [hC, add_dotProduct, hM, dotProduct_add,
      dotProduct_mulVec_eq_of_transpose_mul_eq_one hDual]
    abel
  change σ p q H x -
    RCLike.re ((fun i : channels ↦ C p q L x i) ⬝ᵥ (fun i : channels ↦ M p H L x i)) = _
  rw [hPair]
  simp only [map_add, dotProduct]
  ring

/-- Exact dual evolution preserves factorization. The evolution matrices may depend on the
expansion parameters and need only satisfy the duality and evolution identities near the limit. -/
theorem productionFactorization_iff_of_dual_evolution [DecidableEq ι]
    (U V : ℝ × ℝ → Matrix channels channels 𝕜)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (U x)ᵀ * V x = 1 ∧
      (fun i : channels ↦ C p q L x i) = U x *ᵥ (fun i : channels ↦ C p q L₀ x i) ∧
      (fun i : channels ↦ M p H L x i) = V x *ᵥ (fun i : channels ↦ M p H L₀ x i)) :
    ProductionFactorization σ C M channels p q H L n k ↔
      ProductionFactorization σ C M channels p q H L₀ n k := by
  refine productionFactorization_iff_of_dual_evolution_with_remainders U V 0 0 ?_ ?_
  · simpa only [Pi.zero_apply, add_zero] using hRun
  · simpa only [Pi.zero_apply, zero_dotProduct, dotProduct_zero, add_zero, map_zero] using
      Asymptotics.isBigO_zero (E' := ℝ) (fun x : ℝ × ℝ ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) _

end Factorization

section CutoffEvolution

variable {Process Kinematics State ι : Type*} [DecidableEq ι]
  {σ : Process → Kinematics → State → ℝ × ℝ → ℝ}
  {C : Process → Kinematics → ℝ → ℝ × ℝ → ι → ℝ}
  {M : Process → State → ℝ → ℝ × ℝ → ι → ℝ}
  {retained full : Finset ι} {p : Process} {q : Kinematics} {H : State} {L L₀ : ℝ} {n k : ℕ}

private theorem productionFactorization_iff_of_dual_evolution_of_subset
    (hsub : retained ⊆ full) (U V : ℝ × ℝ → Matrix full full ℝ)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (U x)ᵀ * V x = 1 ∧
      (fun i : full ↦ C p q L x i) = U x *ᵥ (fun i : full ↦ C p q L₀ x i) ∧
      (fun i : full ↦ M p H L x i) = V x *ᵥ (fun i : full ↦ M p H L₀ x i) ∧
      (∀ i j : full, i.val ∈ retained → j.val ∉ retained → U x i j = 0))
    (hMix : (fun x ↦ ∑ i : full, if i.val ∈ retained then 0 else
        (U x *ᵥ (fun j : full ↦ if j.val ∈ retained then C p q L₀ x j else 0)) i * M p H L x i)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1))) :
    ProductionFactorization σ C M retained p q H L n k ↔
      ProductionFactorization σ C M retained p q H L₀ n k := by
  unfold ProductionFactorization
  simp only [RCLike.re_to_real]
  refine (Asymptotics.isBigO_congr ?_ .rfl).trans hMix.add_iff_left
  filter_upwards [hRun] with x ⟨hDual, hC, hM, hTri⟩
  let c : full → ℝ := fun i ↦ if i.val ∈ retained then C p q L₀ x i else 0
  have restrict_sum (f : ι → ℝ) :
      ∑ i : full, (if i.val ∈ retained then f i else 0) = ∑ i ∈ retained, f i := by
    rw [Finset.sum_coe_sort full (fun i ↦ if i ∈ retained then f i else 0)]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hRetained (i : full) (hi : i.val ∈ retained) : (U x *ᵥ c) i = C p q L x i := by
    rw [congrFun hC i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ∈ retained
    · simp [c, hj]
    · simp [hTri i j hi hj]
  have hPair : (U x *ᵥ c) ⬝ᵥ (fun i : full ↦ M p H L x i) =
      c ⬝ᵥ (fun i : full ↦ M p H L₀ x i) := by
    rw [hM, dotProduct_mulVec_eq_of_transpose_mul_eq_one hDual]
  have hInitial : c ⬝ᵥ (fun i : full ↦ M p H L₀ x i) =
      ∑ i ∈ retained, C p q L₀ x i * M p H L₀ x i := by
    simpa only [c, dotProduct, ite_mul, zero_mul] using
      restrict_sum (fun i ↦ C p q L₀ x i * M p H L₀ x i)
  have hFinal : (U x *ᵥ c) ⬝ᵥ (fun i : full ↦ M p H L x i) =
      (∑ i ∈ retained, C p q L x i * M p H L x i) +
        ∑ i : full, if i.val ∈ retained then 0 else (U x *ᵥ c) i * M p H L x i := by
    rw [← restrict_sum (fun i ↦ C p q L x i * M p H L x i), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val ∈ retained
    · simp [hi, hRetained i hi]
    · simp [hi]
  rw [hFinal, hInitial] at hPair
  change _ = _ + ∑ i : full, if i.val ∈ retained then 0 else (U x *ᵥ c) i * M p H L x i
  linarith only [hPair]

end CutoffEvolution

section ConstantGenerator

variable {Process Kinematics State ι : Type*} {σ : Process → Kinematics → State → ℝ × ℝ → ℝ}
  {C : Process → Kinematics → ℝ → ℝ × ℝ → ι → ℝ}
  {M : Process → State → ℝ → ℝ × ℝ → ι → ℝ}
  {channels : Finset ι} {p : Process} {q : Kinematics} {H : State} {L L₀ : ℝ} {n k : ℕ}

/-- If the short-distance coefficients evolve by `γ` and the long-distance entries by
`-γᵀ` on the retained channels, factorisation to the stated orders holds at either scale
exactly when it holds at the other. The evolution assumptions are for the scale separation
`L - L₀`, and `γ x` may depend on the expansion parameters but is constant in log scale. -/
theorem productionFactorization_iff_of_eq_constantRenormalizationGroup
    (γ : ℝ × ℝ → Matrix channels channels ℝ)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (fun i : channels ↦ C p q L x i) =
        constantRenormalizationGroup (γ x) (L - L₀) (fun i : channels ↦ C p q L₀ x i) ∧
      (fun i : channels ↦ M p H L x i) =
        constantRenormalizationGroup (-(γ x)ᵀ) (L - L₀) (fun i : channels ↦ M p H L₀ x i)) :
    ProductionFactorization σ C M channels p q H L n k ↔
      ProductionFactorization σ C M channels p q H L₀ n k := by
  classical
  refine productionFactorization_iff_of_dual_evolution
    (fun x ↦ exp ((L - L₀) • γ x)) (fun x ↦ exp ((L - L₀) • -(γ x)ᵀ)) ?_
  filter_upwards [hRun] with x ⟨hC, hM⟩
  refine ⟨?_, hC.trans (constantRenormalizationGroup_apply _ _ _),
    hM.trans (constantRenormalizationGroup_apply _ _ _)⟩
  let G : Matrix channels channels ℝ := ((L - L₀) • γ x)ᵀ
  have hneg : (L - L₀) • -(γ x)ᵀ = -G := by simp [G]
  rw [← Matrix.exp_transpose, hneg]
  simpa [G] using (Matrix.exp_add_of_commute G (-G) (Commute.refl G).neg_right).symm

end ConstantGenerator

/-- A colour-labelled pair bilinear for velocity power counting. -/
structure ProductionBilinear where
  /-- The singlet or octet colour channel. -/
  color : ColorChannel
  /-- The total angular momentum. -/
  J : ℕ
  /-- The spin-orbital multiplet in the bilinear. -/
  multiplet : PairMultiplet J

/-- A power counting on a selected family of bilinears, with an ambient grading on all
colour-labelled multiplets against which the family can be checked for completeness. -/
@[ext]
structure ProductionPowerCounting (bilinears : Set ProductionBilinear)
    extends PowerCounting bilinears where
  /-- The physical grading, including for multiplets outside the selected family. -/
  ambientDeg : ProductionBilinear → ℕ × ℕ
  /-- A nonzero constant rescaling within the same colour and spin preserves the grading. -/
  ambientDeg_eq_of_smul {J : ℕ} (color : ColorChannel) (K K' : PairMultiplet J)
      {z : ℂ} (hz : z ≠ 0) (hK : K'.toLinearMap = z • K.toLinearMap) :
    ambientDeg ⟨color, J, K'⟩ = ambientDeg ⟨color, J, K⟩
  /-- The chosen family inherits the ambient grading. -/
  deg_eq (b : bilinears) : deg b = ambientDeg b.val
  /-- The momentum insertions count toward the velocity degree. -/
  momentumOrder_le (b : ProductionBilinear) : b.multiplet.momentumOrder ≤ (ambientDeg b).1

variable {bilinears : Set ProductionBilinear}

/-- An ordered pair of power-counted bilinears sharing a colour contraction. -/
@[ext]
structure ProductionChannel (bilinears : Set ProductionBilinear) where
  /-- The bilinear on the left of the hadron insertion. -/
  left : bilinears
  /-- The bilinear on the right of the hadron insertion. -/
  right : bilinears
  /-- Both sides of the production operator contract the same colour channel. -/
  color_eq : left.val.color = right.val.color

/-- The two bilinears have matching intrinsic parity and, for the singlet, matching
charge-conjugation sign. A momentum order `n` gives intrinsic parity `(-1)^(n + 1)`. -/
structure ProductionChannel.IsParityChargeEven (c : ProductionChannel bilinears) : Prop where
  /-- The two intrinsic parity signs agree. -/
  momentumOrder_mod_two_eq :
    c.left.val.multiplet.momentumOrder % 2 = c.right.val.multiplet.momentumOrder % 2
  /-- The two charge signs agree in the singlet. -/
  chargeOdd_eq_of_singlet : c.left.val.color = .singlet →
    c.left.val.multiplet.chargeOdd = c.right.val.multiplet.chargeOdd

/-- The symmetry test is decidable from the bilinear labels. -/
instance (c : ProductionChannel bilinears) : Decidable c.IsParityChargeEven :=
  decidable_of_iff
    (c.left.val.multiplet.momentumOrder % 2 = c.right.val.multiplet.momentumOrder % 2 ∧
      (c.left.val.color = .singlet →
        c.left.val.multiplet.chargeOdd = c.right.val.multiplet.chargeOdd))
    ⟨fun ⟨hP, hC⟩ ↦ ⟨hP, hC⟩, fun h ↦ ⟨h.momentumOrder_mod_two_eq, h.chargeOdd_eq_of_singlet⟩⟩

/-- The production word consists of the same two bilinears used in the matrix element. -/
def ProductionChannel.word (c : ProductionChannel bilinears) : FreeMonoid bilinears :=
  FreeMonoid.ofList [c.left, c.right]

/-- The grading of an ordered channel is the sum of its bilinear gradings. -/
@[simp]
theorem ProductionChannel.compositeDeg_word (deg : bilinears → ℕ × ℕ)
    (c : ProductionChannel bilinears) :
    compositeDeg deg c.word = deg c.left + deg c.right := by
  simp [compositeDeg_def, word]

/-- The two bilinears determine the ordered channel. -/
theorem ProductionChannel.word_injective :
    Function.Injective (ProductionChannel.word (bilinears := bilinears)) := by
  rintro ⟨l, r, _⟩ ⟨l', r', _⟩ h
  have hw := FreeMonoid.ofList.inj h
  simp only [List.cons.injEq] at hw
  obtain ⟨rfl, rfl, _⟩ := hw
  rfl

/-- All ordered production channels through total degree `d`, pulled back from the finite
truncation of the composite words. -/
noncomputable def ProductionChannel.truncation (P : PowerCounting bilinears) (d : ℕ) :
    Finset (ProductionChannel bilinears) :=
  (P.truncation d).preimage ProductionChannel.word ProductionChannel.word_injective.injOn

/-- A production channel is retained exactly when its word meets the cutoff. -/
@[simp]
theorem ProductionChannel.mem_truncation {P : PowerCounting bilinears} {d : ℕ}
    {c : ProductionChannel bilinears} :
    c ∈ ProductionChannel.truncation P d ↔ totalDegree (P.deg c.left + P.deg c.right) ≤ d := by
  rw [truncation, Finset.mem_preimage, PowerCounting.mem_truncation, compositeDeg_word]

/-- Raising the degree cutoff retains all previously retained ordered channels. -/
theorem ProductionChannel.truncation_mono (P : PowerCounting bilinears) :
    Monotone (ProductionChannel.truncation P) :=
  fun _ _ hd _ hc ↦ mem_truncation.mpr ((mem_truncation.mp hc).trans hd)

/-- A spin-summed production channel, with a choice of real or imaginary interference. -/
@[ext]
structure ScalarProductionChannel (bilinears : Set ProductionBilinear) where
  /-- The ordered bilinears contracted in the scalar operator. -/
  channel : ProductionChannel bilinears
  /-- A scalar contraction pairs equal total angular momenta. -/
  J_eq : channel.left.val.J = channel.right.val.J
  /-- Whether to extract the imaginary part of the ordered matrix element. -/
  imaginary : Bool

/-- The factor whose product with the ordered matrix element has the desired real part. -/
def ScalarProductionChannel.phase (c : ScalarProductionChannel bilinears) : ℂ :=
  if c.imaginary then -Complex.I else 1

/-- The phase converts real or imaginary interference into a real-part extraction. -/
theorem ScalarProductionChannel.phase_def (c : ScalarProductionChannel bilinears) :
    c.phase = if c.imaginary then -Complex.I else 1 := (rfl)

/-- The kernel coefficients of the Hermitian part of the phase-weighted scalar operator, before
evaluating the fields. Each index consists of a momentum word and two Pauli matrix indices. -/
noncomputable def ScalarProductionChannel.hermitianCoefficients
    (c : ScalarProductionChannel bilinears) (color : ColorChannel)
    (a b : List (Fin 3) × Fin 2 × Fin 2) : ℂ :=
  let K := c.channel.left.val.multiplet
  let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
  if color = c.channel.left.val.color then
    ∑ m, (c.phase * K.kernel m a.1 a.2.1 a.2.2 * star (K'.kernel m b.1 b.2.1 b.2.2) +
      star c.phase * K'.kernel m a.1 a.2.1 a.2.2 * star (K.kernel m b.1 b.2.1 b.2.2)) / 2
  else 0

/-- Evaluate a coefficient of the Hermitian kernel in the momentum and Pauli indices. -/
theorem ScalarProductionChannel.hermitianCoefficients_apply (c : ScalarProductionChannel bilinears)
    (color : ColorChannel) (a b : List (Fin 3) × Fin 2 × Fin 2) :
    c.hermitianCoefficients color a b =
    let K := c.channel.left.val.multiplet
    let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
    if color = c.channel.left.val.color then
      ∑ m, (c.phase * K.kernel m a.1 a.2.1 a.2.2 * star (K'.kernel m b.1 b.2.1 b.2.2) +
        star c.phase * K'.kernel m a.1 a.2.1 a.2.2 * star (K.kernel m b.1 b.2.1 b.2.2)) / 2
    else 0 := (rfl)

/-- The formal Hermitian scalar production operators through degree `d`. The two bilinears
may be any colour-labelled multiplets with matching colour and spin. -/
noncomputable def gradedProductionOperators (deg : ProductionBilinear → ℕ × ℕ) (d : ℕ) :
    Submodule ℝ (ColorChannel → (List (Fin 3) × Fin 2 × Fin 2) →
      (List (Fin 3) × Fin 2 × Fin 2) → ℂ) :=
  Submodule.span ℝ (ScalarProductionChannel.hermitianCoefficients ''
    {c : ScalarProductionChannel (Set.univ : Set ProductionBilinear) |
      totalDegree (deg c.channel.left.val + deg c.channel.right.val) ≤ d})

/-- A real basis of formal Hermitian scalar production kernels for a power counting on their
bilinears. It spans the ambient graded operator space at every cutoff through `maxDegree`.
Independence excludes zero kernels and redundant formal orderings. Using these channels as
independent represented coordinates additionally requires linear independence of their represented
operators. -/
structure ProductionBasis (P : ProductionPowerCounting bilinears) (maxDegree : ℕ) where
  /-- The scalar production channels representing the basis operators. -/
  channels : Set (ScalarProductionChannel bilinears)
  /-- The Hermitian kernel coefficients form an independent family over the reals. -/
  independent : LinearIndependent ℝ (fun c : channels ↦ c.val.hermitianCoefficients)
  /-- The retained basis spans the ambient space, including sectors outside the chosen family. -/
  spanning (d : ℕ) (hd : d ≤ maxDegree) :
    Submodule.span ℝ (ScalarProductionChannel.hermitianCoefficients ''
      {b ∈ channels | b.channel ∈ ProductionChannel.truncation P.toPowerCounting d}) =
        gradedProductionOperators P.ambientDeg d

namespace ProductionBasis

variable {P : ProductionPowerCounting bilinears} {maxDegree : ℕ}
  (basis : ProductionBasis P maxDegree)

/-- The scalar basis operators through total degree `d`. -/
noncomputable def truncation (d : ℕ) : Finset basis.channels :=
  ((ProductionChannel.truncation P.toPowerCounting d) ×ˢ (Finset.univ : Finset Bool)).preimage
    (fun c ↦ (c.val.channel, c.val.imaginary))
    (fun ⟨⟨_, _, _⟩, _⟩ _ ⟨⟨_, _, _⟩, _⟩ _ h ↦ by
      injection h with h₁ h₂
      subst_vars
      rfl)

/-- A scalar basis operator is retained exactly when its word meets the cutoff. -/
@[simp]
theorem mem_truncation {d : ℕ} {c : basis.channels} :
    c ∈ basis.truncation d ↔
      totalDegree (P.deg c.val.channel.left + P.deg c.val.channel.right) ≤ d := by
  simp [truncation]

/-- Within the certified range, the truncation spans the ambient formal Hermitian kernels. -/
theorem span_truncation {d : ℕ} (hd : d ≤ maxDegree) :
    Submodule.span ℝ (Set.range fun c : basis.truncation d ↦ c.val.val.hermitianCoefficients) =
      gradedProductionOperators P.ambientDeg d := by
  rw [← basis.spanning d hd]
  congr 1
  ext f
  constructor
  · rintro ⟨⟨⟨c, hc⟩, hd⟩, rfl⟩
    exact ⟨c, ⟨hc, ProductionChannel.mem_truncation.mpr (basis.mem_truncation.mp hd)⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hd⟩, rfl⟩
    have hm := (basis.mem_truncation (c := ⟨c, hc⟩)).mpr
      (ProductionChannel.mem_truncation.mp hd)
    exact ⟨⟨⟨c, hc⟩, hm⟩, rfl⟩

/-- Raising the degree cutoff retains every previously retained scalar basis operator. -/
theorem truncation_mono : Monotone basis.truncation :=
  fun _ _ hd _ hc ↦ basis.mem_truncation.mpr ((basis.mem_truncation.mp hc).trans hd)

end ProductionBasis

/-- Evaluate the power sum with coefficients `a` through degree `k` in the hard coupling. -/
noncomputable def hardCouplingPolynomial (a : ℕ → ℝ) (k : ℕ) (α : ℝ) : ℝ :=
  (PowerSeries.trunc (k + 1) (PowerSeries.mk a)).eval α

/-- Evaluate the truncation as the sum of its retained powers. -/
theorem hardCouplingPolynomial_apply (a : ℕ → ℝ) (k : ℕ) (α : ℝ) :
    hardCouplingPolynomial a k α = ∑ j ∈ Finset.range (k + 1), a j * α ^ j := by
  simp [hardCouplingPolynomial, PowerSeries.eval_trunc]

/-- The coefficient function differs from its specified power sum by order `k + 1`. -/
def IsHardCouplingExpansion (f : ℝ → ℝ) (a : ℕ → ℝ) (k : ℕ) : Prop :=
  ApproximatesToOrder f (hardCouplingPolynomial a k) (k + 1)

/-- The specified expansion is equivalent to its one-sided remainder estimate. -/
theorem isHardCouplingExpansion_iff (f : ℝ → ℝ) (a : ℕ → ℝ) (k : ℕ) :
    IsHardCouplingExpansion f a k ↔
      (fun α ↦ f α - hardCouplingPolynomial a k α) =O[𝓝[Set.Ioi 0] (0 : ℝ)]
        (fun α ↦ α ^ (k + 1)) := by
  unfold IsHardCouplingExpansion
  exact approximatesToOrder_def

/-- A real short-distance coefficient has a polynomial expansion through degree `k` in the
hard coupling, with a remainder of order `k + 1` as the coupling tends to zero from above. -/
def HasHardCouplingExpansion (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ a : ℕ → ℝ, IsHardCouplingExpansion f a k

/-- The hard-coupling expansion is a finite power sum with a coupling-only remainder bound. -/
theorem hasHardCouplingExpansion_iff (f : ℝ → ℝ) (k : ℕ) :
    HasHardCouplingExpansion f k ↔ ∃ a : ℕ → ℝ,
      (fun α ↦ f α - ∑ j ∈ Finset.range (k + 1), a j * α ^ j)
        =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun α ↦ α ^ (k + 1)) := by
  simp only [HasHardCouplingExpansion, isHardCouplingExpansion_iff, hardCouplingPolynomial_apply]

namespace HasHardCouplingExpansion

variable {f g : ℝ → ℝ} {k : ℕ}

/-- A constant coefficient has an exact expansion at every order. -/
theorem const (r : ℝ) : HasHardCouplingExpansion (fun _ ↦ r) k := by
  refine ⟨fun j ↦ if j = 0 then r else 0, ?_⟩
  simpa [IsHardCouplingExpansion, approximatesToOrder_def, hardCouplingPolynomial_apply,
    ite_mul, Finset.sum_ite_eq'] using
    (Asymptotics.isBigO_zero _ _ :
      (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun α ↦ α ^ (k + 1)))

/-- The zero coefficient has an exact expansion at every order. -/
theorem zero : HasHardCouplingExpansion (fun _ ↦ 0) k :=
  const 0

/-- Adding coefficients adds their expansions through the same order. -/
theorem add (hf : HasHardCouplingExpansion f k) (hg : HasHardCouplingExpansion g k) :
    HasHardCouplingExpansion (fun α ↦ f α + g α) k := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun j ↦ a j + b j, ?_⟩
  simp only [isHardCouplingExpansion_iff, hardCouplingPolynomial_apply] at ha hb ⊢
  convert ha.add hb using 1
  ext α
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Multiplying a coefficient by a real constant scales its expansion. -/
theorem const_mul (hf : HasHardCouplingExpansion f k) (r : ℝ) :
    HasHardCouplingExpansion (fun α ↦ r * f α) k := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun j ↦ r * a j, ?_⟩
  simp only [isHardCouplingExpansion_iff, hardCouplingPolynomial_apply] at ha ⊢
  convert ha.const_mul_left r using 1
  ext α
  simp only [mul_sub, Finset.mul_sum, mul_assoc]

/-- A finite sum of coefficients with expansions through a common order has such an expansion. -/
theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, HasHardCouplingExpansion (F i) k) :
    HasHardCouplingExpansion (fun α ↦ ∑ i ∈ s, F i α) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (k := k)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end HasHardCouplingExpansion

/-- A coefficient with a hard-coupling expansion is bounded as the coupling tends to zero. -/
theorem IsHardCouplingExpansion.isBigO_one {f : ℝ → ℝ} {a : ℕ → ℝ} {k : ℕ}
    (h : IsHardCouplingExpansion f a k) : f =O[𝓝[Set.Ioi 0] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  refine PowerSeries.isBigO_one_of_isBigO_sub_eval_trunc (w := id) (P := PowerSeries.mk a)
    (N := k + 1) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
  have hr := (isHardCouplingExpansion_iff ..).mp h
  unfold hardCouplingPolynomial at hr
  exact hr

private theorem tendsto_snd_nhdsWithin_pos :
    Tendsto Prod.snd (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)) (𝓝[Set.Ioi 0] (0 : ℝ)) := by
  rw [← @Prod.mk_zero_zero ℝ ℝ _ _, nhdsWithin_prod_eq]
  exact Filter.tendsto_snd

section NRQCD

variable {P : ProductionPowerCounting bilinears}
  {Process Kinematics Hadron OutState V A : Type*} {N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {outState : OutState → V} {contains : Hadron → OutState → Prop}
  {hadronSector : Hadron → Submodule ℂ V} {vacuumSector : Submodule ℂ V}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (out : NRQCDProductionRepresentation Process (A := A) (N := N)
    outState contains hadronSector vacuumSector)

/-- The Hermitian scalar production operator with the full tagged-hadron insertion. -/
noncomputable def ScalarProductionChannel.hermitianOperator
    (c : ScalarProductionChannel bilinears) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : A :=
  let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
  selfAdjointPart ℝ (c.phase • kernelProduction (out.DL L x) (out.DR L x) (out.χdag L x)
    (out.ψ L x) c.channel.left.val.color (out.insertion H).val c.channel.left.val.multiplet.kernel
    K'.kernel)

/-- The operator is the self-adjoint part of the phase-weighted magnetic contraction. -/
theorem ScalarProductionChannel.hermitianOperator_def
    (c : ScalarProductionChannel bilinears) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
    c.hermitianOperator out H L x =
      selfAdjointPart ℝ (c.phase • kernelProduction (out.DL L x) (out.DR L x) (out.χdag L x)
        (out.ψ L x) c.channel.left.val.color (out.insertion H).val
        c.channel.left.val.multiplet.kernel K'.kernel) :=
  (rfl)

variable [PartialOrder A] [StarOrderedRing A]

/-- The ordered spin-summed matrix element, before taking its Hermitian component. -/
noncomputable def ScalarProductionChannel.matrixElement
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : ℂ :=
  let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
  longDistanceMatrixElement (out.vacuumExpectation p) (out.DL L x) (out.DR L x)
    (out.χdag L x) (out.ψ L x) c.channel.left.val.color (out.insertion H).val
    c.channel.left.val.multiplet.kernel K'.kernel

/-- The ordered scalar entry evaluates the two matching magnetic kernel families with the
full tagged-hadron projection inserted. -/
theorem ScalarProductionChannel.matrixElement_def
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    c.matrixElement out p H L x =
      longDistanceMatrixElement (out.vacuumExpectation p) (out.DL L x) (out.DR L x)
        (out.χdag L x) (out.ψ L x) c.channel.left.val.color (out.insertion H).val
        c.channel.left.val.multiplet.kernel
        (c.J_eq.symm ▸ c.channel.right.val.multiplet : PairMultiplet c.channel.left.val.J).kernel :=
  (rfl)

/-- The matrix element of the chosen Hermitian scalar operator, with the normalization of
`longDistanceMatrixElement`. -/
noncomputable def ScalarProductionChannel.hermitianMatrixElement
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  (c.phase * c.matrixElement out p H L x).re

/-- Apply the channel phase before taking the real part of its ordered matrix element. -/
theorem ScalarProductionChannel.hermitianMatrixElement_def
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    c.hermitianMatrixElement out p H L x =
      (c.phase * c.matrixElement out p H L x).re := (rfl)

/-- The vacuum expectation of the Hermitian part of the phase-weighted operator is real
and equals the extracted interference component. -/
theorem ScalarProductionChannel.vacuumExpectation_hermitianOperator
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    out.vacuumExpectation p (c.hermitianOperator out H L x) =
      (c.hermitianMatrixElement out p H L x : ℂ) := by
  rw [hermitianOperator_def, PositiveLinearMap.map_selfAdjointPart,
    hermitianMatrixElement_def, matrixElement_def,
    longDistanceMatrixElement_apply, map_smul, smul_eq_mul]

/-- For a diagonal channel the real component is nonnegative and the imaginary component
vanishes, so either choice gives a nonnegative matrix element. -/
theorem ScalarProductionChannel.hermitianMatrixElement_nonneg
    (c : ScalarProductionChannel bilinears)
    (hc : c.channel.left = c.channel.right) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    0 ≤ c.hermitianMatrixElement out p H L x := by
  obtain ⟨⟨b, b', _⟩, _, im⟩ := c
  dsimp only at hc
  subst b'
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp
    (longDistanceMatrixElement_self_nonneg (out.vacuumExpectation p) (out.DL L x) (out.DR L x)
      (out.χdag L x) (out.ψ L x) (out.insertion H).property.nonneg
      b.val.color b.val.multiplet.kernel)
  cases im
  · simpa [hermitianMatrixElement_def, matrixElement_def, phase_def] using hre
  · simp [hermitianMatrixElement_def, matrixElement_def, phase_def, Complex.mul_re, ← him]

/-- A scalar channel with mismatched parity or singlet charge sign has vanishing ordered
matrix element under the corresponding covariance and invariance hypotheses at `x`. -/
theorem ScalarProductionChannel.matrixElement_eq_zero_of_not_isParityChargeEven
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (θP θC : A →⋆ₐ[ℂ] A)
    (hParity : ∀ (c : ColorChannel) (a : c.BilinearIndex N) w S,
      θP (pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        w (c.bilinearMatrix N a) S) =
        (-1 : ℂ) ^ (w.length + 1) • pairAnnihilationBilinear (out.DL L x) (out.DR L x)
          (out.χdag L x) (out.ψ L x) w (c.bilinearMatrix N a) S)
    (hCharge : ∀ w S, θC (pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x)
      (out.ψ L x) w 1 S) = pairAnnihilationBilinear (out.DL L x) (out.DR L x)
        (out.χdag L x) (out.ψ L x) w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (hP : θP (out.insertion H).val = (out.insertion H).val)
    (hC : θC (out.insertion H).val = (out.insertion H).val)
    (hVP : ∀ a, out.vacuumExpectation p (θP a) = out.vacuumExpectation p a)
    (hVC : ∀ a, out.vacuumExpectation p (θC a) = out.vacuumExpectation p a)
    (hc : ¬ c.channel.IsParityChargeEven) :
    c.matrixElement out p H L x = 0 := by
  obtain ⟨⟨⟨⟨color, J, K⟩, hl⟩, ⟨⟨color', J', K'⟩, hr⟩, hcolor⟩, hJ, im⟩ := c
  dsimp only at hJ
  subst J'
  rw [ScalarProductionChannel.matrixElement_def]
  by_cases hp : K.momentumOrder % 2 = K'.momentumOrder % 2
  · have hcharge : color = .singlet ∧ K.chargeOdd ≠ K'.chargeOdd := by
      by_contra hn
      exact hc ⟨hp, fun hs ↦ not_not.mp fun hd ↦ hn ⟨hs, hd⟩⟩
    obtain ⟨rfl, hodd⟩ := hcharge
    exact longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne
      (out.vacuumExpectation p) (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
      θC K K' id id _ hCharge hC hVC hodd
  · exact longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne
      (out.vacuumExpectation p) (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
      θP color (hParity color) K K' id id _ hP hVP hp

variable {maxDegree : ℕ} (basis : ProductionBasis P maxDegree)
  (σ : Process → Kinematics → Hadron → ℝ × ℝ → ℝ)
  (C : Process → Kinematics → ℝ → ℝ → basis.channels → ℝ)
  (a : Process → Kinematics → ℝ → basis.channels → ℕ → ℝ)

/-- The spin-summed NRQCD production hypothesis for local operators, with real short-distance
coefficients depending on the hard coupling independently of the relative velocity. The sum
takes the Hermitian scalar relative-momentum kernels through total degree `d`.
The degree-`n` truncation uses `d = n`. The two orders can also be varied separately,
since the cutoff includes the inverse-mass degree while the error only varies in velocity
and hard coupling. Contributions from other operators must fit within this error. Each
retained coefficient must have the specified expansion through order `k` in the hard
coupling. The pairing uses these polynomials, so the error bound applies to the order-`k`
prediction. The cutoff must be within the certified range of the formal basis. -/
def LocalNRQCDProductionFactorization
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n k : ℕ) : Prop :=
  d ≤ maxDegree ∧
  (∀ c ∈ basis.truncation d, IsHardCouplingExpansion (fun α ↦ C p q L α c) (a p q L c) k) ∧
  ProductionFactorization σ (fun p q L x c ↦ hardCouplingPolynomial (a p q L c) k x.2)
    (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
    (basis.truncation d) p q H L n k

/-- The local hypothesis combines a certified cutoff, coefficient expansions, and finite-channel
factorization in the truncated Hermitian basis. -/
theorem localNRQCDProductionFactorization_iff
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n k : ℕ) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d n k ↔
      d ≤ maxDegree ∧ (∀ c ∈ basis.truncation d,
        IsHardCouplingExpansion (fun α ↦ C p q L α c) (a p q L c) k) ∧
      ProductionFactorization σ (fun p q L x c ↦ hardCouplingPolynomial (a p q L c) k x.2)
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        (basis.truncation d) p q H L n k := Iff.rfl

private theorem productionFactorization_hardCouplingPolynomial_iff
    {p : Process} {q : Kinematics} {H : Hadron} {L : ℝ} {d n k : ℕ}
    (hExpansion : ∀ c ∈ basis.truncation d,
      IsHardCouplingExpansion (fun α ↦ C p q L α c) (a p q L c) k)
    (hBounded : ∀ c ∈ basis.truncation d,
      (fun x ↦ c.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun _ ↦ (1 : ℝ))) :
    ProductionFactorization σ (fun p q L x c ↦ hardCouplingPolynomial (a p q L c) k x.2)
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        (basis.truncation d) p q H L n k ↔
      ProductionFactorization σ (fun p q L x c ↦ C p q L x.2 c)
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        (basis.truncation d) p q H L n k := by
  have hRemainder : (fun x : ℝ × ℝ ↦ ∑ c ∈ basis.truncation d,
      (C p q L x.2 c - hardCouplingPolynomial (a p q L c) k x.2) *
        c.val.hermitianMatrixElement out p H L x)
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.2 ^ (k + 1)) := by
    refine Asymptotics.IsBigO.fun_sum fun c hc ↦ ?_
    simpa only [Function.comp_apply, mul_one] using
      (((isHardCouplingExpansion_iff ..).mp (hExpansion c hc)).comp_tendsto
        tendsto_snd_nhdsWithin_pos).mul (hBounded c hc)
  have hJoint : (fun x : ℝ × ℝ ↦ x.2 ^ (k + 1))
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
    refine Asymptotics.IsBigOWith.isBigO (c := 1) (Asymptotics.IsBigOWith.of_bound ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hv, hα⟩ : 0 < x.1 ∧ 0 < x.2 := hx
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg hα.le _), Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (pow_nonneg hv.le _)
  unfold ProductionFactorization
  simp only [RCLike.re_to_real]
  refine (Asymptotics.isBigO_congr ?_ .rfl).trans (hRemainder.trans hJoint).add_iff_left
  exact Eventually.of_forall fun x ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring

/-- Dual evolution on the larger finite channel set transfers the order-`k` local hypothesis
under the stated velocity bounds. The coefficient evolution is block lower triangular at the cutoff.
Each omitted matrix element obeys the velocity component of its grading at `L`. Each
mixing entry from a retained channel into an omitted channel has a specified velocity
order. Together those orders suppress each leakage term to order `n + 1`. Bounded retained
matrix elements control the error from replacing each coefficient by its hard-coupling
polynomial at both scales. -/
theorem LocalNRQCDProductionFactorization.iff_of_dual_evolution
    [DecidableEq basis.channels] {p : Process} {q : Kinematics} {H : Hadron}
    {L L₀ : ℝ} {d dFull n k : ℕ} (hd : d ≤ dFull)
    (U V : ℝ × ℝ → Matrix (basis.truncation dFull) (basis.truncation dFull) ℝ)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (U x)ᵀ * V x = 1 ∧
      (fun i : basis.truncation dFull ↦ C p q L x.2 i) =
        U x *ᵥ (fun i : basis.truncation dFull ↦ C p q L₀ x.2 i) ∧
      (fun i : basis.truncation dFull ↦ i.val.val.hermitianMatrixElement out p H L x) =
        V x *ᵥ (fun i : basis.truncation dFull ↦ i.val.val.hermitianMatrixElement out p H L₀ x) ∧
      (∀ i j : basis.truncation dFull, i.val ∈ basis.truncation d →
        j.val ∉ basis.truncation d → U x i j = 0))
    (mixOrder : basis.truncation dFull → basis.truncation dFull → ℕ)
    (hMixing : ∀ i j : basis.truncation dFull, i.val ∉ basis.truncation d →
      j.val ∈ basis.truncation d →
      (fun x ↦ U x i j) =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)]
        (fun x ↦ x.1 ^ mixOrder i j))
    (hOmitted : ∀ i : basis.truncation dFull, i.val ∉ basis.truncation d →
      (fun x ↦ i.val.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)]
          (fun x ↦ x.1 ^ (P.deg i.val.val.channel.left + P.deg i.val.val.channel.right).1))
    (hOrder : ∀ i j : basis.truncation dFull, i.val ∉ basis.truncation d →
      j.val ∈ basis.truncation d →
      n + 1 ≤ mixOrder i j + (P.deg i.val.val.channel.left + P.deg i.val.val.channel.right).1)
    (hBounded : ∀ l ∈ ({L, L₀} : Set ℝ), ∀ c ∈ basis.truncation d,
      (fun x ↦ c.val.hermitianMatrixElement out p H l x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun _ ↦ (1 : ℝ)))
    (hExpansion :
      (∀ c ∈ basis.truncation d,
        IsHardCouplingExpansion (fun α ↦ C p q L α c) (a p q L c) k) ↔
      (∀ c ∈ basis.truncation d,
        IsHardCouplingExpansion (fun α ↦ C p q L₀ α c) (a p q L₀ c) k)) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d n k ↔
      LocalNRQCDProductionFactorization out basis σ C a p q H L₀ d n k := by
  unfold LocalNRQCDProductionFactorization
  rw [← hExpansion]
  refine and_congr_right fun _ ↦ and_congr_right fun h ↦ ?_
  have hPower (m : ℕ) (hm : n + 1 ≤ m) : (fun x : ℝ × ℝ ↦ x.1 ^ m)
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
    refine ((Asymptotics.isBigO_pow_pow hm).comp_tendsto
      ((continuous_fst.tendsto (0 : ℝ × ℝ)).mono_left nhdsWithin_le_nhds)).trans ?_
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hv, hα⟩ : 0 < x.1 ∧ 0 < x.2 := hx
    rw [Function.comp_apply, one_mul, Real.norm_of_nonneg (pow_nonneg hv.le _),
      Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (pow_nonneg hα.le _)
  have hMix : (fun x ↦ ∑ i : basis.truncation dFull, if i.val ∈ basis.truncation d then 0 else
        (U x *ᵥ (fun j : basis.truncation dFull ↦
          if j.val ∈ basis.truncation d then C p q L₀ x.2 j else 0)) i *
          i.val.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
    refine Asymptotics.IsBigO.fun_sum fun i _ ↦ ?_
    by_cases hi : i.val ∈ basis.truncation d
    · simp only [ite_eq_left hi]
      exact Asymptotics.isBigO_zero _ _
    simp only [ite_eq_right hi, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Asymptotics.IsBigO.fun_sum fun j _ ↦ ?_
    by_cases hj : j.val ∈ basis.truncation d
    · simp only [ite_eq_left hj]
      have hCoeff := ((hExpansion.mp h j.val hj).isBigO_one).comp_tendsto tendsto_snd_nhdsWithin_pos
      refine Asymptotics.IsBigO.trans ?_ (hPower _ (hOrder i j hi hj))
      simpa only [Function.comp_apply, mul_one, ← pow_add] using
        ((hMixing i j hi hj).mul hCoeff).mul (hOmitted i hi)
    · simp only [ite_eq_right hj, mul_zero, zero_mul]
      exact Asymptotics.isBigO_zero _ _
  have hTransfer := productionFactorization_iff_of_dual_evolution_of_subset
    (σ := σ) (C := fun p q l x c ↦ C p q l x.2 c)
    (M := fun p H l x c ↦ c.val.hermitianMatrixElement out p H l x)
    (p := p) (q := q) (H := H) (L := L) (L₀ := L₀) (n := n) (k := k)
    (basis.truncation_mono hd) U V hRun hMix
  exact (productionFactorization_hardCouplingPolynomial_iff out basis σ C a
    (n := n) h (hBounded L (by simp))).trans
      (hTransfer.trans (productionFactorization_hardCouplingPolynomial_iff out basis σ C a
        (n := n) (hExpansion.mp h) (hBounded L₀ (by simp))).symm)

/-- If parity and charge conjugation preserve the tagged insertion and the vacuum and the
monomial bilinears obey the stated transformation laws, the finite sum may be restricted to
the parity-even and charge-even (in the singlet) basis operators. The bilinear covariance
assumptions need only hold eventually in the joint expansion limit. The coefficient expansion
conditions continue to apply to all retained basis channels. -/
theorem LocalNRQCDProductionFactorization.iff_filter_isParityChargeEven
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n k : ℕ) (θP θC : A →⋆ₐ[ℂ] A)
    (hParity : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      ∀ (c : ColorChannel) (a : c.BilinearIndex N) w S,
        θP (pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
          w (c.bilinearMatrix N a) S) =
          (-1 : ℂ) ^ (w.length + 1) • pairAnnihilationBilinear (out.DL L x) (out.DR L x)
            (out.χdag L x) (out.ψ L x) w (c.bilinearMatrix N a) S)
    (hCharge : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      ∀ w S, θC (pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        w 1 S) = pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
          w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (hP : θP (out.insertion H).val = (out.insertion H).val)
    (hC : θC (out.insertion H).val = (out.insertion H).val)
    (hVP : ∀ a, out.vacuumExpectation p (θP a) = out.vacuumExpectation p a)
    (hVC : ∀ a, out.vacuumExpectation p (θC a) = out.vacuumExpectation p a) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d n k ↔
      d ≤ maxDegree ∧ (∀ c ∈ basis.truncation d,
        IsHardCouplingExpansion (fun α ↦ C p q L α c) (a p q L c) k) ∧
      ProductionFactorization σ (fun p q L x c ↦ hardCouplingPolynomial (a p q L c) k x.2)
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        ((basis.truncation d).filter fun c ↦ c.val.channel.IsParityChargeEven) p q H L n k := by
  rw [localNRQCDProductionFactorization_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  unfold ProductionFactorization
  refine Asymptotics.isBigO_congr ?_ .rfl
  filter_upwards [hParity, hCharge] with x hParity hCharge
  apply congrArg (fun z : ℝ ↦ σ p q H x - RCLike.re z)
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hout ↦ ?_
  have heven : ¬ c.val.channel.IsParityChargeEven := fun h ↦
    hout (Finset.mem_filter.mpr ⟨hc, h⟩)
  rw [ScalarProductionChannel.hermitianMatrixElement_def]
  rw [c.val.matrixElement_eq_zero_of_not_isParityChargeEven out p H L x θP θC
    hParity hCharge hP hC hVP hVC heven]
  simp

/-- At fixed error orders, lowering the total-degree cutoff preserves NRQCD factorisation exactly
when the sum of omitted matrix elements, weighted by their coefficients, obeys the same bound. -/
theorem LocalNRQCDProductionFactorization.iff_isBigO_sum_sdiff
    [DecidableEq basis.channels] {p : Process} {q : Kinematics} {H : Hadron} {L : ℝ} {d₁ d₂ n k : ℕ}
    (h : LocalNRQCDProductionFactorization out basis σ C a p q H L d₂ n k)
    (hd : d₁ ≤ d₂) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d₁ n k ↔
      (fun x ↦ ∑ c ∈ basis.truncation d₂ \ basis.truncation d₁,
        hardCouplingPolynomial (a p q L c) k x.2 * c.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
  rw [localNRQCDProductionFactorization_iff] at h ⊢
  have hsub := basis.truncation_mono hd
  rw [and_iff_right (hd.trans h.1), and_iff_right (fun c hc ↦ h.2.1 c (hsub hc))]
  simpa only [RCLike.re_to_real] using
    ProductionFactorization.iff_isBigO_sum_sdiff h.2.2 hsub

end NRQCD

end EpsilonEridani.QFT.Quarkonium

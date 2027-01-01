/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.Production.Basis
public import EpsilonEridani.Mathematics.Analysis.Asymptotics.ApproximatesToOrder.Polynomial
public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Group.ConstantGenerator
import EpsilonEridani.Mathematics.Data.Matrix.Mul
import EpsilonEridani.Mathematics.Analysis.Asymptotics.TruncatedExpansion
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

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
projects onto the physical outgoing rest-frame sector for singlets and the gauge-fixed
intermediate rest-frame sector for octets. The matrix elements have no
spin or colour average.
The represented theory supplies a normalized rotation-invariant vacuum for each process,
and rotations fix the represented magnetic contraction on the Hilbert space. Parity and
singlet charge conjugation discard odd interference when the bilinears are covariant and
the insertion and vacuum expectation are invariant. The octet matrix elements use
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

/-- The joint velocity and coupling remainder scale of the local hypothesis. -/
def productionRemainder (n k : ℕ) (x : ℝ × ℝ) : ℝ :=
  x.1 ^ (n + 1) + x.2 ^ (k + 1)

section Factorization

variable {Process Kinematics State ι 𝕜 : Type*} [RCLike 𝕜]

/-- The finite-channel production hypothesis at reaction `p`, kinematic point `q`, state `H`, and
logarithmic factorisation scale `L = log μF`. The inputs to `σ`, `C`, and `M` include the
pair `(v, αs)`. The long-distance matrix elements are shared across kinematic points.
The explicit remainder scale bounds the error as both parameters approach zero from above,
with reaction, point, state and scale fixed. The prediction is the real part of the
bilinear pairing. -/
def ProductionFactorization
    (σ : Process → Kinematics → State → ℝ × ℝ → ℝ)
    (C : Process → Kinematics → ℝ → ℝ × ℝ → ι → 𝕜)
    (M : Process → State → ℝ → ℝ × ℝ → ι → 𝕜)
    (channels : Finset ι) (p : Process) (q : Kinematics) (H : State) (L : ℝ)
    (remainder : ℝ × ℝ → ℝ) : Prop :=
  (fun x ↦ σ p q H x - RCLike.re (∑ i ∈ channels, C p q L x i * M p H L x i))
    =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] remainder

variable {σ : Process → Kinematics → State → ℝ × ℝ → ℝ}
  {C : Process → Kinematics → ℝ → ℝ × ℝ → ι → 𝕜}
  {M : Process → State → ℝ → ℝ × ℝ → ι → 𝕜}
  {channels : Finset ι} {p : Process} {q : Kinematics} {H : State} {L L₀ : ℝ}
  {remainder : ℝ × ℝ → ℝ}

/-- Factorization is equivalent to an eventual absolute error bound on the predicted
cross section, with a single constant for the two expansion parameters. -/
theorem productionFactorization_iff :
    ProductionFactorization σ C M channels p q H L remainder ↔
      ∃ K : ℝ, ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
        ‖σ p q H x - RCLike.re (∑ i ∈ channels, C p q L x i * M p H L x i)‖ ≤
          K * ‖remainder x‖ :=
  Asymptotics.isBigO_iff

/-- Increasing the remainder in the Big-O preorder preserves factorization. -/
theorem ProductionFactorization.mono
    (h : ProductionFactorization σ C M channels p q H L remainder)
    {r : ℝ × ℝ → ℝ}
    (hr : remainder =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] r) :
    ProductionFactorization σ C M channels p q H L r :=
  Asymptotics.IsBigO.trans h hr

/-- Given factorisation on the larger channel set, passing to a subset preserves the stated
accuracy exactly when the sum of omitted channel contributions satisfies the error bound. -/
theorem ProductionFactorization.iff_isBigO_sum_sdiff [DecidableEq ι] {retained : Finset ι}
    (h : ProductionFactorization σ C M channels p q H L remainder) (hsub : retained ⊆ channels) :
    ProductionFactorization σ C M retained p q H L remainder ↔
      (fun x ↦ RCLike.re (∑ i ∈ channels \ retained, C p q L x i * M p H L x i))
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] remainder := by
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
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] remainder) :
    ProductionFactorization σ C M channels p q H L remainder ↔
      ProductionFactorization σ C M channels p q H L₀ remainder := by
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
  rw [← dotProduct, hPair]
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
    ProductionFactorization σ C M channels p q H L remainder ↔
      ProductionFactorization σ C M channels p q H L₀ remainder := by
  refine productionFactorization_iff_of_dual_evolution_with_remainders U V 0 0 ?_ ?_
  · simpa only [Pi.zero_apply, add_zero] using hRun
  · simpa only [Pi.zero_apply, zero_dotProduct, dotProduct_zero, add_zero, map_zero] using
      Asymptotics.isBigO_zero (E' := ℝ) remainder _

/-- A bound on the difference of two channel predictions transfers factorization. -/
theorem productionFactorization_iff_of_isBigO_pairing_sub
    (h : (fun x ↦ RCLike.re (∑ i ∈ channels, C p q L x i * M p H L x i) -
      RCLike.re (∑ i ∈ channels, C p q L₀ x i * M p H L₀ x i))
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] remainder) :
    ProductionFactorization σ C M channels p q H L remainder ↔
      ProductionFactorization σ C M channels p q H L₀ remainder := by
  unfold ProductionFactorization
  refine (Asymptotics.isBigO_congr (.of_forall fun x ↦ ?_) .rfl).trans h.sub_iff_left
  ring

end Factorization

section CutoffEvolution

variable {Process Kinematics State ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
  {σ : Process → Kinematics → State → ℝ × ℝ → ℝ}
  {C : Process → Kinematics → ℝ → ℝ × ℝ → ι → 𝕜}
  {M : Process → State → ℝ → ℝ × ℝ → ι → 𝕜}
  {retained full : Finset ι} {p : Process} {q : Kinematics} {H : State} {L L₀ : ℝ}
  {remainder : ℝ × ℝ → ℝ}

/-- Exact dual evolution with a closed retained coefficient block changes the retained
pairing by the leakage into omitted channels. -/
theorem isBigO_retained_pairing_sub_of_dual_evolution
    (hsub : retained ⊆ full) (U V : ℝ × ℝ → Matrix full full 𝕜)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (U x)ᵀ * V x = 1 ∧
      (fun i : full ↦ C p q L x i) = U x *ᵥ (fun i : full ↦ C p q L₀ x i) ∧
      (fun i : full ↦ M p H L x i) = V x *ᵥ (fun i : full ↦ M p H L₀ x i) ∧
      (∀ i j : full, i.val ∈ retained → j.val ∉ retained → U x i j = 0))
    (hMix : (fun x ↦ RCLike.re (∑ i : full, if i.val ∈ retained then 0 else
        (U x *ᵥ (fun j : full ↦ if j.val ∈ retained then C p q L₀ x j else 0)) i * M p H L x i))
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] remainder) :
    (fun x ↦ RCLike.re (∑ i ∈ retained, C p q L x i * M p H L x i) -
      RCLike.re (∑ i ∈ retained, C p q L₀ x i * M p H L₀ x i))
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] remainder := by
  refine hMix.neg_left.congr' ?_ .rfl
  filter_upwards [hRun] with x ⟨hDual, hC, hM, hTri⟩
  let c : full → 𝕜 := fun i ↦ if i.val ∈ retained then C p q L₀ x i else 0
  have restrict_sum (f : ι → 𝕜) :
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
  have hRe := congrArg (RCLike.re : 𝕜 → ℝ) hPair
  simp only [c, map_add] at hRe
  linarith only [hRe]

end CutoffEvolution

section ConstantGenerator

variable {Process Kinematics State ι : Type*} {σ : Process → Kinematics → State → ℝ × ℝ → ℝ}
  {C : Process → Kinematics → ℝ → ℝ × ℝ → ι → ℝ}
  {M : Process → State → ℝ → ℝ × ℝ → ι → ℝ}
  {channels : Finset ι} {p : Process} {q : Kinematics} {H : State} {L L₀ : ℝ}
  {remainder : ℝ × ℝ → ℝ}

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
    ProductionFactorization σ C M channels p q H L remainder ↔
      ProductionFactorization σ C M channels p q H L₀ remainder := by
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

private theorem isBigO_components_of_eventually_nonneg {α : Type*} {l : Filter α}
    {f g : α → ℝ} (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 ≤ g x) :
    (f =O[l] fun x ↦ f x + g x) ∧ (g =O[l] fun x ↦ f x + g x) := by
  have bound : ∀ᶠ x in l, ‖f x‖ ≤ ‖f x + g x‖ ∧ ‖g x‖ ≤ ‖f x + g x‖ := by
    filter_upwards [hf, hg] with x hx hy
    simpa only [Real.norm_of_nonneg hx, Real.norm_of_nonneg hy,
      Real.norm_of_nonneg (add_nonneg hx hy)] using
      And.intro (le_add_of_nonneg_right hy : f x ≤ f x + g x)
        (le_add_of_nonneg_left hx : g x ≤ f x + g x)
  exact ⟨Asymptotics.isBigO_iff.mpr ⟨1, bound.mono fun _ h ↦ by simpa using h.1⟩,
    Asymptotics.isBigO_iff.mpr ⟨1, bound.mono fun _ h ↦ by simpa using h.2⟩⟩

private theorem isBigO_productionRemainder (n k : ℕ) :
    ((fun x : ℝ × ℝ ↦ x.1 ^ (n + 1))
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] productionRemainder n k) ∧
    ((fun x : ℝ × ℝ ↦ x.2 ^ (k + 1))
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] productionRemainder n k) := by
  apply isBigO_components_of_eventually_nonneg
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_nonneg (le_of_lt (show 0 < x.1 from hx.1)) _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_nonneg (le_of_lt (show 0 < x.2 from hx.2)) _

/-- Replacing finitely many coupling-dependent coefficients by their specified polynomials
changes their pairing with bounded matrix elements by order `k + 1` in the coupling. -/
theorem isBigO_sum_sub_polynomial_mul {ι : Type*} {k : ℕ} (channels : Finset ι)
    (C : ι → ℝ → ℝ) (a : ι → Fin (k + 1) → ℝ) (M : ι → ℝ × ℝ → ℝ)
    (hExpansion : ∀ c ∈ channels, IsOneSidedPolynomialExpansion (C c) (a c))
    (hBounded : ∀ c ∈ channels,
      M c =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun x ↦ (∑ c ∈ channels, C c x.2 * M c x) -
      ∑ c ∈ channels, evalTruncatedPolynomial (a c) x.2 * M c x)
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.2 ^ (k + 1)) := by
  have hs : Tendsto Prod.snd (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)) (𝓝[Set.Ioi 0] (0 : ℝ)) := by
    rw [← @Prod.mk_zero_zero ℝ ℝ _ _, nhdsWithin_prod_eq]
    exact Filter.tendsto_snd
  have hr : (fun x ↦ ∑ c ∈ channels, (C c x.2 - evalTruncatedPolynomial (a c) x.2) * M c x)
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.2 ^ (k + 1)) := by
    refine Asymptotics.IsBigO.fun_sum fun c hc ↦ ?_
    simpa only [Function.comp_apply, mul_one] using
      (((isOneSidedPolynomialExpansion_iff ..).mp (hExpansion c hc)).comp_tendsto
        hs).mul (hBounded c hc)
  exact hr.congr_left fun x ↦ by simp only [sub_mul, Finset.sum_sub_distrib]

section NRQCD

variable {P : ProductionPowerCounting bilinears}
  {Process Kinematics Hadron OutState V A : Type*} {N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {outState : OutState → V} {states : RegulatedProductionStates Hadron OutState}
  {hadronSector : ColorChannel × Hadron → Submodule ℂ V} {vacuumSector : Submodule ℂ V}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (out : NRQCDProductionRepresentation Process (A := A) (N := N)
    outState states hadronSector vacuumSector)

variable {maxDegree : ℕ} (basis : ProductionBasis P maxDegree)
  (σ : Process → Kinematics → Hadron → ℝ × ℝ → ℝ)
  (C : Process → Kinematics → ℝ → ℝ → basis.channels → ℝ)
  {k : ℕ} (a : Process → Kinematics → ℝ → basis.channels → Fin (k + 1) → ℝ)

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
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n : ℕ) : Prop :=
  d ≤ maxDegree ∧
  (∀ c ∈ basis.truncation d, IsOneSidedPolynomialExpansion (fun α ↦ C p q L α c) (a p q L c)) ∧
  ProductionFactorization σ (fun p q L x c ↦ evalTruncatedPolynomial (a p q L c) x.2)
    (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
    (basis.truncation d) p q H L (productionRemainder n k)

/-- The local hypothesis combines a certified cutoff, coefficient expansions, and finite-channel
factorization in the truncated Hermitian basis. -/
theorem localNRQCDProductionFactorization_iff
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n : ℕ) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d n ↔
      d ≤ maxDegree ∧ (∀ c ∈ basis.truncation d,
        IsOneSidedPolynomialExpansion (fun α ↦ C p q L α c) (a p q L c)) ∧
      ProductionFactorization σ (fun p q L x c ↦ evalTruncatedPolynomial (a p q L c) x.2)
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        (basis.truncation d) p q H L (productionRemainder n k) := Iff.rfl

/-- Dual evolution on the larger finite channel set transfers the order-`k` local hypothesis
under the stated velocity bounds. The coefficient evolution is block lower triangular at the cutoff.
Each omitted matrix element obeys the velocity component of its grading at `L`. Each
mixing entry from a retained channel into an omitted channel has a specified velocity
order. Together those orders suppress each leakage term to order `n + 1`. Bounded retained
matrix elements control the error from replacing each coefficient by its hard-coupling
polynomial at both scales. Validity of the specified expansions for the retained coefficients
must be equivalent at the two scales. -/
theorem LocalNRQCDProductionFactorization.iff_of_dual_evolution
    [DecidableEq basis.channels] {p : Process} {q : Kinematics} {H : Hadron}
    {L L₀ : ℝ} {d dFull n : ℕ} (hd : d ≤ dFull) (hFull : dFull ≤ maxDegree)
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
        IsOneSidedPolynomialExpansion (fun α ↦ C p q L α c) (a p q L c)) ↔
      (∀ c ∈ basis.truncation d,
        IsOneSidedPolynomialExpansion (fun α ↦ C p q L₀ α c) (a p q L₀ c))) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d n ↔
      LocalNRQCDProductionFactorization out basis σ C a p q H L₀ d n := by
  unfold LocalNRQCDProductionFactorization
  rw [← hExpansion]
  simp only [hd.trans hFull, true_and]
  refine and_congr_right fun h ↦ ?_
  have hPower (m : ℕ) (hm : n + 1 ≤ m) : (fun x : ℝ × ℝ ↦ x.1 ^ m)
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (productionRemainder n k) := by
    refine ((Asymptotics.isBigO_pow_pow hm).comp_tendsto
      ((continuous_fst.tendsto (0 : ℝ × ℝ)).mono_left nhdsWithin_le_nhds)).trans ?_
    exact (isBigO_productionRemainder n k).1
  have hs : Tendsto Prod.snd (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)) (𝓝[Set.Ioi 0] (0 : ℝ)) := by
    rw [← @Prod.mk_zero_zero ℝ ℝ _ _, nhdsWithin_prod_eq]
    exact Filter.tendsto_snd
  have hMix : (fun x ↦ ∑ i : basis.truncation dFull, if i.val ∈ basis.truncation d then 0 else
        (U x *ᵥ (fun j : basis.truncation dFull ↦
          if j.val ∈ basis.truncation d then C p q L₀ x.2 j else 0)) i *
          i.val.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (productionRemainder n k) := by
    refine Asymptotics.IsBigO.fun_sum fun i _ ↦ ?_
    by_cases hi : i.val ∈ basis.truncation d
    · simp only [ite_eq_left hi]
      exact Asymptotics.isBigO_zero _ _
    simp only [ite_eq_right hi, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Asymptotics.IsBigO.fun_sum fun j _ ↦ ?_
    by_cases hj : j.val ∈ basis.truncation d
    · simp only [ite_eq_left hj]
      have hCoeff := ((hExpansion.mp h j.val hj).isBigO_one).comp_tendsto hs
      refine Asymptotics.IsBigO.trans ?_ (hPower _ (hOrder i j hi hj))
      simpa only [Function.comp_apply, mul_one, ← pow_add] using
        ((hMixing i j hi hj).mul hCoeff).mul (hOmitted i hi)
    · simp only [ite_eq_right hj, mul_zero, zero_mul]
      exact Asymptotics.isBigO_zero _ _
  have hPair := isBigO_retained_pairing_sub_of_dual_evolution
    (C := fun p q l x c ↦ C p q l x.2 c)
    (M := fun p H l x c ↦ c.val.hermitianMatrixElement out p H l x)
    (p := p) (q := q) (H := H) (L := L) (L₀ := L₀) (remainder := productionRemainder n k)
    (basis.truncation_mono hd) U V hRun (by simpa only [RCLike.re_to_real] using hMix)
  have hTransfer := productionFactorization_iff_of_isBigO_pairing_sub (σ := σ)
    (C := fun p q l x c ↦ C p q l x.2 c)
    (M := fun p H l x c ↦ c.val.hermitianMatrixElement out p H l x) hPair
  have replace (l : ℝ) (hl : l ∈ ({L, L₀} : Set ℝ))
      (he : ∀ c ∈ basis.truncation d, IsOneSidedPolynomialExpansion
        (fun α ↦ C p q l α c) (a p q l c)) :
      ProductionFactorization σ (fun p q l x c ↦ evalTruncatedPolynomial (a p q l c) x.2)
          (fun p H l x c ↦ c.val.hermitianMatrixElement out p H l x)
          (basis.truncation d) p q H l (productionRemainder n k) ↔
        ProductionFactorization σ (fun p q l x c ↦ C p q l x.2 c)
          (fun p H l x c ↦ c.val.hermitianMatrixElement out p H l x)
          (basis.truncation d) p q H l (productionRemainder n k) := by
    have hr := (isBigO_sum_sub_polynomial_mul (basis.truncation d)
      (fun c α ↦ C p q l α c) (a p q l)
      (fun c x ↦ c.val.hermitianMatrixElement out p H l x) he (hBounded l hl)).trans
        (isBigO_productionRemainder n k).2
    unfold ProductionFactorization
    simp only [RCLike.re_to_real]
    refine (Asymptotics.isBigO_congr (.of_forall fun x ↦ ?_) .rfl).trans hr.add_iff_left
    ring
  exact (replace L (by simp) h).trans
    (hTransfer.trans (replace L₀ (by simp) (hExpansion.mp h)).symm)

/-- The factorization sum can discard channels whose Hermitian entries vanish eventually.
The specified expansion conditions still apply to the certified truncation. -/
theorem LocalNRQCDProductionFactorization.iff_filter
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n : ℕ)
    (keep : basis.channels → Prop) [DecidablePred keep]
    (hZero : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      ∀ c ∈ basis.truncation d, ¬ keep c → c.val.hermitianMatrixElement out p H L x = 0) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d n ↔
      d ≤ maxDegree ∧ (∀ c ∈ basis.truncation d,
        IsOneSidedPolynomialExpansion (fun α ↦ C p q L α c) (a p q L c)) ∧
      ProductionFactorization σ (fun p q L x c ↦ evalTruncatedPolynomial (a p q L c) x.2)
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        ((basis.truncation d).filter keep) p q H L (productionRemainder n k) := by
  rw [localNRQCDProductionFactorization_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  unfold ProductionFactorization
  refine Asymptotics.isBigO_congr ?_ .rfl
  filter_upwards [hZero] with x hx
  apply congrArg (fun z : ℝ ↦ σ p q H x - RCLike.re z)
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hout ↦ ?_
  rw [hx c hc (fun hk ↦ hout (Finset.mem_filter.mpr ⟨hc, hk⟩)), mul_zero]

/-- At fixed error orders, lowering the total-degree cutoff preserves NRQCD factorisation exactly
when the sum of omitted matrix elements, weighted by their coefficients, obeys the same bound. -/
theorem LocalNRQCDProductionFactorization.iff_isBigO_sum_sdiff
    [DecidableEq basis.channels] {p : Process} {q : Kinematics} {H : Hadron} {L : ℝ} {d₁ d₂ n : ℕ}
    (h : LocalNRQCDProductionFactorization out basis σ C a p q H L d₂ n)
    (hd : d₁ ≤ d₂) :
    LocalNRQCDProductionFactorization out basis σ C a p q H L d₁ n ↔
      (fun x ↦ ∑ c ∈ basis.truncation d₂ \ basis.truncation d₁,
        evalTruncatedPolynomial (a p q L c) x.2 * c.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (productionRemainder n k) := by
  rw [localNRQCDProductionFactorization_iff] at h ⊢
  have hsub := basis.truncation_mono hd
  rw [and_iff_right (hd.trans h.1), and_iff_right (fun c hc ↦ h.2.1 c (hsub hc))]
  simpa only [RCLike.re_to_real] using
    ProductionFactorization.iff_isBigO_sum_sdiff h.2.2 hsub

end NRQCD

end EpsilonEridani.QFT.Quarkonium

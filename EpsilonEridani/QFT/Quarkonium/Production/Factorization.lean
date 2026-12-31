/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import EpsilonEridani.QFT.Quarkonium.Production.MatrixElements
public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Group.ConstantGenerator
public import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Finset.Preimage

/-!
# NRQCD production factorization

`ProductionFactorization` bounds the difference between a cross section and a finite channel
pairing jointly in the relative velocity and hard coupling at a fixed process, kinematic point,
hadron and scale. The matrix
elements depend on the reaction but are shared by all its kinematic points. The pairing is
preserved by dual evolution on the retained channels.

`LocalNRQCDProductionFactorization` specializes the hypothesis to the spin-summed local
long-distance matrix elements of a graded Hermitian production basis. The channel degree is the
sum of the two bilinear degrees. The cutoff on this degree is independent of the two error orders.
Each retained short-distance coefficient also has its own hard-coupling expansion.
The insertion projects onto the entire tagged out-state sector. The matrix elements have no
spin or colour average. The represented theory supplies a normalized vacuum for each process
and a rotation action under which the contracted operators are invariant. Parity and singlet
charge symmetry allow the corresponding odd interference terms to be dropped.
Gauge-invariant octet production
uses Wilson-line-completed matrix elements.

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

/-- Dual evolution preserves the finite pairing. The evolution matrices may depend on the
expansion parameters and need only satisfy the duality and evolution identities near the limit. -/
theorem productionFactorization_iff_of_dual_evolution [DecidableEq ι]
    (U V : ℝ × ℝ → Matrix channels channels 𝕜)
    (hRun : ∀ᶠ x in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ),
      (U x)ᵀ * V x = 1 ∧
      (fun i : channels ↦ C p q L x i) = U x *ᵥ (fun i : channels ↦ C p q L₀ x i) ∧
      (fun i : channels ↦ M p H L x i) = V x *ᵥ (fun i : channels ↦ M p H L₀ x i)) :
    ProductionFactorization σ C M channels p q H L n k ↔
      ProductionFactorization σ C M channels p q H L₀ n k := by
  classical
  unfold ProductionFactorization
  refine Asymptotics.isBigO_congr ?_ .rfl
  filter_upwards [hRun] with x ⟨hDual, hC, hM⟩
  apply congrArg (fun z : 𝕜 ↦ σ p q H x - RCLike.re z)
  simp only [← Finset.sum_coe_sort channels]
  -- The subtype-indexed sums are the dot products of the retained vectors.
  change (fun i : channels ↦ C p q L x i) ⬝ᵥ (fun i : channels ↦ M p H L x i) =
    (fun i : channels ↦ C p q L₀ x i) ⬝ᵥ (fun i : channels ↦ M p H L₀ x i)
  rw [hC, hM]
  rw [← Matrix.vecMul_transpose (U x) (fun i : channels ↦ C p q L₀ x i),
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hDual, Matrix.one_mulVec]

end Factorization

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

/-- Power counting for production bilinears, with velocity degrees that include the relative
momentum order of every bilinear. -/
structure ProductionPowerCounting (bilinears : Set ProductionBilinear)
    extends PowerCounting bilinears where
  /-- The momentum insertions count toward the velocity degree. -/
  momentumOrder_le (b : bilinears) : b.val.multiplet.momentumOrder ≤ (deg b).1

variable {bilinears : Set ProductionBilinear}

/-- An ordered pair of power-counted bilinears sharing a colour contraction. -/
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

/-- A real basis of formal Hermitian scalar production kernels for a power counting on their
bilinears. It spans both interference components at each degree cutoff. Independence excludes
zero kernels and redundant formal orderings. Using these channels as independent represented
coordinates additionally requires linear independence of their represented operators. -/
structure ProductionBasis (P : ProductionPowerCounting bilinears) where
  /-- The scalar production channels representing the basis operators. -/
  channels : Set (ScalarProductionChannel bilinears)
  /-- The Hermitian kernel coefficients form an independent family over the reals. -/
  independent : LinearIndependent ℝ (fun c : channels ↦ c.val.hermitianCoefficients)
  /-- Each scalar kernel through a cutoff is in the span of basis kernels through that cutoff. -/
  spanning : ∀ d (c : ScalarProductionChannel bilinears),
    c.channel ∈ ProductionChannel.truncation P.toPowerCounting d →
    c.hermitianCoefficients ∈ Submodule.span ℝ (ScalarProductionChannel.hermitianCoefficients ''
      {b ∈ channels | b.channel ∈ ProductionChannel.truncation P.toPowerCounting d})

namespace ProductionBasis

variable {P : ProductionPowerCounting bilinears} (basis : ProductionBasis P)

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

/-- Raising the degree cutoff retains every previously retained scalar basis operator. -/
theorem truncation_mono : Monotone basis.truncation :=
  fun _ _ hd _ hc ↦ basis.mem_truncation.mpr ((basis.mem_truncation.mp hc).trans hd)

end ProductionBasis

section NRQCD

variable {P : ProductionPowerCounting bilinears}
  {Process Kinematics Hadron OutState V A : Type*} {N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {outState : OutState → V} {contains : Hadron → OutState → Prop}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (out : NRQCDProductionRepresentation Process (A := A) (N := N) outState contains)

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
theorem ScalarProductionChannel.vacuumExpectation_hermitianPart
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    out.vacuumExpectation p (c.hermitianOperator out H L x) =
      (c.hermitianMatrixElement out p H L x : ℂ) := by
  rw [hermitianOperator_def, out.vacuumExpectation_selfAdjointPart,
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

/-- A real hard coefficient has an expansion through degree `k` in the hard coupling.
Its polynomial coefficients may depend on velocity. The remainder is bounded by the
`(k + 1)`st power of the coupling uniformly in the joint positive limit. -/
def HasHardCouplingExpansion (f : ℝ × ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ a : ℕ → ℝ → ℝ,
    (fun x ↦ f x - ∑ j ∈ Finset.range (k + 1), a j x.1 * x.2 ^ j)
      =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.2 ^ (k + 1))

/-- The hard-coupling expansion is a finite power sum with a coupling-only remainder bound. -/
theorem hasHardCouplingExpansion_iff (f : ℝ × ℝ → ℝ) (k : ℕ) :
    HasHardCouplingExpansion f k ↔ ∃ a : ℕ → ℝ → ℝ,
      (fun x ↦ f x - ∑ j ∈ Finset.range (k + 1), a j x.1 * x.2 ^ j)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.2 ^ (k + 1)) :=
  Iff.rfl

variable (basis : ProductionBasis P) (σ : Process → Kinematics → Hadron → ℝ × ℝ → ℝ)
  (C : Process → Kinematics → ℝ → ℝ × ℝ → basis.channels → ℝ)

/-- The spin-summed NRQCD production hypothesis for local operators, with real short-distance
coefficients. The sum takes the Hermitian scalar basis kernels through total degree `d`.
The error orders `n` and `k` are independent of this cutoff. Each retained coefficient must
admit a hard-coupling expansion through order `k`. The formal basis spans interference between
all scalar pairs sharing a colour, including pairs of opposite parity and singlet pairs of
opposite charge sign. -/
def LocalNRQCDProductionFactorization
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n k : ℕ) : Prop :=
  (∀ c ∈ basis.truncation d, HasHardCouplingExpansion (fun x ↦ C p q L x c) k) ∧
  ProductionFactorization σ C
    (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
    (basis.truncation d) p q H L n k

/-- The local hypothesis combines coefficient expansions with finite-channel factorization in
the truncated Hermitian basis. -/
theorem localNRQCDProductionFactorization_iff
    (p : Process) (q : Kinematics) (H : Hadron) (L : ℝ) (d n k : ℕ) :
    LocalNRQCDProductionFactorization out basis σ C p q H L d n k ↔
      (∀ c ∈ basis.truncation d, HasHardCouplingExpansion (fun x ↦ C p q L x c) k) ∧
      ProductionFactorization σ C
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        (basis.truncation d) p q H L n k := Iff.rfl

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
    LocalNRQCDProductionFactorization out basis σ C p q H L d n k ↔
      (∀ c ∈ basis.truncation d, HasHardCouplingExpansion (fun x ↦ C p q L x c) k) ∧
      ProductionFactorization σ C
        (fun p H L x c ↦ c.val.hermitianMatrixElement out p H L x)
        ((basis.truncation d).filter fun c ↦ c.val.channel.IsParityChargeEven) p q H L n k := by
  rw [localNRQCDProductionFactorization_iff]
  refine and_congr Iff.rfl ?_
  unfold ProductionFactorization
  refine Asymptotics.isBigO_congr ?_ .rfl
  filter_upwards [hParity, hCharge] with x hParity hCharge
  apply congrArg (fun z : ℝ ↦ σ p q H x - RCLike.re z)
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hout ↦ ?_
  have heven : ¬ c.val.channel.IsParityChargeEven := fun h ↦
    hout (Finset.mem_filter.mpr ⟨hc, h⟩)
  rw [ScalarProductionChannel.hermitianMatrixElement_def]
  have hzero (b : ScalarProductionChannel bilinears) (hb : ¬ b.channel.IsParityChargeEven) :
      b.matrixElement out p H L x = 0 := by
    obtain ⟨⟨⟨⟨color, J, K⟩, hl⟩, ⟨⟨color', J', K'⟩, hr⟩, hcolor⟩, hJ, im⟩ := b
    dsimp only at hJ
    subst J'
    rw [ScalarProductionChannel.matrixElement_def]
    by_cases hp : K.momentumOrder % 2 = K'.momentumOrder % 2
    · have hcharge : color = .singlet ∧ K.chargeOdd ≠ K'.chargeOdd := by
        by_contra hn
        exact hb ⟨hp, fun hs ↦ not_not.mp fun hd ↦ hn ⟨hs, hd⟩⟩
      obtain ⟨rfl, hodd⟩ := hcharge
      exact longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne
        (out.vacuumExpectation p) (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        θC K K' id id _ hCharge hC hVC hodd
    · exact longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne
        (out.vacuumExpectation p) (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        θP color (hParity color) K K' id id _ hP hVP hp
  simp [hzero c.val heven]

/-- At fixed error orders, lowering the total-degree cutoff preserves NRQCD factorisation exactly
when the omitted production matrix elements, weighted by their coefficients, obey the same bound. -/
theorem LocalNRQCDProductionFactorization.iff_isBigO_sum_sdiff
    [DecidableEq basis.channels] {p : Process} {q : Kinematics} {H : Hadron} {L : ℝ} {d₁ d₂ n k : ℕ}
    (h : LocalNRQCDProductionFactorization out basis σ C p q H L d₂ n k)
    (hd : d₁ ≤ d₂) :
    LocalNRQCDProductionFactorization out basis σ C p q H L d₁ n k ↔
      (fun x ↦ ∑ c ∈ basis.truncation d₂ \ basis.truncation d₁,
        C p q L x c * c.val.hermitianMatrixElement out p H L x)
        =O[𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0 : ℝ × ℝ)] (fun x ↦ x.1 ^ (n + 1) + x.2 ^ (k + 1)) := by
  rw [localNRQCDProductionFactorization_iff] at h ⊢
  have hsub := basis.truncation_mono hd
  rw [and_iff_right (fun c hc ↦ h.1 c (hsub hc))]
  simpa only [RCLike.re_to_real] using
    ProductionFactorization.iff_isBigO_sum_sdiff h.2 hsub

end NRQCD

end EpsilonEridani.QFT.Quarkonium

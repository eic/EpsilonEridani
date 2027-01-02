/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.PowerCounting
public import EpsilonEridani.QFT.Quarkonium.Production.MatrixElements

/-!
# Graded scalar NRQCD production basis

Formal Hermitian channels are graded by the degrees of their two bilinears. The certified
basis spans their coefficient arrays at each cutoff. The scalar evaluation contracts the
magnetic components with the regulated rest-frame insertion in the appropriate sector.
-/

public section

open scoped ComplexOrder Matrix

namespace EpsilonEridani.QFT.Quarkonium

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
structure ProductionChannel.IsParityEvenAndSingletChargeEven
    (c : ProductionChannel bilinears) : Prop where
  /-- The two intrinsic parity signs agree. -/
  momentumOrder_mod_two_eq :
    c.left.val.multiplet.momentumOrder % 2 = c.right.val.multiplet.momentumOrder % 2
  /-- The two charge signs agree in the singlet. -/
  chargeOdd_eq_of_singlet : c.left.val.color = .singlet →
    c.left.val.multiplet.chargeOdd = c.right.val.multiplet.chargeOdd

/-- The symmetry test is decidable from the bilinear labels. -/
instance (c : ProductionChannel bilinears) : Decidable c.IsParityEvenAndSingletChargeEven :=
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

/-- The colour and the momentum words and Pauli matrix entries of both bilinears. -/
abbrev ProductionCoefficientIndex :=
  ColorChannel × (List (Fin 3) × Fin 2 × Fin 2) × (List (Fin 3) × Fin 2 × Fin 2)

private noncomputable def orderedCoefficients (color : ColorChannel) (K K' : PairKernel) :
    ProductionCoefficientIndex →₀ ℂ :=
  K.sum fun w S ↦ K'.sum fun w' T ↦
    ∑ i, ∑ j, ∑ i', ∑ j', Finsupp.single (color, (w, i, j), (w', i', j'))
      (S i j * star (T i' j'))

/-- The finite coefficients of the Hermitian part of the phase-weighted scalar kernel,
before evaluating the fields. -/
noncomputable def ScalarProductionChannel.hermitianCoefficients
    (c : ScalarProductionChannel bilinears) : ProductionCoefficientIndex →₀ ℂ :=
  let K := c.channel.left.val.multiplet
  let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
  let color := c.channel.left.val.color
  (⅟ (2 : ℝ)) • (c.phase • ∑ m, orderedCoefficients color (K.kernel m) (K'.kernel m) +
    star c.phase • ∑ m, orderedCoefficients color (K'.kernel m) (K.kernel m))

/-- The formal Hermitian scalar production operators through degree `d`. The two bilinears
may be any colour-labelled multiplets with matching colour and spin. -/
noncomputable def gradedProductionOperators (deg : ProductionBilinear → ℕ × ℕ) (d : ℕ) :
    Submodule ℝ (ProductionCoefficientIndex →₀ ℂ) :=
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
  /-- Every stored channel lies within the certified cutoff. -/
  degree_le (c : channels) :
    totalDegree (P.deg c.val.channel.left + P.deg c.val.channel.right) ≤ maxDegree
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

section NRQCD

variable {P : ProductionPowerCounting bilinears}
  {Process Kinematics Hadron OutState V A : Type*} {N : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {outState : OutState → V} {states : RegulatedProductionStates Hadron OutState}
  {hadronSector : ColorChannel × Hadron → Submodule ℂ V} {vacuumSector : Submodule ℂ V}
  [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (out : NRQCDProductionRepresentation Process (A := A) (N := N)
    outState states hadronSector vacuumSector)

/-- The Hermitian scalar production operator with the full tagged-hadron insertion. -/
noncomputable def ScalarProductionChannel.hermitianOperator
    (c : ScalarProductionChannel bilinears) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : A :=
  let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
  selfAdjointPart ℝ (c.phase • kernelProduction (out.DL L x) (out.DR L x) (out.χdag L x)
    (out.ψ L x) c.channel.left.val.color (out.insertion (c.channel.left.val.color, H)).val
    c.channel.left.val.multiplet.kernel
    K'.kernel)

/-- The operator is the self-adjoint part of the phase-weighted magnetic contraction. -/
theorem ScalarProductionChannel.hermitianOperator_def
    (c : ScalarProductionChannel bilinears) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
    c.hermitianOperator out H L x =
      selfAdjointPart ℝ (c.phase • kernelProduction (out.DL L x) (out.DR L x) (out.χdag L x)
        (out.ψ L x) c.channel.left.val.color (out.insertion (c.channel.left.val.color, H)).val
        c.channel.left.val.multiplet.kernel K'.kernel) :=
  (rfl)

private noncomputable def monomialProduction (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (i : ProductionCoefficientIndex) : A :=
  ∑ a : i.1.BilinearIndex N,
    let B (j : List (Fin 3) × Fin 2 × Fin 2) :=
      pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        j.1 (i.1.bilinearMatrix N a) (Matrix.single j.2.1 j.2.2 1)
    B i.2.1 * (out.insertion (i.1, H)).val * star (B i.2.2)

/-- Real-linear evaluation is obtained by restricting this complex-linear evaluation of the
finite colour and Pauli coefficient array. -/
noncomputable def evaluateCoefficients (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    (ProductionCoefficientIndex →₀ ℂ) →ₗ[ℂ] A :=
  Finsupp.lsum ℂ fun i ↦ LinearMap.toSpanSingleton ℂ A (monomialProduction out H L x i)

/-- Evaluate the Hermitian coefficients of a graded production operator in the fields. -/
noncomputable def gradedProductionOperators.evaluate
    (deg : ProductionBilinear → ℕ × ℕ) (d : ℕ) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    gradedProductionOperators deg d →ₗ[ℝ] A :=
  ((evaluateCoefficients out H L x).restrictScalars ℝ).comp
    (gradedProductionOperators deg d).subtype

omit [StarModule ℂ A] in
private theorem kernelBilinear_eq_sum_single (L : ℝ) (x : ℝ × ℝ)
    (C : Matrix (Fin N) (Fin N) ℂ) (K : PairKernel) :
    kernelBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x) C K =
      ∑ w ∈ K.support, ∑ i, ∑ j, K w i j •
        pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
          w C (Matrix.single i j 1) := by
  rw [kernelBilinear_apply]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x) w C
        (∑ i, ∑ j, Matrix.single i j (K w i j)) :=
      congrArg _ (Matrix.matrix_eq_sum_single (K w))
    _ = _ := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

private theorem evaluateCoefficients_orderedCoefficients (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (color : ColorChannel) (K K' : PairKernel) :
    evaluateCoefficients out H L x (orderedCoefficients color K K') =
      ∑ a : color.BilinearIndex N,
        kernelBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
          (color.bilinearMatrix N a) K * (out.insertion (color, H)).val *
        star (kernelBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
          (color.bilinearMatrix N a) K') := by
  simp only [orderedCoefficients, Finsupp.sum, map_sum, evaluateCoefficients, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, monomialProduction, Finset.smul_sum]
  conv_rhs =>
    simp only [kernelBilinear_eq_sum_single out L x, Finset.sum_mul, star_sum, star_smul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_lhs =>
    tactic =>
      simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (color.BilinearIndex N)))]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_comm (s := K'.support)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := K'.support)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [mul_comm (K w i j)]

/-- Evaluation sends the formal coefficient generator to its Hermitian field operator. -/
theorem ScalarProductionChannel.evaluateCoefficients_hermitianCoefficients
    (c : ScalarProductionChannel bilinears) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    evaluateCoefficients out H L x c.hermitianCoefficients = c.hermitianOperator out H L x := by
  rw [hermitianCoefficients, hermitianOperator_def, selfAdjointPart_apply_coe,
    LinearMap.map_smul_of_tower]
  simp only [map_add, map_smul, map_sum, evaluateCoefficients_orderedCoefficients,
    star_smul, star_kernelProduction]
  rw [(out.insertion (c.channel.left.val.color, H)).property.isSelfAdjoint.star_eq]
  simp_rw [kernelProduction_apply]
  congr 2
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

/-- Evaluation on the graded submodule sends a certified generator to its field operator. -/
theorem gradedProductionOperators.evaluate_generator
    (deg : ProductionBilinear → ℕ × ℕ) (d : ℕ) (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (c : ScalarProductionChannel bilinears)
    (hc : c.hermitianCoefficients ∈ gradedProductionOperators deg d) :
    gradedProductionOperators.evaluate out deg d H L x ⟨c.hermitianCoefficients, hc⟩ =
      c.hermitianOperator out H L x :=
  c.evaluateCoefficients_hermitianCoefficients out H L x

/-- The evaluated certified basis spans the image of the graded formal operator space. -/
theorem ProductionBasis.span_hermitianOperator {P : ProductionPowerCounting bilinears}
    {maxDegree d : ℕ} (basis : ProductionBasis P maxDegree) (hd : d ≤ maxDegree)
    (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    Submodule.span ℝ (Set.range fun c : basis.truncation d ↦
      c.val.val.hermitianOperator out H L x) =
        LinearMap.range (gradedProductionOperators.evaluate out P.ambientDeg d H L x) := by
  rw [gradedProductionOperators.evaluate, LinearMap.range_comp, Submodule.range_subtype,
    ← basis.span_truncation hd, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℝ)
  apply congrArg Set.range
  funext c
  exact (c.val.val.evaluateCoefficients_hermitianCoefficients out H L x).symm

/-- The images of the certified basis in the Hilbert-space representation span all represented
operators obtained from the graded formal space. -/
theorem ProductionBasis.span_representation_hermitianOperator
    {P : ProductionPowerCounting bilinears} {maxDegree d : ℕ}
    (basis : ProductionBasis P maxDegree) (hd : d ≤ maxDegree)
    (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    Submodule.span ℝ (Set.range fun c : basis.truncation d ↦
      out.representation (c.val.val.hermitianOperator out H L x)) =
        LinearMap.range ((out.representation.toAlgHom.toLinearMap.restrictScalars ℝ).comp
          (gradedProductionOperators.evaluate out P.ambientDeg d H L x)) := by
  rw [LinearMap.range_comp, ← basis.span_hermitianOperator out hd H L x, Submodule.map_span,
    ← Set.range_comp]
  rfl

/-- The ordered spin-summed matrix element, before taking its Hermitian component. -/
noncomputable def ScalarProductionChannel.matrixElement
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) : ℂ :=
  let K' : PairMultiplet c.channel.left.val.J := c.J_eq.symm ▸ c.channel.right.val.multiplet
  longDistanceMatrixElement (out.vacuumExpectation p).toLinearMap (out.DL L x) (out.DR L x)
    (out.χdag L x) (out.ψ L x) c.channel.left.val.color
    (out.insertion (c.channel.left.val.color, H)).val
    c.channel.left.val.multiplet.kernel K'.kernel

/-- The ordered scalar entry evaluates the two matching magnetic kernel families with the
full tagged-hadron projection inserted. -/
theorem ScalarProductionChannel.matrixElement_def
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    c.matrixElement out p H L x =
      longDistanceMatrixElement (out.vacuumExpectation p).toLinearMap (out.DL L x) (out.DR L x)
        (out.χdag L x) (out.ψ L x) c.channel.left.val.color
        (out.insertion (c.channel.left.val.color, H)).val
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
  rw [hermitianOperator_def, hermitianMatrixElement_def, matrixElement_def,
    longDistanceMatrixElement_apply, TauCeti.StarPositiveFunctional.toLinearMap_apply]
  have : StarHomClass (TauCeti.StarPositiveFunctional A) A ℂ :=
    ⟨TauCeti.StarPositiveFunctional.map_star⟩
  rw [show (selfAdjointPart ℝ : A →ₗ[ℝ] selfAdjoint A) = realPart from rfl,
    map_realPart, Complex.coe_realPart, map_smul, smul_eq_mul]

/-- The real interference channel extracts the real part of its ordered entry. -/
@[simp]
theorem ScalarProductionChannel.hermitianMatrixElement_of_imaginary_eq_false
    (c : ScalarProductionChannel bilinears) (hc : c.imaginary = false)
    (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    c.hermitianMatrixElement out p H L x = (c.matrixElement out p H L x).re := by
  simp [hermitianMatrixElement_def, phase_def, hc]

/-- The imaginary interference channel extracts the imaginary part of its ordered entry. -/
@[simp]
theorem ScalarProductionChannel.hermitianMatrixElement_of_imaginary_eq_true
    (c : ScalarProductionChannel bilinears) (hc : c.imaginary = true)
    (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    c.hermitianMatrixElement out p H L x = (c.matrixElement out p H L x).im := by
  simp [hermitianMatrixElement_def, phase_def, hc, Complex.mul_re]

/-- A diagonal ordered entry is nonnegative by square positivity at a projection insertion. -/
theorem ScalarProductionChannel.matrixElement_nonneg_of_left_eq_right
    (c : ScalarProductionChannel bilinears)
    (hc : c.channel.left = c.channel.right) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    0 ≤ c.matrixElement out p H L x := by
  obtain ⟨⟨b, b', _⟩, _, im⟩ := c
  dsimp only at hc
  subst b'
  rw [ScalarProductionChannel.matrixElement_def, longDistanceMatrixElement_apply,
    TauCeti.StarPositiveFunctional.toLinearMap_apply, kernelProduction_apply, map_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  let Q := out.insertion (b.val.color, H)
  let B := kernelBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
    (b.val.color.bilinearMatrix N a) (b.val.multiplet.kernel m)
  have hQ : star Q.val = Q.val := Q.property.isSelfAdjoint.star_eq
  have hQQ : Q.val * Q.val = Q.val := Q.property.isIdempotentElem.eq
  have hSquare : star (Q.val * star B) * (Q.val * star B) = B * Q.val * star B := by
    rw [star_mul, star_star, hQ, ← mul_assoc, mul_assoc B, hQQ]
  rw [← hSquare]
  exact (out.vacuumExpectation p).square_nonneg _

/-- Either Hermitian component of a diagonal entry is nonnegative. -/
theorem ScalarProductionChannel.hermitianMatrixElement_nonneg_of_left_eq_right
    (c : ScalarProductionChannel bilinears)
    (hc : c.channel.left = c.channel.right) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ) :
    0 ≤ c.hermitianMatrixElement out p H L x := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp
    (c.matrixElement_nonneg_of_left_eq_right out hc p H L x)
  cases hi : c.imaginary
  · simpa only [c.hermitianMatrixElement_of_imaginary_eq_false out hi] using hre
  · rw [c.hermitianMatrixElement_of_imaginary_eq_true out hi, ← him]

/-- Parity covariance of the monomial bilinears and invariance of the insertion and
vacuum force an opposite-parity scalar interference entry to vanish. -/
theorem ScalarProductionChannel.matrixElement_eq_zero_of_momentumOrder_mod_two_ne
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (θP : A →⋆ₐ[ℂ] A)
    (hParity : ∀ (c : ColorChannel) (a : c.BilinearIndex N) w S,
      θP (pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
        w (c.bilinearMatrix N a) S) =
        (-1 : ℂ) ^ (w.length + 1) • pairAnnihilationBilinear (out.DL L x) (out.DR L x)
          (out.χdag L x) (out.ψ L x) w (c.bilinearMatrix N a) S)
    (hP : θP (out.insertion (c.channel.left.val.color, H)).val =
      (out.insertion (c.channel.left.val.color, H)).val)
    (hVP : ∀ a, out.vacuumExpectation p (θP a) = out.vacuumExpectation p a)
    (hc : c.channel.left.val.multiplet.momentumOrder % 2 ≠
      c.channel.right.val.multiplet.momentumOrder % 2) :
    c.matrixElement out p H L x = 0 := by
  obtain ⟨⟨⟨⟨color, J, K⟩, hl⟩, ⟨⟨color', J', K'⟩, hr⟩, hcolor⟩, hJ, im⟩ := c
  dsimp only at hJ
  subst J'
  rw [ScalarProductionChannel.matrixElement_def]
  exact longDistanceMatrixElement_eq_zero_of_momentumOrder_mod_two_ne
    (out.vacuumExpectation p).toLinearMap (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
    θP color (hParity color) K K' id id _ hP hVP hc

/-- Charge covariance of the monomial singlet bilinears and invariance of the insertion
and vacuum force an opposite-charge singlet interference entry to vanish. -/
theorem ScalarProductionChannel.matrixElement_eq_zero_of_singlet_chargeOdd_ne
    (c : ScalarProductionChannel bilinears) (p : Process) (H : Hadron) (L : ℝ) (x : ℝ × ℝ)
    (θC : A →⋆ₐ[ℂ] A)
    (hCharge : ∀ w S, θC (pairAnnihilationBilinear (out.DL L x) (out.DR L x) (out.χdag L x)
      (out.ψ L x) w 1 S) = pairAnnihilationBilinear (out.DL L x) (out.DR L x)
        (out.χdag L x) (out.ψ L x) w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (hC : θC (out.insertion (.singlet, H)).val = (out.insertion (.singlet, H)).val)
    (hVC : ∀ a, out.vacuumExpectation p (θC a) = out.vacuumExpectation p a)
    (hSinglet : c.channel.left.val.color = .singlet)
    (hc : c.channel.left.val.multiplet.chargeOdd ≠ c.channel.right.val.multiplet.chargeOdd) :
    c.matrixElement out p H L x = 0 := by
  obtain ⟨⟨⟨⟨color, J, K⟩, hl⟩, ⟨⟨color', J', K'⟩, hr⟩, hcolor⟩, hJ, im⟩ := c
  dsimp only at hJ
  subst J'
  rw [ScalarProductionChannel.matrixElement_def]
  dsimp only at hSinglet
  subst color
  exact longDistanceMatrixElement_singlet_eq_zero_of_chargeOdd_ne
    (out.vacuumExpectation p).toLinearMap (out.DL L x) (out.DR L x) (out.χdag L x) (out.ψ L x)
    θC K K' id id _ hCharge hC hVC hc

end NRQCD

end EpsilonEridani.QFT.Quarkonium

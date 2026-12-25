/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal

/-!
# Parity-odd elastic partonic channel

For a massless spin-half quark with real vector and axial couplings `v` and `a`, the
spin-averaged Dirac trace has imaginary part `4 v a z ε(·, ·, p, q)` when the incoming
parton momentum is `z p` and the outgoing momentum is `z p + q`. The basis in
`Hadronic.fromF1F2F3` is half this volume-form contraction, so the odd tensor coefficient
is the spin-averaged coefficient `8 z v a`. Applying the existing `elasticWeight`
normalization gives the Born coefficient `2 v a` for `F₃`. The elastic atom is represented
by `CoefficientFunctional.deltaAtOne` in the Mellin fraction, as for the even channel.

The symmetric coefficients of the vector/axial channel have effective charge squared
`v² + a²`. The theorem
`PVES.Electroweak.helicityLeptonicTrace_true_add_false_im_div_two_eq_spinHalfChannelOdd`
identifies the imaginary coefficient with the massless helicity trace. See Devenish and
Cooper-Sarkar, *Deep Inelastic Scattering* (2004), chapters 3 and 5.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal

open EpsilonEridani.QFT.Factorization (CoefficientFunctional)
open EpsilonEridani.QFT.Factorization.DIS (HardKernel)

variable {Flavor : Type}

/-- An elastic channel with an additional coefficient for the parity-odd basis
`ε(·, ·, p, q) / 2`, factored into the vector/axial coupling product and a kinematic coefficient. -/
structure ElasticChannelOdd (Flavor : Type) extends ElasticChannel Flavor where
  /-- Vector times axial coupling for the parity-odd tensor. -/
  vectorAxialCoupling : Flavor → ℝ
  /-- Coefficient of the parity-odd tensor before the coupling product and elastic weight. -/
  oddCoeff : ℝ → ℝ

/-- The factor `p·q` converts the parity-odd invariant tensor coefficient to `F₃`. -/
def ElasticChannelOdd.hardF3 (E : ElasticChannelOdd Flavor) : HardKernel Flavor :=
  fun i x z Q2 => E.vectorAxialCoupling i * (E.pq * E.oddCoeff z) * E.weight x z Q2

/-- Evaluation of the parity-odd hard kernel. -/
@[simp] theorem ElasticChannelOdd.hardF3_apply (E : ElasticChannelOdd Flavor)
    (i : Flavor) (x z Q2 : ℝ) :
    E.hardF3 i x z Q2 =
      E.vectorAxialCoupling i * (E.pq * E.oddCoeff z) * E.weight x z Q2 := (rfl)

/-- The elastic `F₃` coefficient functional samples the Mellin fraction `1`, corresponding to
`z = x` in the partonic tensor. -/
def ElasticChannelOdd.hardF3Coefficient (E : ElasticChannelOdd Flavor) (i : Flavor) (x Q2 : ℝ) :
    CoefficientFunctional :=
  CoefficientFunctional.deltaAtOne (E.hardF3 i x x Q2)

/-- The elastic `F₃` coefficient functional is the atom weighted by the on-shell hard kernel. -/
theorem ElasticChannelOdd.hardF3Coefficient_eq_deltaAtOne (E : ElasticChannelOdd Flavor)
    (i : Flavor) (x Q2 : ℝ) :
    E.hardF3Coefficient i x Q2 = CoefficientFunctional.deltaAtOne (E.hardF3 i x x Q2) := (rfl)

/-- Action of the elastic `F₃` coefficient functional on a test function. -/
@[simp] theorem ElasticChannelOdd.hardF3Coefficient_apply (E : ElasticChannelOdd Flavor)
    (i : Flavor) (x Q2 : ℝ) (φ : ℝ → ℝ) :
    E.hardF3Coefficient i x Q2 φ = E.hardF3 i x x Q2 * φ 1 := by
  simp [ElasticChannelOdd.hardF3Coefficient]

/-- The massless spin-half elastic vector/axial channel. The even squared coupling is `v² + a²`.
The odd coefficient `8 z` times `v a` is input from the spin-averaged trace in the
half-volume-form basis, as verified in `PVES.Electroweak.PartonTrace`. -/
def spinHalfChannelOdd (v a : Flavor → ℝ) (pq : ℝ) (weight : ℝ → ℝ → ℝ → ℝ) :
    ElasticChannelOdd Flavor where
  toElasticChannel := spinHalfChannel (fun i => v i ^ 2 + a i ^ 2) pq weight
  vectorAxialCoupling := fun i => v i * a i
  oddCoeff := fun z => 8 * z

/-- The parity-even channel of the vector/axial spin-half channel. -/
@[simp] theorem spinHalfChannelOdd_toElasticChannel (v a : Flavor → ℝ) (pq : ℝ)
    (weight : ℝ → ℝ → ℝ → ℝ) :
    (spinHalfChannelOdd v a pq weight).toElasticChannel =
      spinHalfChannel (fun i => v i ^ 2 + a i ^ 2) pq weight := (rfl)

/-- The odd coupling product of the vector/axial spin-half channel. -/
@[simp] theorem spinHalfChannelOdd_vectorAxialCoupling (v a : Flavor → ℝ) (pq : ℝ)
    (weight : ℝ → ℝ → ℝ → ℝ) :
    (spinHalfChannelOdd v a pq weight).vectorAxialCoupling = fun i => v i * a i := (rfl)

/-- The coefficient of the parity-odd tensor of the spin-half channel. -/
@[simp] theorem spinHalfChannelOdd_oddCoeff (v a : Flavor → ℝ) (pq : ℝ)
    (weight : ℝ → ℝ → ℝ → ℝ) :
    (spinHalfChannelOdd v a pq weight).oddCoeff = fun z => 8 * z := (rfl)

/-- The odd hard kernel before elastic normalization, including the vector/axial factors. -/
theorem spinHalfChannelOdd_hardF3_apply (v a : Flavor → ℝ) (pq : ℝ)
    (weight : ℝ → ℝ → ℝ → ℝ) (i : Flavor) (x z Q2 : ℝ) :
    (spinHalfChannelOdd v a pq weight).hardF3 i x z Q2 =
      v i * a i * (pq * (8 * z)) * weight x z Q2 := (rfl)

/-- The normalized parity-odd spin-half hard coefficient is `2 vᵢ aᵢ`. -/
theorem spinHalfChannelOdd_hardF3_elasticWeight (v a : Flavor → ℝ) {pq z : ℝ}
    (hpq : pq ≠ 0) (hz : z ≠ 0) (i : Flavor) (x Q2 : ℝ) :
    (spinHalfChannelOdd v a pq (elasticWeight pq)).hardF3 i x z Q2 = 2 * v i * a i := by
  rw [spinHalfChannelOdd_hardF3_apply, elasticWeight_apply]
  field_simp
  ring

/-- The normalized `F₃` Born coefficient is `2 vᵢ aᵢ δ(1-u)` in the Mellin fraction `u`. -/
theorem spinHalfChannelOdd_hardF3Coefficient_elasticWeight (v a : Flavor → ℝ) {pq x : ℝ}
    (hpq : pq ≠ 0) (hx : x ≠ 0) (i : Flavor) (Q2 : ℝ) :
    (spinHalfChannelOdd v a pq (elasticWeight pq)).hardF3Coefficient i x Q2 =
      CoefficientFunctional.deltaAtOne (2 * v i * a i) := by
  rw [ElasticChannelOdd.hardF3Coefficient_eq_deltaAtOne,
    spinHalfChannelOdd_hardF3_elasticWeight v a hpq hx]

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal

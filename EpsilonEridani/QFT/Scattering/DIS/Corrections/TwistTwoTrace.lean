/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Positivity.Finset

/-!
# Target-mass terms of a spin-two twist-two operator

The symmetric traceless spin-two quark and gluon operators have canonical dimension four, hence
geometric twist two. For a spin-averaged forward matrix element, Lorentz covariance permits the
tensor structures `p_μ p_ν` and `g_{μν}`. Tracelessness fixes their relative coefficient. With
reduced matrix element `A` and the mostly-minus metric, the matrix element is
`A (p_μ p_ν - (p² / 4) g_{μν})`.

Contracting this tensor twice with the probe momentum and dividing by `(p·q)²` gives
`A (1 + M² x² / Q²)`. This shows explicitly how the trace subtraction of a twist-two operator
produces a power-suppressed term without an additional twist-four matrix element. The calculation
concerns the spin-two contraction entering the moment expansion, with its overall Wilson
coefficient factored out. It does not derive the full structure function or its Wilson coefficients.

The projection uses `Matrix.tracelessPart`, also used for the quark and gluon energy-momentum
tensors in `EpsilonEridani.QFT.QCD.EnergyMomentumTensor.TraceDecomposition`.

## References

* H. Georgi and H. D. Politzer, *Freedom at moderate energies: masses in color dynamics*,
  Phys. Rev. D **14** (1976) 1829.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*,
  arXiv:hep-ph/9602236.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Matrix Kinematics Filter Asymptotics
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spin-two forward tensor of a twist-two operator, with reduced matrix element `A`.
The momentum is contravariant and is lowered by the metric `g` before taking its outer product.
The trace is subtracted in dimension `Fintype.card n`. -/
def twistTwoSpinTwoTensor (g : Matrix n n ℝ) (p : n → ℝ) (A : ℝ) : Matrix n n ℝ :=
  A • tracelessPart g (vecMulVec (g *ᵥ p) (g *ᵥ p))

/-- The forward tensor is the reduced matrix element times the traceless projection. -/
lemma twistTwoSpinTwoTensor_def (g : Matrix n n ℝ) (p : n → ℝ) (A : ℝ) :
    twistTwoSpinTwoTensor g p A = A • tracelessPart g (vecMulVec (g *ᵥ p) (g *ᵥ p)) := (rfl)

/-- A vanishing reduced matrix element gives a vanishing spin-two tensor. -/
@[simp] theorem twistTwoSpinTwoTensor_zero (g : Matrix n n ℝ) (p : n → ℝ) :
    twistTwoSpinTwoTensor g p 0 = 0 := by
  rw [twistTwoSpinTwoTensor_def, zero_smul]

/-- The spin-two tensor is additive in the reduced matrix element. -/
@[simp] theorem twistTwoSpinTwoTensor_add (g : Matrix n n ℝ) (p : n → ℝ) (A B : ℝ) :
    twistTwoSpinTwoTensor g p (A + B) =
      twistTwoSpinTwoTensor g p A + twistTwoSpinTwoTensor g p B := by
  simp only [twistTwoSpinTwoTensor_def, add_smul]

/-- Scaling the reduced matrix element scales the spin-two tensor. -/
theorem twistTwoSpinTwoTensor_mul (g : Matrix n n ℝ) (p : n → ℝ) (c A : ℝ) :
    twistTwoSpinTwoTensor g p (c * A) = c • twistTwoSpinTwoTensor g p A := by
  simp only [twistTwoSpinTwoTensor_def, mul_smul]

/-- The spin-two tensor has zero metric trace. -/
@[simp] theorem trace_inv_mul_twistTwoSpinTwoTensor [Nonempty n]
    (g : Matrix n n ℝ) (p : n → ℝ) (A : ℝ) :
    trace (g⁻¹ * twistTwoSpinTwoTensor g p A) = 0 := by
  rw [twistTwoSpinTwoTensor_def, Matrix.mul_smul, trace_smul,
    trace_inv_mul_tracelessPart (by positivity), smul_zero]

/-- The spin-two tensor is symmetric for a symmetric metric. -/
theorem isSymm_twistTwoSpinTwoTensor {g : Matrix n n ℝ} (hg : g.IsSymm)
    (p : n → ℝ) (A : ℝ) : (twistTwoSpinTwoTensor g p A).IsSymm := by
  rw [twistTwoSpinTwoTensor_def]
  apply IsSymm.smul
  apply isSymm_tracelessPart hg
  exact transpose_vecMulVec _ _

/-- Tracelessness fixes the metric term of a forward matrix element with the two
spin-averaged Lorentz structures. The coefficient of the outer product is the sole reduced
matrix element. -/
theorem eq_twistTwoSpinTwoTensor_of_trace_inv_mul_eq_zero [Nonempty n]
    {g T : Matrix n n ℝ} (hg : g.det ≠ 0) {p : n → ℝ} {A B : ℝ}
    (hT : T = A • vecMulVec (g *ᵥ p) (g *ᵥ p) + B • g)
    (htrace : trace (g⁻¹ * T) = 0) :
    T = twistTwoSpinTwoTensor g p A := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
  calc
    T = tracelessPart g T := ((tracelessPart_eq_self_iff hn).2 htrace).symm
    _ = twistTwoSpinTwoTensor g p A := by
      rw [hT, map_add, map_smul, map_smul, tracelessPart_self hg hn, smul_zero, add_zero,
        twistTwoSpinTwoTensor_def]

/-- The trace subtraction is `(p·p)/D` times the metric in dimension `D`. -/
theorem twistTwoSpinTwoTensor_eq {g : Matrix n n ℝ} (hg : g.det ≠ 0)
    (p : n → ℝ) (A : ℝ) :
    twistTwoSpinTwoTensor g p A =
      A • (vecMulVec (g *ᵥ p) (g *ᵥ p) -
        (g.toBilin' p p / Fintype.card n) • g) := by
  simp [twistTwoSpinTwoTensor_def, tracelessPart_apply, tracePart_apply, mul_vecMulVec,
    nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg),
    trace_vecMulVec, toBilin'_apply']

/-- Evaluation on two probe vectors gives the outer product of the two scalar products
and the metric correction fixed by tracelessness. -/
theorem twistTwoSpinTwoTensor_toBilin'_apply {g : Matrix n n ℝ}
    (hg : g.det ≠ 0) (hs : g.IsSymm) (p u v : n → ℝ) (A : ℝ) :
    (twistTwoSpinTwoTensor g p A).toBilin' u v =
      A * (g.toBilin' p u * g.toBilin' p v -
        g.toBilin' p p / Fintype.card n * g.toBilin' u v) := by
  have hsymm := isSymm_toBilin'_iff_isSymm.mpr hs
  simp only [twistTwoSpinTwoTensor_eq hg, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.BilinForm.sub_apply, smul_eq_mul, toBilin'_vecMulVec,
    dotProduct_comm (g *ᵥ p) v, ← toBilin'_apply', hsymm.eq u p, hsymm.eq v p]

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The double contraction with the DIS momentum transfer in four dimensions is
`A ((p·q)² + M² Q² / 4)`. The sign of the correction follows from `q² = -Q²`. -/
theorem twistTwoSpinTwoTensor_contract {g : Matrix d d ℝ}
    (hg : g.det ≠ 0) (hs : g.IsSymm) (hn : Fintype.card d = 4)
    (K : DisKinematics (d → ℝ)) (A : ℝ) :
    (twistTwoSpinTwoTensor g K.p A).toBilin' K.q K.q =
      A * (g.toBilin' K.p K.q ^ 2 + K.M2 g.toBilin' * K.Q2 g.toBilin' / 4) := by
  rw [twistTwoSpinTwoTensor_toBilin'_apply hg hs, hn, K.M2_def, K.Q2_def]
  push_cast
  ring

/-- For nonvanishing `p·q`, the normalized spin-two contraction consists of the
reduced matrix element and its exact relative target-mass term `γ²/4`. -/
theorem twistTwoSpinTwoTensor_contract_div {g : Matrix d d ℝ}
    (hg : g.det ≠ 0) (hs : g.IsSymm) (hn : Fintype.card d = 4)
    (K : DisKinematics (d → ℝ)) (A : ℝ) (hpq : g.toBilin' K.p K.q ≠ 0) :
    (twistTwoSpinTwoTensor g K.p A).toBilin' K.q K.q / g.toBilin' K.p K.q ^ 2 =
      A * (1 + K.gammaSq g.toBilin' / 4) := by
  rw [twistTwoSpinTwoTensor_contract hg hs hn, K.gammaSq_eq_M2_mul_Q2_div]
  field_simp

/-- The difference between the normalized contraction and its leading term is
`A M² x² / Q²`. This is a power correction from the spin-two twist-two tensor. -/
theorem twistTwoSpinTwoTensor_contract_div_sub {g : Matrix d d ℝ}
    (hg : g.det ≠ 0) (hs : g.IsSymm) (hn : Fintype.card d = 4)
    (K : DisKinematics (d → ℝ)) (A : ℝ) (hpq : g.toBilin' K.p K.q ≠ 0) :
    (twistTwoSpinTwoTensor g K.p A).toBilin' K.q K.q / g.toBilin' K.p K.q ^ 2 - A =
      A * K.M2 g.toBilin' * K.xBj g.toBilin' ^ 2 / K.Q2 g.toBilin' := by
  rw [twistTwoSpinTwoTensor_contract_div hg hs hn K A hpq, K.gammaSq_def]
  ring

/-- For a nonzero reduced matrix element, squared target mass and Bjorken fraction, the
trace-subtraction contribution is nonzero even though the source operator is twist two. -/
theorem twistTwoSpinTwoTensor_contract_div_ne {g : Matrix d d ℝ}
    (hg : g.det ≠ 0) (hs : g.IsSymm) (hn : Fintype.card d = 4)
    (K : DisKinematics (d → ℝ)) {A : ℝ} (hA : A ≠ 0)
    (hM : K.M2 g.toBilin' ≠ 0) (hx : K.xBj g.toBilin' ≠ 0) :
    (twistTwoSpinTwoTensor g K.p A).toBilin' K.q K.q / g.toBilin' K.p K.q ^ 2 ≠ A := by
  rw [← sub_ne_zero, twistTwoSpinTwoTensor_contract_div_sub hg hs hn K A
    (K.pq_ne_zero_of_xBj_ne_zero _ hx)]
  have hQ : K.Q2 g.toBilin' ≠ 0 := by
    rw [K.Q2_def, neg_ne_zero]
    exact K.q_sq_ne_zero_of_xBj_ne_zero _ hx
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hA hM) (pow_ne_zero _ hx)) hQ

/-- At fixed nonzero Bjorken fraction and squared target mass, the nonzero trace correction
has precisely the inverse-hard-scale-squared order. -/
theorem isTheta_twistTwoSpinTwoTensor_contract_div_sub {g : Matrix d d ℝ}
    (hg : g.det ≠ 0) (hs : g.IsSymm) (hn : Fintype.card d = 4)
    {ι : Type*} {l : Filter ι} (K : ι → DisKinematics (d → ℝ))
    {A M2 x : ℝ} (hA : A ≠ 0) (hM : M2 ≠ 0) (hx : x ≠ 0)
    (hMass : ∀ᶠ i in l, (K i).M2 g.toBilin' = M2)
    (hBj : ∀ᶠ i in l, (K i).xBj g.toBilin' = x) :
    (fun i => (twistTwoSpinTwoTensor g (K i).p A).toBilin' (K i).q (K i).q /
      g.toBilin' (K i).p (K i).q ^ 2 - A) =Θ[l]
      (fun i => ((K i).Q2 g.toBilin')⁻¹) := by
  have hc : A * M2 * x ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA hM) (pow_ne_zero _ hx)
  refine Filter.EventuallyEq.trans_isTheta ?_
    ((isTheta_refl (fun i => ((K i).Q2 g.toBilin')⁻¹) l).const_mul_left hc)
  filter_upwards [hMass, hBj] with i hMi hBi
  have hxi : (K i).xBj g.toBilin' ≠ 0 := by simpa only [hBi] using hx
  simpa only [hMi, hBi, div_eq_mul_inv] using
    twistTwoSpinTwoTensor_contract_div_sub hg hs hn (K i) A
      ((K i).pq_ne_zero_of_xBj_ne_zero _ hxi)

end EpsilonEridani.QFT.Scattering.DIS.Corrections

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.Slash
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Parameters

/-!
# Helicity-projected leptonic traces

For massless fermions the incoming spin density of definite helicity is
`P_λ (slash k)`, with `P_λ = (1 + λ γ⁵)/2`; summing over the outgoing spin gives `slash k'`.
For real vector and axial couplings `c, d`, the trace with the two current vertices is

`Tr[P_λ (slash k) (slash v) (c_V - c_A γ⁵) (slash k') (slash w) (d_V - d_A γ⁵)]`.

This file evaluates this trace with both couplings and the helicity explicit.
The slots `v, w` are Lorentz vectors. In the ordering displayed above, the unit-vector-current
trace is `2 (S - i λ A)`, with the symmetric tensor `S = lMuNu` and the antisymmetric tensor
`A = lMuNuOdd` using the Minkowski volume form (ε₀₁₂₃ = −1).
Each vertex contributes its chiral coupling `g_V - λ g_A`, including for interference
between distinct currents. Summing over the incoming helicities recovers the spin-summed
vector/axial tensor, restoring the factor of `i` in the antisymmetric part.

The massless approximation enters in the spin densities used in the trace. The algebraic
identities themselves hold for arbitrary momentum vectors. In the charged-current case the
vertex is `(slash v) P_L`, and the positive-helicity fermion trace vanishes by
projector orthogonality (`trace_rightChiralProjector_mul_slash_mul_leftChiralProjector_eq_zero`).
The charged-current coupling pairs are `leptonChargedCurrentCouplings`, the pair `(1, 1)` with
vertex `1 - γ⁵ = 2 P_L`, and its charge conjugate `antileptonChargedCurrentCouplings`, the pair
`(-1, 1)` with vertex `-1 - γ⁵ = -2 P_R`.
More generally, the trace vanishes whenever either vertex annihilates the chiral component
selected by the helicity (`helicityLeptonicTrace_eq_zero_of_helicityCoupling_eq_zero`).

References: Halzen and Martin, *Quarks and Leptons* (1984); Devenish and Cooper-Sarkar,
*Deep Inelastic Scattering* (2004), ch. 3.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open spaceTime spaceTime.γ.Slash Lorentz Lorentz.Vector Matrix Complex
open Tensors.Leptonic Kinematics

/-- The chiral projector selecting the incoming massless fermion of the given helicity.
For a fermion, positive helicity is right chirality and negative helicity is left chirality. -/
def helicityProjector (h : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  if h then rightChiralProjector else leftChiralProjector

/-- Positive helicity selects the right chiral projector. -/
@[simp]
theorem helicityProjector_true : helicityProjector true = rightChiralProjector := (rfl)

/-- Negative helicity selects the left chiral projector. -/
@[simp]
theorem helicityProjector_false : helicityProjector false = leftChiralProjector := (rfl)

/-- The projector of helicity λ is `(1 + λ γ⁵)/2`. -/
theorem helicityProjector_eq (h : Bool) :
    helicityProjector h = (2 : ℂ)⁻¹ • (1 + (helicitySign h : ℂ) • γ5) := by
  cases h <;> simp [leftChiralProjector_eq, rightChiralProjector_eq, sub_eq_add_neg]

/-- The chirality matrix acts on the helicity projector with eigenvalue λ. -/
@[simp]
theorem helicityProjector_mul_γ5 (h : Bool) :
    helicityProjector h * γ5 = (helicitySign h : ℂ) • helicityProjector h := by
  cases h <;>
    simp [leftChiralProjector_eq, rightChiralProjector_eq, sub_mul, add_mul] <;>
    module

/-- The incoming helicity projector commutes with the product of two slashes. -/
theorem helicityProjector_mul_slash_mul_slash (h : Bool) (a b : Vector 3) :
    helicityProjector h * (slash a * slash b) = (slash a * slash b) * helicityProjector h := by
  rw [helicityProjector_eq]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    EpsilonEridani.gamma5_mul_slash_mul_slash]

/-- The vector/axial factor acts on the incoming helicity projector by the chiral coupling. -/
@[simp]
theorem helicityProjector_mul_va (h : Bool) (c : FermionNeutralCurrentCouplings) :
    helicityProjector h * (c.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) - c.gA • γ5) =
      c.helicityCoupling h • helicityProjector h := by
  rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, helicityProjector_mul_γ5,
    Complex.coe_smul, FermionNeutralCurrentCouplings.helicityCoupling_def]
  module

/-- The same chiral coupling multiplies the projector when the vector/axial factor is on
its left. -/
@[simp]
theorem va_mul_helicityProjector (h : Bool) (c : FermionNeutralCurrentCouplings) :
    (c.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) - c.gA • γ5) * helicityProjector h =
      c.helicityCoupling h • helicityProjector h := by
  rw [← helicityProjector_mul_va h c]
  -- Both factors are polynomials in γ⁵.
  simp only [← Complex.coe_smul, helicityProjector_eq, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, γ5_mul_self, smul_smul]
  module

private theorem minkowskiVolumeForm_leptonic_order (k k' v w : Vector 3) :
    minkowskiVolumeForm ![k, v, k', w] = -minkowskiVolumeForm ![v, w, k, k'] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3
  have he : ![k, v, k', w] = ![v, w, k, k'] ∘ σ := by
    funext i
    fin_cases i <;> rfl
  rw [he, minkowskiVolumeForm.map_perm]
  simp [σ, Equiv.Perm.sign_swap']

/-- The trace with a helicity projector and two vector vertices is the symmetric leptonic tensor
minus `i λ` times its parity-odd part, with the factor two from the Dirac trace and projector. -/
theorem trace_helicityProjector_mul_slash_mul_slash_mul_slash_mul_slash
    (K : DisKinematics (Vector 3)) (h : Bool) (v w : Vector 3) :
    Matrix.trace (helicityProjector h * (slash K.k * slash v * slash K.kPrime * slash w)) =
      2 * ((lMuNu (minkowskiProduct (d := 3)).toBilinForm K v w : ℂ) -
        I * (helicitySign h : ℂ) * (lMuNuOdd minkowskiVolumeForm K v w : ℂ)) := by
  rw [helicityProjector_eq]
  simp only [smul_mul_assoc, add_mul, one_mul, Matrix.trace_smul, Matrix.trace_add,
    ← mul_assoc, smul_eq_mul, spaceTime.γ.Trace.slash_mul_slash_mul_slash_mul_slash_trace,
    gamma5_slash_mul_slash_mul_slash_mul_slash_trace_eq_volumeForm, lMuNu_apply,
    lMuNuOdd_apply, ContinuousLinearMap.toBilinForm_apply,
    ofReal_sub, ofReal_mul, ofReal_add]
  rw [minkowskiVolumeForm_leptonic_order K.k K.kPrime v w, ofReal_neg,
    minkowskiProduct_symm v K.kPrime]
  ring

/-- The massless leptonic trace for an incoming fermion of helicity h, summed over the outgoing
spin, with real vector/axial coupling pairs c and d at the two vertices. -/
def helicityLeptonicTrace (K : DisKinematics (Vector 3)) (h : Bool)
    (c d : FermionNeutralCurrentCouplings) (v w : Vector 3) : ℂ :=
  Matrix.trace (helicityProjector h *
    (slash K.k * slash v * (c.gV • 1 - c.gA • γ5)) *
    (slash K.kPrime * slash w * (d.gV • 1 - d.gA • γ5)))

/-- Both vector/axial vertices contribute their own helicity coupling, multiplying the same
kinematic trace. This holds also for distinct currents in an interference term. -/
theorem helicityLeptonicTrace_eq (K : DisKinematics (Vector 3)) (h : Bool)
    (c d : FermionNeutralCurrentCouplings) (v w : Vector 3) :
    helicityLeptonicTrace K h c d v w =
      (c.helicityCoupling h : ℂ) * (d.helicityCoupling h : ℂ) *
        (2 * ((lMuNu (minkowskiProduct (d := 3)).toBilinForm K v w : ℂ) -
          I * (helicitySign h : ℂ) * (lMuNuOdd minkowskiVolumeForm K v w : ℂ))) := by
  let A := slash K.k * slash v
  let B := slash K.kPrime * slash w
  let C := c.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) - c.gA • γ5
  let D := d.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) - d.gA • γ5
  have hA : helicityProjector h * A = A * helicityProjector h :=
    helicityProjector_mul_slash_mul_slash h K.k v
  have hC : helicityProjector h * C = (c.helicityCoupling h : ℂ) • helicityProjector h := by
    simpa only [Complex.coe_smul, C] using helicityProjector_mul_va h c
  have hD : D * helicityProjector h = (d.helicityCoupling h : ℂ) • helicityProjector h := by
    simpa only [Complex.coe_smul, D] using va_mul_helicityProjector h d
  have hPC : helicityProjector h * (A * C) =
      (c.helicityCoupling h : ℂ) • (helicityProjector h * A) := by
    rw [← mul_assoc, hA, mul_assoc, hC, mul_smul_comm, ← hA]
  rw [helicityLeptonicTrace]
  calc
    _ = Matrix.trace (D * helicityProjector h * (A * C) * B) := by
      simpa only [mul_assoc, A, B, C, D] using
        Matrix.trace_mul_comm (helicityProjector h * (A * C) * B) D
    _ = (c.helicityCoupling h : ℂ) * (d.helicityCoupling h : ℂ) *
        Matrix.trace (helicityProjector h * (A * B)) := by
      rw [hD, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, hPC, smul_mul_assoc,
        Matrix.trace_smul, mul_assoc (helicityProjector h)]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      simpa only [A, B, mul_assoc] using
        congrArg (fun z : ℂ => (c.helicityCoupling h : ℂ) * (d.helicityCoupling h : ℂ) * z)
          (trace_helicityProjector_mul_slash_mul_slash_mul_slash_mul_slash K h v w)

/-- **The chiral projection.** If either vertex `γ^μ (c_V - c_A γ⁵)` annihilates the chiral
component selected by the helicity, `c_V - λ c_A = 0`, the helicity-projected leptonic trace
vanishes for every pair of Lorentz slots. For a purely left-handed vertex (`g_R = 0`) this is the
vanishing of the right-helicity trace. -/
theorem helicityLeptonicTrace_eq_zero_of_helicityCoupling_eq_zero (K : DisKinematics (Vector 3))
    {h : Bool} {c d : FermionNeutralCurrentCouplings}
    (hcd : c.helicityCoupling h = 0 ∨ d.helicityCoupling h = 0) (v w : Vector 3) :
    helicityLeptonicTrace K h c d v w = 0 := by
  rcases hcd with hc | hd <;> simp [helicityLeptonicTrace_eq, *]

/-- The helicity sum of the interference trace has a symmetric coefficient
c_V d_V + c_A d_A and a parity-odd coefficient c_V d_A + c_A d_V. -/
theorem helicityLeptonicTrace_true_add_false (K : DisKinematics (Vector 3))
    (c d : FermionNeutralCurrentCouplings) (v w : Vector 3) :
    helicityLeptonicTrace K true c d v w + helicityLeptonicTrace K false c d v w =
      4 * (((c.gV * d.gV + c.gA * d.gA : ℝ) : ℂ) *
          (lMuNu (minkowskiProduct (d := 3)).toBilinForm K v w : ℂ) +
        I * ((c.gV * d.gA + c.gA * d.gV : ℝ) : ℂ) *
          (lMuNuOdd minkowskiVolumeForm K v w : ℂ)) := by
  simp only [helicityLeptonicTrace_eq, FermionNeutralCurrentCouplings.helicityCoupling_def,
    helicitySign_true, helicitySign_false, ofReal_sub, ofReal_mul, ofReal_add, ofReal_one,
    ofReal_neg]
  ring

/-- The real tensor convention, which removes the factor of i from the parity-odd part,
is recovered from the real and imaginary parts of the spin-summed trace. -/
theorem re_add_im_helicityLeptonicTrace_true_add_false_self (K : DisKinematics (Vector 3))
    (c : FermionNeutralCurrentCouplings) (v w : Vector 3) :
    (helicityLeptonicTrace K true c c v w + helicityLeptonicTrace K false c c v w).re +
      (helicityLeptonicTrace K true c c v w + helicityLeptonicTrace K false c c v w).im =
        4 * lMuNuVA (minkowskiProduct (d := 3)).toBilinForm
          minkowskiVolumeForm K c.gV c.gA v w := by
  rw [helicityLeptonicTrace_true_add_false]
  simp [Complex.mul_re, Complex.mul_im, lMuNuVA_apply]
  ring

/-- In the spin-summed pure-photon trace, both axial couplings are zero. The parity-odd part
vanishes, leaving the symmetric tensor weighted by the two vector couplings. -/
theorem helicityLeptonicTrace_true_add_false_vector (K : DisKinematics (Vector 3))
    (q q' : ℝ) (v w : Vector 3) :
    helicityLeptonicTrace K true ⟨q, 0⟩ ⟨q', 0⟩ v w +
      helicityLeptonicTrace K false ⟨q, 0⟩ ⟨q', 0⟩ v w =
        4 * (q : ℂ) * (q' : ℂ) * (lMuNu (minkowskiProduct (d := 3)).toBilinForm K v w : ℂ) := by
  rw [helicityLeptonicTrace_true_add_false]
  simp [mul_assoc]

/-!
## The charged-current vertex
-/

/-- The vector/axial coupling pair `(1, 1)` of the charged-current vertex of an incoming lepton,
`γ^μ (1 - γ⁵) = 2 γ^μ P_L`. -/
def leptonChargedCurrentCouplings : FermionNeutralCurrentCouplings := ⟨1, 1⟩

/-- The charge-conjugate pair `(-1, 1)`, describing the charged-current vertex of an incoming
antilepton in the conventions of `CrossSection.neutralCurrent`. -/
def antileptonChargedCurrentCouplings : FermionNeutralCurrentCouplings := ⟨-1, 1⟩

/-- The lepton vertex has vector coupling `1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gV : leptonChargedCurrentCouplings.gV = 1 := (rfl)

/-- The lepton vertex has axial coupling `1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gA : leptonChargedCurrentCouplings.gA = 1 := (rfl)

/-- The antilepton vertex has vector coupling `-1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gV : antileptonChargedCurrentCouplings.gV = -1 := (rfl)

/-- The antilepton vertex has axial coupling `1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gA : antileptonChargedCurrentCouplings.gA = 1 := (rfl)

/-- The lepton vertex is purely left-handed: `g_R = 0`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gR : leptonChargedCurrentCouplings.gR = 0 := by
  simp [FermionNeutralCurrentCouplings.gR_def]

/-- The lepton vertex has `g_L = 1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gL : leptonChargedCurrentCouplings.gL = 1 := by
  norm_num [FermionNeutralCurrentCouplings.gL_def]

/-- The antilepton vertex has no left-handed coupling: `g_L = 0`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gL : antileptonChargedCurrentCouplings.gL = 0 := by
  simp [FermionNeutralCurrentCouplings.gL_def]

/-- The antilepton vertex has `g_R = -1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gR : antileptonChargedCurrentCouplings.gR = -1 := by
  norm_num [FermionNeutralCurrentCouplings.gR_def]

/-- The lepton vertex matrix `1 - γ⁵` is twice the left chiral projector. -/
theorem leptonChargedCurrentCouplings_vertex :
    leptonChargedCurrentCouplings.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        leptonChargedCurrentCouplings.gA • γ5 = (2 : ℂ) • leftChiralProjector := by
  rw [leftChiralProjector_eq, smul_smul]
  norm_num

/-- The antilepton vertex matrix `-1 - γ⁵` is minus twice the right chiral projector. -/
theorem antileptonChargedCurrentCouplings_vertex :
    antileptonChargedCurrentCouplings.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        antileptonChargedCurrentCouplings.gA • γ5 = (-2 : ℂ) • rightChiralProjector := by
  rw [rightChiralProjector_eq, smul_smul, antileptonChargedCurrentCouplings_gV,
    antileptonChargedCurrentCouplings_gA]
  norm_num
  module

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

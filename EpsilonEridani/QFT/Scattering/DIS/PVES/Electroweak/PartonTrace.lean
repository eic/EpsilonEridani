/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ElasticOdd
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.LeptonicTrace

/-!
# Parity-odd partonic Dirac trace

The imaginary part of the spin-averaged massless vector/axial trace, evaluated on the
incoming and outgoing parton momenta, determines the parity-odd tensor coefficient of
`Tensors.Longitudinal.spinHalfChannelOdd` in the half-volume-form basis.
The trace conventions are those of `PVES.Electroweak.LeptonicTrace`; see Devenish and
Cooper-Sarkar, *Deep Inelastic Scattering* (2004), chapters 3 and 5.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open Lorentz Lorentz.Vector Kinematics Tensors.Hadronic

/-- The independent Dirac-trace calculation of the odd spin-half tensor coefficient. With
massless spin densities, the half-sum of incoming helicities (spin average) has imaginary part
`8 z v a` times the parity-odd basis `ε(·, ·, p, q) / 2`.
Here `P` supplies the two parton momenta to the existing fermion trace. -/
theorem helicityLeptonicTrace_true_add_false_im_div_two_eq_of_partonic (v a : ℝ)
    (K P : DisKinematics (Vector 3)) (z : ℝ)
    (hk : P.k = z • K.p) (hk' : P.kPrime = z • K.p + K.q) (u w : Vector 3) :
    ((helicityLeptonicTrace P true ⟨v, a⟩ ⟨v, a⟩ u w +
      helicityLeptonicTrace P false ⟨v, a⟩ ⟨v, a⟩ u w).im / 2) =
      v * a * (8 * z) * (((2 : ℝ)⁻¹ • aOfAlt minkowskiVolumeForm K) u w) := by
  rw [helicityLeptonicTrace_true_add_false, lMuNuOdd_eq_smul_aOfAlt_of_k_eq_smul _ _ _ _ hk hk']
  simp [Complex.mul_im, Complex.mul_re]
  ring

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

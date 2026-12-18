/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ParityOdd
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm

/-!
# Leptonic–hadronic tensor contraction in inclusive DIS

For massless leptons, contracting the transverse projector and the transverse target momentum
with the leptonic tensor produces the two parity-even coefficients of the inclusive cross
section. The alternating tensors give the parity-odd coefficient, with the mixed terms
vanishing by symmetry. The coefficients `F1`, `F2c` and `F3c` of the real hadronic tensor
are arbitrary. In the physical specialization in `Inclusive.Contraction`, the hadronic
coefficients are F₁, F₂/(p·q), and F₃/(2 p·q). The transposed hadronic argument incorporates
the factor i² = -1 from the two omitted parity-odd factors of i.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Contraction

open Kinematics Hadronic Leptonic
open Lorentz Lorentz.Vector LinearMap.BilinForm
open scoped Lorentz.Vector

section Even

variable {d : ℕ} (K : DisKinematics (Vector d))

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := d))

/-- The leptonic trace in one time and d spatial dimensions. -/
theorem minkowskiContract_lMuNu_minkowskiProduct :
    minkowskiContract (lMuNu η K) η = (1 - (d : ℝ)) * η K.k K.kPrime := by
  have h : lMuNu η K = linMulLin (η K.k) (η K.kPrime) +
      linMulLin (η K.kPrime) (η K.k) + (-η K.k K.kPrime) • η := by
    ext v w
    simp only [lMuNu_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      linMulLin_apply]
    ring
  rw [h]
  simp only [add_left (B := minkowskiContract),
    smul_left (B := minkowskiContract),
    minkowskiContract_linMulLin,
    minkowskiContract_minkowskiProduct_minkowskiProduct]
  rw [isSymm_toBilinForm_minkowskiProduct.eq K.kPrime K.k]
  ring

/-- The parity-even contraction uses precisely the two transverse basis tensors.
For massless leptons, conservation lets us evaluate at the unprojected target momentum. -/
theorem minkowskiContract_lMuNu_fromF1F2 (F1 F2c : ℝ)
    (hk : η K.k K.k = 0) (hk' : η K.kPrime K.kPrime = 0) :
    minkowskiContract (lMuNu η K) (fromF1F2 η K F1 F2c) =
      ((d : ℝ) - 1) * η K.k K.kPrime * F1 +
        (2 * η K.p K.k * η K.p K.kPrime - η K.k K.kPrime * η K.p K.p) * F2c := by
  have hq (v : Vector d) : lMuNu η K K.q v = 0 := by
    rw [lMuNu_apply_q_left η K isSymm_toBilinForm_minkowskiProduct, hk, hk']
    ring
  have hq' (v : Vector d) : lMuNu η K v K.q = 0 :=
    (lMuNu_isSymm η K isSymm_toBilinForm_minkowskiProduct).eq v K.q |>.trans (hq v)
  have ht : lMuNu η K (pTransverse η K) (pTransverse η K) = lMuNu η K K.p K.p := by
    rw [← apply_p_eq_apply_pTransverse (g := η) (K := K) (hq _),
      pTransverse_eq_sub_smul]
    simp [LinearMap.map_sub, hq']
  rw [isSymm_minkowskiContract.eq, fromF1F2, transverseMetric]
  simp only [add_left (B := minkowskiContract), smul_left (B := minkowskiContract),
    minkowskiContract_linMulLin, hq, mul_zero, add_zero, ht]
  rw [isSymm_minkowskiContract.eq η, minkowskiContract_lMuNu_minkowskiProduct]
  simp only [lMuNu_apply, isSymm_toBilinForm_minkowskiProduct.eq K.k K.p,
    isSymm_toBilinForm_minkowskiProduct.eq K.kPrime K.p]
  ring

end Even

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

variable (K : DisKinematics (Vector 3))

/-- The odd–odd contraction is the Lorentzian double Levi-Civita contraction in the
four external momenta. -/
theorem minkowskiContract_lMuNuOdd_aOfAlt :
    minkowskiContract (lMuNuOdd minkowskiVolumeForm K) (aOfAlt minkowskiVolumeForm K) =
      -2 * (η K.k K.p * η K.kPrime K.q - η K.k K.q * η K.kPrime K.p) := by
  have hA : aOfAlt minkowskiVolumeForm K = minkowskiVolumeForm.bilinMap ![K.p, K.q] :=
    LinearMap.ext₂ fun v w => (aOfAlt_apply _ _ v w).trans
      (AlternatingMap.bilinMap_apply _ _ v w).symm
  rw [lMuNuOdd, hA]
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    minkowskiContract_minkowskiVolumeForm_bilinMap K.k K.kPrime K.p K.q

/-- The real tensor contraction separates the even and odd sectors. The mixed products
vanish for any value of the structure functions and any odd leptonic coefficient. -/
theorem minkowskiContract_add_smul_odd (s F1 F2c F3c : ℝ) :
    minkowskiContract (lMuNu η K + s • lMuNuOdd minkowskiVolumeForm K)
      (fromF1F2 η K F1 F2c + F3c • aOfAlt minkowskiVolumeForm K) =
      minkowskiContract (lMuNu η K) (fromF1F2 η K F1 F2c) +
        s * F3c * minkowskiContract (lMuNuOdd minkowskiVolumeForm K)
          (aOfAlt minkowskiVolumeForm K) := by
  have h₁ := minkowskiContract_eq_zero_of_isSymm_of_isAlt
    (lMuNu_isSymm η K isSymm_toBilinForm_minkowskiProduct)
    (isAlt_aOfAlt minkowskiVolumeForm K)
  have h₂ := minkowskiContract_eq_zero_of_isSymm_of_isAlt
    (fromF1F2_isSymm η K isSymm_toBilinForm_minkowskiProduct F1 F2c)
    (isAlt_lMuNuOdd minkowskiVolumeForm K)
  rw [isSymm_minkowskiContract.eq] at h₂
  simp only [add_left (B := minkowskiContract), smul_left (B := minkowskiContract),
    add_right (B := minkowskiContract),
    smul_right (B := minkowskiContract), h₁, h₂]
  ring

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Contraction

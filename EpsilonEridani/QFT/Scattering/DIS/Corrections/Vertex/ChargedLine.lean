/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.NullCoefficient
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.FormFactors
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.OnShellTriangle
public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

/-!
# Infrared cancellation for a charged line in an arbitrary cutoff frame

A charged particle scatters from momentum `p` to momentum `p'`. The soft-real emission from this
line, integrated up to an energy cutoff `ω₀` in a chosen frame, contains the logarithm of the
photon mass with the coefficient `eikonalAngularAverage` at the null endpoint. This file supplies
the virtual side for two arbitrary timelike momenta in a common time cone.

A virtual photon exchanged between an incoming leg `p` and an outgoing leg `q` gives the scalar
triangle `onShellTriangleIntegral` with the squared-mass profile
`interpolatedMassSq p q t = ((1 - t) p + t q)²`. The same denominator appears when the two photon
denominators of the soft-real pair term are combined by a Feynman parameter, which is why the two
infrared logarithms agree pair by pair. Summing over the two legs, with the self terms fixed by
the subtraction at zero transfer, gives the virtual correction of the line with the numerators
taken at zero photon momentum. Its sum with the soft-real correction has a finite limit as the
photon mass is removed.

Neither the masses of the two legs nor the cutoff frame is restricted, so different charged lines
of one process can be treated with a common cutoff. For a lepton line of mass `m` the one-loop
Dirac form factor is also covered. This extends
`tendsto_two_mul_vertexDiracCorrection_add_chargedLineSoftRelativeCorrection` from the rest frame
of the incoming lepton to every frame.

The scalar triangle here describes a pair with one incoming and one outgoing leg. Two incoming or
two outgoing legs have a denominator of indefinite sign and an additional Coulomb phase, and are
not described by this file.

## Main definitions

* `chargedLineSoftVirtualCorrection`: the virtual soft-numerator correction of a charged line.
* `chargedLineSoftVirtualFinitePart`: its finite part.

## Main statements

* `eikonalAngularAverage_one_eq_neg_sum_onShellTriangleLogCoefficient`: the soft-real
  logarithm as minus a sum over pairs of legs of virtual triangle coefficients.
* `tendsto_chargedLineSoftVirtualCorrection_add_eikonalSoftRealContraction`: the infrared
  cancellation for a charged line.
* `tendsto_chargedLineSoftVirtualCorrection_nhdsGT_zero_atBot`: without soft emission the virtual
  correction of a scattered charge diverges to `-∞`.
* `tendsto_eikonalSoftRealContraction_chargedLine_nhdsGT_zero_atTop`: the soft-real correction of a
  scattered charge diverges to `+∞`.
* `tendsto_two_mul_vertexDiracCorrection_add_eikonalSoftRealContraction`: the infrared
  cancellation for the Dirac form factor of a lepton in an arbitrary cutoff frame.

## References

* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. **13** (1961) 379.
* M. E. Peskin and D. V. Schroeder, *An Introduction to Quantum Field Theory*, §§6.3–6.5.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open Set Filter Kinematics Lorentz.Vector
open scoped Topology Lorentz.Vector

/-! ### The scalar triangle of two legs -/

section TwoLegs

variable {d : ℕ}

/-- For legs of equal mass the profile is that of the lepton vertex at the momentum transfer
`-(p - q)²`. -/
lemma interpolatedMassSq_eq_vertexParameterMassSq {p q : Lorentz.Vector d} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hq : ⟪q, q⟫ₘ = m ^ 2) :
    interpolatedMassSq p q = vertexParameterMassSq m (-⟪p - q, p - q⟫ₘ) := by
  funext t
  rw [interpolatedMassSq_eq, vertexParameterMassSq_def, minkowskiProduct_sub_self, hp, hq]
  ring

/-- Exchanging the legs preserves the logarithmic coefficient of their triangle. -/
lemma onShellTriangleLogCoefficient_interpolatedMassSq_comm (p q : Lorentz.Vector d) :
    onShellTriangleLogCoefficient (interpolatedMassSq p q) =
      onShellTriangleLogCoefficient (interpolatedMassSq q p) := by
  simpa only [interpolatedMassSq_one_sub] using
    onShellTriangleLogCoefficient_comp_one_sub (interpolatedMassSq q p)

/-- Exchanging the legs preserves their triangle. -/
lemma onShellTriangleIntegral_interpolatedMassSq_comm (p q : Lorentz.Vector d) (lam : ℝ) :
    onShellTriangleIntegral (interpolatedMassSq p q) lam =
      onShellTriangleIntegral (interpolatedMassSq q p) lam := by
  simpa only [interpolatedMassSq_one_sub] using
    onShellTriangleIntegral_comp_one_sub (interpolatedMassSq q p) lam

/-- Exchanging the legs preserves the finite part of their triangle. -/
lemma onShellTriangleFinitePart_interpolatedMassSq_comm (p q : Lorentz.Vector d) :
    onShellTriangleFinitePart (interpolatedMassSq p q) =
      onShellTriangleFinitePart (interpolatedMassSq q p) := by
  simpa only [interpolatedMassSq_one_sub] using
    onShellTriangleFinitePart_comp_one_sub (interpolatedMassSq q p)

/-- The infrared asymptotics of the triangle with timelike legs in a common time cone. -/
theorem tendsto_onShellTriangleIntegral_interpolatedMassSq_sub_log {p q : Lorentz.Vector d}
    (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ) (hpq : 0 < ⟪p, q⟫ₘ) :
    Tendsto (fun lam => onShellTriangleIntegral (interpolatedMassSq p q) lam -
      Real.log lam⁻¹ * onShellTriangleLogCoefficient (interpolatedMassSq p q)) (𝓝[>] 0)
      (𝓝 (onShellTriangleFinitePart (interpolatedMassSq p q))) :=
  tendsto_onShellTriangleIntegral_sub_log (continuous_interpolatedMassSq p q).continuousOn
    fun _ ht => interpolatedMassSq_pos hp hq hpq ht

end TwoLegs

/-! ### The soft-real logarithm in terms of virtual triangles -/

/-- For pairs of timelike legs in a common time cone, the coefficient of the soft-real infrared
logarithm is minus the sum over the pairs of the logarithmic coefficients of the scalar triangles
with the same two legs, weighted by the signed charges and the product of the momenta. -/
theorem eikonalAngularAverage_one_eq_neg_sum_onShellTriangleLogCoefficient {ι κ : Type*}
    [Fintype ι] [Fintype κ] (L : ι → ChargedLeg (Lorentz.Vector 3))
    (M : κ → ChargedLeg (Lorentz.Vector 3))
    (hLM : ∀ i j, 0 < ⟪(L i).momentum, (L i).momentum⟫ₘ ∧
      0 < ⟪(M j).momentum, (M j).momentum⟫ₘ ∧ 0 < ⟪(L i).momentum, (M j).momentum⟫ₘ) :
    eikonalAngularAverage L M 1 =
      -(∑ i, ∑ j, (L i).signedCharge * (M j).signedCharge *
        ⟪(L i).momentum, (M j).momentum⟫ₘ *
          onShellTriangleLogCoefficient
            (interpolatedMassSq (L i).momentum (M j).momentum)) := by
  simp only [eikonalAngularAverage_one_eq_neg_sum L M hLM, onShellTriangleLogCoefficient_def,
    interpolatedMassSq_eq]

/-- The coefficient of the soft-real infrared logarithm of a charged line, for timelike legs of any
nonzero masses in a common time cone. -/
theorem eikonalAngularAverage_chargedLine_one {p p' : Lorentz.Vector 3} (hp : 0 < ⟪p, p⟫ₘ)
    (hp' : 0 < ⟪p', p'⟫ₘ) (hpp' : 0 < ⟪p, p'⟫ₘ) (Q : ℝ) :
    eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 =
      Q ^ 2 * (2 * ⟪p, p'⟫ₘ * onShellTriangleLogCoefficient (interpolatedMassSq p p') - 2) := by
  have hself (v : Lorentz.Vector 3) :
      onShellTriangleLogCoefficient (interpolatedMassSq v v) = ⟪v, v⟫ₘ⁻¹ := by
    rw [interpolatedMassSq_self, onShellTriangleLogCoefficient_const]
  rw [eikonalAngularAverage_one_eq_neg_sum_onShellTriangleLogCoefficient _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hp, hp', hpp', minkowskiProduct_symm p' p]]
  simp only [Fin.sum_univ_two, chargedLine_zero, chargedLine_one, ChargedLeg.signedCharge_mk,
    LegDirection.sign_incoming, LegDirection.sign_outgoing, hself, minkowskiProduct_symm p' p,
    onShellTriangleLogCoefficient_interpolatedMassSq_comm p' p]
  field_simp
  ring

/-- The soft-real infrared logarithm of a charged line has the invariant null coefficient of
`SoftEmission.Basic`, in every frame and for timelike legs of any nonzero masses, in the same or in
opposite time cones. -/
theorem eikonalAngularAverage_chargedLine_one_eq_chargedLineNullCoefficient
    {p p' : Lorentz.Vector 3} (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ) (Q : ℝ) :
    eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 =
      Q ^ 2 * chargedLineNullCoefficient p p' := by
  have hne : ⟪p, p'⟫ₘ ≠ 0 := minkowskiProduct_ne_zero_of_timeLike
    ((timeLike_iff_norm_sq_pos _).2 hp) ((timeLike_iff_norm_sq_pos _).2 hp')
  -- Both sides are unchanged when `p'` is rescaled, so `p'` may be put on the mass shell and in
  -- the time cone of `p`.
  obtain ⟨c, hc, hcp, hpc⟩ : ∃ c : ℝ, c ≠ 0 ∧ ⟪c • p', c • p'⟫ₘ = ⟪p, p⟫ₘ ∧ 0 < ⟪p, c • p'⟫ₘ := by
    have hr : 0 < √(⟪p, p⟫ₘ / (⟪p', p'⟫ₘ * ⟪p, p'⟫ₘ ^ 2)) := by positivity
    refine ⟨√(⟪p, p⟫ₘ / (⟪p', p'⟫ₘ * ⟪p, p'⟫ₘ ^ 2)) * ⟪p, p'⟫ₘ, mul_ne_zero hr.ne' hne, ?_, ?_⟩
    · rw [minkowskiProduct_smul_self, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    · rw [map_smul, smul_eq_mul, mul_assoc]
      exact mul_pos hr (mul_self_pos.2 hne)
  have hm : ⟪p, p⟫ₘ = √⟪p, p⟫ₘ ^ 2 := (Real.sq_sqrt hp.le).symm
  rw [← eikonalAngularAverage_chargedLine_smul_right hc,
    ← eikonalAngularAverage_right_chargedLine_smul_right hc,
    ← chargedLineNullCoefficient_smul_right hc,
    eikonalAngularAverage_chargedLine_one hp (hcp ▸ hp) hpc,
    interpolatedMassSq_eq_vertexParameterMassSq hm (hcp.trans hm),
    ← vertexTriangleLogCoefficient_eq_onShellTriangleLogCoefficient,
    mul_vertexTriangleLogCoefficient_sub_two_eq_chargedLineNullCoefficient
      (Real.sqrt_pos.2 hp).ne' hm (hcp.trans hm)
      (neg_nonneg.2 (minkowskiProduct_sub_self_nonpos_of_minkowskiProduct_pos hcp.symm hpc))]

/-- The coefficient of the soft-real infrared logarithm of a charged line is positive for nonzero
charge and timelike legs with nonzero relative speed. -/
theorem eikonalAngularAverage_chargedLine_one_pos {Q : ℝ} (hQ : Q ≠ 0) {p p' : Lorentz.Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ) (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) :
    0 < eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 := by
  rw [eikonalAngularAverage_chargedLine_one_eq_chargedLineNullCoefficient hp hp']
  exact mul_pos (sq_pos_of_ne_zero hQ) (chargedLineNullCoefficient_pos hp hp' hrel)

/-! ### The virtual correction of a charged line -/

/-- The virtual correction to the relative cross section from one photon of mass `lam` attached
to a charged line `p → p'` of charge `Q`, with the numerators taken at zero photon momentum. The
exchange between the two legs contributes `-2 p·p'` times their scalar triangle. The self terms
`p²` and `p'²` subtract the zero-transfer value for each leg, so that the correction vanishes for
`p' = p`. It is twice the amplitude correction. The hypotheses of the results below describe the
physical domain: timelike legs in a common time cone and `lam > 0`. -/
def chargedLineSoftVirtualCorrection (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) : ℝ :=
  α / Real.pi * Q ^ 2 *
    (⟪p, p⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p) lam +
      ⟪p', p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p' p') lam -
      2 * ⟪p, p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p') lam)

lemma chargedLineSoftVirtualCorrection_def (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineSoftVirtualCorrection α Q p p' lam = α / Real.pi * Q ^ 2 *
      (⟪p, p⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p) lam +
        ⟪p', p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p' p') lam -
        2 * ⟪p, p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p') lam) := (rfl)

/-- The virtual correction is linear in the fine-structure constant. -/
theorem chargedLineSoftVirtualCorrection_eq_mul (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineSoftVirtualCorrection α Q p p' lam =
      α * chargedLineSoftVirtualCorrection 1 Q p p' lam := by
  rw [chargedLineSoftVirtualCorrection_def, chargedLineSoftVirtualCorrection_def]
  ring

/-- For legs of equal mass `m` and `Q2 = -(p - p')²` the virtual correction is the combination
`-(2 m² + Q2) C(Q2) + 2 m² C(0)` of lepton vertex triangles `C`. At unit charge these are the
infrared-singular terms of twice the renormalised Dirac correction `vertexDiracCorrection`. -/
theorem chargedLineSoftVirtualCorrection_eq_vertexTriangleIntegral (α Q : ℝ)
    {p p' : Lorentz.Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (lam : ℝ) :
    chargedLineSoftVirtualCorrection α Q p p' lam = α / Real.pi * Q ^ 2 *
      (-(2 * m ^ 2 + -⟪p - p', p - p'⟫ₘ) * vertexTriangleIntegral m (-⟪p - p', p - p'⟫ₘ) lam +
        2 * m ^ 2 * vertexTriangleIntegral m 0 lam) := by
  have hI (q q' : Lorentz.Vector 3) (hq : ⟪q, q⟫ₘ = m ^ 2) (hq' : ⟪q', q'⟫ₘ = m ^ 2) :
      onShellTriangleIntegral (interpolatedMassSq q q') lam =
        vertexTriangleIntegral m (-⟪q - q', q - q'⟫ₘ) lam := by
    rw [interpolatedMassSq_eq_vertexParameterMassSq hq hq',
      vertexTriangleIntegral_eq_onShellTriangleIntegral]
  have hprod : 2 * ⟪p, p'⟫ₘ = 2 * m ^ 2 + -⟪p - p', p - p'⟫ₘ := by
    rw [minkowskiProduct_sub_self, hp, hp']
    ring
  rw [chargedLineSoftVirtualCorrection_def, hI p p hp hp, hI p' p' hp' hp', hI p p' hp hp', hprod,
    hp, hp']
  simp only [sub_self, map_zero, neg_zero]
  ring

/-- Without momentum transfer the virtual correction of a charged line vanishes. -/
@[simp] theorem chargedLineSoftVirtualCorrection_self (α Q : ℝ) (p : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineSoftVirtualCorrection α Q p p lam = 0 := by
  rw [chargedLineSoftVirtualCorrection_def]
  ring

/-- Exchanging the incoming and outgoing momenta preserves the virtual correction. -/
theorem chargedLineSoftVirtualCorrection_comm (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineSoftVirtualCorrection α Q p p' lam =
      chargedLineSoftVirtualCorrection α Q p' p lam := by
  rw [chargedLineSoftVirtualCorrection_def, chargedLineSoftVirtualCorrection_def,
    minkowskiProduct_symm p' p, onShellTriangleIntegral_interpolatedMassSq_comm p' p]
  ring

/-- The virtual correction is Lorentz invariant. -/
@[simp] theorem chargedLineSoftVirtualCorrection_invariant (α Q : ℝ) (p p' : Lorentz.Vector 3)
    (Λ : LorentzGroup 3) (lam : ℝ) :
    chargedLineSoftVirtualCorrection α Q (Λ • p) (Λ • p') lam =
      chargedLineSoftVirtualCorrection α Q p p' lam := by
  simp only [chargedLineSoftVirtualCorrection_def, minkowskiProduct_invariant,
    interpolatedMassSq_invariant]

/-- The finite part of `chargedLineSoftVirtualCorrection` after subtracting its infrared logarithm,
in the mass units used for the photon regulator. -/
def chargedLineSoftVirtualFinitePart (α Q : ℝ) (p p' : Lorentz.Vector 3) : ℝ :=
  α / Real.pi * Q ^ 2 *
    (Real.log ⟪p, p⟫ₘ / 2 + Real.log ⟪p', p'⟫ₘ / 2 -
      2 * ⟪p, p'⟫ₘ * onShellTriangleFinitePart (interpolatedMassSq p p'))

lemma chargedLineSoftVirtualFinitePart_def (α Q : ℝ) (p p' : Lorentz.Vector 3) :
    chargedLineSoftVirtualFinitePart α Q p p' = α / Real.pi * Q ^ 2 *
      (Real.log ⟪p, p⟫ₘ / 2 + Real.log ⟪p', p'⟫ₘ / 2 -
        2 * ⟪p, p'⟫ₘ * onShellTriangleFinitePart (interpolatedMassSq p p')) := (rfl)

/-- Without momentum transfer the finite part vanishes. -/
@[simp] theorem chargedLineSoftVirtualFinitePart_self (α Q : ℝ) (p : Lorentz.Vector 3) :
    chargedLineSoftVirtualFinitePart α Q p p = 0 := by
  rw [chargedLineSoftVirtualFinitePart_def, interpolatedMassSq_self,
    onShellTriangleFinitePart_const]
  rcases eq_or_ne ⟪p, p⟫ₘ 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- Exchanging the incoming and outgoing momenta preserves the finite part. -/
theorem chargedLineSoftVirtualFinitePart_comm (α Q : ℝ) (p p' : Lorentz.Vector 3) :
    chargedLineSoftVirtualFinitePart α Q p p' = chargedLineSoftVirtualFinitePart α Q p' p := by
  rw [chargedLineSoftVirtualFinitePart_def, chargedLineSoftVirtualFinitePart_def,
    minkowskiProduct_symm p' p, onShellTriangleFinitePart_interpolatedMassSq_comm p' p]
  ring

/-- The finite part is Lorentz invariant. -/
@[simp] theorem chargedLineSoftVirtualFinitePart_invariant (α Q : ℝ) (p p' : Lorentz.Vector 3)
    (Λ : LorentzGroup 3) :
    chargedLineSoftVirtualFinitePart α Q (Λ • p) (Λ • p') =
      chargedLineSoftVirtualFinitePart α Q p p' := by
  simp only [chargedLineSoftVirtualFinitePart_def, minkowskiProduct_invariant,
    interpolatedMassSq_invariant]

/-- **The virtual infrared logarithm of a charged line.** For timelike legs of any masses in a
common time cone, the virtual correction contains `log (1 / lam)` with the opposite of the
soft-real coefficient. -/
theorem tendsto_chargedLineSoftVirtualCorrection_add_log (α Q : ℝ) {p p' : Lorentz.Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ) (hpp' : 0 < ⟪p, p'⟫ₘ) :
    Tendsto (fun lam => chargedLineSoftVirtualCorrection α Q p p' lam + α / Real.pi *
      eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 * Real.log lam⁻¹)
      (𝓝[>] 0) (𝓝 (chargedLineSoftVirtualFinitePart α Q p p')) := by
  have hself {v : Lorentz.Vector 3} (hv : 0 < ⟪v, v⟫ₘ) :
      Tendsto (fun lam => ⟪v, v⟫ₘ * onShellTriangleIntegral (interpolatedMassSq v v) lam -
        Real.log lam⁻¹) (𝓝[>] 0) (𝓝 (Real.log ⟪v, v⟫ₘ / 2)) := by
    have h := (tendsto_onShellTriangleIntegral_interpolatedMassSq_sub_log hv hv hv).const_mul
      ⟪v, v⟫ₘ
    simp only [interpolatedMassSq_self, onShellTriangleLogCoefficient_const,
      onShellTriangleFinitePart_const] at h ⊢
    convert h using 2 <;> field_simp
  have hcross := (tendsto_onShellTriangleIntegral_interpolatedMassSq_sub_log hp hp' hpp').const_mul
    (2 * ⟪p, p'⟫ₘ)
  refine ((((hself hp).add (hself hp')).sub hcross).const_mul (α / Real.pi * Q ^ 2)).congr
    fun lam => ?_
  rw [chargedLineSoftVirtualCorrection_def, eikonalAngularAverage_chargedLine_one hp hp' hpp']
  ring

/-- For timelike legs with nonzero relative speed, a charged line has a virtual correction that
diverges to `-∞` as the photon mass is removed: the logarithm cancelled by soft emission is
really present. -/
theorem tendsto_chargedLineSoftVirtualCorrection_nhdsGT_zero_atBot {α Q : ℝ} (hα : 0 < α)
    (hQ : Q ≠ 0) {p p' : Lorentz.Vector 3} (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ)
    (hpp' : 0 < ⟪p, p'⟫ₘ)
    (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) :
    Tendsto (chargedLineSoftVirtualCorrection α Q p p') (𝓝[>] 0) atBot := by
  have hc : 0 < α / Real.pi *
      eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 :=
    mul_pos (div_pos hα Real.pi_pos) (eikonalAngularAverage_chargedLine_one_pos hQ hp hp' hrel)
  refine ((Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc).atBot_add
    (tendsto_chargedLineSoftVirtualCorrection_add_log α Q hp hp' hpp')).congr fun lam => ?_
  simp only [Real.log_inv]
  ring

section FutureTimelike

variable {p p' : Lorentz.Vector 3}

/-- **Infrared cancellation for a charged line.** For future timelike legs of any masses and a
positive energy cutoff `ω₀` in any fixed frame, the virtual correction plus the soft-real
correction of the line has a finite limit as the photon mass is removed. -/
theorem tendsto_chargedLineSoftVirtualCorrection_add_eikonalSoftRealContraction (α Q : ℝ)
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    let L := chargedLine p p' Q
    Tendsto (fun lam => chargedLineSoftVirtualCorrection α Q p p' lam +
      eikonalSoftRealContraction α L L lam ω₀) (𝓝[>] 0)
      (𝓝 (chargedLineSoftVirtualFinitePart α Q p p' + α / Real.pi *
        (softRadialRemainder (eikonalAngularAverage L L) +
          eikonalAngularAverage L L 1 * Real.log ω₀))) := by
  obtain ⟨h, h', hc⟩ := minkowskiProducts_pos_of_norm_lt_timeComponent hp hp'
  exact tendsto_add_eikonalSoftRealContraction_of_tendsto_add_log
    (tendsto_chargedLineSoftVirtualCorrection_add_log α Q h h' hc)
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' Q)
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' Q) hω

/-- For future timelike legs with nonzero relative speed, the soft-real correction of a charged line
diverges to `+∞` as the photon mass is removed. This is the real-emission counterpart of
`tendsto_chargedLineSoftVirtualCorrection_nhdsGT_zero_atBot`. -/
theorem tendsto_eikonalSoftRealContraction_chargedLine_nhdsGT_zero_atTop {α Q : ℝ} (hα : 0 < α)
    (hQ : Q ≠ 0) (hp : ‖p.spatialPart‖ < p.timeComponent)
    (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => eikonalSoftRealContraction α (chargedLine p p' Q) (chargedLine p p' Q)
      lam ω₀) (𝓝[>] 0) atTop := by
  obtain ⟨h, h', -⟩ := minkowskiProducts_pos_of_norm_lt_timeComponent hp hp'
  have hL := norm_spatialPart_chargedLine_lt_timeComponent hp hp' Q
  exact tendsto_eikonalSoftRealContraction_nhdsGT_zero_atTop hα _ _ hL hL
    (eikonalAngularAverage_chargedLine_one_pos hQ h h' hrel) hω

/-- **Infrared cancellation for the Dirac form factor in any cutoff frame.** For a unit-charged
lepton of mass `m` scattering from `p` to `p'`, twice the one-loop Dirac correction plus the
soft-real correction with energy cutoff `ω₀` has a finite limit as the photon mass is removed. The
frame in which `ω₀` is imposed is the one in which the momenta are given, not necessarily the rest
frame of the incoming lepton. -/
theorem tendsto_two_mul_vertexDiracCorrection_add_eikonalSoftRealContraction (α : ℝ) {m : ℝ}
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    (hpm : ⟪p, p⟫ₘ = m ^ 2) (hpm' : ⟪p', p'⟫ₘ = m ^ 2) {ω₀ : ℝ} (hω : 0 < ω₀) :
    let L := chargedLine p p' 1
    Tendsto (fun lam => 2 * vertexDiracCorrection α m (-⟪p - p', p - p'⟫ₘ) lam +
      eikonalSoftRealContraction α L L lam ω₀) (𝓝[>] 0)
      (𝓝 (2 * vertexDiracFinitePart α m (-⟪p - p', p - p'⟫ₘ) + α / Real.pi *
        (softRadialRemainder (eikonalAngularAverage L L) +
          eikonalAngularAverage L L 1 * Real.log ω₀))) := by
  obtain ⟨h, h', hc⟩ := minkowskiProducts_pos_of_norm_lt_timeComponent hp hp'
  have hm : m ≠ 0 := by
    rintro rfl
    simp [hpm] at h
  have hQ := minkowskiProduct_sub_self_nonpos_of_minkowskiProduct_pos (hpm.trans hpm'.symm) hc
  refine tendsto_add_eikonalSoftRealContraction_of_tendsto_add_log ?_
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' 1)
    (norm_spatialPart_chargedLine_lt_timeComponent hp hp' 1) hω
  refine ((tendsto_vertexDiracCorrection_add_log α hm (neg_nonneg.2 hQ)).const_mul 2).congr
    fun lam => ?_
  rw [eikonalAngularAverage_chargedLine_one_eq_chargedLineNullCoefficient h h',
    chargedLineNullCoefficient_def, invariantRelativeSpeed_eq_vertexRelativeSpeed hpm hpm']
  field_simp

end FutureTimelike

end EpsilonEridani.QFT.Scattering.DIS.Corrections

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.NullCoefficient
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.FormFactors
public import EpsilonEridani.QFT.Scattering.DIS.Corrections.Vertex.OnShellTriangle
import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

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

* `interpolatedMassSq p q`: the squared mass of the interpolated momentum.
* `chargedLineVirtualCorrection`: the virtual soft-numerator correction of a charged line.
* `chargedLineVirtualFinitePart`: its finite part.

## Main statements

* `eikonalAngularAverage_one_eq_neg_sum_onShellTriangleLogCoefficient`: the soft-real logarithm
  as a sum over pairs of legs of virtual triangle coefficients.
* `tendsto_chargedLineVirtualCorrection_add_eikonalSoftRealContraction`: the infrared
  cancellation for a charged line.
* `tendsto_chargedLineVirtualCorrection_nhdsGT_zero_atBot`: without soft emission the virtual
  correction of a scattered charge diverges.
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

/-! ### The interpolated squared mass of two legs -/

section InterpolatedMassSq

variable {d : ℕ}

/-- The Minkowski square of the momentum interpolated linearly from `p` at `t = 0` to `q` at
`t = 1`: the squared-mass profile of the scalar triangle with external legs `p` and `q`. -/
def interpolatedMassSq (p q : Lorentz.Vector d) (t : ℝ) : ℝ :=
  ⟪AffineMap.lineMap p q t, AffineMap.lineMap p q t⟫ₘ

lemma interpolatedMassSq_def (p q : Lorentz.Vector d) (t : ℝ) :
    interpolatedMassSq p q t = ⟪AffineMap.lineMap p q t, AffineMap.lineMap p q t⟫ₘ := (rfl)

/-- The interpolated squared mass as a quadratic polynomial in the interpolation parameter. -/
lemma interpolatedMassSq_eq (p q : Lorentz.Vector d) (t : ℝ) :
    interpolatedMassSq p q t =
      (1 - t) ^ 2 * ⟪p, p⟫ₘ + 2 * t * (1 - t) * ⟪p, q⟫ₘ + t ^ 2 * ⟪q, q⟫ₘ := by
  rw [interpolatedMassSq_def, AffineMap.lineMap_apply_module, minkowskiProduct_add_self]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- Coinciding legs have a constant squared mass. -/
@[simp] lemma interpolatedMassSq_self (p : Lorentz.Vector d) (t : ℝ) :
    interpolatedMassSq p p t = ⟪p, p⟫ₘ := by
  simp [interpolatedMassSq_def]

lemma interpolatedMassSq_one_sub (p q : Lorentz.Vector d) (t : ℝ) :
    interpolatedMassSq p q (1 - t) = interpolatedMassSq q p t := by
  simp only [interpolatedMassSq_def, AffineMap.lineMap_apply_one_sub]

/-- The interpolated squared mass is Lorentz invariant. -/
@[simp] lemma interpolatedMassSq_invariant (p q : Lorentz.Vector d) (Λ : LorentzGroup d) (t : ℝ) :
    interpolatedMassSq (Λ • p) (Λ • q) t = interpolatedMassSq p q t := by
  simp only [interpolatedMassSq_eq, minkowskiProduct_invariant]

@[fun_prop] lemma continuous_interpolatedMassSq (p q : Lorentz.Vector d) :
    Continuous (interpolatedMassSq p q) := by
  rw [funext (interpolatedMassSq_eq p q)]
  fun_prop

/-- For timelike legs in a common time cone the interpolated momentum stays timelike. -/
lemma interpolatedMassSq_pos {p q : Lorentz.Vector d} (hp : 0 < ⟪p, p⟫ₘ) (hq : 0 < ⟪q, q⟫ₘ)
    (hpq : 0 < ⟪p, q⟫ₘ) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < interpolatedMassSq p q t :=
  (minkowskiProduct_self_pos_iff _).2
    (norm_spatialPart_lineMap_lt_abs_timeComponent hp hq hpq ht)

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

end InterpolatedMassSq

/-! ### The soft-real logarithm in terms of virtual triangles -/

/-- The coefficient of the soft-real infrared logarithm is, pair by pair, the coefficient of the
scalar triangle with the same two legs, weighted by the signed charges and the product of the
momenta. -/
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

/-- The coefficient of the soft-real infrared logarithm of a charged line, for legs of any
nonzero masses. -/
theorem eikonalAngularAverage_chargedLine_one {p p' : Lorentz.Vector 3} (hp : 0 < ⟪p, p⟫ₘ)
    (hp' : 0 < ⟪p', p'⟫ₘ) (hpp' : 0 < ⟪p, p'⟫ₘ) (Q : ℝ) :
    eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 =
      Q ^ 2 * (2 * ⟪p, p'⟫ₘ * onShellTriangleLogCoefficient (interpolatedMassSq p p') - 2) := by
  have hself (v : Lorentz.Vector 3) :
      onShellTriangleLogCoefficient (interpolatedMassSq v v) = ⟪v, v⟫ₘ⁻¹ := by
    rw [funext (interpolatedMassSq_self v), onShellTriangleLogCoefficient_const]
  rw [eikonalAngularAverage_one_eq_neg_sum_onShellTriangleLogCoefficient _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hp, hp', hpp', minkowskiProduct_symm p' p]]
  simp only [Fin.sum_univ_two, chargedLine_zero, chargedLine_one, ChargedLeg.signedCharge_mk,
    LegDirection.sign_incoming, LegDirection.sign_outgoing, hself, minkowskiProduct_symm p' p,
    onShellTriangleLogCoefficient_interpolatedMassSq_comm p' p]
  field_simp
  ring

/-- The soft-real infrared logarithm of a charged line has the invariant null coefficient of
`SoftEmission.Basic`, in every frame and for legs of any nonzero masses. -/
theorem eikonalAngularAverage_chargedLine_one_eq_chargedLineNullCoefficient
    {p p' : Lorentz.Vector 3} (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ) (hpp' : 0 < ⟪p, p'⟫ₘ)
    (Q : ℝ) :
    eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 =
      Q ^ 2 * chargedLineNullCoefficient p p' := by
  -- Both sides are unchanged when `p'` is rescaled, so `p'` may be put on the mass shell of `p`.
  obtain ⟨c, hc, hcp⟩ : ∃ c : ℝ, 0 < c ∧ ⟪c • p', c • p'⟫ₘ = ⟪p, p⟫ₘ := by
    refine ⟨√(⟪p, p⟫ₘ / ⟪p', p'⟫ₘ), Real.sqrt_pos.2 (div_pos hp hp'), ?_⟩
    rw [minkowskiProduct_smul_self, Real.sq_sqrt (div_pos hp hp').le, div_mul_cancel₀ _ hp'.ne']
  have hpc : ⟪p, c • p'⟫ₘ = c * ⟪p, p'⟫ₘ := by simp
  have hscale : eikonalAngularAverage (chargedLine p (c • p') Q) (chargedLine p (c • p') Q) 1 =
      eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 := by
    have hQ (i : Fin 2) :
        (chargedLine p (c • p') Q i).signedCharge = (chargedLine p p' Q i).signedCharge := by
      fin_cases i <;> rfl
    have hmom (i : Fin 2) : (chargedLine p (c • p') Q i).momentum =
        (![1, c] : Fin 2 → ℝ) i • (chargedLine p p' Q i).momentum := by
      fin_cases i <;> simp
    have hne (i : Fin 2) : (![1, c] : Fin 2 → ℝ) i ≠ 0 := by
      fin_cases i <;> simp [hc.ne']
    exact eikonalAngularAverage_eq_of_momentum_eq_smul _ _ _ _ 1 _ _ hQ hQ hmom hmom hne hne
  have hnull : chargedLineNullCoefficient p (c • p') = chargedLineNullCoefficient p p' := by
    rw [chargedLineNullCoefficient_def, chargedLineNullCoefficient_def, invariantRelativeSpeed_def,
      invariantRelativeSpeed_def, hpc, minkowskiProduct_smul_self]
    congr 3
    field_simp
  have hpc' : 0 < ⟪p, c • p'⟫ₘ := hpc ▸ mul_pos hc hpp'
  have hm : ⟪p, p⟫ₘ = √⟪p, p⟫ₘ ^ 2 := (Real.sq_sqrt hp.le).symm
  rw [← hscale, ← hnull, eikonalAngularAverage_chargedLine_one hp (hcp ▸ hp) hpc',
    interpolatedMassSq_eq_vertexParameterMassSq hm (hcp.trans hm),
    onShellTriangleLogCoefficient_def, ← vertexTriangleLogCoefficient_def,
    mul_vertexTriangleLogCoefficient_sub_two_eq_chargedLineNullCoefficient
      (Real.sqrt_pos.2 hp).ne' hm (hcp.trans hm)
      (neg_nonneg.2 (minkowskiProduct_sub_self_nonpos hp hcp.symm hpc'))]

/-! ### Cancellation of a virtual logarithm against soft emission -/

/-- A virtual correction `V` whose infrared logarithm is opposite to that of the soft-real
contraction of two families of legs has a finite sum with it. The limit depends on the soft cutoff
through the logarithm of `ω₀`. -/
theorem tendsto_add_eikonalSoftRealContraction_of_tendsto_add_log {ι κ : Type*} [Fintype ι]
    [Fintype κ] {α F : ℝ} {V : ℝ → ℝ} {L : ι → ChargedLeg (Lorentz.Vector 3)}
    {M : κ → ChargedLeg (Lorentz.Vector 3)}
    (hV : Tendsto (fun lam => V lam + α / Real.pi * eikonalAngularAverage L M 1 *
      Real.log lam⁻¹) (𝓝[>] 0) (𝓝 F))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    Tendsto (fun lam => V lam + eikonalSoftRealContraction α L M lam ω₀) (𝓝[>] 0)
      (𝓝 (F + α / Real.pi * (softRadialRemainder (eikonalAngularAverage L M) +
        eikonalAngularAverage L M 1 * Real.log ω₀))) := by
  have hlim := (hV.add (tendsto_eikonalSoftRealContraction_sub_log α L M hL hM hω)).add_const
    (α / Real.pi * (eikonalAngularAverage L M 1 * Real.log ω₀))
  rw [add_assoc, ← mul_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [Real.log_div hω.ne' hlam.ne', Real.log_inv]
  ring

/-! ### The virtual correction of a charged line -/

/-- The virtual correction to the relative cross section from one photon of mass `lam` attached
to a charged line `p → p'` of charge `Q`, with the numerators taken at zero photon momentum. The
exchange between the two legs contributes `-2 p·p'` times their scalar triangle. The self terms
`p²` and `p'²` subtract the zero-transfer value for each leg, so that the correction vanishes for
`p' = p`. It is twice the amplitude correction. The hypotheses of the results below describe the
physical domain: timelike legs in a common time cone and `lam > 0`. -/
def chargedLineVirtualCorrection (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) : ℝ :=
  α / Real.pi * Q ^ 2 *
    (⟪p, p⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p) lam +
      ⟪p', p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p' p') lam -
      2 * ⟪p, p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p') lam)

lemma chargedLineVirtualCorrection_def (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineVirtualCorrection α Q p p' lam = α / Real.pi * Q ^ 2 *
      (⟪p, p⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p) lam +
        ⟪p', p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p' p') lam -
        2 * ⟪p, p'⟫ₘ * onShellTriangleIntegral (interpolatedMassSq p p') lam) := (rfl)

/-- For legs of equal mass `m` and `Q2 = -(p - p')²` the virtual correction is the combination
`-(2 m² + Q2) C(Q2) + 2 m² C(0)` of lepton vertex triangles `C`. At unit charge these are the
infrared-singular terms of twice the renormalised Dirac correction `vertexDiracCorrection`. -/
theorem chargedLineVirtualCorrection_eq_vertexTriangleIntegral (α Q : ℝ)
    {p p' : Lorentz.Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (lam : ℝ) :
    chargedLineVirtualCorrection α Q p p' lam = α / Real.pi * Q ^ 2 *
      (-(2 * m ^ 2 + -⟪p - p', p - p'⟫ₘ) * vertexTriangleIntegral m (-⟪p - p', p - p'⟫ₘ) lam +
        2 * m ^ 2 * vertexTriangleIntegral m 0 lam) := by
  have hI (q q' : Lorentz.Vector 3) (hq : ⟪q, q⟫ₘ = m ^ 2) (hq' : ⟪q', q'⟫ₘ = m ^ 2) :
      onShellTriangleIntegral (interpolatedMassSq q q') lam =
        vertexTriangleIntegral m (-⟪q - q', q - q'⟫ₘ) lam := by
    rw [interpolatedMassSq_eq_vertexParameterMassSq hq hq', onShellTriangleIntegral_def,
      vertexTriangleIntegral_def]
  have hprod : 2 * ⟪p, p'⟫ₘ = 2 * m ^ 2 + -⟪p - p', p - p'⟫ₘ := by
    rw [minkowskiProduct_sub_self, hp, hp']
    ring
  rw [chargedLineVirtualCorrection_def, hI p p hp hp, hI p' p' hp' hp', hI p p' hp hp', hprod,
    hp, hp']
  simp only [sub_self, map_zero, neg_zero]
  ring

/-- Without momentum transfer the virtual correction of a charged line vanishes. -/
@[simp] theorem chargedLineVirtualCorrection_self (α Q : ℝ) (p : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineVirtualCorrection α Q p p lam = 0 := by
  rw [chargedLineVirtualCorrection_def]
  ring

/-- Exchanging the incoming and outgoing momenta preserves the virtual correction. -/
theorem chargedLineVirtualCorrection_comm (α Q : ℝ) (p p' : Lorentz.Vector 3) (lam : ℝ) :
    chargedLineVirtualCorrection α Q p p' lam = chargedLineVirtualCorrection α Q p' p lam := by
  rw [chargedLineVirtualCorrection_def, chargedLineVirtualCorrection_def,
    minkowskiProduct_symm p' p, onShellTriangleIntegral_interpolatedMassSq_comm p' p]
  ring

/-- The virtual correction is Lorentz invariant. -/
@[simp] theorem chargedLineVirtualCorrection_invariant (α Q : ℝ) (p p' : Lorentz.Vector 3)
    (Λ : LorentzGroup 3) (lam : ℝ) :
    chargedLineVirtualCorrection α Q (Λ • p) (Λ • p') lam =
      chargedLineVirtualCorrection α Q p p' lam := by
  simp only [chargedLineVirtualCorrection_def, minkowskiProduct_invariant,
    funext (interpolatedMassSq_invariant _ _ Λ)]

/-- The finite part of `chargedLineVirtualCorrection` after subtracting its infrared logarithm, in
the mass units used for the photon regulator. -/
def chargedLineVirtualFinitePart (α Q : ℝ) (p p' : Lorentz.Vector 3) : ℝ :=
  α / Real.pi * Q ^ 2 *
    (Real.log ⟪p, p⟫ₘ / 2 + Real.log ⟪p', p'⟫ₘ / 2 -
      2 * ⟪p, p'⟫ₘ * onShellTriangleFinitePart (interpolatedMassSq p p'))

lemma chargedLineVirtualFinitePart_def (α Q : ℝ) (p p' : Lorentz.Vector 3) :
    chargedLineVirtualFinitePart α Q p p' = α / Real.pi * Q ^ 2 *
      (Real.log ⟪p, p⟫ₘ / 2 + Real.log ⟪p', p'⟫ₘ / 2 -
        2 * ⟪p, p'⟫ₘ * onShellTriangleFinitePart (interpolatedMassSq p p')) := (rfl)

/-- Exchanging the incoming and outgoing momenta preserves the finite part. -/
theorem chargedLineVirtualFinitePart_comm (α Q : ℝ) (p p' : Lorentz.Vector 3) :
    chargedLineVirtualFinitePart α Q p p' = chargedLineVirtualFinitePart α Q p' p := by
  rw [chargedLineVirtualFinitePart_def, chargedLineVirtualFinitePart_def,
    minkowskiProduct_symm p' p, onShellTriangleFinitePart_interpolatedMassSq_comm p' p]
  ring

/-- The finite part is Lorentz invariant. -/
@[simp] theorem chargedLineVirtualFinitePart_invariant (α Q : ℝ) (p p' : Lorentz.Vector 3)
    (Λ : LorentzGroup 3) :
    chargedLineVirtualFinitePart α Q (Λ • p) (Λ • p') = chargedLineVirtualFinitePart α Q p p' := by
  simp only [chargedLineVirtualFinitePart_def, minkowskiProduct_invariant,
    funext (interpolatedMassSq_invariant _ _ Λ)]

/-- **The virtual infrared logarithm of a charged line.** For timelike legs of any masses in a
common time cone, the virtual correction contains `log (1 / lam)` with the opposite of the
soft-real coefficient. -/
theorem tendsto_chargedLineVirtualCorrection_add_log (α Q : ℝ) {p p' : Lorentz.Vector 3}
    (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ) (hpp' : 0 < ⟪p, p'⟫ₘ) :
    Tendsto (fun lam => chargedLineVirtualCorrection α Q p p' lam + α / Real.pi *
      eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 * Real.log lam⁻¹)
      (𝓝[>] 0) (𝓝 (chargedLineVirtualFinitePart α Q p p')) := by
  have hself {v : Lorentz.Vector 3} (hv : 0 < ⟪v, v⟫ₘ) :
      Tendsto (fun lam => ⟪v, v⟫ₘ * onShellTriangleIntegral (interpolatedMassSq v v) lam -
        Real.log lam⁻¹) (𝓝[>] 0) (𝓝 (Real.log ⟪v, v⟫ₘ / 2)) := by
    have h := (tendsto_onShellTriangleIntegral_interpolatedMassSq_sub_log hv hv hv).const_mul
      ⟪v, v⟫ₘ
    simp only [funext (interpolatedMassSq_self v), onShellTriangleLogCoefficient_const,
      onShellTriangleFinitePart_const] at h ⊢
    convert h using 2 <;> field_simp
  have hcross := (tendsto_onShellTriangleIntegral_interpolatedMassSq_sub_log hp hp' hpp').const_mul
    (2 * ⟪p, p'⟫ₘ)
  refine ((((hself hp).add (hself hp')).sub hcross).const_mul (α / Real.pi * Q ^ 2)).congr
    fun lam => ?_
  rw [chargedLineVirtualCorrection_def, eikonalAngularAverage_chargedLine_one hp hp' hpp']
  ring

/-- For timelike legs with nonzero relative speed, a charged line has a virtual correction that
diverges to `-∞` as the photon mass is removed: the logarithm cancelled by soft emission is
really present. -/
theorem tendsto_chargedLineVirtualCorrection_nhdsGT_zero_atBot {α Q : ℝ} (hα : 0 < α) (hQ : Q ≠ 0)
    {p p' : Lorentz.Vector 3} (hp : 0 < ⟪p, p⟫ₘ) (hp' : 0 < ⟪p', p'⟫ₘ) (hpp' : 0 < ⟪p, p'⟫ₘ)
    (hrel : ⟪p, p⟫ₘ * ⟪p', p'⟫ₘ < ⟪p, p'⟫ₘ ^ 2) :
    Tendsto (chargedLineVirtualCorrection α Q p p') (𝓝[>] 0) atBot := by
  have hc : 0 < α / Real.pi *
      eikonalAngularAverage (chargedLine p p' Q) (chargedLine p p' Q) 1 := by
    rw [eikonalAngularAverage_chargedLine_one_eq_chargedLineNullCoefficient hp hp' hpp']
    have := chargedLineNullCoefficient_pos hp hp' hrel
    positivity
  refine ((Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc).atBot_add
    (tendsto_chargedLineVirtualCorrection_add_log α Q hp hp' hpp')).congr fun lam => ?_
  simp only [Real.log_inv]
  ring

section FutureTimelike

variable {p p' : Lorentz.Vector 3}

private lemma chargedLine_norm_lt_timeComponent (hp : ‖p.spatialPart‖ < p.timeComponent)
    (hp' : ‖p'.spatialPart‖ < p'.timeComponent) (Q : ℝ) (i : Fin 2) :
    ‖(chargedLine p p' Q i).momentum.spatialPart‖ <
      (chargedLine p p' Q i).momentum.timeComponent := by
  fin_cases i
  exacts [hp, hp']

/-- **Infrared cancellation for a charged line.** For future timelike legs of any masses and a
positive energy cutoff `ω₀` in any fixed frame, the virtual correction plus the soft-real
correction of the line has a finite limit as the photon mass is removed. -/
theorem tendsto_chargedLineVirtualCorrection_add_eikonalSoftRealContraction (α Q : ℝ)
    (hp : ‖p.spatialPart‖ < p.timeComponent) (hp' : ‖p'.spatialPart‖ < p'.timeComponent)
    {ω₀ : ℝ} (hω : 0 < ω₀) :
    let L := chargedLine p p' Q
    Tendsto (fun lam => chargedLineVirtualCorrection α Q p p' lam +
      eikonalSoftRealContraction α L L lam ω₀) (𝓝[>] 0)
      (𝓝 (chargedLineVirtualFinitePart α Q p p' + α / Real.pi *
        (softRadialRemainder (eikonalAngularAverage L L) +
          eikonalAngularAverage L L 1 * Real.log ω₀))) := by
  obtain ⟨h, h', hc⟩ := minkowskiProducts_pos_of_norm_lt_timeComponent hp hp'
  exact tendsto_add_eikonalSoftRealContraction_of_tendsto_add_log
    (tendsto_chargedLineVirtualCorrection_add_log α Q h h' hc)
    (chargedLine_norm_lt_timeComponent hp hp' Q) (chargedLine_norm_lt_timeComponent hp hp' Q) hω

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
  have hQ := minkowskiProduct_sub_self_nonpos h (hpm.trans hpm'.symm) hc
  refine tendsto_add_eikonalSoftRealContraction_of_tendsto_add_log ?_
    (chargedLine_norm_lt_timeComponent hp hp' 1) (chargedLine_norm_lt_timeComponent hp hp' 1) hω
  refine ((tendsto_vertexDiracCorrection_add_log α hm (neg_nonneg.2 hQ)).const_mul 2).congr
    fun lam => ?_
  rw [eikonalAngularAverage_chargedLine_one_eq_chargedLineNullCoefficient h h' hc,
    chargedLineNullCoefficient_def, invariantRelativeSpeed_eq_vertexRelativeSpeed hpm hpm']
  field_simp

end FutureTimelike

end EpsilonEridani.QFT.Scattering.DIS.Corrections

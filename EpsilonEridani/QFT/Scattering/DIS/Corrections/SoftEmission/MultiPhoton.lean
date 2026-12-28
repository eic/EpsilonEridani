/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Corrections.SoftEmission.Interference
public import EpsilonEridani.QFT.Scattering.Kinematics.PhaseSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.Normed.Algebra.Exponential
import EpsilonEridani.Mathematics.Algebra.BigOperators.InvPartialSum
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.VolumeOfBallsExtensions
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Emission of many soft photons

A process with charged external legs `L` radiates `n` photons of momenta `ℓ k` and polarisation
vectors `ε k`. In the leading soft approximation each photon is attached to an external leg, with
the vertex `η Q (p·ε)`, and the leg propagator that carries the photons emitted further from the
hard scattering is `1 / (p·∑ ℓ)`. The amplitude relative to the process without photons is the sum
over all ways to distribute the photons over the legs and to order them on each leg.

The eikonal identity turns this sum of diagrams into a product of one-photon factors: the amplitude
is `∏ k, J(ℓ k)·ε k` with the eikonal current `J`, and its square summed over polarisations is
`∏ k, -J(ℓ k)²`. Integrated over the phase space of `n` identical photons of mass `λ`, each with
energy at most `ω₀`, it is therefore `Sⁿ / n!`, where `S` is the one-photon correction
`eikonalSoftRealContraction`.

The approximation drops the photon momenta in the numerators, the photon spin couplings of the
legs, the squares `(∑ ℓ)²` in the propagators and the recoil of the hard process. The energy cutoff
applies to each photon separately, not to their total energy.

## Main definitions

* `eikonalEmissionAmplitude g L ℓ ε`: the sum of diagrams for the emission of the photons `ℓ`.
* `eikonalEmissionSquare L ℓ`: its square, summed over polarisations with `-η_{μν}`.
* `softEmissionRate α L n lam ω₀`: the emission of `n` photons relative to the process without
  photons.

## Main statements

* `eikonalEmissionAmplitude_eq_prod`: factorisation of the amplitude.
* `eikonalEmissionSquare_eq_prod`: factorisation of the polarisation-summed square.
* `eikonalSoftRealContraction_eq_setIntegral_massShellMeasure`: `eikonalSoftRealContraction` as an
  integral over the invariant phase space of one photon.
* `softEmissionRate_eq_pow_div_factorial`: the emission of `n` photons is `Sⁿ / n!`.
* `hasSum_softEmissionRate`: the sum over the number of photons is `exp S`.
* `mk_softEmissionRate_eq_rescale_exp`: the same as an identity of power series in `α`.

## References

* D. R. Yennie, S. C. Frautschi and H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. **13** (1961) 379.
* S. Weinberg, *Infrared photons and gravitons*, Phys. Rev. **140** (1965) B516.
-/

public section
noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Corrections

open DIS.Kinematics Lorentz.Vector Set MeasureTheory Metric
open Scattering.Kinematics.PhaseSpace
open scoped Lorentz.Vector InnerProductSpace Nat

/-! ### The sum of diagrams -/

section Amplitude

variable {V : Type} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup V] [Module ℝ V]

/-- The leading soft amplitude for the emission of photons with momenta `ℓ k` and polarisation
vectors `ε k`, relative to the process without photons. The sum runs over the assignments `f` of
photons to legs and, on each leg `i`, over the orderings `e` of its photons outwards from the hard
scattering. The propagator next to photon `k` carries the momenta of `k` and of all photons
emitted further out. -/
def eikonalEmissionAmplitude (g : Bilin V) (L : ι → ChargedLeg V) (ℓ ε : κ → V) : ℝ :=
  ∑ f : κ → ι, ∏ i, ∑ e : {k // f k = i} ≃ Fin (Fintype.card {k // f k = i}),
    ∏ k : {k // f k = i}, (L i).signedCharge * g (L i).momentum (ε k) /
      g (L i).momentum (∑ j with e k ≤ e j, ℓ j)

lemma eikonalEmissionAmplitude_def (g : Bilin V) (L : ι → ChargedLeg V) (ℓ ε : κ → V) :
    eikonalEmissionAmplitude g L ℓ ε =
      ∑ f : κ → ι, ∏ i, ∑ e : {k // f k = i} ≃ Fin (Fintype.card {k // f k = i}),
        ∏ k : {k // f k = i}, (L i).signedCharge * g (L i).momentum (ε k) /
          g (L i).momentum (∑ j with e k ≤ e j, ℓ j) := (rfl)

/-- **Factorisation of soft emission.** If no leg momentum is orthogonal to a nonempty partial sum
of the photon momenta, the sum of diagrams is the product of the couplings `J(ℓ k)·ε k` of the
photons to the eikonal current. -/
theorem eikonalEmissionAmplitude_eq_prod (g : Bilin V) (L : ι → ChargedLeg V) (ℓ ε : κ → V)
    (hL : ∀ i, ∀ s : Finset κ, s.Nonempty → g (L i).momentum (∑ k ∈ s, ℓ k) ≠ 0) :
    eikonalEmissionAmplitude g L ℓ ε = ∏ k, g (eikonalCurrent g L (ℓ k)) (ε k) := by
  have hleg (f : κ → ι) (i : ι) :
      ∑ e : {k // f k = i} ≃ Fin (Fintype.card {k // f k = i}),
        ∏ k : {k // f k = i}, (L i).signedCharge * g (L i).momentum (ε k) /
          g (L i).momentum (∑ j with e k ≤ e j, ℓ j) =
      ∏ k : {k // f k = i}, (L (f k)).signedCharge / g (L (f k)).momentum (ℓ k) *
        g (L (f k)).momentum (ε k) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, ← Finset.mul_sum, map_sum]
    rw [sum_equiv_fin_prod_inv_sum (fun k : {k // f k = i} => g (L i).momentum (ℓ k))]
    · simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [k.property]
      ring
    · intro s hs
      simpa using hL i (s.map (Function.Embedding.subtype _)) hs.map
  simp only [eikonalEmissionAmplitude_def, hleg, apply_eikonalCurrent_left]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun f _ => Fintype.prod_fiberwise f fun k =>
    (L (f k)).signedCharge / g (L (f k)).momentum (ℓ k) * g (L (f k)).momentum (ε k)

/-- Without photons the relative amplitude is one. -/
@[simp] lemma eikonalEmissionAmplitude_of_isEmpty [IsEmpty κ] (g : Bilin V)
    (L : ι → ChargedLeg V) (ℓ ε : κ → V) : eikonalEmissionAmplitude g L ℓ ε = 1 := by
  rw [eikonalEmissionAmplitude_eq_prod g L ℓ ε fun _ _ hs => isEmptyElim hs.choose,
    Fintype.prod_empty]

end Amplitude

/-! ### The polarisation sum -/

section Square

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The square of the leading soft amplitude, with the polarisation sum of each photon replaced by
`-η_{μν}`. For a process that conserves charge this is the sum over physical polarisations. -/
def eikonalEmissionSquare {d : ℕ} (L : ι → ChargedLeg (Lorentz.Vector d))
    (ℓ : κ → Lorentz.Vector d) : ℝ :=
  ∑ μ : κ → Fin 1 ⊕ Fin d, (∏ k, -minkowskiMatrix (μ k) (μ k)) *
    eikonalEmissionAmplitude (minkowskiProduct (d := d)).toBilinForm L ℓ
      (fun k => basis (μ k)) ^ 2

lemma eikonalEmissionSquare_def {d : ℕ} (L : ι → ChargedLeg (Lorentz.Vector d))
    (ℓ : κ → Lorentz.Vector d) :
    eikonalEmissionSquare L ℓ = ∑ μ : κ → Fin 1 ⊕ Fin d, (∏ k, -minkowskiMatrix (μ k) (μ k)) *
      eikonalEmissionAmplitude (minkowskiProduct (d := d)).toBilinForm L ℓ
        (fun k => basis (μ k)) ^ 2 := (rfl)

/-- Without photons the relative square is one. -/
@[simp] lemma eikonalEmissionSquare_of_isEmpty [IsEmpty κ] {d : ℕ}
    (L : ι → ChargedLeg (Lorentz.Vector d)) (ℓ : κ → Lorentz.Vector d) :
    eikonalEmissionSquare L ℓ = 1 := by
  simp [eikonalEmissionSquare_def]

/-- The polarisation-summed square of the soft amplitude is the product of the one-photon factors
`-J(ℓ k)²`. -/
theorem eikonalEmissionSquare_eq_prod {d : ℕ} (L : ι → ChargedLeg (Lorentz.Vector d))
    (ℓ : κ → Lorentz.Vector d)
    (hL : ∀ i, ∀ s : Finset κ, s.Nonempty → ⟪(L i).momentum, ∑ k ∈ s, ℓ k⟫ₘ ≠ 0) :
    eikonalEmissionSquare L ℓ = ∏ k,
      -⟪eikonalCurrent (minkowskiProduct (d := d)).toBilinForm L (ℓ k),
        eikonalCurrent (minkowskiProduct (d := d)).toBilinForm L (ℓ k)⟫ₘ := by
  have hself (v : Lorentz.Vector d) :
      -⟪v, v⟫ₘ = ∑ μ, -minkowskiMatrix μ μ * ⟪v, basis μ⟫ₘ ^ 2 := by
    rw [minkowskiProduct_toCoord_minkowskiMatrix, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [minkowskiProduct_basis_right]
    linear_combination minkowskiMatrix μ μ * v μ ^ 2 *
      (minkowskiMatrix.η_apply_mul_η_apply_diag μ)
  simp only [hself]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, eikonalEmissionSquare_def]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eikonalEmissionAmplitude_eq_prod _ _ _ _ hL, Finset.prod_mul_distrib, Finset.prod_pow]
  simp

end Square

/-! ### One photon -/

section OnePhoton

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (L : ι → ChargedLeg (Lorentz.Vector 3))
  (M : κ → ChargedLeg (Lorentz.Vector 3))

/-- The integrand of the one-photon phase-space integral in the spatial momentum `p`, with the
eikonal contraction written through the photon velocity `p / E`. -/
private def photonWeight (lam : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * onShellEnergy lam p)⁻¹ *
    (eikonalAngularWeight L M ((onShellEnergy lam p)⁻¹ • p) / onShellEnergy lam p ^ 2)

private lemma continuous_photonWeight
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {lam : ℝ} (hlam : 0 < lam) : Continuous (photonWeight L M lam) := by
  have hE (p : EuclideanSpace ℝ (Fin 3)) : onShellEnergy lam p ≠ 0 :=
    (onShellEnergy_pos_of_mass_ne_zero hlam.ne' p).ne'
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (onShellEnergy lam p)⁻¹ • p :=
    ((continuous_onShellEnergy lam).inv₀ hE).smul continuous_id
  refine ((continuous_const.mul (continuous_onShellEnergy lam)).inv₀ fun p => by simp [hE]).mul
    (Continuous.div₀ ?_ ((continuous_onShellEnergy lam).pow 2) fun p => by simp [hE])
  exact (contDiffOn_eikonalAngularWeight L M hL hM 0).continuousOn.comp_continuous hc
    fun p => by simpa using norm_inv_onShellEnergy_smul_le_one lam p

/-- The one-photon phase-space integral in the spatial momentum. -/
private lemma setIntegral_massShellMeasure_eq_photonWeight (lam ω₀ : ℝ) :
    ∫ ℓ in {ℓ : Lorentz.Vector 3 | ℓ.timeComponent ≤ ω₀},
      -⟪eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L ℓ,
        eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm M ℓ⟫ₘ ∂massShellMeasure lam =
    ∫ p in {p : EuclideanSpace ℝ (Fin 3) | onShellEnergy lam p ≤ ω₀}, photonWeight L M lam p := by
  rw [setIntegral_massShellMeasure]
  simp only [preimage_ofPred_eq, timeComponent_onShellMomentum, smul_eq_mul, photonWeight]
  simp only [onShellMomentum_eq_smul_ofTimeAndSpatial_one,
    neg_minkowskiProduct_eikonalCurrent_eikonalCurrent_smul_eq_eikonalAngularWeight_div]

/-- The angular integral at fixed magnitude `r` of the photon momentum. -/
private lemma integral_sphere_photonWeight {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      photonWeight L M lam (r • (u : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere =
      2 * Real.pi *
        (eikonalAngularAverage L M (r / √(lam ^ 2 + r ^ 2)) / √(lam ^ 2 + r ^ 2) ^ 3) := by
  have hE (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      onShellEnergy lam (r • (u : EuclideanSpace ℝ (Fin 3))) = √(lam ^ 2 + r ^ 2) := by
    rw [onShellEnergy_def, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr]
  have : √(lam ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [photonWeight, hE, smul_smul]
  rw [integral_const_mul, integral_div, eikonalAngularAverage_def, average_eq,
    EuclideanSpace.volume_toSphere_real_univ_fin_three, smul_eq_mul, inv_mul_eq_div _ r]
  field_simp
  ring

/-- **The soft-real correction as a phase-space integral.** The correction
`eikonalSoftRealContraction` is the contraction of two eikonal currents, integrated over the
invariant phase space `d³ℓ / ((2π)³ 2E)` of a photon of mass `lam` and energy at most `ω₀` with the
squared coupling `4πα`. The prefactor is `4πα / (2π)³ = α / (2π²)`. -/
theorem eikonalSoftRealContraction_eq_setIntegral_massShellMeasure (α : ℝ)
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hM : ∀ j, ‖(M j).momentum.spatialPart‖ < (M j).momentum.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    eikonalSoftRealContraction α L M lam ω₀ =
      α / (2 * Real.pi ^ 2) * ∫ ℓ in {ℓ : Lorentz.Vector 3 | ℓ.timeComponent ≤ ω₀},
        -⟪eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L ℓ,
          eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm M ℓ⟫ₘ ∂massShellMeasure lam := by
  set R := √(ω₀ ^ 2 - lam ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hset : {p : EuclideanSpace ℝ (Fin 3) | onShellEnergy lam p ≤ ω₀} = closedBall 0 R := by
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff,
      onShellEnergy_le_iff ((abs_of_pos hlam).trans_le hcut)]
  have hint : IntegrableOn (photonWeight L M lam) (ball 0 R) :=
    ((continuous_photonWeight L M hL hM hlam).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc
    eikonalSoftRealContraction α L M lam ω₀ =
        α / Real.pi * ∫ r in 0..R, r ^ 2 *
          (eikonalAngularAverage L M (r / √(lam ^ 2 + r ^ 2)) / √(lam ^ 2 + r ^ 2) ^ 3) := by
      rw [eikonalSoftRealContraction_def, softRadialIntegral_eq_integral_momentum _ hlam hcut]
    _ = α / (2 * Real.pi ^ 2) * ∫ r in 0..R, r ^ 2 *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            photonWeight L M lam (r • (u : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hR0] at hr
      simp only [integral_sphere_photonWeight L M hlam hr.1]
      field_simp
    _ = α / (2 * Real.pi ^ 2) * ∫ p in ball 0 R, photonWeight L M lam p := by
      rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin,
        intervalIntegral.integral_of_le hR0, integral_Ioc_eq_integral_Ioo]
      simp only [Nat.reduceSub, smul_eq_mul]
    _ = _ := by
      rw [setIntegral_massShellMeasure_eq_photonWeight, hset,
        setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball _ _)]

end OnePhoton

/-! ### Many photons -/

section ManyPhotons

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rate for the emission of `n` soft photons of mass `lam`, relative to the process without
photons: the polarisation-summed square of the sum of diagrams, integrated over the invariant phase
space of `n` photons, each with energy at most `ω₀`. Each photon contributes the prefactor
`4πα / (2π)³ = α / (2π²)`, and `1 / n!` accounts for identical photons. -/
def softEmissionRate (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3)) (n : ℕ) (lam ω₀ : ℝ) : ℝ :=
  (α / (2 * Real.pi ^ 2)) ^ n / n ! *
    ∫ ℓ in univ.pi fun _ : Fin n => {v : Lorentz.Vector 3 | v.timeComponent ≤ ω₀},
      eikonalEmissionSquare L ℓ ∂Measure.pi fun _ => massShellMeasure lam

lemma softEmissionRate_def (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3)) (n : ℕ)
    (lam ω₀ : ℝ) :
    softEmissionRate α L n lam ω₀ = (α / (2 * Real.pi ^ 2)) ^ n / n ! *
      ∫ ℓ in univ.pi fun _ : Fin n => {v : Lorentz.Vector 3 | v.timeComponent ≤ ω₀},
        eikonalEmissionSquare L ℓ ∂Measure.pi fun _ => massShellMeasure lam := (rfl)

/-- The rate for `n` photons is homogeneous of degree `n` in the fine-structure constant. -/
theorem softEmissionRate_eq_pow_mul (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3)) (n : ℕ)
    (lam ω₀ : ℝ) : softEmissionRate α L n lam ω₀ = α ^ n * softEmissionRate 1 L n lam ω₀ := by
  rw [softEmissionRate_def, softEmissionRate_def]
  ring

/-- Without photons the relative rate is one. -/
@[simp] lemma softEmissionRate_zero (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (lam ω₀ : ℝ) : softEmissionRate α L 0 lam ω₀ = 1 := by
  simp [softEmissionRate_def, measureReal_def, Measure.pi_pi]

/-- **Independent emission of soft photons.** For future timelike external momenta the rate for `n`
photons is `Sⁿ / n!`, where `S` is the one-photon correction `eikonalSoftRealContraction`. -/
theorem softEmissionRate_eq_pow_div_factorial (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent) (n : ℕ)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    softEmissionRate α L n lam ω₀ = eikonalSoftRealContraction α L L lam ω₀ ^ n / n ! := by
  have hpos (i : ι) {v : Lorentz.Vector 3} (hv : ⟪v, v⟫ₘ = lam ^ 2 ∧ 0 ≤ v.timeComponent) :
      0 < ⟪(L i).momentum, v⟫ₘ := by
    obtain ⟨p, rfl⟩ := exists_onShellMomentum_eq_iff.2 hv
    exact minkowskiProduct_onShellMomentum_pos (hL i)
      (onShellEnergy_pos_of_mass_ne_zero hlam.ne' p)
  have hae : ∀ᵐ ℓ : Fin n → Lorentz.Vector 3 ∂(Measure.pi fun _ => massShellMeasure lam),
      ∀ k, ⟪ℓ k, ℓ k⟫ₘ = lam ^ 2 ∧ 0 ≤ (ℓ k).timeComponent :=
    ae_all_iff.2 fun k => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => massShellMeasure lam) k).ae (ae_onShell_massShellMeasure lam)
  rw [softEmissionRate_def, integral_congr_ae (ae_restrict_of_ae (hae.mono fun ℓ hℓ =>
    eikonalEmissionSquare_eq_prod L ℓ fun i s hs => by
      rw [map_sum]
      exact (Finset.sum_pos (fun k _ => hpos i (hℓ k)) hs).ne')),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_pow (fun v : Lorentz.Vector 3 =>
      -⟪eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L v,
        eikonalCurrent (minkowskiProduct (d := 3)).toBilinForm L v⟫ₘ), Fintype.card_fin,
    eikonalSoftRealContraction_eq_setIntegral_massShellMeasure L L α hL hL hlam hcut]
  ring

/-- **Exponentiation of real soft emission.** The rates for any number of photons sum to the
exponential of the one-photon correction. -/
theorem hasSum_softEmissionRate (α : ℝ) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    HasSum (fun n => softEmissionRate α L n lam ω₀)
      (Real.exp (eikonalSoftRealContraction α L L lam ω₀)) := by
  simp only [softEmissionRate_eq_pow_div_factorial α L hL _ hlam hcut]
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

open PowerSeries in
/-- Exponentiation of real soft emission order by order in the fine-structure constant, as an
identity of formal power series in `α`. The rate for `n` photons is homogeneous of degree `n`
(`softEmissionRate_eq_pow_mul`), so its coefficient is the value at `α = 1`. -/
theorem mk_softEmissionRate_eq_rescale_exp (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    PowerSeries.mk (fun n => softEmissionRate 1 L n lam ω₀) =
      rescale (eikonalSoftRealContraction 1 L L lam ω₀) (PowerSeries.exp ℝ) := by
  ext n
  rw [coeff_mk, coeff_rescale, coeff_exp, softEmissionRate_eq_pow_div_factorial 1 L hL n hlam hcut]
  simp [div_eq_mul_inv]

/-- For a process that conserves charge the emission rates are nonnegative. -/
theorem softEmissionRate_nonneg {α : ℝ} (hα : 0 ≤ α) (L : ι → ChargedLeg (Lorentz.Vector 3))
    (hL : ∀ i, ‖(L i).momentum.spatialPart‖ < (L i).momentum.timeComponent)
    (hQ : netCharge L = 0) (n : ℕ) {lam ω₀ : ℝ} (hlam : 0 < lam) (hcut : lam ≤ ω₀) :
    0 ≤ softEmissionRate α L n lam ω₀ := by
  rw [softEmissionRate_eq_pow_div_factorial α L hL n hlam hcut]
  have := eikonalSoftRealContraction_self_nonneg hα L hL hQ hlam hcut
  positivity

end ManyPhotons

end EpsilonEridani.QFT.Scattering.DIS.Corrections

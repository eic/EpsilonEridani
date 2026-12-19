/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Field.Fourier
public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.ImpactParameter
import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Energy and photon-number spectra of the Coulomb pulse

In rationalized natural units (`c = ℏ = 1`), the Poynting flux in the direction of motion of
a uniformly moving charge is `|β| ‖E⊥‖²`. For the time transform
`Ê(k) = ∫ E(t) exp(-ikt) dt`, the corresponding energy spectrum per unit transverse area
and positive angular frequency is `|β| / π ∑ᵢ |Êᵢ(k)|²`: the two frequency signs give a
factor two in the Plancherel convention `dk/(2π)`.

Dividing this energy spectrum by the photon energy gives the classical equivalent-photon
number spectrum. The finite-speed expression retains `|β|` in the prefactor and in the
argument of the Bessel function. The Coulomb coefficient `q` of the field is `Ze/(4π)`
in these units, so `4π q² = Z² α`. At fixed positive scaling variable `ξ = k b / γ`,
the multiplicative correction to the ultra-relativistic impact-parameter spectrum tends
to one as the speed approaches one.

The normalization uses Mathlib's Fourier pairing identity and inversion, and TauCeti's
integrability of the rescaled Japanese bracket, `TauCeti.integrable_rpow_neg_sq_add_norm_sq`,
and Bessel-potential kernel, `TauCeti.integrable_besselKernel`.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §§13.3 and 15.4.
* C. A. Bertulani and G. Baur, *Electromagnetic processes in relativistic heavy ion collisions*,
  Phys. Rep. **163** (1988) 299, section 2.
-/

public section

noncomputable section

open Real LorentzGroup MeasureTheory Set Filter Topology
open scoped FourierTransform InnerProductSpace Matrix

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.Electromagnetism

/-- The energy crossing the plane normal to the beam, per transverse area and per positive
angular frequency `k`, from the transverse Coulomb pulse of coefficient `q` and signed speed
`β`. The plane passes through the origin and the observation position `s` lies in it.
The normal is oriented in the direction of motion. -/
def boostedCoulombEnergyFluxSpectrum (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) (k : ℝ) : ℝ :=
  |β| / π * ∑ i : Fin 3, ‖𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
    ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) (k / (2 * π))‖ ^ 2

/-- The energy spectrum in the unnormalized angular-frequency Fourier convention. -/
theorem boostedCoulombEnergyFluxSpectrum_def (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) (k : ℝ) :
    boostedCoulombEnergyFluxSpectrum q hβ s k =
      |β| / π * ∑ i : Fin 3, ‖𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
        ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) (k / (2 * π))‖ ^ 2 := (rfl)

/-- The energy spectrum is nonnegative. -/
theorem boostedCoulombEnergyFluxSpectrum_nonneg (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) (k : ℝ) : 0 ≤ boostedCoulombEnergyFluxSpectrum q hβ s k := by
  rw [boostedCoulombEnergyFluxSpectrum_def]
  positivity

-- The time pulse belongs to both Fourier integration spaces; its scalar bracket is
-- integrable at powers 3/2 and 3.
private theorem component_integrable_memLp (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) (i : Fin 3) :
    let f : ℝ → ℂ := fun t ↦ ↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i)
    Integrable f ∧ MemLp f 2 := by
  dsimp only
  let c := γ β * |β|
  have hc : c ≠ 0 := mul_ne_zero (γ_pos hβ).ne' (abs_pos.2 hβ₀).ne'
  have hbase (r : ℝ) (hr : 1 < r) :
      Integrable (fun t : ℝ ↦ (‖s‖ ^ 2 + (c * t) ^ 2) ^ (-r / 2)) := by
    have H := TauCeti.integrable_rpow_neg_sq_add_norm_sq (V := ℝ) volume hb.ne'
      (r := r) (by simpa using hr)
    simpa only [Real.norm_eq_abs, sq_abs] using
      H.comp_mul_left' hc
  have heq (t : ℝ) := boostedCoulombTransverseElectricField_component_at_plane q hβ s hs hb t i
  have hint : Integrable (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) := by
    refine (((hbase 3 (by norm_num)).const_mul (q * γ β * s i)).ofReal).congr
      (.of_forall fun t ↦ ?_)
    beta_reduce
    rw [heq]
    simp [c, neg_div]
  refine ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).2 ?_⟩
  refine ((hbase 6 (by norm_num)).const_mul ((q * γ β * s i) ^ 2)).congr
    (.of_forall fun t ↦ ?_)
  beta_reduce
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, heq]
  simp only [mul_pow]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num [c, mul_pow, sq_abs]

private theorem integrable_norm_sq_fourier_component (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) (i : Fin 3) :
    Integrable (fun k : ℝ ↦ ‖𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) k‖ ^ 2) := by
  have hF :=
    integrable_fourier_boostedCoulombTransverseElectricField_component_at_plane q hβ hβ₀ s hs hb i
  simpa only [sq, Real.norm_eq_abs, abs_norm] using
    hF.norm.bdd_mul hF.norm.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_norm]
        exact Real.norm_fourier_le_integral_norm _ x)

private theorem integrable_fourier_component_sq (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) (i : Fin 3) :
    Integrable (fun k : ℝ ↦ ‖𝓕 (fun t : ℝ ↦ (↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i) : ℂ)) (k / (2 * π))‖ ^ 2) := by
  exact (integrable_comp_div_iff _ (mul_pos two_pos pi_pos).ne').2
    (integrable_norm_sq_fourier_component q hβ hβ₀ s hs hb i)

/-- The angular-frequency energy spectrum is integrable at every nonzero transverse distance
and nonzero subluminal speed. -/
theorem integrable_boostedCoulombEnergyFluxSpectrum (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) :
    Integrable (boostedCoulombEnergyFluxSpectrum q hβ s) := by
  rw [funext (boostedCoulombEnergyFluxSpectrum_def q hβ s)]
  exact (integrable_finsetSum _ (fun i _ ↦
    integrable_fourier_component_sq q hβ hβ₀ s hs hb i)).const_mul _

-- The two-sided ordinary-frequency Plancherel identity becomes the positive angular-frequency
-- identity after restricting the even Fourier magnitude and dilating by 2π.
private theorem integral_fourier_component_sq (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) (i : Fin 3) :
    let f : ℝ → ℂ := fun t ↦ ↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i)
    (∫ k in Ioi (0 : ℝ), ‖𝓕 f (k / (2 * π))‖ ^ 2) = π * ∫ t, ‖f t‖ ^ 2 := by
  let f : ℝ → ℂ := fun t ↦ ↑(boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i)
  have ⟨hf, hf₂⟩ := component_integrable_memLp q hβ hβ₀ s hs hb i
  have hF : Integrable (𝓕 f) :=
    integrable_fourier_boostedCoulombTransverseElectricField_component_at_plane q hβ hβ₀ s hs hb i
  have hcont : Continuous f := by
    simp_rw [f, boostedCoulombTransverseElectricField_component_at_plane q hβ s hs hb]
    have hbase : Continuous (fun t : ℝ ↦ ‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) := by fun_prop
    have hp : Continuous (fun t : ℝ ↦
        (‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ (-(3 / 2) : ℝ)) :=
      continuous_iff_continuousAt.mpr fun t ↦ hbase.continuousAt.rpow_const (Or.inl (by positivity))
    exact Complex.continuous_ofReal.comp (continuous_const.mul hp)
  have hInv := hcont.fourierInv_fourier_eq hf hF
  have ht : Integrable (fun x ↦ ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf₂
  have hfreq : Integrable (fun x ↦ ‖𝓕 f x‖ ^ 2) :=
    integrable_norm_sq_fourier_component q hβ hβ₀ s hs hb i
  have h₁ : Integrable (fun x ↦ ⟪f x, f x⟫_ℂ) := by simpa using ht.ofReal (𝕜 := ℂ)
  have h₂ : Integrable (fun x ↦ ⟪𝓕 f x, 𝓕 f x⟫_ℂ) := by
    simpa using hfreq.ofReal (𝕜 := ℂ)
  have hpair : (∫ x, ⟪𝓕 f x, 𝓕 f x⟫_ℂ) = ∫ x, ⟪f x, 𝓕⁻ (𝓕 f) x⟫_ℂ := by
    simpa only [flip_innerₗ, innerSL_apply_apply] using!
      VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
        (f := f) (g := 𝓕 f) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hF
  have hsq : (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
    simp_rw [@norm_sq_eq_re_inner ℂ, integral_re h₁, integral_re h₂, hpair, hInv]
  have heven : Function.Even f := by
    intro t
    simp [f, boostedCoulombTransverseElectricField_component_at_plane q hβ s hs hb, mul_neg]
  have hcomp : f ∘ LinearIsometryEquiv.neg ℝ = f := funext heven
  have hFeven : Function.Even (𝓕 f) := by
    intro x
    have h := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) f x
    rw [hcomp] at h
    simpa only [LinearIsometryEquiv.coe_neg] using h.symm
  have habs : (fun x : ℝ ↦ ‖𝓕 f |x|‖ ^ 2) = fun x ↦ ‖𝓕 f x‖ ^ 2 := by
    funext x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hFeven x]
  have hhalf := integral_comp_abs (f := fun x ↦ ‖𝓕 f x‖ ^ 2)
  rw [habs, hsq] at hhalf
  have hscale := integral_comp_mul_right_Ioi (fun x ↦ ‖𝓕 f x‖ ^ 2) 0
    (inv_pos.mpr (mul_pos two_pos pi_pos))
  simp only [inv_inv, smul_eq_mul, ← div_eq_mul_inv, zero_div] at hscale
  dsimp only
  rw [hscale, hhalf]
  ring

/-- The frequency spectrum integrates to the energy carried by the transverse pulse through
the beam-normal plane per unit area. The normalization is for positive angular frequencies. -/
theorem integral_boostedCoulombEnergyFluxSpectrum (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) :
    (∫ k in Ioi (0 : ℝ), boostedCoulombEnergyFluxSpectrum q hβ s k) =
      ∫ t : ℝ, |(boostedCoulombElectricField q hβ ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s))
        ⨯ₑ₃ boostedCoulombMagneticField q hβ ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s))) 0| := by
  simp_rw [crossProduct_boostedCoulombElectricField_magneticField_apply_zero, abs_mul,
    abs_pow, abs_norm]
  let f (i : Fin 3) (t : ℝ) : ℂ := ↑(boostedCoulombTransverseElectricField q hβ
    ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i)
  have hf (i : Fin 3) : Integrable (f i) ∧ MemLp (f i) 2 :=
    component_integrable_memLp q hβ hβ₀ s hs hb i
  have ht (i : Fin 3) : Integrable (fun t ↦ ‖f i t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (hf i).1.aestronglyMeasurable).1 (hf i).2
  have hfreq (i : Fin 3) : Integrable (fun k : ℝ ↦ ‖𝓕 (f i) (k / (2 * π))‖ ^ 2) :=
    integrable_fourier_component_sq q hβ hβ₀ s hs hb i
  have htime (t : ℝ) : ‖boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s))‖ ^ 2 = ∑ i : Fin 3, ‖f i t‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, f, Complex.norm_real]
  simp_rw [boostedCoulombEnergyFluxSpectrum_def, htime]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ ↦ (hfreq i).integrableOn),
    integral_finsetSum _ (fun i _ ↦ ht i)]
  have hcomp (i : Fin 3) :
      (∫ k in Ioi (0 : ℝ), ‖𝓕 (f i) (k / (2 * π))‖ ^ 2) = π * ∫ t, ‖f i t‖ ^ 2 :=
    integral_fourier_component_sq q hβ hβ₀ s hs hb i
  simp_rw [hcomp]
  rw [← Finset.mul_sum]
  field_simp

/-- The energy spectrum of the boosted Coulomb field at nonzero transverse distance, retaining
the exact speed of the source. -/
theorem boostedCoulombEnergyFluxSpectrum_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    {k : ℝ} (hk : 0 < k) :
    boostedCoulombEnergyFluxSpectrum q hβ s k =
      4 * q ^ 2 * k ^ 2 / (π * (γ β) ^ 2 * |β| ^ 3) *
        besselK 1 (‖s‖ * k / (γ β * |β|)) ^ 2 := by
  rw [boostedCoulombEnergyFluxSpectrum_def,
    sum_sq_norm_fourier_boostedCoulombTransverseElectricField_at_plane q hβ hβ₀ s hs hb hk]
  have hγ := (γ_pos hβ).ne'
  have hv := (abs_pos.2 hβ₀).ne'
  field_simp
  ring

/-- The classical equivalent-photon spectrum of the moving point charge, counting photons per
unit transverse area and unit energy `k > 0`. It is the energy spectrum divided by the photon
energy in units with `ℏ = 1`. -/
def boostedCoulombPhotonSpectrum (q : ℝ) {β : ℝ} (hβ : |β| < 1) (s : Space 3) (k : ℝ) : ℝ :=
  boostedCoulombEnergyFluxSpectrum q hβ s k / k

/-- The photon number spectrum is the energy spectrum divided by photon energy. -/
theorem boostedCoulombPhotonSpectrum_def (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) (k : ℝ) :
    boostedCoulombPhotonSpectrum q hβ s k =
      boostedCoulombEnergyFluxSpectrum q hβ s k / k := (rfl)

/-- The classical photon number spectrum, evaluated at positive energy. -/
theorem boostedCoulombPhotonSpectrum_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    {k : ℝ} (hk : 0 < k) :
    boostedCoulombPhotonSpectrum q hβ s k =
      4 * q ^ 2 * k / (π * (γ β) ^ 2 * |β| ^ 3) *
        besselK 1 (‖s‖ * k / (γ β * |β|)) ^ 2 := by
  rw [boostedCoulombPhotonSpectrum_def, boostedCoulombEnergyFluxSpectrum_eq q hβ hβ₀ s hs hb hk]
  field_simp

/-- The photon number spectrum is nonnegative at nonnegative photon energy. -/
theorem boostedCoulombPhotonSpectrum_nonneg (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ boostedCoulombPhotonSpectrum q hβ s k :=
  div_nonneg (boostedCoulombEnergyFluxSpectrum_nonneg q hβ s k) hk

/-- At zero energy the totalized photon-number spectrum is zero. -/
@[simp]
theorem boostedCoulombPhotonSpectrum_zero_energy (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (s : Space 3) : boostedCoulombPhotonSpectrum q hβ s 0 = 0 := by
  rw [boostedCoulombPhotonSpectrum_def, div_zero]

/-- The photon number spectrum of a nonzero Coulomb coefficient is positive at positive
transverse distance and photon energy. -/
theorem boostedCoulombPhotonSpectrum_pos {q : ℝ} (hq : q ≠ 0) {β : ℝ} (hβ : |β| < 1)
    (hβ₀ : β ≠ 0) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    {k : ℝ} (hk : 0 < k) : 0 < boostedCoulombPhotonSpectrum q hβ s k := by
  rw [boostedCoulombPhotonSpectrum_eq q hβ hβ₀ s hs hb hk]
  have hγ := γ_pos hβ
  have hv := abs_pos.2 hβ₀
  have := besselK_pos 1 (by positivity : 0 < ‖s‖ * k / (γ β * |β|))
  positivity

/-- The exact field spectrum is the usual ultra-relativistic impact-parameter flux times
a dimensionless finite-speed correction, with `ξ = k b / γ`. In rationalized units the
Coulomb coefficient satisfies `4π q² = Z² α`. -/
theorem boostedCoulombPhotonSpectrum_eq_photonFluxImpact (source : Kinematics.ChargedSource)
    (q α : ℝ) {β : ℝ} (hβ : |β| < 1) (hβ₀ : β ≠ 0) (hγ : source.gamma = γ β)
    (hq : 4 * π * q ^ 2 = source.charge ^ 2 * α)
    (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖) {k : ℝ} (hk : 0 < k) :
    boostedCoulombPhotonSpectrum q hβ s k =
      source.photonFluxImpact α ‖s‖ k *
        (besselK 1 (k * ‖s‖ / source.gamma / |β|) ^ 2 /
          (|β| ^ 3 * besselK 1 (k * ‖s‖ / source.gamma) ^ 2)) := by
  rw [boostedCoulombPhotonSpectrum_eq q hβ hβ₀ s hs hb hk,
    source.photonFluxImpact_eq_mul_besselK_one_sq, hγ, ← hq]
  have hv := abs_pos.2 hβ₀
  have hγ₀ := γ_pos hβ
  have hK := besselK_pos 1 (by positivity : 0 < k * ‖s‖ / γ β)
  rw [div_div, mul_comm k ‖s‖]
  field_simp

/-- At every fixed positive scaling variable `ξ = k b / γ`, the dimensionless correction of
`boostedCoulombPhotonSpectrum_eq_photonFluxImpact` tends to one as the speed approaches one.
This limit allows photon energies and impact parameters that vary with the Lorentz factor,
provided their scaled product is fixed. -/
theorem tendsto_photonFluxImpact_speed_factor {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun v : ℝ ↦ besselK 1 (ξ / v) ^ 2 / (v ^ 3 * besselK 1 ξ ^ 2))
      (𝓝 1) (𝓝 1) := by
  have hK := (besselK_pos 1 hξ).ne'
  have hc : ContinuousAt (fun v : ℝ ↦ ξ / v) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hB : ContinuousAt (fun v : ℝ ↦ besselK 1 (ξ / v)) 1 := by
    refine ContinuousAt.comp ?_ hc
    simpa using continuousAt_besselK_of_ne_zero 1 hξ.ne'
  have hn : ContinuousAt (fun v : ℝ ↦ besselK 1 (ξ / v) ^ 2) 1 := hB.pow 2
  have hd : ContinuousAt (fun v : ℝ ↦ v ^ 3 * besselK 1 ξ ^ 2) 1 := by fun_prop
  have h : ContinuousAt (fun v : ℝ ↦ besselK 1 (ξ / v) ^ 2 /
      (v ^ 3 * besselK 1 ξ ^ 2)) 1 := hn.div hd (by simp [hK])
  simpa [ContinuousAt, hK] using h

end EpsilonEridani.QFT.Scattering.Photoproduction

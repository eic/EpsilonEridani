/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.PartialWave.Basic
public import EpsilonEridani.Mathematics.MeasureTheory.Function.Radial
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Radial wave functions

A square-integrable wave function that has a radial representative belongs to the
orbital angular momentum zero subspace. Conversely, every degree-zero partial wave
has such a representative. The same sector consists of the states fixed by every proper
rotation, with invariance understood almost everywhere for each rotation. This identifies
the s-wave sector independently of the choice of sign of the normalized real spherical
harmonic of degree zero.

## References

* R. G. Newton, *Scattering Theory of Waves and Particles*, 2nd ed., Chapter 11.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter

namespace EpsilonEridani

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : V) 1
local notation "R" => Set.Ioi (0 : ℝ)
local notation "I" => (Σ l : ℕ, Fin (2 * l + 1))
local notation "i₀" => (⟨0, 0⟩ : I)
local notation "radialPower" => (Module.finrank ℝ V - 1)

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Every square-integrable radial wave belongs to the orbital angular momentum zero subspace. -/
theorem mem_partialWaveSubmodule_zero_of_ae_eq_comp_norm (f : Lp ℝ 2 μ) (g : ℝ → ℝ)
    (hg : f =ᵐ[μ] fun x ↦ g ‖x‖) : f ∈ partialWaveSubmodule μ 0 := by
  obtain ⟨c, hc, hconst⟩ := exists_ne_zero_sphericalHarmonic_zero_eq_const μ
  let ν := Measure.volumeIoiPow radialPower
  let F := polarLpEquiv ℝ μ f
  have hpolar : F =ᵐ[μ.toSphere.prod ν] fun q : S × R ↦ g q.2.val := by
    filter_upwards [coeFn_polarLpEquiv ℝ μ f, μ.ae_toSphere_prod_volumeIoiPow_of_ae hg]
      with q hq hrad
    have hω : ‖q.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.property
    have hnorm : ‖q.2.val • q.1.val‖ = q.2.val := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos q.2.property, hω]
    exact hq.trans (hrad.trans (congrArg g hnorm))
  -- Take an almost-everywhere square-integrable section of the polar representative.
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  have hsec : ∀ᵐ ω ∂μ.toSphere, MemLp (fun r : R ↦ F (ω, r)) 2 ν :=
    (Lp.memLp F).ae_memLp_prod_right
  have hs : ∀ᵐ ω ∂μ.toSphere, MemLp (fun r : R ↦ g r.val) 2 ν :=
    (hsec.and (Measure.ae_ae_of_ae_prod hpolar)).mono fun _ h ↦ (memLp_congr_ae h.2).mp h.1
  obtain ⟨_, hmem⟩ := hs.exists
  have hscaled : MemLp (fun r : R ↦ c⁻¹ * g r.val) 2 ν :=
    hmem.const_smul c⁻¹
  let v : Lp ℝ 2 ν := hscaled.toLp _
  have hv : v =ᵐ[ν] fun r : R ↦ c⁻¹ * g r.val := hscaled.coeFn_toLp
  let u := volumeIoiPowL2Equiv ℝ radialPower v
  have hu : partialWaveEmbedding μ (sphericalHarmonicHilbertBasis μ) i₀ u = f := by
    apply (polarLpEquiv ℝ μ).injective
    rw [polarLpEquiv_partialWaveEmbedding]
    simp only [u, LinearIsometryEquiv.symm_apply_apply, sphericalHarmonicHilbertBasis_apply]
    apply Lp.ext
    filter_upwards [coeFn_prodMul (sphericalHarmonicLp μ i₀) v,
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_sphericalHarmonicLp μ i₀),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hv,
      hpolar] with q hprod hy hv hf
    simp only [Function.comp_apply] at hy hv
    calc
      _ = c * (c⁻¹ * g q.2.val) := by rw [hprod, hy, hv, hconst]
      _ = g q.2.val := by simp [hc]
      _ = F q := hf.symm
  rw [← hu]
  exact partialWaveEmbedding_mem_partialWaveSubmodule μ 0 0 u

/-- The s-wave sector consists exactly of the `L²` classes with a radial representative. -/
theorem mem_partialWaveSubmodule_zero_iff_exists_isRadial (f : Lp ℝ 2 μ) :
    f ∈ partialWaveSubmodule μ 0 ↔ ∃ g : V → ℝ, g.IsRadial ∧ f =ᵐ[μ] g := by
  constructor
  · intro hf
    obtain ⟨u, hu⟩ := (mem_partialWaveSubmodule_iff μ).mp hf
    rw [Fin.sum_univ_one] at hu
    obtain ⟨c, _, hconst⟩ := exists_ne_zero_sphericalHarmonic_zero_eq_const μ
    let g (r : ℝ) : ℝ := if hr : 0 < r then c * u 0 ⟨r, hr⟩ / r else 0
    refine ⟨fun x ↦ g ‖x‖, Function.IsRadial.comp_norm g, ?_⟩
    rw [← hu]
    filter_upwards [coeFn_partialWaveEmbedding μ i₀ (u 0), μ.ae_ne (0 : V)] with x hx hne
    rw [hx hne, hconst]
    simp [g, norm_pos_iff.mpr hne]
  · rintro ⟨g, hg, hfg⟩
    apply mem_partialWaveSubmodule_zero_of_ae_eq_comp_norm μ f g.radialPart
    filter_upwards [hfg] with x hx
    rw [hg.radialPart_norm, hx]

/-- All positive-degree partial-wave coefficients vanish if the wave has a radial
representative. -/
theorem partialWaveTransform_eq_zero_of_isRadial {f : Lp ℝ 2 μ} {g : V → ℝ}
    (hg : g.IsRadial) (hfg : f =ᵐ[μ] g) (i : I) (hi : i.1 ≠ 0) :
    partialWaveTransform μ (sphericalHarmonicHilbertBasis μ) f i = 0 :=
  (mem_partialWaveSubmodule_iff_partialWaveTransform μ).mp
    ((mem_partialWaveSubmodule_zero_iff_exists_isRadial μ f).mpr ⟨g, hg, hfg⟩) i hi

/-- A square-integrable wave is an s-wave exactly when it is invariant almost everywhere
under every proper rotation of three-space. -/
theorem mem_partialWaveSubmodule_zero_iff_forall_det_eq_one_ae_eq_comp_linearIsometryEquiv
    (f : Lp ℝ 2 μ) :
    f ∈ partialWaveSubmodule μ 0 ↔
      ∀ r : V ≃ₗᵢ[ℝ] V, (LinearEquiv.det r.toLinearEquiv : ℝ) = 1 →
        (⇑f) ∘ r =ᵐ[μ] f :=
  (mem_partialWaveSubmodule_zero_iff_exists_isRadial μ f).trans
    (exists_isRadial_ae_eq_iff_forall_det_eq_one_ae_eq_comp_linearIsometryEquiv
      (by simp) (Lp.aestronglyMeasurable f))

/-- Rotation invariance eliminates all partial-wave coefficients of positive degree. -/
theorem partialWaveTransform_eq_zero_of_forall_det_eq_one_ae_eq_comp_linearIsometryEquiv
    (f : Lp ℝ 2 μ)
    (hf : ∀ r : V ≃ₗᵢ[ℝ] V, (LinearEquiv.det r.toLinearEquiv : ℝ) = 1 →
      (⇑f) ∘ r =ᵐ[μ] f) (i : I) (hi : i.1 ≠ 0) :
    partialWaveTransform μ (sphericalHarmonicHilbertBasis μ) f i = 0 :=
  (mem_partialWaveSubmodule_iff_partialWaveTransform μ).mp
    ((mem_partialWaveSubmodule_zero_iff_forall_det_eq_one_ae_eq_comp_linearIsometryEquiv μ f).mpr
      hf) i hi

/-- Every centered Gaussian `exp (-b ‖x‖²)` with `b > 0` represents a square-integrable
wave with all its positive-degree partial-wave coefficients zero. -/
theorem exists_gaussian_partialWaveTransform_eq_zero {b : ℝ} (hb : 0 < b) :
    ∃ f : Lp ℝ 2 (volume : Measure V),
      (f =ᵐ[volume] fun x ↦ Real.exp (-b * ‖x‖ ^ 2)) ∧
      ∀ i : I, i.1 ≠ 0 →
        partialWaveTransform volume (sphericalHarmonicHilbertBasis volume) f i = 0 := by
  let g (x : V) := Real.exp (-b * ‖x‖ ^ 2)
  have hmem : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq (by dsimp [g]; fun_prop)).mpr
    have hint : Integrable (fun x : V ↦ Real.exp (-(2 * b) * ‖x‖ ^ 2)) := by
      simpa using TauCeti.integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq
        (E := V) (b := 2 * b) (by positivity) 0
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp [g]
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
    ring
  refine ⟨hmem.toLp g, hmem.coeFn_toLp, ?_⟩
  exact partialWaveTransform_eq_zero_of_isRadial volume
    (Function.IsRadial.comp_norm fun r ↦ Real.exp (-b * r ^ 2)) hmem.coeFn_toLp

end EpsilonEridani

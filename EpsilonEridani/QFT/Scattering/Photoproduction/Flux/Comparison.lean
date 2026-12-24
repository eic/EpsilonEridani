/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Asymptotics

/-!
# Comparing the equivalent-photon fluxes of two sources

Two point sources `s` and `t` of charges `Z_s`, `Z_t`, Lorentz factors `γ_s`, `γ_t`, seen beyond
minimum impact parameters `b_s`, `b_t`, have integrated equivalent-photon spectra
`n_s(k) = s.photonFlux α b_s k` and `n_t(k) = t.photonFlux α b_t k` whose maximal coherent photon
energies are `γ_s / b_s` and `γ_t / b_t`. The charge enters each spectrum only through the overall
factor `Z²`, and the cutoff only through the scaling variable `k b / γ`; this file compares the two
spectra in the two regimes of the photon energy.

* Far below both coherence bounds the scaling variable only enters through a logarithm, which
  forgets the scale: the ratio of the spectra tends to the ratio of the squared charges,
  `n_s(k) / n_t(k) → Z_s² / Z_t²` as `k → 0⁺`
  (`tendsto_photonFlux_div_photonFlux_nhdsGT_zero`).
* Above the coherence bounds both spectra are exponentially suppressed, the one with the lower
  coherence bound faster: if `b_t / γ_t < b_s / γ_s` then `n_s(k) / n_t(k) → 0` as `k → ∞`
  (`tendsto_photonFlux_div_photonFlux_atTop`), whatever the charges.

For a gold nucleus (`Z = 79`, radius about `6.4 fm`) and a proton (`Z = 1`, radius about
`0.9 fm`) at the same Lorentz factor, with each minimum impact parameter taken as the source
radius, the ratio of the gold spectrum to the proton spectrum tends to `79² = 6241` at low photon
energy, while at large photon energy, where the gold spectrum is cut off by its lower coherence
bound, the proton spectrum is the larger. In general, a source with the larger squared charge and
the lower coherence bound is the brighter one at all small enough photon energies
(`eventually_photonFlux_lt_photonFlux_nhdsGT_zero`) and the dimmer one at all large enough photon
energies (`eventually_photonFlux_lt_photonFlux_atTop`), so the two spectra are equal at some
positive photon energy (`exists_photonFlux_eq_photonFlux`). This is the trade-off between the `Z²`
brightness of a heavy ion and the reach in photon energy of a small source. Where the crossing lies
relative to the two coherence bounds, and whether it is unique, is not established here.

## References

* C. A. Bertulani and G. Baur, *Electromagnetic processes in relativistic heavy ion collisions*,
  Phys. Rep. **163** (1988) 299.
* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*, Phys. Rep. **458**
  (2008) 1, section 2.
-/

public section

noncomputable section

open Real Set Filter Topology Asymptotics

namespace EpsilonEridani.QFT.Scattering.Photoproduction

namespace Kinematics.ChargedSource

open Flux

variable {s t : ChargedSource} {α bs bt : ℝ}

/-- The ratio of two spectra at a common photon energy is the ratio of the squared charges times
the ratio of the two flux profiles. -/
private theorem photonFlux_div_photonFlux (hα : α ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    s.photonFlux α bs k / t.photonFlux α bt k = s.charge ^ 2 / t.charge ^ 2 *
      (photonFluxProfile (k * bs / s.gamma) / photonFluxProfile (k * bt / t.gamma)) := by
  rw [photonFlux_def, photonFlux_def, mul_div_mul_comm]
  congr 1
  rcases eq_or_ne t.charge 0 with ht | ht
  · simp [ht]
  · field_simp

/-- The scaling variable of `s` is a fixed multiple of that of `t`. -/
private theorem mul_div_gamma_eq (hγs : 0 < s.gamma) (hγt : 0 < t.gamma) (hbt : 0 < bt) (k : ℝ) :
    k * bs / s.gamma = bs * t.gamma / (s.gamma * bt) * (bt / t.gamma * k) := by
  field_simp

/-- **Far below both coherence bounds the spectra are in the ratio of the squared charges:**
`n_s(k) / n_t(k) → Z_s² / Z_t²` as `k → 0⁺`, for any positive Lorentz factors and minimum impact
parameters. The cutoffs only enter the logarithm `log (γ / (k b))`, whose ratio for two different
cutoffs tends to one. -/
theorem tendsto_photonFlux_div_photonFlux_nhdsGT_zero (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbs : 0 < bs) (hbt : 0 < bt) (hα : α ≠ 0) :
    Tendsto (fun k ↦ s.photonFlux α bs k / t.photonFlux α bt k) (𝓝[>] 0)
      (𝓝 (s.charge ^ 2 / t.charge ^ 2)) := by
  have hscale : Tendsto (fun k : ℝ ↦ bt / t.gamma * k) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero (by positivity)).ge
  have hratio := (isEquivalent_iff_tendsto_one
    (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ (photonFluxProfile_pos hξ).ne')).1
    (isEquivalent_photonFluxProfile_const_mul (c := bs * t.gamma / (s.gamma * bt))
      (by positivity))
  have h := ((hratio.comp hscale).const_mul (s.charge ^ 2 / t.charge ^ 2))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  have hkt : k * bt / t.gamma = bt / t.gamma * k := by ring
  simp only [Function.comp_apply, Pi.div_apply]
  rw [photonFlux_div_photonFlux hα hk.ne', mul_div_gamma_eq hγs hγt hbt k, hkt]

/-- **Above the coherence bounds the source with the lower bound is exponentially dimmer:** if
the maximal coherent photon energy `γ_s / b_s` of `s` is below the one `γ_t / b_t` of `t`, then
`n_s(k) / n_t(k) → 0` as `k → ∞`, whatever the two charges. -/
theorem tendsto_photonFlux_div_photonFlux_atTop (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbt : 0 < bt) (hα : α ≠ 0) (hlt : bt / t.gamma < bs / s.gamma) :
    Tendsto (fun k ↦ s.photonFlux α bs k / t.photonFlux α bt k) atTop (𝓝 0) := by
  have hscale : Tendsto (fun k : ℝ ↦ bt / t.gamma * k) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hc : 1 < bs * t.gamma / (s.gamma * bt) := by
    rw [div_lt_div_iff₀ hγt hγs] at hlt
    rw [one_lt_div (by positivity)]
    linarith
  have h := ((tendsto_photonFluxProfile_const_mul_div_atTop hc).comp hscale).const_mul
    (s.charge ^ 2 / t.charge ^ 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k (hk : 0 < k)
  have hkt : k * bt / t.gamma = bt / t.gamma * k := by ring
  simp only [Function.comp_apply]
  rw [photonFlux_div_photonFlux hα hk.ne', mul_div_gamma_eq hγs hγt hbt k, hkt]

/-- **At low photon energy the source with the larger squared charge is the brighter one:** if
`Z_t² < Z_s²` then `n_t(k) < n_s(k)` for all small enough positive photon energies, whatever the
Lorentz factors and minimum impact parameters. -/
theorem eventually_photonFlux_lt_photonFlux_nhdsGT_zero (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbs : 0 < bs) (hbt : 0 < bt) (hα : 0 < α) (hZ : t.charge ^ 2 < s.charge ^ 2) :
    ∀ᶠ k in 𝓝[>] 0, t.photonFlux α bt k < s.photonFlux α bs k := by
  have hs : s.charge ≠ 0 := by
    rintro hs
    rw [hs] at hZ
    nlinarith
  rcases eq_or_ne t.charge 0 with ht | ht
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [photonFlux_def t, ht]
    simpa using photonFlux_pos hs hγs hα hbs hk
  · have hlim := tendsto_photonFlux_div_photonFlux_nhdsGT_zero hγs hγt hbs hbt hα.ne'
    have h1 : 1 < s.charge ^ 2 / t.charge ^ 2 := (one_lt_div (by positivity)).2 hZ
    filter_upwards [hlim.eventually (eventually_gt_nhds h1), self_mem_nhdsWithin]
      with k hk (hk0 : 0 < k)
    exact (one_lt_div (photonFlux_pos ht hγt hα hbt hk0)).1 hk

/-- **At high photon energy the source with the lower coherence bound is the dimmer one:** if
`b_t / γ_t < b_s / γ_s` and `t` is charged, then `n_s(k) < n_t(k)` for all large enough photon
energies, whatever the charge of `s`. -/
theorem eventually_photonFlux_lt_photonFlux_atTop (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbt : 0 < bt) (hα : 0 < α) (ht : t.charge ≠ 0) (hlt : bt / t.gamma < bs / s.gamma) :
    ∀ᶠ k in atTop, s.photonFlux α bs k < t.photonFlux α bt k := by
  have hlim := tendsto_photonFlux_div_photonFlux_atTop hγs hγt hbt hα.ne' hlt
  filter_upwards [hlim.eventually (eventually_lt_nhds one_pos), eventually_gt_atTop 0]
    with k hk hk0
  exact (div_lt_one (photonFlux_pos ht hγt hα hbt hk0)).1 hk

/-- **The two spectra cross:** if `s` has the larger squared charge and the lower coherence bound,
`Z_t² < Z_s²` and `b_t / γ_t < b_s / γ_s`, with `t` charged, then the two spectra are equal at
some positive photon energy. The ordering is `n_t < n_s` at small photon energy and `n_s < n_t` at
large photon energy (`eventually_photonFlux_lt_photonFlux_nhdsGT_zero`,
`eventually_photonFlux_lt_photonFlux_atTop`), and the spectra are continuous in between. -/
theorem exists_photonFlux_eq_photonFlux (hγs : 0 < s.gamma) (hγt : 0 < t.gamma) (hbt : 0 < bt)
    (hα : 0 < α) (ht : t.charge ≠ 0) (hZ : t.charge ^ 2 < s.charge ^ 2)
    (hlt : bt / t.gamma < bs / s.gamma) :
    ∃ k, 0 < k ∧ s.photonFlux α bs k = t.photonFlux α bt k := by
  have hbs : 0 < bs := by
    have : 0 < bs / s.gamma := (div_pos hbt hγt).trans hlt
    exact (div_pos_iff_of_pos_right hγs).1 this
  obtain ⟨k₁, hk₁, hk₁0⟩ := ((eventually_photonFlux_lt_photonFlux_nhdsGT_zero hγs hγt hbs hbt hα
    hZ).and self_mem_nhdsWithin).exists
  obtain ⟨k₂, hk₂, hk₁₂⟩ := ((eventually_photonFlux_lt_photonFlux_atTop hγs hγt hbt hα ht
    hlt).and (eventually_gt_atTop k₁)).exists
  have hk₁0' : 0 < k₁ := hk₁0
  -- The difference `n_s - n_t` is continuous on `[k₁, k₂] ⊆ (0, ∞)`, positive at `k₁` and
  -- negative at `k₂`, so it vanishes in between.
  have hcont : ContinuousOn (fun k ↦ s.photonFlux α bs k - t.photonFlux α bt k) (Icc k₁ k₂) :=
    ((continuousOn_photonFlux hγs hbs).sub (continuousOn_photonFlux hγt hbt)).mono
      fun k hk ↦ mem_Ioi.2 (hk₁0'.trans_le hk.1)
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc' hk₁₂.le hcont
    (mem_Icc.2 ⟨sub_nonpos.2 hk₂.le, sub_nonneg.2 hk₁.le⟩)
  exact ⟨k, hk₁0'.trans_le hk.1, sub_eq_zero.1 hk0⟩

end Kinematics.ChargedSource

end EpsilonEridani.QFT.Scattering.Photoproduction

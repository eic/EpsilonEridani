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
  (`tendsto_photonFlux_div_photonFlux_atTop_nhds_zero`), whatever the charges.

For a gold nucleus (`Z = 79`, radius about `6.4 fm`) and a proton (`Z = 1`, radius about
`0.9 fm`) at the same Lorentz factor, with each minimum impact parameter taken as the source
radius, the ratio of the gold spectrum to the proton spectrum tends to `79² = 6241` at low photon
energy, while at large photon energy, where the gold spectrum is cut off by its lower coherence
bound, the proton spectrum is the larger. In general, compared with a charged source of smaller
squared charge and higher coherence bound, a source is the brighter one at all small enough photon
energies (`eventually_photonFlux_lt_photonFlux_nhdsGT_zero`) and the dimmer one at all large enough
photon energies (`eventually_photonFlux_lt_photonFlux_atTop`), so the two spectra are equal at some
positive photon energy (`exists_photonFlux_eq_photonFlux`), and above any photon energy at which the
first source is still the brighter (`exists_gt_photonFlux_eq_photonFlux`), in particular above its
own coherence bound `γ_s / b_s` if it is still the brighter there
(`exists_gamma_div_lt_photonFlux_eq_photonFlux`). This is the trade-off between the `Z²`
brightness of a heavy ion and the reach in photon energy of a small source.

For gold on proton, with each minimum impact parameter taken as the charge radius, the two spectra
are equal at some photon energy above the nuclear coherence bound `γ / R_Au`
(`exists_gamma_div_radius_lt_photonFlux_eq_photonFlux_gold_proton`), which follows from the
two-sided bounds on the profile (`exp_neg_div_le_photonFluxProfile`,
`abs_photonFluxProfile_le_mul_exp_neg`). Whether the crossing is unique is not established here.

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

/-- The ratio of two spectra as the ratio of the squared charges times the ratio of the profile at
a dilated argument to the profile itself: with `ξ = b_t k / γ_t` and `c = b_s γ_t / (γ_s b_t)`,
`n_s(k) / n_t(k) = (Z_s² / Z_t²) · P(c ξ) / P(ξ)`. -/
private theorem photonFlux_div_photonFlux_eq_dilate (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbt : 0 < bt) (hα : α ≠ 0) (k : ℝ) :
    s.photonFlux α bs k / t.photonFlux α bt k = s.charge ^ 2 / t.charge ^ 2 *
      (photonFluxProfile (bs * t.gamma / (s.gamma * bt) * (bt / t.gamma * k)) /
        photonFluxProfile (bt / t.gamma * k)) := by
  have hs : bs * t.gamma / (s.gamma * bt) * (bt / t.gamma * k) = k * bs / s.gamma := by
    field_simp
  have ht : bt / t.gamma * k = k * bt / t.gamma := by ring
  rw [hs, ht, photonFlux_div_photonFlux s t hα]

/-- **Far below both coherence bounds the spectra are in the ratio of the squared charges:**
`n_s(k) / n_t(k) → Z_s² / Z_t²` as `k → 0⁺`, for any positive Lorentz factors and minimum impact
parameters. The cutoffs only enter the logarithm `log (γ / (k b))`, whose ratio for two different
cutoffs tends to one. For an uncharged `t` both sides are `0` under the convention `x / 0 = 0`,
so the physical content is for `t.charge ≠ 0`. -/
theorem tendsto_photonFlux_div_photonFlux_nhdsGT_zero (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbs : 0 < bs) (hbt : 0 < bt) (hα : α ≠ 0) :
    Tendsto (fun k ↦ s.photonFlux α bs k / t.photonFlux α bt k) (𝓝[>] 0)
      (𝓝 (s.charge ^ 2 / t.charge ^ 2)) := by
  have hscale : Tendsto (fun k : ℝ ↦ bt / t.gamma * k) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero (by positivity)).ge
  have hratio := (isEquivalent_iff_tendsto_one
    (eventually_mem_nhdsWithin.mono fun ξ (hξ : 0 < ξ) ↦ (photonFluxProfile_pos hξ).ne')).1
    (isEquivalent_photonFluxProfile_const_mul_nhdsGT_zero (c := bs * t.gamma / (s.gamma * bt))
      (by positivity))
  have h := ((hratio.comp hscale).const_mul (s.charge ^ 2 / t.charge ^ 2))
  rw [mul_one] at h
  exact h.congr fun k ↦ (photonFlux_div_photonFlux_eq_dilate hγs hγt hbt hα k).symm

/-- **At large photon energy the source with the lower coherence bound is negligible:** if
the maximal coherent photon energy `γ_s / b_s` of `s` is below the one `γ_t / b_t` of `t`, then
`n_s(k) / n_t(k) → 0` as `k → ∞`, whatever the two charges. -/
theorem tendsto_photonFlux_div_photonFlux_atTop_nhds_zero (hγs : 0 < s.gamma)
    (hγt : 0 < t.gamma) (hbt : 0 < bt) (hα : α ≠ 0) (hlt : bt / t.gamma < bs / s.gamma) :
    Tendsto (fun k ↦ s.photonFlux α bs k / t.photonFlux α bt k) atTop (𝓝 0) := by
  have hscale : Tendsto (fun k : ℝ ↦ bt / t.gamma * k) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hc : 1 < bs * t.gamma / (s.gamma * bt) := by
    rw [div_lt_div_iff₀ hγt hγs] at hlt
    rw [one_lt_div (by positivity)]
    linarith
  have h := ((tendsto_photonFluxProfile_const_mul_div_atTop_nhds_zero hc).comp
    hscale).const_mul (s.charge ^ 2 / t.charge ^ 2)
  rw [mul_zero] at h
  exact h.congr fun k ↦ (photonFlux_div_photonFlux_eq_dilate hγs hγt hbt hα k).symm

/-- **At low photon energy the source with the larger squared charge is the brighter one:** if
`Z_t² < Z_s²` then `n_t(k) < n_s(k)` for all small enough positive photon energies, for any
positive Lorentz factors and minimum impact parameters. -/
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
  have hlim := tendsto_photonFlux_div_photonFlux_atTop_nhds_zero hγs hγt hbt hα.ne' hlt
  filter_upwards [hlim.eventually (eventually_lt_nhds one_pos), eventually_gt_atTop 0]
    with k hk hk0
  exact (div_lt_one (photonFlux_pos ht hγt hα hbt hk0)).1 hk

/-- **The spectra cross above any energy where the brighter source still leads:** if `s` has the
lower coherence bound, `b_t / γ_t < b_s / γ_s`, with `t` charged, and `n_t(k₀) < n_s(k₀)` at some
positive photon energy `k₀`, then the two spectra are equal at some photon energy above `k₀`. The
ordering is reversed at large photon energy (`eventually_photonFlux_lt_photonFlux_atTop`), and the
spectra are continuous on `[k₀, ∞)`. -/
theorem exists_gt_photonFlux_eq_photonFlux (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbt : 0 < bt) (hα : 0 < α) (ht : t.charge ≠ 0) (hlt : bt / t.gamma < bs / s.gamma)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (h₀ : t.photonFlux α bt k₀ < s.photonFlux α bs k₀) :
    ∃ k, k₀ < k ∧ s.photonFlux α bs k = t.photonFlux α bt k := by
  have hbs : 0 < bs := (div_pos_iff_of_pos_right hγs).1 ((div_pos hbt hγt).trans hlt)
  have hsub : Ici k₀ ⊆ Ioi 0 := Ici_subset_Ioi.2 hk₀
  obtain ⟨k, hk, h⟩ := isPreconnected_Ici.intermediate_value₂_eventually₁ (mem_Ici.2 le_rfl)
    (le_principal_iff.2 (Ici_mem_atTop k₀)) ((continuousOn_photonFlux hγt hbt).mono hsub)
    ((continuousOn_photonFlux hγs hbs).mono hsub) h₀.le
    ((eventually_photonFlux_lt_photonFlux_atTop hγs hγt hbt hα ht hlt).mono fun _ h ↦ h.le)
  refine ⟨k, lt_of_le_of_ne hk ?_, h.symm⟩
  rintro rfl
  exact h₀.ne h

/-- **The two spectra cross:** if `s` has the larger squared charge and the lower coherence bound,
`Z_t² < Z_s²` and `b_t / γ_t < b_s / γ_s`, with `t` charged, then the two spectra are equal at
some positive photon energy. The ordering is `n_t < n_s` at small photon energy
(`eventually_photonFlux_lt_photonFlux_nhdsGT_zero`), so `exists_gt_photonFlux_eq_photonFlux`
applies. -/
theorem exists_photonFlux_eq_photonFlux (hγs : 0 < s.gamma) (hγt : 0 < t.gamma) (hbt : 0 < bt)
    (hα : 0 < α) (ht : t.charge ≠ 0) (hZ : t.charge ^ 2 < s.charge ^ 2)
    (hlt : bt / t.gamma < bs / s.gamma) :
    ∃ k, 0 < k ∧ s.photonFlux α bs k = t.photonFlux α bt k := by
  have hbs : 0 < bs := (div_pos_iff_of_pos_right hγs).1 ((div_pos hbt hγt).trans hlt)
  obtain ⟨k₀, h₀, hk₀ : 0 < k₀⟩ :=
    ((eventually_photonFlux_lt_photonFlux_nhdsGT_zero hγs hγt hbs hbt hα hZ).and
      self_mem_nhdsWithin).exists
  obtain ⟨k, hk, h⟩ := exists_gt_photonFlux_eq_photonFlux hγs hγt hbt hα ht hlt hk₀ h₀
  exact ⟨k, hk₀.trans hk, h⟩

/-- **The spectra cross above the coherence bound of the source cut off first:** if `s` has the
lower coherence bound, `b_t / γ_t < b_s / γ_s`, with `t` charged, and `s` is still the brighter
source at its own coherence bound `γ_s / b_s`, that is
`Z_t² P(γ_s b_t / (γ_t b_s)) < Z_s² P(1)` with `P` the profile, then the two spectra are equal at
some photon energy above `γ_s / b_s`. -/
theorem exists_gamma_div_lt_photonFlux_eq_photonFlux (hγs : 0 < s.gamma) (hγt : 0 < t.gamma)
    (hbt : 0 < bt) (hα : 0 < α) (ht : t.charge ≠ 0) (hlt : bt / t.gamma < bs / s.gamma)
    (h : t.charge ^ 2 * photonFluxProfile (s.gamma * bt / (t.gamma * bs)) <
      s.charge ^ 2 * photonFluxProfile 1) :
    ∃ k, s.gamma / bs < k ∧ s.photonFlux α bs k = t.photonFlux α bt k := by
  have hbs : 0 < bs := (div_pos_iff_of_pos_right hγs).1 ((div_pos hbt hγt).trans hlt)
  refine exists_gt_photonFlux_eq_photonFlux hγs hγt hbt hα ht hlt (by positivity) ?_
  -- At `k₀ = γ_s / b_s` the scaling variables are `1` for `s` and `γ_s b_t / (γ_t b_s)` for `t`.
  have h1 : s.gamma / bs * bs / s.gamma = 1 := by field_simp
  have h2 : s.gamma / bs * bt / t.gamma = s.gamma * bt / (t.gamma * bs) := by
    field_simp
  have hpos : 0 < 2 * α / π / (s.gamma / bs) := by positivity
  rw [photonFlux_def, photonFlux_def, h1, h2]
  calc 2 * t.charge ^ 2 * α / π / (s.gamma / bs) *
        photonFluxProfile (s.gamma * bt / (t.gamma * bs))
      = 2 * α / π / (s.gamma / bs) *
          (t.charge ^ 2 * photonFluxProfile (s.gamma * bt / (t.gamma * bs))) := by ring
    _ < 2 * α / π / (s.gamma / bs) * (s.charge ^ 2 * photonFluxProfile 1) :=
        mul_lt_mul_of_pos_left h hpos
    _ = 2 * s.charge ^ 2 * α / π / (s.gamma / bs) * photonFluxProfile 1 := by ring

/-- **Gold on proton: the spectra cross above the nuclear coherence bound.** Let `s` be a gold
nucleus (`Z = 79`) and `t` a proton (`Z = 1`) at the same Lorentz factor `γ`, with charge radii
`R_p < R_Au` and `R_p / R_Au ≥ 9/64` (the ratio `0.9 fm / 6.4 fm`), and take each minimum impact
parameter to be the charge radius. Then the two spectra are equal at some photon energy above the
gold coherence bound `γ / R_Au`. -/
theorem exists_gamma_div_radius_lt_photonFlux_eq_photonFlux_gold_proton (hs : s.charge = 79)
    (ht : t.charge = 1) (hγ : s.gamma = t.gamma) (hγt : 0 < t.gamma) (hR : 0 < t.radius)
    (hRlt : t.radius < s.radius) (hRle : 9 * s.radius ≤ 64 * t.radius) (hα : 0 < α) :
    ∃ k, s.gamma / s.radius < k ∧
      s.photonFlux α s.radius k = t.photonFlux α t.radius k := by
  have hRs : 0 < s.radius := hR.trans hRlt
  have hγs : 0 < s.gamma := hγ ▸ hγt
  have hlt : t.radius / t.gamma < s.radius / s.gamma := by
    rw [hγ]
    exact div_lt_div_of_pos_right hRlt hγt
  refine exists_gamma_div_lt_photonFlux_eq_photonFlux hγs hγt hR hα (by simp [ht]) hlt ?_
  rw [hs, ht, hγ, mul_div_mul_left _ _ hγt.ne']
  -- The proton profile at `R_p / R_Au ≥ 9/64` is below `11`, by the upper bound
  -- `abs_photonFluxProfile_le_mul_exp_neg` at `9/64` and monotonicity.
  have hρ : 9 / 64 ≤ t.radius / s.radius := by rw [le_div_iff₀ hRs]; linarith
  have hP : photonFluxProfile (t.radius / s.radius) < 11 := by
    have hmono : photonFluxProfile (t.radius / s.radius) ≤ photonFluxProfile (9 / 64) :=
      strictAntiOn_photonFluxProfile.antitoneOn (mem_Ioi.2 (by norm_num))
        (mem_Ioi.2 (by positivity)) hρ
    have h := (le_abs_self _).trans (abs_photonFluxProfile_le_mul_exp_neg (ξ := 9 / 64)
      (by norm_num))
    have he : exp (-(2 * (9 / 64 : ℝ))) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    have : (1 + 9 / 64 : ℝ) ^ 3 / (9 / 64) * exp (-(2 * (9 / 64))) < 11 := by
      nlinarith [exp_pos (-(2 * (9 / 64 : ℝ)))]
    linarith
  -- The gold profile at `1` is at least `exp (-4) / 2 ≥ 1/512`, by the lower bound
  -- `exp_neg_div_le_photonFluxProfile` and `exp (-1/2) ≥ 1/2`; and `11 < 79² / 512`.
  have hQ : 1 / 512 ≤ photonFluxProfile 1 := by
    have h := exp_neg_div_le_photonFluxProfile (ξ := 1) one_pos
    rw [show -(2 * ((1 : ℝ) + 1)) = -4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h
    have he : (1 / 2 : ℝ) ^ 8 ≤ exp (-4) := by
      have h0 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      calc (1 / 2 : ℝ) ^ 8 ≤ exp (-(1 / 2)) ^ 8 := by gcongr
        _ = exp (-4) := by rw [← exp_natCast_mul]; norm_num
    linarith
  linarith

end Kinematics.ChargedSource

end EpsilonEridani.QFT.Scattering.Photoproduction

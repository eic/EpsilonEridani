/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.ReggeFactorization
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.IntegratedStructureFunctions
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Basic
public import EpsilonEridani.QFT.Scattering.Regge.EffectiveExponent

/-!
# The energy dependence of `t`-integrated diffraction under Regge factorisation

If the diffractive parton distributions are Regge-factorised with a flux `f(ξ, t)`, then at fixed
`β` and `Q²` the `ξ`-dependence of `F₂^{D(3)}`, the integral of `F₂^{D(4)}` over a range of momentum
transfer, is that of the flux integrated over the same range.

* `F2D3_eq_mul_tIntegrate_flux`: for one event, `F₂^{D(3)}` is the integrated flux times a
  convolution at `(β, Q²)` that does not involve `ξ`.
* `effectiveExponent_F2D3_eq`: along events with varying `ξ` at fixed `β` and `Q²`, `F₂^{D(3)}` has
  the effective exponent of the integrated flux.

For the flux `N R(t) ξ ^ (1 - 2 α(t))` of a trajectory the integrated flux is computed in
`EpsilonEridani.QFT.Scattering.Regge.IntegratedFlux`. Its effective exponent there is the
flux-weighted average of `2 α(t) - 1`, which for a positive flux of a linear trajectory of positive
slope and a range in `t ≤ 0` is strictly below `2 α₀ - 1`.

Two physical hypotheses enter, and neither is proved here. One is the collinear factorisation
formula for `F₂^{D(4)}`, with coefficient functions that do not depend on `ξ` and `t`. The other is
the Regge factorisation of the diffractive parton distributions,
`Particles.Parton.Diffractive.IsReggeFactorized`, which does not follow from the first. That
`F₂^{D(4)}` is the flux times a function of `β` and `Q²` is a consequence of the two when the
coefficient functionals are homogeneous, as regular kernels, plus distributions and `δ(1 - z)` are.

## References

* J. C. Collins, *Proof of factorization for diffractive hard scattering*, Phys. Rev. D **57**
  (1998) 3051, erratum Phys. Rev. D **61** (2000) 019902, for the collinear factorisation formula.
* G. Ingelman and P. E. Schlein, *Jet structure in high mass diffractive scattering*, Phys. Lett. B
  **152** (1985) 256, for the Regge-factorised form.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, for its use with `F₂^{D(3)}`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Diffractive

open Filter MeasureTheory Set Topology
open Regge (effectiveExponent effectiveExponent_congr effectiveExponent_const_mul)
open _root_.EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Tensors (HadronicTensorDensity)
open EpsilonEridani.Particles.Parton.Diffractive (IsReggeFactorized ReggeFactorizedForm)
open EpsilonEridani.QFT.Factorization (CoefficientFunctional CoefficientFunctional.convolve)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {Flavor : Type} [Fintype Flavor] {g : Bilin V} {MYmax tLo tHi μ2 : ℝ}
  {D : Flavor → ℝ → ℝ → ℝ → ℝ → ℝ} {F : ReggeFactorizedForm Flavor}

/-- **`F₂^{D(3)}` under Regge factorisation.** For one event `K`, let the four-fold structure
function be given on the range of `t` by the collinear factorisation formula at the scale `μ²`, with
coefficient functions `C a` that do not depend on `t` (`hfac`) and are homogeneous (`hC`), and let
the diffractive distributions `D` be Regge-factorised (`hD`). Then `F₂^{D(3)}` is the integrated
flux times the convolution of the distributions of the exchange at `β`. -/
theorem F2D3_eq_mul_tIntegrate_flux {ν : ℝ → Measure Ω} {K : DisKinematics V} {e : V}
    {w : ∀ t, HadronicTensorDensity V (ν t)} {mY : ℝ → Ω → ℝ} {C : Flavor → CoefficientFunctional}
    (hfac : ∀ t ∈ Icc tLo tHi, F2D4 g K e (w t) (mY t) MYmax =
      ∑ a, (C a).convolve (fun z => D a z μ2 (Kinematics.xi g K) t) (Kinematics.beta g K))
    (hC : ∀ a (c : ℝ) φ, C a (c • φ) = c * C a φ) (hD : IsReggeFactorized D F)
    (hβ : 0 < Kinematics.beta g K) (hμ : 0 < μ2) (hξ : Kinematics.xi g K ∈ Ioc 0 1)
    (hHi : tHi ≤ 0) :
    F2D3 g K e w mY MYmax tLo tHi =
      (∑ a, (C a).convolve (fun z => F.distribution a z μ2) (Kinematics.beta g K)) *
        tIntegrate tLo tHi (F.flux (Kinematics.xi g K)) := by
  rw [F2D3_def]
  refine tIntegrate_eq_const_mul_of_eqOn fun t ht => (hfac t ht).trans ?_
  rw [hD.sum_convolve_eq hC hβ hμ hξ (ht.2.trans hHi), mul_comm]

/-- **The energy dependence of `F₂^{D(3)}` under Regge factorisation.** The events `K x` have
momentum loss `x` and fixed `β` and `Q²` (`hK`). Their four-fold structure function is given by the
collinear factorisation formula at the scale `μ²`, with coefficient functions `C a β Q² μ²` that do
not depend on `ξ` and `t` (`hfac`) and are homogeneous (`hC`), and the diffractive distributions `D`
are Regge-factorised (`hD`). Then `F₂^{D(3)}` has the effective exponent of the flux integrated over
the same range of `t`, provided that the convolution of the distributions of the exchange does not
vanish (`h₀`). -/
theorem effectiveExponent_F2D3_eq {ν : ℝ → ℝ → Measure Ω} {K : ℝ → DisKinematics V} {e : ℝ → V}
    {w : ∀ x t, HadronicTensorDensity V (ν x t)} {mY : ℝ → ℝ → Ω → ℝ} {ξ β Q2 : ℝ}
    {C : Flavor → ℝ → ℝ → ℝ → CoefficientFunctional}
    (hK : ∀ᶠ x in 𝓝 ξ, Kinematics.xi g (K x) = x ∧ Kinematics.beta g (K x) = β ∧ (K x).Q2 g = Q2)
    (hfac : ∀ᶠ x in 𝓝 ξ, ∀ t ∈ Icc tLo tHi, F2D4 g (K x) (e x) (w x t) (mY x t) MYmax =
      ∑ a, (C a (Kinematics.beta g (K x)) ((K x).Q2 g) μ2).convolve
        (fun z => D a z μ2 (Kinematics.xi g (K x)) t) (Kinematics.beta g (K x)))
    (hC : ∀ a (c : ℝ) φ, C a β Q2 μ2 (c • φ) = c * C a β Q2 μ2 φ) (hD : IsReggeFactorized D F)
    (hβ : 0 < β) (hμ : 0 < μ2) (hξ : ξ ∈ Ioo 0 1) (hHi : tHi ≤ 0)
    (h₀ : ∑ a, (C a β Q2 μ2).convolve (fun z => F.distribution a z μ2) β ≠ 0) :
    effectiveExponent (fun x => F2D3 g (K x) (e x) (w x) (mY x) MYmax tLo tHi) ξ =
      effectiveExponent (fun x => tIntegrate tLo tHi (F.flux x)) ξ := by
  have hD3 : (fun x => F2D3 g (K x) (e x) (w x) (mY x) MYmax tLo tHi) =ᶠ[𝓝 ξ] fun x =>
      (∑ a, (C a β Q2 μ2).convolve (fun z => F.distribution a z μ2) β) *
        tIntegrate tLo tHi (F.flux x) := by
    filter_upwards [hK, hfac, Ioo_mem_nhds hξ.1 hξ.2] with x ⟨hxi, hbeta, hQ2⟩ hx hx₁
    have h := F2D3_eq_mul_tIntegrate_flux (C := fun a => C a (Kinematics.beta g (K x))
      ((K x).Q2 g) μ2) hx (by rwa [hbeta, hQ2]) hD (by rwa [hbeta]) hμ
      (by rw [hxi]; exact Ioo_subset_Ioc_self hx₁) hHi
    rwa [hxi, hbeta, hQ2] at h
  rw [effectiveExponent_congr hD3, effectiveExponent_const_mul h₀]

end EpsilonEridani.QFT.Scattering.DIS.Diffractive

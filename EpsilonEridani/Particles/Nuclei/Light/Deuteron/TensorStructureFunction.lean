/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.Deuteron.StructureFunction
public import EpsilonEridani.QuantumMechanics.SpinHalf.TripletState

/-!
# The leading tensor structure function of the deuteron

A deuteron with spin projection `m` along the direction of the virtual photon has a transverse
structure function `F₁^{(m)}`. The leading tensor structure function, in the normalisation of
Hoodbhoy, Jaffe and Manohar, is the difference

`b₁ = F₁^{(0)} - (F₁^{(1)} + F₁^{(-1)}) / 2`

between spin projection zero and the average over the projections `±1`. This is the combination of
transverse components of the hadronic tensor that `SpinOne.fromB1B2B3B4_zero_projection_sub_average`
shows to be `b₁`, up to corrections in the target mass. An unpolarised spin-independent term and a
term linear in the spin both drop out of it.

In the convolution picture `F₁^{(m)}` is the fold `Deuteron.convolutionF1` of the nucleon structure
functions with the momentum distribution of the deuteron in the state of projection `m`, and the
difference is `Deuteron.convolutionB1`. The nucleons are unpolarised on average in this observable,
so `b₁` measures how the momentum distribution depends on the spin projection.

* **It vanishes without a d-wave** (`Deuteron.convolutionB1_eq_zero_of_dStateProbability_eq_zero`):
  in a pure s-wave the momentum distribution does not depend on the spin projection. This holds for
  arbitrary nucleon structure functions, off-shell dependence included.
* If the nucleon structure functions satisfy the Callan–Gross relation, `x b₁(x)` is the same
  difference of spin projections of the structure function `F₂` (`Deuteron.mul_convolutionB1`). In
  the scaling limit that difference is the second tensor structure function `b₂`, and the statement
  is its Callan–Gross relation `b₂ = 2 x_D b₁` at the Bjorken variable `x_D = x / 2`.
* **It has a vanishing first moment**, `∫₀^∞ b₁(x) dx = 0`
  (`Deuteron.setIntegral_Ioi_convolutionB1_eq_zero`), because every spin projection contains one
  proton and one neutron. The hypotheses are that the nucleon structure functions are integrable
  over `z > 0`, uniformly in the invariant mass, and that their integrals do not depend on the
  invariant mass. Integrability excludes a sea that grows as `1 / z` or faster at small `z`.

The variable `x` is twice the Bjorken variable of the deuteron, as for `Deuteron.convolutionF2`.

## Main definitions

* `Deuteron.convolutionB1`: the leading tensor structure function in the convolution picture.

## References

* P. Hoodbhoy, R. L. Jaffe and A. Manohar, *Novel effects in deep inelastic scattering from
  spin-one hadrons*, Nucl. Phys. B312 (1989) 571.
* F. E. Close and S. Kumano, *A sum rule for the spin-dependent structure function `b₁(x)` for
  spin-one hadrons*, Phys. Rev. D **42** (1990) 2377.
* W. Cosyn, Yu-Bing Dong, S. Kumano and M. Sargsian, *Tensor-polarized structure function `b₁` in
  the standard convolution description of the deuteron*, Phys. Rev. D **95** (2017) 074036,
  arXiv:1702.05337.
-/

public section

noncomputable section

open MeasureTheory Set
open EpsilonEridani.QuantumMechanics.SpinHalf

namespace EpsilonEridani.Particles.Nuclei.Deuteron

variable (d : Deuteron) (Fp Fn : ℝ → ℝ → ℝ) (x : ℝ)

/-- The leading tensor structure function `b₁` of the deuteron in the convolution picture, at a
fixed hard scale, for the transverse structure functions `Fp z v` and `Fn z v` of the proton and the
neutron: the transverse structure function `F₁` of the deuteron at spin projection zero minus its
average over the spin projections `±1`,

`b₁ = F₁^{(0)} - (F₁^{(1)} + F₁^{(-1)}) / 2`.

The spin is quantised along `quantizationAxis`, which is also the light-cone direction of the fold
and hence points opposite to the momentum of the virtual photon. The argument `x` is twice the
Bjorken variable of the deuteron. -/
def convolutionB1 : ℝ :=
  d.convolutionF1 quantizationAxis (tripletState 1) Fp Fn x -
    (d.convolutionF1 quantizationAxis (tripletState 0) Fp Fn x +
      d.convolutionF1 quantizationAxis (tripletState 2) Fp Fn x) / 2

theorem convolutionB1_def : d.convolutionB1 Fp Fn x =
    d.convolutionF1 quantizationAxis (tripletState 1) Fp Fn x -
      (d.convolutionF1 quantizationAxis (tripletState 0) Fp Fn x +
        d.convolutionF1 quantizationAxis (tripletState 2) Fp Fn x) / 2 := (rfl)

/-- The tensor structure function vanishes if the nucleon structure functions do. -/
@[simp]
theorem convolutionB1_zero : d.convolutionB1 0 0 x = 0 := by
  simp [convolutionB1_def]

/-- The tensor structure function is homogeneous in the pair of nucleon structure functions. -/
@[simp]
theorem convolutionB1_smul (c : ℝ) :
    d.convolutionB1 (c • Fp) (c • Fn) x = c * d.convolutionB1 Fp Fn x := by
  simp only [convolutionB1_def, weightedConvolution_smul]
  ring

/-- The tensor structure function is additive in the pair of nucleon structure functions, provided
the folds of the spin projections that it combines converge. -/
theorem convolutionB1_add {Gp Gn : ℝ → ℝ → ℝ}
    (hFp : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Fp (x / p.1) p.2)
      (d.protonOffShellDistribution quantizationAxis (tripletState i)))
    (hGp : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Gp (x / p.1) p.2)
      (d.protonOffShellDistribution quantizationAxis (tripletState i)))
    (hFn : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Fn (x / p.1) p.2)
      (d.neutronOffShellDistribution quantizationAxis (tripletState i)))
    (hGn : ∀ i : Fin 3, Integrable (fun p : ℝ × ℝ ↦ 2 / p.1 * Gn (x / p.1) p.2)
      (d.neutronOffShellDistribution quantizationAxis (tripletState i))) :
    d.convolutionB1 (Fp + Gp) (Fn + Gn) x =
      d.convolutionB1 Fp Fn x + d.convolutionB1 Gp Gn x := by
  simp only [convolutionB1_def,
    d.weightedConvolution_add quantizationAxis (tripletState 1) (hFp 1) (hGp 1) (hFn 1) (hGn 1),
    d.weightedConvolution_add quantizationAxis (tripletState 0) (hFp 0) (hGp 0) (hFn 0) (hGn 0),
    d.weightedConvolution_add quantizationAxis (tripletState 2) (hFp 2) (hGp 2) (hFn 2) (hGn 2)]
  ring

/-- For nucleon structure functions that do not depend on the invariant mass, the tensor structure
function is the same combination of the folds of the free nucleon structure functions against the
light-cone momentum distributions of the spin-triplet states: the value at spin projection zero
minus the average over the projections `±1`. -/
theorem convolutionB1_eq_integral_lightConeDistribution {fp fn : ℝ → ℝ}
    (hfp : Measurable fp) (hfn : Measurable fn) :
    d.convolutionB1 (fun z _ ↦ fp z) (fun z _ ↦ fn z) x =
      (∫ α, 2 / α * fp (x / α) ∂d.protonLightConeDistribution quantizationAxis (tripletState 1) +
        ∫ α, 2 / α * fn (x / α) ∂d.neutronLightConeDistribution quantizationAxis (tripletState 1)) -
        (∫ α, 2 / α * fp (x / α) ∂d.protonLightConeDistribution quantizationAxis (tripletState 0) +
        ∫ α, 2 / α * fn (x / α) ∂d.neutronLightConeDistribution quantizationAxis (tripletState 0) +
        ∫ α, 2 / α * fp (x / α) ∂d.protonLightConeDistribution quantizationAxis (tripletState 2) +
        ∫ α, 2 / α * fn (x / α) ∂d.neutronLightConeDistribution quantizationAxis (tripletState 2)) /
        2 := by
  have hw : Measurable fun α : ℝ ↦ 2 / α := measurable_const.div measurable_id
  simp only [convolutionB1_def,
    d.weightedConvolution_eq_integral_lightConeDistribution quantizationAxis _ hw hfp hfn]
  ring

/-- **The Callan–Gross relation of the tensor structure functions.** If the structure functions of
the nucleons are related by `F₂ = 2 z F₁`, then `x b₁(x)`, with `x` twice the Bjorken variable of
the deuteron, is the structure function `F₂` of the deuteron at spin projection zero minus its
average over the spin projections `±1`. -/
theorem mul_convolutionB1 :
    let F₂ (i : Fin 3) := d.convolutionF2 quantizationAxis (tripletState i)
      (fun z v ↦ 2 * z * Fp z v) (fun z v ↦ 2 * z * Fn z v) x
    x * d.convolutionB1 Fp Fn x = F₂ 1 - (F₂ 0 + F₂ 2) / 2 := by
  simp only [convolutionB1_def, ← mul_convolutionF1]
  ring

variable {d Fp Fn x}

/-- If the nucleon structure functions vanish outside `(0, 1]`, the tensor structure function of the
deuteron vanishes outside `(0, 2)`. -/
theorem convolutionB1_eq_zero_of_notMem
    (hFp : ∀ v < d.protonMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fp z v = 0)
    (hFn : ∀ v < d.neutronMass ^ 2, ∀ z ∉ Ioc (0 : ℝ) 1, Fn z v = 0) (hx : x ∉ Ioo (0 : ℝ) 2) :
    d.convolutionB1 Fp Fn x = 0 := by
  simp [convolutionB1_def, d.weightedConvolution_eq_zero_of_notMem _ _ hFp hFn hx]

/-- **The leading tensor structure function vanishes without a d-wave.** If the d-state probability
of the deuteron vanishes, then `b₁ = 0`, for all nucleon structure functions. -/
theorem convolutionB1_eq_zero_of_dStateProbability_eq_zero (h : d.wave.dStateProbability = 0)
    (Fp Fn : ℝ → ℝ → ℝ) : d.convolutionB1 Fp Fn = 0 := by
  ext x
  have hF (i : Fin 3) : d.convolutionF1 quantizationAxis (tripletState i) Fp Fn x =
      d.convolutionF1 quantizationAxis (tripletState 1) Fp Fn x :=
    d.weightedConvolution_eq_of_dStateProbability_eq_zero quantizationAxis h
      ((norm_tripletState i).trans (norm_tripletState 1).symm) _ Fp Fn x
  rw [convolutionB1_def, hF 0, hF 2, Pi.zero_apply]
  ring

/-- The tensor structure function is integrable over `x > 0` if the nucleon structure functions
are integrable over `z > 0`, uniformly in the invariant mass. -/
theorem integrableOn_convolutionB1 {Cp Cn : ℝ}
    (hFp : Measurable (Function.uncurry Fp)) (hFn : Measurable (Function.uncurry Fn))
    (hip : ∀ v < d.protonMass ^ 2, IntegrableOn (Fp · v) (Ioi 0))
    (hin : ∀ v < d.neutronMass ^ 2, IntegrableOn (Fn · v) (Ioi 0))
    (hCp : ∀ v < d.protonMass ^ 2, ∫ z in Ioi 0, |Fp z v| ≤ Cp)
    (hCn : ∀ v < d.neutronMass ^ 2, ∫ z in Ioi 0, |Fn z v| ≤ Cn) :
    IntegrableOn (d.convolutionB1 Fp Fn) (Ioi 0) := by
  have hint (i : Fin 3) :=
    d.integrableOn_convolutionF1 quantizationAxis (tripletState i) hFp hFn hip hin hCp hCn
  exact (hint 1).sub (((hint 0).add (hint 2)).div_const 2)

/-- **The sum rule for the leading tensor structure function.** Let the nucleon structure functions
be integrable over `z > 0`, uniformly in the invariant mass, with integrals `Ip` and `In` that do
not depend on it. Then the integral of `b₁` over `x > 0` vanishes: each spin projection of the
deuteron contains the same number of nucleons. Under these hypotheses `b₁` is integrable over
`x > 0` (`Deuteron.integrableOn_convolutionB1`), so the vanishing integral is a genuine
moment. -/
theorem setIntegral_Ioi_convolutionB1_eq_zero {Cp Cn Ip In : ℝ}
    (hFp : Measurable (Function.uncurry Fp)) (hFn : Measurable (Function.uncurry Fn))
    (hip : ∀ v < d.protonMass ^ 2, IntegrableOn (Fp · v) (Ioi 0))
    (hin : ∀ v < d.neutronMass ^ 2, IntegrableOn (Fn · v) (Ioi 0))
    (hCp : ∀ v < d.protonMass ^ 2, ∫ z in Ioi 0, |Fp z v| ≤ Cp)
    (hCn : ∀ v < d.neutronMass ^ 2, ∫ z in Ioi 0, |Fn z v| ≤ Cn)
    (hIp : ∀ v < d.protonMass ^ 2, ∫ z in Ioi 0, Fp z v = Ip)
    (hIn : ∀ v < d.neutronMass ^ 2, ∫ z in Ioi 0, Fn z v = In) :
    ∫ x in Ioi 0, d.convolutionB1 Fp Fn x = 0 := by
  have hint (i : Fin 3) :=
    d.integrableOn_convolutionF1 quantizationAxis (tripletState i) hFp hFn hip hin hCp hCn
  have hF (i : Fin 3) := d.setIntegral_Ioi_convolutionF1 quantizationAxis hFp hFn hip hin hCp hCn
    hIp hIn (tripletState_mem_symmetricTensors i)
  have havg : IntegrableOn (fun x ↦
      (d.convolutionF1 quantizationAxis (tripletState 0) Fp Fn x +
        d.convolutionF1 quantizationAxis (tripletState 2) Fp Fn x) / 2) (Ioi 0) :=
    ((hint 0).add (hint 2)).div_const 2
  simp only [convolutionB1_def]
  rw [integral_sub (hint 1) havg, integral_div, integral_add (hint 0) (hint 2), hF, hF, hF]
  simp only [norm_tripletState]
  ring

end EpsilonEridani.Particles.Nuclei.Deuteron

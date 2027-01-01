/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Fragmentation.Completeness
public import EpsilonEridani.Particles.Parton.Species
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Decomposition.RadonNikodymExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.Reciprocal
import EpsilonEridani.Relativity.LightConeBasis
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The gluon fragmentation function

A gluon fragments through the field strength. Its light-cone correlator has the same sum over final
states as that of a quark, with the good quark field replaced by the transverse components
`F^{+i}` of the gauge-dressed field strength:

`D_h^g(z) ∝ (z / k⁺) ∑_X ∫ ds e^{i s / z} (-g_{κλ}) ⟨0| F^{+κ}(s n) |h X⟩ ⟨h X| F^{+λ}(0) |0⟩`.

There are two differences from the quark.

* The sum over polarisations is the contraction of the index of `F^{+κ}` with minus the metric.
  Since the field strength is alternating, `F^{+κ}` is transverse to the light-like direction `n`,
  and the contraction is a sum over two orthonormal transverse directions. This is the inner product
  of the amplitudes `gluonField`, and it does not depend on the choice of these directions
  (`inner_gluonField`).
* The field strength contains one more power of the momentum than a density of gluons, which is
  removed by the factor `1 / k⁺`. For a hadron momentum with `P_h · n = 1` this is the momentum
  fraction `z` of the hadron in the final state. The amplitude `gluonAmplitude` carries its square
  root, so that all the results for the correlators of
  `EpsilonEridani.Particles.Fragmentation.Correlator.Basic`, `Collinear.Basic` and `Completeness`
  apply to the gluon with this amplitude.

With almost-everywhere measurable spectral frequency and field-strength weights, a Lebesgue
decomposition of the field-strength fraction spectrum relative to Lebesgue measure restricted
to `(0, 1]` yields the gluon density as `z` times
the quark-normalized density, Lebesgue-almost everywhere on `(0, 1]`. A Lebesgue decomposition of
the frequency spectrum relative to full Lebesgue measure on `ℝ`, with the same almost-everywhere
measurability hypotheses, gives the
formula `z ^ 2` times the Radon–Nikodym derivative at frequency `1 / z`, Lebesgue-almost
everywhere on `(0, 1]`. The derivative is converted with `ENNReal.toReal`, which sends infinity
to zero.
The quark density has a single factor `z` (`FragCorrelator.collinearDensity_ae_eq_mul`). For a
translation-covariant field strength with a σ-finite, absolutely continuous spectrum and
almost-everywhere measurable frequency and field-strength weights, the bilocal equals the
totalized Fourier integral of the spectral density, by
`FragCorrelator.lightConeProfile_eq_integral_rnDeriv_smul_of_translation` applied to `gluonField`
and `FragCorrelator.lightConeProfile_gluonField`. Finite spectral mass gives absolute convergence.
The displayed formula is the formal inverse of this relation. As for the quark, constant factors
such as the average over the colours and polarisations of the gluon are absorbed into the
amplitude. Their product is fixed by the momentum
sum rule (`IsHadronComplete.sum_setIntegral_mul_const_mul_collinearDensity_eq_one_iff`). Without the
factor `1 / k⁺` the first moment is the multiplicity of the hadron instead of its share of the
momentum (`IsHadronComplete.setLIntegral_ofReal_mul_collinearDensity_of_gluonAmplitude`).

The quarks, the antiquarks and the gluon together form the vector `fragmentationVector`, indexed by
the hadron and the parton species, on which the evolution with the scale acts as a matrix. The gluon
enters its momentum sum rule with the same unit weight as each quark
(`momentumSumRule_fragmentationVector`).

The gauge link is part of the field strength, which is an input here, as is the renormalisation of
the operator.

## Main definitions

* `gluonField`: the two transverse components of the field strength along the light-cone direction.
* `gluonAmplitude`: an amplitude with the factor `(1 / k⁺)^{1/2}` of a gluon operator.
* `partonAmplitude`: the amplitude of a quark, an antiquark or the gluon, according to the flavour
  of the correlator.
* `fragmentationVector`: the collinear fragmentation functions of all parton species.

## Main results

* `inner_gluonField`: the inner product of the transverse amplitudes is minus the metric
  contraction.
* `FragCorrelator.collinearDensity_gluonField_eq_of_frame`: the gluon density does not depend on the
  transverse frame.
* `FragCorrelator.collinearDensity_gluonAmplitude_ae_eq`: on `(0, 1]` the gluon density is
  almost everywhere `z` times the quark-normalized density, given a decomposition of the
  fraction spectrum relative to Lebesgue measure on `(0, 1]` and almost-everywhere measurable
  frequency and field-strength weights.
* `FragCorrelator.collinearDensity_gluonAmplitude_ae_eq_sq_mul`: almost everywhere on `(0, 1]`,
  the gluon density as `z ^ 2` times the field-strength spectrum’s Radon–Nikodym derivative
  at `1 / z` converted with `ENNReal.toReal`, given a spectral decomposition relative to full
  Lebesgue measure on `ℝ` and almost-everywhere measurable frequency and field-strength weights.
* `momentumSumRule_fragmentationVector`: the momentum sum rule for all parton species.

## References

* J. C. Collins and D. E. Soper, *Parton distribution and decay functions*, Nucl. Phys. B194 (1982)
  445–492.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 12.
* P. J. Mulders and J. Rodrigues, *Transverse momentum dependence in gluon distribution and
  fragmentation functions*, Phys. Rev. D 63 (2001) 094021, arXiv:hep-ph/0009343.
-/

public section

noncomputable section

open MeasureTheory Lorentz.Vector Set
open scoped ENNReal InnerProductSpace

namespace EpsilonEridani.Particles.Fragmentation

variable {Hadron Flavor X Y E : Type*}

/-! ### The field strength along the light cone -/

section Field

variable {H C : Type*} [AddCommGroup H] [Module ℂ H] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  (F : FragCorrelator Hadron Flavor → Lorentz.Vector →
    H →ₗ[ℂ] Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] C)
  (e : FragCorrelator Hadron Flavor → Fin 2 → Lorentz.Vector)

/-- The gluon field of the fragmentation correlator `K` at the point `y`: the components `F^{+i} =
F(n, e i)` of the gauge-dressed field strength along the light-cone direction `n` of `K` and the two
transverse directions `e K i`. The matrix elements `F K y w` of the field strength on a state `w`
are bilinear in the two directions, with values in the space `C` of colour amplitudes. The result is
a field in the sense of `amplitudeOfField`, whose amplitudes are the matrix elements on the final
states. -/
def gluonField (K : FragCorrelator Hadron Flavor) (y : Lorentz.Vector) :
    H →ₗ[ℂ] PiLp 2 fun _ : Fin 2 => C where
  toFun w := WithLp.toLp 2 fun i => F K y w K.lightConeDirection (e K i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem gluonField_apply (K : FragCorrelator Hadron Flavor) (y : Lorentz.Vector) (w : H)
    (i : Fin 2) : gluonField F e K y w i = F K y w K.lightConeDirection (e K i) := (rfl)

variable {F e} {K : FragCorrelator Hadron Flavor}

/-- **The polarisation sum of the gluon.** For an alternating field strength the sum over two
orthonormal directions orthogonal to the light-cone direction is the contraction of the open index
of `F^{+κ}` with minus the metric. -/
theorem inner_gluonField (he : ∀ i, ⟪e K i, K.lightConeDirection⟫ₘ = 0)
    (hee : ∀ i j, ⟪e K i, e K j⟫ₘ = if i = j then -1 else 0)
    {y y' : Lorentz.Vector} {w w' : H} (hF : (F K y w).IsAlt) (hF' : (F K y' w').IsAlt) :
    ⟪gluonField F e K y w, gluonField F e K y' w'⟫_ℂ =
      -∑ κ, minkowskiMatrix κ κ • ⟪F K y w K.lightConeDirection (basis κ),
        F K y' w' K.lightConeDirection (basis κ)⟫_ℂ := by
  have hn : K.lightConeDirection ≠ 0 := fun h => by
    simpa [h] using K.lightConeDirection_normalized
  let B : LinearMap.BilinMap ℝ Lorentz.Vector ℂ := LinearMap.mk₂ ℝ
    (fun u v => ⟪F K y w K.lightConeDirection u, F K y' w' K.lightConeDirection v⟫_ℂ)
    (fun _ _ _ => by simp [inner_add_left]) (fun _ _ _ => by simp [inner_smul_left_eq_smul])
    (fun _ _ _ => by simp [inner_add_right]) (fun _ _ _ => by simp [inner_smul_right_eq_smul])
  have h := sum_minkowskiMatrix_smul_eq_neg_sum_of_null (B := B) (by simp) hn
    K.lightConeDirection_null he hee (by ext v; simp [B, hF _]) (by ext v; simp [B, hF' _])
  simpa [B, PiLp.inner_apply, neg_eq_iff_eq_neg] using (neg_eq_iff_eq_neg.2 h).symm

variable [MeasurableSpace X] (μ : Measure X) {u : X → H}

/-- The light-cone bilocal of the gluon field is the final-state sum of
`-g_{κλ} F^{+κ}(0)^* F^{+λ}(s n)`, if the field strength is alternating at the two points on almost
every final state. -/
theorem FragCorrelator.lightConeProfile_gluonField
    (he : ∀ i, ⟪e K i, K.lightConeDirection⟫ₘ = 0)
    (hee : ∀ i j, ⟪e K i, e K j⟫ₘ = if i = j then -1 else 0) (s : ℝ)
    (hF : ∀ᵐ x ∂μ, (F K 0 (u x)).IsAlt)
    (hFs : ∀ᵐ x ∂μ, (F K (s • K.lightConeDirection) (u x)).IsAlt) :
    K.lightConeProfile μ (amplitudeOfField (gluonField F e) u) s =
      -∫ x, ∑ κ, minkowskiMatrix κ κ • ⟪F K 0 (u x) K.lightConeDirection (basis κ),
        F K (s • K.lightConeDirection) (u x) K.lightConeDirection (basis κ)⟫_ℂ ∂μ := by
  rw [K.lightConeProfile_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hF, hFs] with x hx hxs
  simp only [amplitudeOfField_apply, zero_smul, inner_gluonField he hee hx hxs]

omit [MeasurableSpace X] in
/-- The weight of a final state on which the field strength is alternating does not depend on the
orthonormal transverse frame. -/
theorem FragCorrelator.stateWeight_gluonField_eq_of_frame
    {e' : FragCorrelator Hadron Flavor → Fin 2 → Lorentz.Vector}
    (he : ∀ i, ⟪e K i, K.lightConeDirection⟫ₘ = 0)
    (hee : ∀ i j, ⟪e K i, e K j⟫ₘ = if i = j then -1 else 0)
    (he' : ∀ i, ⟪e' K i, K.lightConeDirection⟫ₘ = 0)
    (hee' : ∀ i j, ⟪e' K i, e' K j⟫ₘ = if i = j then -1 else 0)
    {x : X} (hF : (F K 0 (u x)).IsAlt) :
    K.stateWeight (amplitudeOfField (gluonField F e) u) x =
      K.stateWeight (amplitudeOfField (gluonField F e') u) x := by
  ext
  simp only [coe_stateWeight, amplitudeOfField_apply, zero_smul,
    ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_gluonField he hee hF hF,
    inner_gluonField he' hee' hF hF]

end Field

/-! ### The normalisation of the gluon operator -/

section Amplitude

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  (r : FragCorrelator Hadron Flavor → X → Lorentz.Vector)
  (A : FragCorrelator Hadron Flavor → ℝ → X → E)

/-- The amplitude `A` with the factor `(1 / k⁺)^{1/2}` of a gluon operator, where `k` is the total
momentum of the final state. With the hadron momentum normalized by `P_h · n = 1`, the factor
`1 / k⁺` is the momentum fraction of the hadron. The unobserved momentum `r K` of the correlator `K`
is a function on the final states. -/
def gluonAmplitude (K : FragCorrelator Hadron Flavor) (s : ℝ) (x : X) : E :=
  √(K.fraction (r K x)) • A K s x

@[simp]
theorem gluonAmplitude_apply (K : FragCorrelator Hadron Flavor) (s : ℝ) (x : X) :
    gluonAmplitude r A K s x = √(K.fraction (r K x)) • A K s x := (rfl)

namespace FragCorrelator

variable (K : FragCorrelator Hadron Flavor)

/-- The gluon operator multiplies the squared field-strength weight by `ENNReal.ofReal z`.
This factor is the momentum fraction for positive fractions and zero for nonpositive fractions. -/
@[simp]
theorem coe_stateWeight_gluonAmplitude (x : X) :
    (K.stateWeight (gluonAmplitude r A) x : ℝ≥0∞) =
      ENNReal.ofReal (K.fraction (r K x)) * K.stateWeight A x := by
  rw [stateWeight_def, stateWeight_def, gluonAmplitude_apply, nnNorm_smul, mul_pow,
    ENNReal.coe_mul, ENNReal.ofReal]
  congr 2
  ext
  simp [Real.sq_sqrt', Real.coe_toNNReal']

variable [MeasurableSpace X] (μ : Measure X)

/-- Almost-everywhere measurability of the frequency and field-strength weights gives
almost-everywhere measurability of the gluon operator weights. -/
@[fun_prop]
theorem aemeasurable_stateWeight_gluonAmplitude
    (hr : AEMeasurable (fun x => K.frequency (r K x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) :
    AEMeasurable (K.stateWeight (gluonAmplitude r A)) μ := by
  rw [← aemeasurable_coe_nnreal_ennreal_iff]
  simp only [coe_stateWeight_gluonAmplitude]
  exact (K.aemeasurable_fraction_comp hr).ennreal_ofReal.mul hA.coe_nnreal_ennreal

/-- For almost-everywhere measurable frequency and field-strength weights, the gluon fraction
spectrum is the field-strength fraction spectrum weighted by `ENNReal.ofReal z`. The weight
vanishes for nonpositive `z`. -/
theorem fractionMeasure_gluonAmplitude (hr : AEMeasurable (fun x => K.frequency (r K x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) :
    K.fractionMeasure μ (r K) (gluonAmplitude r A) =
      (K.fractionMeasure μ (r K) A).withDensity ENNReal.ofReal := by
  have hf := K.aemeasurable_fraction_comp hr
  rw [K.fractionMeasure_eq_map μ _ _ hr, K.fractionMeasure_eq_map μ _ _ hr,
    ← Measure.map_withDensity_comp (hf.mono_ac (withDensity_absolutelyContinuous _ _))
      (by fun_prop), Function.comp_def,
    ← withDensity_mul₀ hA.coe_nnreal_ennreal hf.ennreal_ofReal, Pi.mul_def]
  simp only [K.coe_stateWeight_gluonAmplitude r A, mul_comm]

/-- If the field-strength fraction spectrum decomposes relative to Lebesgue measure on `(0, 1]`
and frequency and state weights are almost everywhere measurable, the gluon density is `z` times
the density with quark normalization, Lebesgue-almost everywhere on `(0, 1]`. -/
theorem collinearDensity_gluonAmplitude_ae_eq (hr : AEMeasurable (fun x => K.frequency (r K x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ)
    [(K.fractionMeasure μ (r K) A).HaveLebesgueDecomposition (volume.restrict (Ioc (0 : ℝ) 1))] :
    K.collinearDensity μ (r K) (gluonAmplitude r A) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun z => z * K.collinearDensity μ (r K) A z := by
  have h := rnDeriv_withDensity_left_of_haveLebesgueDecomposition
    (μ := K.fractionMeasure μ (r K) A) (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (w := ENNReal.ofReal) (by fun_prop)
  rw [← K.fractionMeasure_gluonAmplitude r A μ hr hA] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with z hz hmem
  rw [K.collinearDensity_of_mem _ _ _ hmem, K.collinearDensity_of_mem _ _ _ hmem, hz,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hmem.1.le]
  ring

/-- For a field-strength frequency spectrum that decomposes relative to full Lebesgue measure on
`ℝ`, the gluon density is `z ^ 2` times the Radon–Nikodym derivative at `1 / z` converted with
`ENNReal.toReal`, which sends infinity to zero. This holds Lebesgue-almost everywhere on `(0, 1]`
when the frequency and field-strength state weights are almost everywhere measurable.
One factor `z` is the collinear quark prefactor,
and the other is `1 / k⁺`. -/
theorem collinearDensity_gluonAmplitude_ae_eq_sq_mul
    (hr : AEMeasurable (fun x => K.frequency (r K x)) μ) (hA : AEMeasurable (K.stateWeight A) μ)
    [(K.spectralMeasure μ (r K) A).HaveLebesgueDecomposition volume] :
    K.collinearDensity μ (r K) (gluonAmplitude r A) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun z => z ^ 2 * ((K.spectralMeasure μ (r K) A).rnDeriv volume z⁻¹).toReal := by
  have : (K.fractionMeasure μ (r K) A).HaveLebesgueDecomposition
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [K.fractionMeasure_def]
    exact haveLebesgueDecomposition_map_inv_restrict measurableSet_Ioc
  filter_upwards [K.collinearDensity_gluonAmplitude_ae_eq r A μ hr hA,
    K.collinearDensity_ae_eq_mul μ (r K) A] with z h₁ h₂
  rw [h₁, h₂]
  ring

/-- The gluon fragmentation function does not depend on the orthonormal transverse frame in which
the polarisations of the gluon are summed, if the field strength at the origin is alternating on
almost every final state. -/
theorem collinearDensity_gluonField_eq_of_frame {H C : Type*} [AddCommGroup H] [Module ℂ H]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    {F : FragCorrelator Hadron Flavor → Lorentz.Vector →
      H →ₗ[ℂ] Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] C} {u : X → H}
    {e e' : FragCorrelator Hadron Flavor → Fin 2 → Lorentz.Vector}
    (he : ∀ i, ⟪e K i, K.lightConeDirection⟫ₘ = 0)
    (hee : ∀ i j, ⟪e K i, e K j⟫ₘ = if i = j then -1 else 0)
    (he' : ∀ i, ⟪e' K i, K.lightConeDirection⟫ₘ = 0)
    (hee' : ∀ i j, ⟪e' K i, e' K j⟫ₘ = if i = j then -1 else 0)
    (hF : ∀ᵐ x ∂μ, (F K 0 (u x)).IsAlt) :
    K.collinearDensity μ (r K) (gluonAmplitude r (amplitudeOfField (gluonField F e) u)) =
      K.collinearDensity μ (r K)
        (gluonAmplitude r (amplitudeOfField (gluonField F e') u)) := by
  refine K.collinearDensity_congr_stateWeight μ (r K) ?_
  filter_upwards [hF] with x hx
  rw [← ENNReal.coe_inj, coe_stateWeight_gluonAmplitude, coe_stateWeight_gluonAmplitude,
    stateWeight_gluonField_eq_of_frame he hee he' hee' hx]

end FragCorrelator

variable {r A}

/-- **Without the factor `1 / k⁺` the first moment counts hadrons.** Let the hadron sum be complete
for the gluon operator, and let the fraction spectrum of the field strength for the hadron species
`h` be σ-finite and absolutely continuous on `(0, 1]`. If the factor `1 / k⁺` is left out, the first
moment of the density is the integral over `ν` of the number of hadrons of species `h` in the
complete final states, the mean multiplicity if `ν` is a probability measure, and not their share of
the momentum. Both sides may be infinite. -/
theorem IsHadronComplete.setLIntegral_ofReal_mul_collinearDensity_of_gluonAmplitude
    [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq Hadron] {i : Flavor} {Q2 : ℝ}
    {K : Hadron → FragCorrelator Hadron Flavor} {μ : Hadron → Measure X} {ν : Measure Y}
    {S : Y → Multiset (Hadron × Lorentz.Vector)} {n : Lorentz.Vector}
    (hK : IsHadronComplete i Q2 K μ (fun h => r (K h)) (gluonAmplitude r A) ν S n) {h : Hadron}
    (hA : AEMeasurable ((K h).stateWeight A) (μ h))
    [SigmaFinite ((K h).fractionMeasure (μ h) (r (K h)) A)]
    (hac : (K h).fractionMeasure (μ h) (r (K h)) A ≪ volume.restrict (Ioc (0 : ℝ) 1)) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * (K h).collinearDensity (μ h) (r (K h)) A z) =
      ∫⁻ y, ((S y).countP fun p => p.1 = h : ℕ) ∂ν := by
  have hr := hK.aemeasurable_frequency h
  have heq := (K h).fractionMeasure_gluonAmplitude r A (μ h) hr hA
  have : SigmaFinite ((K h).fractionMeasure (μ h) (r (K h)) (gluonAmplitude r A)) := by
    rw [heq]
    exact SigmaFinite.withDensity_ofReal fun z => z
  rw [← hK.setLIntegral_collinearDensity
    (heq ▸ (withDensity_absolutelyContinuous _ _).trans hac)]
  refine lintegral_congr_ae ?_
  filter_upwards [(K h).collinearDensity_gluonAmplitude_ae_eq r A (μ h) hr hA] with z hz
  rw [hz]

end Amplitude

/-! ### The vector of fragmentation functions of all parton species -/

section Vector

open Parton (Species)

variable {Quark : Type} {Vq Vg : Type*} [NormedAddCommGroup Vq] [NormedAddCommGroup Vg]
  [NormedSpace ℝ Vg]

section Amplitude

variable (r : FragCorrelator Hadron (Species Quark) → X → Lorentz.Vector)
  (Aq : FragCorrelator Hadron (Species Quark) → ℝ → X → Vq)
  (Ag : FragCorrelator Hadron (Species Quark) → ℝ → X → Vg)

/-- The amplitude of a correlator for any parton species: the amplitude `Aq` of the quark field for
a quark or an antiquark, and that of the gluon operator with the field strength `Ag` for the gluon.
The two are orthogonal components of one amplitude space. -/
def partonAmplitude (K : FragCorrelator Hadron (Species Quark)) (s : ℝ) (x : X) :
    WithLp 2 (Vq × Vg) :=
  match K.flavor with
  | .gluon => WithLp.toLp 2 (0, gluonAmplitude r Ag K s x)
  | .quark _ | .antiquark _ => WithLp.toLp 2 (Aq K s x, 0)

variable {K : FragCorrelator Hadron (Species Quark)}

@[simp]
theorem partonAmplitude_of_flavor_eq_gluon (hK : K.flavor = .gluon) (s : ℝ) (x : X) :
    partonAmplitude r Aq Ag K s x = WithLp.toLp 2 (0, gluonAmplitude r Ag K s x) := by
  rw [partonAmplitude, hK]

@[simp]
theorem partonAmplitude_of_flavor_ne_gluon (hK : K.flavor ≠ .gluon) (s : ℝ) (x : X) :
    partonAmplitude r Aq Ag K s x = WithLp.toLp 2 (Aq K s x, 0) := by
  rw [partonAmplitude]
  split <;> simp_all

/-- In a gluon correlator the final states have the weights of the gluon operator. -/
@[simp]
theorem stateWeight_partonAmplitude_of_flavor_eq_gluon (hK : K.flavor = .gluon) :
    K.stateWeight (partonAmplitude r Aq Ag) = K.stateWeight (gluonAmplitude r Ag) := by
  ext x
  simp [hK]

/-- In a quark or antiquark correlator the final states have the weights of the quark field. -/
@[simp]
theorem stateWeight_partonAmplitude_of_flavor_ne_gluon (hK : K.flavor ≠ .gluon) :
    K.stateWeight (partonAmplitude r Aq Ag) = K.stateWeight Aq := by
  ext x
  simp [hK]

end Amplitude

variable {H : Type} [MeasurableSpace X]
  (C : H → Species Quark → ℝ → FragCorrelator H (Species Quark))
  (m : H → Species Quark → ℝ → Measure X)
  (r : FragCorrelator H (Species Quark) → X → Lorentz.Vector)
  (Aq : FragCorrelator H (Species Quark) → ℝ → X → Vq)
  (Ag : FragCorrelator H (Species Quark) → ℝ → X → Vg)

/-- The collinear fragmentation functions `D_h^i(z, Q²)` of all parton species `i`, the gluon
included, as one family. The component `i` is the density of the correlator `C h i Q²`, with the
amplitude selected by the flavour label of this correlator (`partonAmplitude`). It is the
fragmentation function of the species `i` when `(C h i Q²).flavor = i`, which completeness of the
hadron sum ensures (`IsHadronComplete.flavor_eq`). -/
def fragmentationVector : Frag H (Species Quark) := fun h i z Q2 =>
  (C h i Q2).collinearDensity (m h i Q2) (r (C h i Q2)) (partonAmplitude r Aq Ag) z

theorem fragmentationVector_def : fragmentationVector C m r Aq Ag = fun h i z Q2 =>
    (C h i Q2).collinearDensity (m h i Q2) (r (C h i Q2)) (partonAmplitude r Aq Ag) z := (rfl)

/-- The gluon component is the collinear density of the gluon operator, if its correlator has the
gluon label. -/
@[simp]
theorem fragmentationVector_gluon {h : H} {Q2 : ℝ} (hC : (C h .gluon Q2).flavor = .gluon)
    (z : ℝ) :
    fragmentationVector C m r Aq Ag h .gluon z Q2 =
      (C h .gluon Q2).collinearDensity (m h .gluon Q2) (r (C h .gluon Q2))
        (gluonAmplitude r Ag) z :=
  congrFun ((C h .gluon Q2).collinearDensity_congr_stateWeight _ _
    (.of_eq (stateWeight_partonAmplitude_of_flavor_eq_gluon r Aq Ag hC))) z

/-- A component whose correlator has a quark or antiquark label is the collinear density of the
quark field. -/
@[simp]
theorem fragmentationVector_of_flavor_ne_gluon {h : H} {i : Species Quark} {Q2 : ℝ}
    (hC : (C h i Q2).flavor ≠ .gluon) (z : ℝ) :
    fragmentationVector C m r Aq Ag h i z Q2 =
      (C h i Q2).collinearDensity (m h i Q2) (r (C h i Q2)) Aq z :=
  congrFun ((C h i Q2).collinearDensity_congr_stateWeight _ _
    (.of_eq (stateWeight_partonAmplitude_of_flavor_ne_gluon r Aq Ag hC))) z

/-- The fragmentation functions of all parton species are supported on the unit interval and
non-negative. -/
theorem assumptions_fragmentationVector : Assumptions (fragmentationVector C m r Aq Ag) :=
  FragCorrelator.assumptions_collinearDensity C m (fun h i Q2 => r (C h i Q2))
    (partonAmplitude r Aq Ag)

variable {C m r Aq Ag}

/-- **The gluon enters the momentum sum rule with unit weight.** Suppose that at every scale the
hadron sum is complete for the quark field of every quark and antiquark and for the gluon operator,
that the complete final states of each species have total probability one and carry the nonzero
light-cone momentum of the parton, and that the fraction spectra are absolutely continuous on `(0,
1]`. Then the momentum fractions of the hadrons produced by any parton species, the gluon included,
add up to one. -/
theorem momentumSumRule_fragmentationVector [MeasurableSpace Y] [Fintype H] [DecidableEq H]
    {ν : Species Quark → ℝ → Measure Y} [∀ i Q2, IsProbabilityMeasure (ν i Q2)]
    {S : Species Quark → ℝ → Y → Multiset (H × Lorentz.Vector)}
    {k n : Species Quark → ℝ → Lorentz.Vector}
    (hq : ∀ i Q2, i ≠ .gluon → IsHadronComplete i Q2 (fun h => C h i Q2) (fun h => m h i Q2)
      (fun h => r (C h i Q2)) Aq (ν i Q2) (S i Q2) (n i Q2))
    (hg : ∀ Q2, IsHadronComplete .gluon Q2 (fun h => C h .gluon Q2) (fun h => m h .gluon Q2)
      (fun h => r (C h .gluon Q2)) (gluonAmplitude r Ag) (ν .gluon Q2) (S .gluon Q2) (n .gluon Q2))
    (hacq : ∀ h i Q2, i ≠ .gluon →
      (C h i Q2).fractionMeasure (m h i Q2) (r (C h i Q2)) Aq ≪ volume.restrict (Ioc (0 : ℝ) 1))
    (hacg : ∀ h Q2, (C h .gluon Q2).fractionMeasure (m h .gluon Q2) (r (C h .gluon Q2))
      (gluonAmplitude r Ag) ≪ volume.restrict (Ioc (0 : ℝ) 1))
    (hk : ∀ i Q2, ⟪k i Q2, n i Q2⟫ₘ ≠ 0)
    (hS : ∀ i Q2, ∀ᵐ y ∂ν i Q2, ⟪((S i Q2 y).map Prod.snd).sum, n i Q2⟫ₘ = ⟪k i Q2, n i Q2⟫ₘ) :
    MomentumSumRule (fragmentationVector C m r Aq Ag) := by
  have hwg (h : H) (Q2 : ℝ) := stateWeight_partonAmplitude_of_flavor_eq_gluon r Aq Ag
    ((hg Q2).flavor_eq h)
  have hwq (h : H) (i : Species Quark) (Q2 : ℝ) (hi : i ≠ .gluon) :=
    stateWeight_partonAmplitude_of_flavor_ne_gluon r Aq Ag
      (((hq i Q2 hi).flavor_eq h).trans_ne hi)
  refine momentumSumRule_collinearDensity (p := fun h i Q2 => r (C h i Q2)) (fun i Q2 => ?_)
    (fun h i Q2 => ?_) hk hS
  · by_cases hi : i = .gluon
    · subst hi
      exact (hg Q2).congr_stateWeight fun h => .of_eq (hwg h Q2).symm
    · exact (hq i Q2 hi).congr_stateWeight fun h => .of_eq (hwq h i Q2 hi).symm
  · by_cases hi : i = .gluon
    · subst hi
      exact (C h .gluon Q2).fractionMeasure_congr_stateWeight _ _ (.of_eq (hwg h Q2)) ▸ hacg h Q2
    · exact (C h i Q2).fractionMeasure_congr_stateWeight _ _ (.of_eq (hwq h i Q2 hi)) ▸
        hacq h i Q2 hi

end Vector

end EpsilonEridani.Particles.Fragmentation

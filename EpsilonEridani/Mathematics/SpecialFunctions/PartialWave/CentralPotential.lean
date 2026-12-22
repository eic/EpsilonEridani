/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.PartialWave.Basic
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Central multiplication in partial waves

An essentially bounded potential on the positive half-line induces a multiplication
operator on the full wave-function space by evaluating the potential at the radius.
The partial-wave transform intertwines this operator with multiplication by the
same radial potential in every angular channel. In particular, central multiplication
preserves the fixed orbital angular momentum subspaces of three-dimensional space.

The construction uses TauCeti's `MeasureTheory.Lp.multiplicationOperator` and applies
to real or complex wave functions and arbitrary angular Hilbert bases.

## References

* R. G. Newton, *Scattering Theory of Waves and Particles*, 2nd ed., Chapter 11.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped ENNReal InnerProductSpace

namespace EpsilonEridani

local notation "R" => Set.Ioi (0 : ℝ)
local notation "dr" => (volume.comap ((↑) : R → ℝ))

section AngularBasis

variable {E 𝕜 ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜]
  (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "radialPower" => (Module.finrank ℝ E - 1)
local notation "P" => μ.toSphere.prod (Measure.volumeIoiPow radialPower)

/-- The symbol on ambient space of a bounded central potential, with the radial
profile given as an essentially bounded function on the positive half-line. -/
noncomputable def radialSymbol : Lp 𝕜 ∞ dr →L[𝕜] Lp 𝕜 ∞ μ :=
  (polarLpEquiv 𝕜 μ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (compQuasiMeasurePreservingTop 𝕜
      (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower))

/-- Central symbols have essential supremum bounded by that of their radial profiles. -/
theorem norm_radialSymbol_le (a : Lp 𝕜 ∞ dr) :
    ‖radialSymbol μ a‖ ≤ ‖a‖ := by
  simpa [radialSymbol] using
    norm_compQuasiMeasurePreservingTop_le (𝕜 := 𝕜)
      (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower) a

/-- In polar coordinates the central symbol is the radial profile, independent of direction. -/
theorem coeFn_polarLpEquiv_radialSymbol (a : Lp 𝕜 ∞ dr) :
    polarLpEquiv 𝕜 μ (radialSymbol μ a) =ᵐ[P]
      fun q : Metric.sphere (0 : E) 1 × R ↦ a q.2 := by
  simpa [radialSymbol, Function.comp_def] using
    coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜)
      (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower) a

/-- Away from the origin, the central symbol is evaluated at the positive radius. -/
theorem coeFn_radialSymbol (a : Lp 𝕜 ∞ dr) :
    ∀ᵐ x ∂μ, ∀ hx : x ≠ 0, radialSymbol μ a x = a ⟨‖x‖, norm_pos_iff.mpr hx⟩ := by
  have h := coeFn_polarLpEquiv_symm_of_ae_eq 𝕜 μ
    (polarLpEquiv 𝕜 μ (radialSymbol μ a)) (coeFn_polarLpEquiv_radialSymbol μ a)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  filter_upwards [h] with x hx hx'
  exact (hx (Set.mem_compl_singleton_iff.mpr hx')).trans
    (congrArg a (Subtype.ext (homeomorphUnitSphereProd_apply_snd_coe E _)))

/-- Lifting a radial symbol preserves conjugation. -/
@[simp]
theorem radialSymbol_star (a : Lp 𝕜 ∞ dr) :
    radialSymbol μ (star a) = star (radialSymbol μ a) := by
  apply (polarLpEquiv 𝕜 μ).injective
  apply Lp.ext
  filter_upwards [coeFn_polarLpEquiv_radialSymbol μ (star a),
    coeFn_polarLpEquiv 𝕜 μ (star (radialSymbol μ a)),
    coeFn_polarLpEquiv_radialSymbol μ a, coeFn_polarLpEquiv 𝕜 μ (radialSymbol μ a),
    μ.ae_toSphere_prod_volumeIoiPow_of_ae (Lp.coeFn_star (radialSymbol μ a)),
    (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower).ae_eq_comp (Lp.coeFn_star a)]
    with q ha hs hb hc hd he
  simpa only [Function.comp_apply, Pi.star_apply, ha, hs, hd, ← hc, hb] using he

variable (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ.toSphere))

/-- Multiplication by a central symbol on a single partial wave acts only on its
weighted radial amplitude. -/
@[simp]
theorem multiplicationOperator_radialSymbol_partialWaveEmbedding (a : Lp 𝕜 ∞ dr)
    (i : ι) (u : Lp 𝕜 2 dr) :
    multiplicationOperator (radialSymbol μ a) (partialWaveEmbedding μ b i u) =
      partialWaveEmbedding μ b i (multiplicationOperator a u) := by
  apply (polarLpEquiv 𝕜 μ).injective
  apply Lp.ext
  rw [polarLpEquiv_partialWaveEmbedding]
  have hprod (v : Lp 𝕜 2 dr) :
      prodMul (b i) ((volumeIoiPowL2Equiv 𝕜 radialPower).symm v) =ᵐ[P]
        fun q : Metric.sphere (0 : E) 1 × R ↦
          b i q.1 * ((√(q.2.val ^ radialPower))⁻¹ • v q.2) := by
    filter_upwards [coeFn_prodMul (b i) ((volumeIoiPowL2Equiv 𝕜 radialPower).symm v),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp
        (coeFn_volumeIoiPowL2Equiv_symm 𝕜 radialPower v)] with q hq hv
    exact hq.trans (congrArg (b i q.1 * ·) hv)
  have hemb := coeFn_polarLpEquiv 𝕜 μ (partialWaveEmbedding μ b i u)
  rw [polarLpEquiv_partialWaveEmbedding] at hemb
  have hrad := coeFn_polarLpEquiv 𝕜 μ (radialSymbol μ a)
  filter_upwards [coeFn_polarLpEquiv 𝕜 μ
      (multiplicationOperator (radialSymbol μ a) (partialWaveEmbedding μ b i u)),
    μ.ae_toSphere_prod_volumeIoiPow_of_ae
      (multiplicationOperator_ae (radialSymbol μ a) (partialWaveEmbedding μ b i u)),
    hrad, coeFn_polarLpEquiv_radialSymbol μ a, hemb, hprod u,
    hprod (multiplicationOperator a u),
    (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower).ae_eq_comp
      (multiplicationOperator_ae a u)]
    with q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [Function.comp_apply] at h₈
  simp only [h₁, h₂, ← h₃, h₄, ← h₅, h₆, h₇, h₈, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  ring

/-- The partial-wave transform of a wave function multiplied by a bounded central potential
is obtained by multiplying each radial coefficient by that potential. -/
@[simp]
theorem partialWaveTransform_multiplicationOperator_radialSymbol (a : Lp 𝕜 ∞ dr)
    (f : Lp 𝕜 2 μ) (i : ι) :
    partialWaveTransform μ b (multiplicationOperator (radialSymbol μ a) f) i =
      multiplicationOperator a (partialWaveTransform μ b f i) := by
  apply ext_inner_left 𝕜
  intro g
  rw [inner_partialWaveTransform_apply, ← star_star (radialSymbol μ a),
    ← inner_multiplicationOperator_left, ← radialSymbol_star,
    multiplicationOperator_radialSymbol_partialWaveEmbedding,
    ← inner_partialWaveTransform_apply, inner_multiplicationOperator_left, star_star]

/-- As an operator identity, the partial-wave transform intertwines central multiplication
with the componentwise multiplication operator on the Hilbert sum of radial amplitudes. -/
theorem partialWaveTransform_comp_multiplicationOperator_radialSymbol (a : Lp 𝕜 ∞ dr) :
    (partialWaveTransform μ b).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (multiplicationOperator (radialSymbol μ a)) =
      (lp.mapCLM 2 (fun _ : ι ↦ multiplicationOperator (E := 𝕜) (p := 2) a)
        (norm_nonneg a) (fun _ ↦ norm_multiplicationOperator_le a)).comp
          (partialWaveTransform μ b).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext1 f
  apply lp.ext
  funext i
  simp [lp.coe_mapCLM_apply]

end AngularBasis

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Every orbital angular momentum subspace is invariant under bounded central multiplication. -/
theorem multiplicationOperator_radialSymbol_mem_partialWaveSubmodule
    (a : Lp ℝ ∞ dr) {f : Lp ℝ 2 μ} {l : ℕ} (hf : f ∈ partialWaveSubmodule μ l) :
    multiplicationOperator (radialSymbol μ a) f ∈ partialWaveSubmodule μ l := by
  rw [mem_partialWaveSubmodule_iff_partialWaveTransform] at hf ⊢
  intro i hi
  rw [partialWaveTransform_multiplicationOperator_radialSymbol, hf i hi, map_zero]

end EpsilonEridani

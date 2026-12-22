/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.PartialWave.Basic
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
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
  have hemb := (coeFn_polarLpEquiv 𝕜 μ (partialWaveEmbedding μ b i u)).symm.trans
    (coeFn_polarLpEquiv_partialWaveEmbedding_hilbertBasis μ b i u)
  filter_upwards [coeFn_polarLpEquiv 𝕜 μ
      (multiplicationOperator (radialSymbol μ a) (partialWaveEmbedding μ b i u)),
    μ.ae_toSphere_prod_volumeIoiPow_of_ae
      (multiplicationOperator_ae (radialSymbol μ a) (partialWaveEmbedding μ b i u)),
    coeFn_radialSymbol_apply_smul μ a, hemb,
    coeFn_polarLpEquiv_partialWaveEmbedding_hilbertBasis μ b i (multiplicationOperator a u),
    (quasiMeasurePreserving_snd_volumeIoiPow μ.toSphere radialPower).ae_eq_comp
      (multiplicationOperator_ae a u)] with q hmul hamb hrad he hprod hu
  simp only [Function.comp_apply] at hu
  rw [hmul, hamb, hrad, he, hprod, hu]
  simp only [smul_eq_mul, RCLike.real_smul_eq_coe_mul]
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
  calc
    _ = ⟪partialWaveEmbedding μ b i g, multiplicationOperator (radialSymbol μ a) f⟫_𝕜 :=
      inner_partialWaveTransform_apply μ b i _ g
    _ = ⟪multiplicationOperator (radialSymbol μ (star a)) (partialWaveEmbedding μ b i g), f⟫_𝕜 := by
      -- The adjoint of central multiplication has the conjugated radial symbol.
      rw [inner_multiplicationOperator_left, radialSymbol_star, star_star]
    _ = ⟪partialWaveEmbedding μ b i (multiplicationOperator (star a) g), f⟫_𝕜 := by
      rw [multiplicationOperator_radialSymbol_partialWaveEmbedding]
    _ = ⟪multiplicationOperator (star a) g, partialWaveTransform μ b f i⟫_𝕜 :=
      (inner_partialWaveTransform_apply μ b i f _).symm
    _ = _ := by rw [inner_multiplicationOperator_left, star_star]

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

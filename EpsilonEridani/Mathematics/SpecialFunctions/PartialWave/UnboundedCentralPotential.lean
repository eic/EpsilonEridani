/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.PartialWave.CentralPotential
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Basic

/-!
# Unbounded central multiplication in partial waves

A central potential can be singular at the origin or grow without bound at infinity.
Its maximal multiplication operator acts on the wave functions for which the product
with the potential is square-integrable. The partial-wave transform identifies its graph
with componentwise multiplication on the weighted radial amplitudes. The maximal domain
requires both square-integrability of each multiplied radial amplitude and square-summability
of the family of resulting amplitudes.

The graph identity follows from bounded central multiplication by dividing both sides of the
multiplication equation by `1 + ‖a(r)‖`.

## References

* R. G. Newton, *Scattering Theory of Waves and Particles*, 2nd ed., Chapter 11.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped ENNReal

namespace EpsilonEridani

local notation "R" => Set.Ioi (0 : ℝ)
local notation "dr" => (volume.comap ((↑) : R → ℝ))

section AngularBasis

variable {E 𝕜 ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ.toSphere))

/-- The maximal central multiplication graph is carried by the partial-wave transform to
componentwise maximal radial multiplication. Both wave functions and their images are in
`L²`; the potential need only be almost everywhere strongly measurable on positive radii. -/
theorem mem_graph_maximalMultiplication_radial_iff (a : ℝ → 𝕜)
    (ha : AEStronglyMeasurable (fun r : R ↦ a r) dr) (f g : Lp 𝕜 2 μ) :
    (f, g) ∈ (maximalMultiplication (E := 𝕜) 2 μ (fun x ↦ a ‖x‖)).graph ↔
      ∀ i, (partialWaveTransform μ b f i, partialWaveTransform μ b g i) ∈
        (maximalMultiplication (E := 𝕜) 2 dr (fun r : R ↦ a r)).graph := by
  -- Rescale the multiplication equation so that both coefficients are bounded by one.
  let d : ℝ → 𝕜 := fun r ↦ ((1 + ‖a r‖ : ℝ) : 𝕜)⁻¹
  have hd : MemLp (fun r : R ↦ d r) ∞ dr := by
    refine memLp_top_inv_of_ae_le_norm (ε := 1) ?_ zero_lt_one ?_
    · exact RCLike.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add ha.norm)
    · exact ae_of_all _ fun r ↦ by
        rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        exact le_add_of_nonneg_right (norm_nonneg _)
  have hc : MemLp (fun r : R ↦ d r * a r) ∞ dr := by
    apply memLp_top_of_bound (hd.aestronglyMeasurable.fun_mul ha) 1
    exact ae_of_all _ fun r ↦ by
      simp only [d, norm_mul, norm_inv, RCLike.norm_ofReal]
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 + ‖a r.val‖), ← div_eq_inv_mul,
        div_le_iff₀ (by positivity), one_mul]
      exact le_add_of_nonneg_left zero_le_one
  let u := hd.toLp _
  let v := hc.toLp _
  have hclear (r : ℝ) (x y : 𝕜) : y = a r • x ↔ d r * y = (d r * a r) * x := by
    have hne : d r ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr (by positivity))
    rw [smul_eq_mul, mul_assoc, mul_right_inj' hne]
  have hrad (x y : Lp 𝕜 2 dr) :
      (x, y) ∈ (maximalMultiplication (E := 𝕜) 2 dr (fun r : R ↦ a r)).graph ↔
        multiplicationOperator u y = multiplicationOperator v x := by
    rw [mem_graph_maximalMultiplication_iff, Lp.ext_iff]
    apply eventually_congr
    filter_upwards [multiplicationOperator_ae u y, multiplicationOperator_ae v x,
      hd.coeFn_toLp, hc.coeFn_toLp] with r hy hx hu hv
    rw [hy, hx, hu, hv, smul_eq_mul, smul_eq_mul]
    exact hclear r _ _
  have hamb :
      (f, g) ∈ (maximalMultiplication (E := 𝕜) 2 μ (fun x ↦ a ‖x‖)).graph ↔
        multiplicationOperator (radialSymbol μ u) g =
          multiplicationOperator (radialSymbol μ v) f := by
    rw [mem_graph_maximalMultiplication_iff, Lp.ext_iff]
    apply eventually_congr
    filter_upwards [multiplicationOperator_ae (radialSymbol μ u) g,
      multiplicationOperator_ae (radialSymbol μ v) f,
      coeFn_radialSymbol_of_ae_eq μ u (f := d) hd.coeFn_toLp,
      coeFn_radialSymbol_of_ae_eq μ v (f := fun r ↦ d r * a r) hc.coeFn_toLp] with x hg hf hu hv
    rw [hg, hf, hu, hv, smul_eq_mul, smul_eq_mul]
    exact hclear ‖x‖ _ _
  -- The bounded intertwining theorem now transports the rescaled equation in both directions.
  rw [hamb]
  simp_rw [hrad, ← partialWaveTransform_multiplicationOperator_radialSymbol]
  exact ⟨fun h i ↦ congrArg (fun z : Lp 𝕜 2 μ ↦ partialWaveTransform μ b z i) h,
    fun h ↦ (partialWaveTransform μ b).injective (lp.ext (funext h))⟩

/-- A wave function is in the maximal domain of a central potential exactly when every
multiplied radial amplitude is square-integrable and the resulting family is square-summable. -/
theorem mem_domain_maximalMultiplication_radial_iff (a : ℝ → 𝕜)
    (ha : AEStronglyMeasurable (fun r : R ↦ a r) dr) (f : Lp 𝕜 2 μ) :
    f ∈ (maximalMultiplication (E := 𝕜) 2 μ (fun x ↦ a ‖x‖)).domain ↔
      ∃ h : ∀ i, MemLp (fun r : R ↦ a r • partialWaveTransform μ b f i r) 2 dr,
        Memℓp (fun i ↦ (h i).toLp _) 2 := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g, hg⟩
    have heq (i : ι) := mem_graph_maximalMultiplication_iff.1
      ((mem_graph_maximalMultiplication_radial_iff μ b a ha f g).1 hg i)
    let h (i : ι) := (Lp.memLp (partialWaveTransform μ b g i)).ae_eq (heq i)
    refine ⟨h, ?_⟩
    have hfamily : (fun i ↦ (h i).toLp _) = ⇑(partialWaveTransform μ b g) :=
      funext fun i ↦ Lp.ext ((h i).coeFn_toLp.trans (heq i).symm)
    rw [hfamily]
    exact lp.memℓp _
  · rintro ⟨h, hs⟩
    let v : lp (fun _ : ι ↦ Lp 𝕜 2 dr) 2 := ⟨_, hs⟩
    refine ⟨(partialWaveTransform μ b).symm v,
      (mem_graph_maximalMultiplication_radial_iff μ b a ha _ _).2 fun i ↦ ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply, mem_graph_maximalMultiplication_iff]
    exact (h i).coeFn_toLp

/-- The radial amplitudes of the image of a wave function in the maximal domain are obtained
by multiplying its original amplitudes by the radial potential, almost everywhere. -/
theorem coeFn_partialWaveTransform_maximalMultiplication_radial (a : ℝ → 𝕜)
    (ha : AEStronglyMeasurable (fun r : R ↦ a r) dr)
    (f : (maximalMultiplication (E := 𝕜) 2 μ (fun x ↦ a ‖x‖)).domain) (i : ι) :
    partialWaveTransform μ b (maximalMultiplication 2 μ (fun x ↦ a ‖x‖) f) i =ᵐ[dr]
      fun r : R ↦ a r • partialWaveTransform μ b (f : Lp 𝕜 2 μ) i r :=
  mem_graph_maximalMultiplication_iff.1
    ((mem_graph_maximalMultiplication_radial_iff μ b a ha _ _).1
      (LinearPMap.mem_graph _ f) i)

/-- A single angular mode and its image satisfy the central multiplication equation exactly
when their weighted radial amplitudes satisfy the radial multiplication equation. -/
theorem mem_graph_maximalMultiplication_radial_partialWaveEmbedding_iff (a : ℝ → 𝕜)
    (ha : AEStronglyMeasurable (fun r : R ↦ a r) dr) (i : ι) (u v : Lp 𝕜 2 dr) :
    (partialWaveEmbedding μ b i u, partialWaveEmbedding μ b i v) ∈
      (maximalMultiplication (E := 𝕜) 2 μ (fun x ↦ a ‖x‖)).graph ↔
        (u, v) ∈ (maximalMultiplication (E := 𝕜) 2 dr (fun r : R ↦ a r)).graph := by
  classical
  rw [mem_graph_maximalMultiplication_radial_iff μ b a ha]
  simp only [partialWaveTransform_partialWaveEmbedding]
  constructor
  · intro h
    simpa only [lp.single_apply_self] using h i
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa only [lp.single_apply_self] using h
    · rw [lp.single_apply_ne 2 _ _ hj, lp.single_apply_ne 2 _ _ hj]
      exact Submodule.zero_mem _

/-- A single partial wave belongs to the maximal domain of a central potential if and only if
its radial amplitude belongs to the maximal domain of the radial potential. -/
theorem mem_domain_maximalMultiplication_radial_partialWaveEmbedding_iff (a : ℝ → 𝕜)
    (ha : AEStronglyMeasurable (fun r : R ↦ a r) dr) (i : ι) (u : Lp 𝕜 2 dr) :
    partialWaveEmbedding μ b i u ∈
      (maximalMultiplication (E := 𝕜) 2 μ (fun x ↦ a ‖x‖)).domain ↔
        u ∈ (maximalMultiplication (E := 𝕜) 2 dr (fun r : R ↦ a r)).domain := by
  classical
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨partialWaveTransform μ b g i, ?_⟩
    have h := (mem_graph_maximalMultiplication_radial_iff μ b a ha _ _).1 hg i
    simpa only [partialWaveTransform_partialWaveEmbedding, lp.single_apply_self] using h
  · rintro ⟨v, hv⟩
    exact ⟨partialWaveEmbedding μ b i v,
      (mem_graph_maximalMultiplication_radial_partialWaveEmbedding_iff μ b a ha i u v).2 hv⟩

end AngularBasis

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The maximal central multiplication operator preserves each orbital angular momentum
subspace on the intersection with its natural domain. -/
theorem maximalMultiplication_radial_mem_partialWaveSubmodule (a : ℝ → ℝ)
    (ha : AEStronglyMeasurable (fun r : R ↦ a r) dr)
    (f : (maximalMultiplication (E := ℝ) 2 μ (fun x ↦ a ‖x‖)).domain) {l : ℕ}
    (hf : (f : Lp ℝ 2 μ) ∈ partialWaveSubmodule μ l) :
    maximalMultiplication 2 μ (fun x ↦ a ‖x‖) f ∈ partialWaveSubmodule μ l := by
  rw [mem_partialWaveSubmodule_iff_partialWaveTransform] at hf ⊢
  intro i hi
  exact (maximalMultiplication (E := ℝ) 2 dr (fun r : R ↦ a r)).graph_fst_eq_zero_snd
    ((mem_graph_maximalMultiplication_radial_iff μ (sphericalHarmonicHilbertBasis μ) a ha _ _).1
      (LinearPMap.mem_graph _ f) i) (hf i hi)

end EpsilonEridani

/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Function.Lp.PolarCoordinates
public import EpsilonEridani.Mathematics.MeasureTheory.Function.Lp.Product
public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.HilbertBasis
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# The partial-wave expansion

Polar coordinates identify square-integrable functions on a finite-dimensional real normed
space with functions on the unit sphere times the positive half-line, with the angular measure
induced by ambient Haar measure and radial measure `r^(dim E - 1) dr`
(Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd`). The radial Hilbert
space itself uses `dr`, with the radial amplitude weighted by the square root of the radial
density via `TauCeti.weightL2Isometry`.
For each vector of an angular Hilbert basis, its product with the unweighted radial amplitude
embeds the radial Hilbert space isometrically into the full space. The embeddings
form a Hilbert sum: the angular basis is complete and the product of two Hilbert bases is a
Hilbert basis (`HilbertBasis.prod`). Consequently every square-integrable function has a
unique square-summable family of radial amplitudes and the partial-wave series converges in
`L²`. In three dimensions with real spherical harmonics, the radial amplitude is divided by
`r` in the wave function. The fixed-degree subspaces are characterized by finite sums or by
the support of the radial coefficients. They are closed and form an internal Hilbert sum.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Chapter IV, Section 2.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped InnerProductSpace

namespace EpsilonEridani

local notation "R" => Set.Ioi (0 : ℝ)
local notation "dr" => (volume.comap ((↑) : R → ℝ))

section AngularBasis

variable {E 𝕜 ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ.toSphere))

local notation "radialPower" => (Module.finrank ℝ E - 1)

/-- The embedding of a weighted radial amplitude into the partial wave indexed by an
angular Hilbert basis vector. -/
noncomputable def partialWaveEmbedding (i : ι) :
    Lp 𝕜 2 dr →ₗᵢ[𝕜] Lp 𝕜 2 μ :=
  (polarLpEquiv 𝕜 μ).symm.toLinearIsometry.comp <|
    (prodMulₗᵢ 𝕜 (b i) (b.orthonormal.norm_eq_one i)).comp
      (volumeIoiPowL2Equiv 𝕜 radialPower).symm.toLinearIsometry

/-- In polar coordinates a single partial wave is the product of the selected angular basis vector
and the unweighted radial amplitude. -/
@[simp]
theorem polarLpEquiv_partialWaveEmbedding (i : ι) (f : Lp 𝕜 2 dr) :
    polarLpEquiv 𝕜 μ (partialWaveEmbedding μ b i f) =
      prodMul (b i) ((volumeIoiPowL2Equiv 𝕜 radialPower).symm f) := by
  simp [partialWaveEmbedding]

/-- The polar representative of a partial wave is the angular basis vector times the radial
amplitude divided by the square root of the radial density. -/
theorem coeFn_polarLpEquiv_partialWaveEmbedding (i : ι) (f : Lp 𝕜 2 dr) :
    polarLpEquiv 𝕜 μ (partialWaveEmbedding μ b i f) =ᵐ[
      μ.toSphere.prod (Measure.volumeIoiPow radialPower)]
      fun q : Metric.sphere (0 : E) 1 × R ↦
        b i q.1 * ((√(q.2.val ^ radialPower))⁻¹ • f q.2) := by
  rw [polarLpEquiv_partialWaveEmbedding]
  filter_upwards [coeFn_prodMul (b i) ((volumeIoiPowL2Equiv 𝕜 radialPower).symm f),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (coeFn_volumeIoiPowL2Equiv_symm 𝕜 radialPower f)] with q hq hf
  exact hq.trans (congrArg (b i q.1 * ·) hf)

/-- Partial waves are orthogonal whenever their angular basis indices differ. -/
theorem orthogonalFamily_partialWaveEmbedding :
    OrthogonalFamily 𝕜 (fun _ : ι ↦ Lp 𝕜 2 dr)
      (partialWaveEmbedding μ b) := by
  intro i j hij f g
  rw [← (polarLpEquiv 𝕜 μ).inner_map_map, polarLpEquiv_partialWaveEmbedding,
    polarLpEquiv_partialWaveEmbedding, inner_prodMul,
    b.orthonormal.2 hij, zero_mul]

/-- The partial-wave subspaces together span a dense subspace of `L²` of the ambient space. -/
theorem topologicalClosure_iSup_range_partialWaveEmbedding :
    (⨆ i, LinearMap.range (partialWaveEmbedding μ b i).toLinearMap).topologicalClosure = ⊤ := by
  obtain ⟨_, c, _⟩ :=
    exists_hilbertBasis (𝕜 := 𝕜) (E := Lp 𝕜 2 (Measure.volumeIoiPow radialPower))
  let B := b.prod c
  let W := (⨆ i, LinearMap.range (partialWaveEmbedding μ b i).toLinearMap)
  have hle : Submodule.span 𝕜 (Set.range B) ≤
      W.map (polarLpEquiv 𝕜 μ).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨partialWaveEmbedding μ b i (volumeIoiPowL2Equiv 𝕜 radialPower (c j)),
      ?_, ?_⟩
    · exact (le_iSup (fun i ↦ LinearMap.range (partialWaveEmbedding μ b i).toLinearMap) i)
        ⟨volumeIoiPowL2Equiv 𝕜 radialPower (c j), rfl⟩
    · simp [B]
  have hdense :
      (W.map (polarLpEquiv 𝕜 μ).toLinearMap).topologicalClosure = ⊤ :=
    top_unique (B.dense_span ▸ Submodule.topologicalClosure_mono hle)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hdense ⊢
  exact (polarLpEquiv 𝕜 μ).toHomeomorph.isDenseEmbedding.dense_image.mp
    (by simpa [Submodule.map_coe] using hdense)

/-- The ambient `L²` is the Hilbert sum of the radial spaces embedded in all partial waves. -/
theorem isHilbertSum_partialWaveEmbedding :
    IsHilbertSum 𝕜 (fun _ : ι ↦ Lp 𝕜 2 dr)
      (partialWaveEmbedding μ b) :=
  IsHilbertSum.mk (orthogonalFamily_partialWaveEmbedding μ b)
    (topologicalClosure_iSup_range_partialWaveEmbedding μ b).ge

/-- The partial-wave transform gives the unique square-summable family of radial amplitudes
of a square-integrable wave function. -/
noncomputable def partialWaveTransform :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ Lp 𝕜 2 dr) 2 :=
  (isHilbertSum_partialWaveEmbedding μ b).linearIsometryEquiv

/-- The partial-wave series of a wave function converges to it in `L²`. -/
theorem hasSum_partialWaveEmbedding (f : Lp 𝕜 2 μ) :
    HasSum (fun i ↦ partialWaveEmbedding μ b i (partialWaveTransform μ b f i)) f := by
  simpa [partialWaveTransform] using
    (isHilbertSum_partialWaveEmbedding μ b).hasSum_linearIsometryEquiv_symm
      (partialWaveTransform μ b f)

/-- A wave function consisting of a single partial wave has exactly its specified radial
amplitude in that channel, and zero amplitude in all others. -/
@[simp]
theorem partialWaveTransform_partialWaveEmbedding [DecidableEq ι] (i : ι)
    (f : Lp 𝕜 2 dr) :
    partialWaveTransform μ b (partialWaveEmbedding μ b i f) = lp.single 2 i f := by
  apply (partialWaveTransform μ b).symm.injective
  simp [partialWaveTransform]

/-- The radial coefficient is characterized by pairing the wave function against an arbitrary
radial amplitude in the corresponding angular channel. -/
theorem inner_partialWaveTransform_apply (i : ι) (f : Lp 𝕜 2 μ)
    (g : Lp 𝕜 2 dr) :
    ⟪g, partialWaveTransform μ b f i⟫_𝕜 = ⟪partialWaveEmbedding μ b i g, f⟫_𝕜 := by
  classical
  rw [← lp.inner_single_left (𝕜 := 𝕜) i g (partialWaveTransform μ b f),
    ← partialWaveTransform_partialWaveEmbedding μ b, (partialWaveTransform μ b).inner_map_map]

end AngularBasis

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : V) 1
local notation "I" => (Σ l : ℕ, Fin (2 * l + 1))
local notation "radialPower" => (Module.finrank ℝ V - 1)

variable (μ : Measure V) [μ.IsAddHaarMeasure]

local notation "Y" => sphericalHarmonicHilbertBasis μ

/-- The polar representative of a single partial wave is `Yᵢ(ω) u(r) / r`. -/
theorem coeFn_polarLpEquiv_partialWaveEmbedding_sphericalHarmonic (i : I) (f : Lp ℝ 2 dr) :
    polarLpEquiv ℝ μ (partialWaveEmbedding μ Y i f) =ᵐ[
      μ.toSphere.prod (Measure.volumeIoiPow radialPower)]
      fun q : S × R ↦ sphericalHarmonic μ i q.1 * (f q.2 / q.2.val) := by
  filter_upwards [coeFn_polarLpEquiv_partialWaveEmbedding μ Y i f,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_sphericalHarmonicLp μ i)]
    with q hq hy
  have hweight : √(q.2.val ^ radialPower) = q.2.val := by
    norm_num [finrank_euclideanSpace_fin, Real.sqrt_sq q.2.property.le]
  simp only [Function.comp_apply] at hy
  rw [hweight, smul_eq_mul, ← div_eq_inv_mul, sphericalHarmonicHilbertBasis_apply, hy] at hq
  exact hq

/-- On three-space away from the origin, the single partial wave has representative
`Yᵢ(x / ‖x‖) u(‖x‖) / ‖x‖` almost everywhere. -/
theorem coeFn_partialWaveEmbedding (i : I) (f : Lp ℝ 2 dr) :
    ∀ᵐ x ∂μ, ∀ hx : x ≠ 0,
      partialWaveEmbedding μ Y i f x =
        sphericalHarmonic μ i ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr
          (NormedSpace.norm_normalize hx)⟩ *
          f ⟨‖x‖, norm_pos_iff.mpr hx⟩ / ‖x‖ := by
  have h := coeFn_polarLpEquiv_symm_of_ae_eq ℝ μ
    (polarLpEquiv ℝ μ (partialWaveEmbedding μ Y i f))
    (coeFn_polarLpEquiv_partialWaveEmbedding_sphericalHarmonic μ i f)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  filter_upwards [h] with x hx hx'
  have hx'' : x ∈ ({0}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hx'
  have hfst : (homeomorphUnitSphereProd V ⟨x, hx''⟩).1 =
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr
        (NormedSpace.norm_normalize hx')⟩ :=
    Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe V ⟨x, hx''⟩)
  have hsnd : (homeomorphUnitSphereProd V ⟨x, hx''⟩).2 = ⟨‖x‖, norm_pos_iff.mpr hx'⟩ :=
    Subtype.ext (homeomorphUnitSphereProd_apply_snd_coe V ⟨x, hx''⟩)
  simpa only [hfst, hsnd, mul_div_assoc] using hx hx''

/-- The partial-wave subspace of a fixed orbital angular momentum `l`, spanned by the radial
amplitudes times spherical harmonics of degree `l`. -/
noncomputable def partialWaveSubmodule (l : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  ⨆ m : Fin (2 * l + 1), LinearMap.range (partialWaveEmbedding μ Y ⟨l, m⟩).toLinearMap

/-- The individual partial wave belongs to its orbital angular momentum subspace. -/
theorem partialWaveEmbedding_mem_partialWaveSubmodule (l : ℕ) (m : Fin (2 * l + 1))
    (f : Lp ℝ 2 dr) :
    partialWaveEmbedding μ Y ⟨l, m⟩ f ∈ partialWaveSubmodule μ l :=
  (le_iSup (fun m ↦ LinearMap.range (partialWaveEmbedding μ Y ⟨l, m⟩).toLinearMap) m) ⟨f, rfl⟩

/-- A degree-`l` partial wave is a finite sum of its degree-`l` angular modes with arbitrary
radial amplitudes. -/
theorem mem_partialWaveSubmodule_iff {l : ℕ} {f : Lp ℝ 2 μ} :
    f ∈ partialWaveSubmodule μ l ↔
      ∃ u : Fin (2 * l + 1) → Lp ℝ 2 dr, (∑ m, partialWaveEmbedding μ Y ⟨l, m⟩ (u m)) = f := by
  constructor
  · intro hf
    obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
      (s := Finset.univ) (fun m : Fin (2 * l + 1) ↦
        LinearMap.range (partialWaveEmbedding μ Y ⟨l, m⟩).toLinearMap) f).mp
          (by simpa [partialWaveSubmodule] using hf)
    choose u hu using fun m ↦ (v m).property
    exact ⟨u, by simpa only [← hu, LinearIsometry.coe_toLinearMap] using hv⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun m _ ↦ partialWaveEmbedding_mem_partialWaveSubmodule μ l m (u m)

/-- Partial-wave subspaces of different orbital angular momentum are orthogonal. -/
theorem isOrtho_partialWaveSubmodule {l k : ℕ} (h : l ≠ k) :
    partialWaveSubmodule μ l ⟂ partialWaveSubmodule μ k := by
  unfold partialWaveSubmodule
  simp only [Submodule.isOrtho_iSup_left, Submodule.isOrtho_iSup_right]
  intro m n
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact orthogonalFamily_partialWaveEmbedding μ Y (fun he ↦ h (congrArg Sigma.fst he)) f g

/-- The partial-wave subspaces of all orbital angular momenta together span a dense subspace
of `L²` of three-space. -/
theorem topologicalClosure_iSup_partialWaveSubmodule :
    (⨆ l, partialWaveSubmodule μ l).topologicalClosure = ⊤ := by
  unfold partialWaveSubmodule
  rw [← iSup_sigma (f := fun i : I ↦ LinearMap.range (partialWaveEmbedding μ Y i).toLinearMap)]
  exact topologicalClosure_iSup_range_partialWaveEmbedding μ Y

/-- A function belongs to the degree-`l` partial-wave subspace exactly when its radial
coefficients vanish in all other degrees. -/
theorem mem_partialWaveSubmodule_iff_partialWaveTransform {l : ℕ} {f : Lp ℝ 2 μ} :
    f ∈ partialWaveSubmodule μ l ↔
      ∀ i : I, i.1 ≠ l → partialWaveTransform μ Y f i = 0 := by
  classical
  have hsum (u : Fin (2 * l + 1) → Lp ℝ 2 dr) (i : I) :
      partialWaveTransform μ Y (∑ m, partialWaveEmbedding μ Y ⟨l, m⟩ (u m)) i =
        ∑ m, lp.single 2 (E := fun _ : I ↦ Lp ℝ 2 dr) ⟨l, m⟩ (u m) i := by
    rw [map_sum]
    simp only [partialWaveTransform_partialWaveEmbedding]
    rw [FunLike.coe_sum, Finset.sum_apply]
  rw [mem_partialWaveSubmodule_iff]
  constructor
  · rintro ⟨u, rfl⟩ i hi
    rw [hsum]
    exact Finset.sum_eq_zero fun m _ ↦
      lp.single_apply_ne 2 _ _ (fun he ↦ hi (congrArg Sigma.fst he))
  · intro h
    refine ⟨fun m ↦ partialWaveTransform μ Y f ⟨l, m⟩, (partialWaveTransform μ Y).injective ?_⟩
    apply lp.ext
    funext i
    rw [hsum]
    obtain ⟨k, n⟩ := i
    by_cases hkl : k = l
    · subst k
      rw [Finset.sum_eq_single n]
      · exact lp.single_apply_self 2 _ _
      · intro m _ hmn
        exact lp.single_apply_ne 2 _ _ (fun he ↦ hmn (by simpa using he.symm))
      · simp
    · rw [h ⟨k, n⟩ hkl]
      exact Finset.sum_eq_zero fun m _ ↦
        lp.single_apply_ne 2 _ _ (fun he ↦ hkl (congrArg Sigma.fst he))

/-- Every fixed-degree partial-wave subspace is closed in the norm of `L²`. -/
theorem isClosed_partialWaveSubmodule (l : ℕ) :
    IsClosed (partialWaveSubmodule μ l : Set (Lp ℝ 2 μ)) := by
  have heq : (partialWaveSubmodule μ l : Set (Lp ℝ 2 μ)) =
      ⋂ (i : I) (_ : i.1 ≠ l), {f | partialWaveTransform μ Y f i = 0} := by
    ext f
    simp [mem_partialWaveSubmodule_iff_partialWaveTransform]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  exact (lp.evalCLM ℝ (fun _ : I ↦ Lp ℝ 2 dr) 2 i).continuous.comp
    (partialWaveTransform μ Y).continuous

instance (l : ℕ) : CompleteSpace (partialWaveSubmodule μ l) :=
  (isClosed_partialWaveSubmodule μ l).completeSpace_coe

/-- The partial-wave subspaces of fixed orbital angular momentum form an internal Hilbert sum
of the full three-dimensional `L²`. -/
theorem isHilbertSum_partialWaveSubmodule :
    IsHilbertSum ℝ (fun l ↦ partialWaveSubmodule μ l)
      (fun l ↦ (partialWaveSubmodule μ l).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal (partialWaveSubmodule μ)
    (orthogonalFamily_iff_pairwise.2 fun _ _ h ↦ isOrtho_partialWaveSubmodule μ h)
    (topologicalClosure_iSup_partialWaveSubmodule μ).ge

end EpsilonEridani

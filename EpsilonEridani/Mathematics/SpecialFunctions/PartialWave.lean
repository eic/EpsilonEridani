/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Function.Lp.PolarCoordinates
public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.HilbertBasis
public import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# The partial-wave expansion in three dimensions

Polar coordinates identify real square-integrable functions on three-space with functions on
`S² × (0, ∞)`, with the angular measure induced by ambient Haar measure and radial measure
`r² dr` (Mathlib's `Measure.measurePreserving_homeomorphUnitSphereProd`). The radial Hilbert
space itself uses `dr`, with the radial amplitude weighted by `r` via
`TauCeti.weightL2Isometry`.
For each spherical harmonic, the product of that harmonic with the radial amplitude divided by
`r` embeds the radial Hilbert space isometrically into the full space. The embeddings
form a Hilbert sum: the angular basis is complete and the product of two Hilbert bases is a
Hilbert basis (`HilbertBasis.prod`). Consequently every square-integrable function has a
unique square-summable family of radial amplitudes and the partial-wave series converges in
`L²`. The fixed-degree subspaces are characterized by finite sums or by the support of the
radial coefficients. They are closed and form an internal Hilbert sum.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Chapter IV, Section 2.
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped InnerProductSpace

namespace EpsilonEridani

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : V) 1
local notation "R" => Set.Ioi (0 : ℝ)
local notation "I" => (Σ l : ℕ, Fin (2 * l + 1))
local notation "radialPower" => (Module.finrank ℝ V - 1)
local notation "dr" => (volume.comap ((↑) : R → ℝ))

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The embedding of an `r`-weighted radial amplitude into the partial wave indexed by a
spherical harmonic. -/
noncomputable def partialWaveEmbedding (i : I) :
    Lp ℝ 2 dr →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (polarLpEquiv (𝕜 := ℝ) μ).symm.toLinearIsometry.comp <|
    ({ (prodMulL ℝ (sphericalHarmonicLp μ i)).toLinearMap with
        norm_map' := fun f ↦ by
          simp [(orthonormal_sphericalHarmonicLp μ).norm_eq_one i] } :
      Lp ℝ 2 (Measure.volumeIoiPow radialPower) →ₗᵢ[ℝ] _).comp
        (volumeIoiPowL2Equiv (𝕜 := ℝ) radialPower).symm.toLinearIsometry

/-- In polar coordinates a single partial wave is the product of the selected spherical harmonic
and the unweighted radial amplitude. -/
@[simp]
theorem polarLpEquiv_partialWaveEmbedding (i : I) (f : Lp ℝ 2 dr) :
    polarLpEquiv (𝕜 := ℝ) μ (partialWaveEmbedding μ i f) =
      prodMul (sphericalHarmonicLp μ i)
        ((volumeIoiPowL2Equiv (𝕜 := ℝ) radialPower).symm f) := by
  simp [partialWaveEmbedding]

/-- The polar representative of a single partial wave is `Yᵢ(ω) u(r) / r`. -/
theorem coeFn_polarLpEquiv_partialWaveEmbedding (i : I) (f : Lp ℝ 2 dr) :
    polarLpEquiv (𝕜 := ℝ) μ (partialWaveEmbedding μ i f) =ᵐ[
      μ.toSphere.prod (Measure.volumeIoiPow radialPower)]
      fun q : S × R ↦ sphericalHarmonic μ i q.1 * (f q.2 / q.2.val) := by
  rw [polarLpEquiv_partialWaveEmbedding]
  filter_upwards [coeFn_prodMul (sphericalHarmonicLp μ i)
      ((volumeIoiPowL2Equiv (𝕜 := ℝ) radialPower).symm f),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_sphericalHarmonicLp μ i),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (coeFn_volumeIoiPowL2Equiv_symm (𝕜 := ℝ) radialPower f)]
    with q hq hy hf
  have hweight : √(q.2.val ^ radialPower) = q.2.val := by
    rw [finrank_euclideanSpace_fin, show 3 - 1 = 2 by decide, Real.sqrt_sq q.2.property.le]
  simp only [Function.comp_apply] at hf
  rw [hweight, smul_eq_mul, ← div_eq_inv_mul] at hf
  exact hq.trans (congrArg₂ (· * ·) hy hf)

/-- On three-space away from the origin, the single partial wave has representative
`Yᵢ(x / ‖x‖) u(‖x‖) / ‖x‖` almost everywhere. -/
theorem coeFn_partialWaveEmbedding (i : I) (f : Lp ℝ 2 dr) :
    ∀ᵐ x ∂μ, ∀ hx : x ≠ 0,
      partialWaveEmbedding μ i f x =
        sphericalHarmonic μ i ⟨‖x‖⁻¹ • x, by
          simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩ *
          f ⟨‖x‖, norm_pos_iff.mpr hx⟩ / ‖x‖ := by
  have h := coeFn_polarLpEquiv_symm_of_ae_eq (𝕜 := ℝ) μ
    (polarLpEquiv (𝕜 := ℝ) μ (partialWaveEmbedding μ i f))
    (coeFn_polarLpEquiv_partialWaveEmbedding μ i f)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  filter_upwards [h] with x hx hx'
  have hx'' : x ∈ ({0}ᶜ : Set V) := hx'
  have hfst : (homeomorphUnitSphereProd V ⟨x, hx''⟩).1 =
      ⟨‖x‖⁻¹ • x, by
        simp [norm_smul, norm_ne_zero_iff.mpr hx']⟩ :=
    Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe V ⟨x, hx''⟩)
  have hsnd : (homeomorphUnitSphereProd V ⟨x, hx''⟩).2 = ⟨‖x‖, norm_pos_iff.mpr hx'⟩ :=
    Subtype.ext (homeomorphUnitSphereProd_apply_snd_coe V ⟨x, hx''⟩)
  simpa only [hfst, hsnd, mul_div_assoc] using hx hx''

/-- Partial waves are orthogonal whenever their spherical harmonic indices differ. -/
theorem orthogonalFamily_partialWaveEmbedding :
    OrthogonalFamily ℝ (fun _ : I ↦ Lp ℝ 2 dr)
      (partialWaveEmbedding μ) := by
  intro i j hij f g
  rw [← (polarLpEquiv (𝕜 := ℝ) μ).inner_map_map, polarLpEquiv_partialWaveEmbedding,
    polarLpEquiv_partialWaveEmbedding, inner_prodMul,
    (orthonormal_sphericalHarmonicLp μ).2 hij, zero_mul]

/-- The partial-wave subspaces together span a dense subspace of `L²` of three-space. -/
theorem topologicalClosure_iSup_range_partialWaveEmbedding :
    (⨆ i, LinearMap.range (partialWaveEmbedding μ i).toLinearMap).topologicalClosure = ⊤ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 (Measure.volumeIoiPow radialPower))
  let B := (sphericalHarmonicHilbertBasis μ).prod b
  let W := (⨆ i, LinearMap.range (partialWaveEmbedding μ i).toLinearMap)
  have hle : Submodule.span ℝ (Set.range B) ≤
      W.map (polarLpEquiv (𝕜 := ℝ) μ).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨partialWaveEmbedding μ i (volumeIoiPowL2Equiv (𝕜 := ℝ) radialPower (b j)),
      ?_, ?_⟩
    · exact (le_iSup (fun i ↦ LinearMap.range (partialWaveEmbedding μ i).toLinearMap) i)
        ⟨volumeIoiPowL2Equiv (𝕜 := ℝ) radialPower (b j), rfl⟩
    · simp [B]
  have hdense :
      (W.map (polarLpEquiv (𝕜 := ℝ) μ).toLinearMap).topologicalClosure = ⊤ :=
    top_unique (B.dense_span ▸ Submodule.topologicalClosure_mono hle)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hdense ⊢
  exact (polarLpEquiv (𝕜 := ℝ) μ).toHomeomorph.isDenseEmbedding.dense_image.mp
    (by simpa [Submodule.map_coe] using hdense)

/-- The partial-wave subspace of a fixed orbital angular momentum `l`, spanned by the radial
amplitudes times spherical harmonics of degree `l`. -/
noncomputable def partialWaveSubmodule (l : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  ⨆ m : Fin (2 * l + 1), LinearMap.range (partialWaveEmbedding μ ⟨l, m⟩).toLinearMap

/-- The individual partial wave belongs to its orbital angular momentum subspace. -/
theorem partialWaveEmbedding_mem_partialWaveSubmodule (l : ℕ) (m : Fin (2 * l + 1))
    (f : Lp ℝ 2 dr) :
    partialWaveEmbedding μ ⟨l, m⟩ f ∈ partialWaveSubmodule μ l :=
  (le_iSup (fun m ↦ LinearMap.range (partialWaveEmbedding μ ⟨l, m⟩).toLinearMap) m) ⟨f, rfl⟩

/-- A degree-`l` partial wave is a finite sum of its degree-`l` angular modes with arbitrary
radial amplitudes. -/
theorem mem_partialWaveSubmodule_iff {l : ℕ} {f : Lp ℝ 2 μ} :
    f ∈ partialWaveSubmodule μ l ↔
      ∃ u : Fin (2 * l + 1) → Lp ℝ 2 dr, (∑ m, partialWaveEmbedding μ ⟨l, m⟩ (u m)) = f := by
  constructor
  · intro hf
    obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
      (s := Finset.univ) (fun m : Fin (2 * l + 1) ↦
        LinearMap.range (partialWaveEmbedding μ ⟨l, m⟩).toLinearMap) f).mp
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
  exact orthogonalFamily_partialWaveEmbedding μ (fun he ↦ h (congrArg Sigma.fst he)) f g

/-- The partial-wave subspaces of all orbital angular momenta together span a dense subspace
of `L²` of three-space. -/
theorem topologicalClosure_iSup_partialWaveSubmodule :
    (⨆ l, partialWaveSubmodule μ l).topologicalClosure = ⊤ := by
  unfold partialWaveSubmodule
  rw [← iSup_sigma (f := fun i : I ↦ LinearMap.range (partialWaveEmbedding μ i).toLinearMap)]
  exact topologicalClosure_iSup_range_partialWaveEmbedding μ

/-- Three-space `L²` is the Hilbert sum of the radial spaces embedded in all partial waves. -/
theorem isHilbertSum_partialWaveEmbedding :
    IsHilbertSum ℝ (fun _ : I ↦ Lp ℝ 2 dr)
      (partialWaveEmbedding μ) :=
  IsHilbertSum.mk (orthogonalFamily_partialWaveEmbedding μ)
    (topologicalClosure_iSup_range_partialWaveEmbedding μ).ge

/-- The partial-wave transform gives the unique square-summable family of radial amplitudes
of a square-integrable wave function. -/
noncomputable def partialWaveTransform :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] lp (fun _ : I ↦ Lp ℝ 2 dr) 2 :=
  (isHilbertSum_partialWaveEmbedding μ).linearIsometryEquiv

/-- The partial-wave series of a wave function converges to it in `L²`. -/
theorem hasSum_partialWaveEmbedding (f : Lp ℝ 2 μ) :
    HasSum (fun i ↦ partialWaveEmbedding μ i (partialWaveTransform μ f i)) f := by
  simpa [partialWaveTransform] using
    (isHilbertSum_partialWaveEmbedding μ).hasSum_linearIsometryEquiv_symm (partialWaveTransform μ f)

/-- A wave function consisting of a single partial wave has exactly its specified radial
amplitude in that channel, and zero amplitude in all others. -/
@[simp]
theorem partialWaveTransform_partialWaveEmbedding (i : I) (f : Lp ℝ 2 dr) :
    partialWaveTransform μ (partialWaveEmbedding μ i f) = lp.single 2 i f := by
  classical
  apply (partialWaveTransform μ).symm.injective
  simp [partialWaveTransform]

/-- The radial coefficient is characterized by pairing the wave function against an arbitrary
radial amplitude in the corresponding angular channel. -/
theorem inner_partialWaveTransform_apply (i : I) (f : Lp ℝ 2 μ)
    (g : Lp ℝ 2 dr) :
    ⟪g, partialWaveTransform μ f i⟫_ℝ = ⟪partialWaveEmbedding μ i g, f⟫_ℝ := by
  classical
  rw [← lp.inner_single_left (𝕜 := ℝ) i g (partialWaveTransform μ f),
    ← partialWaveTransform_partialWaveEmbedding μ, (partialWaveTransform μ).inner_map_map]

/-- A function belongs to the degree-`l` partial-wave subspace exactly when its radial
coefficients vanish in all other degrees. -/
theorem mem_partialWaveSubmodule_iff_partialWaveTransform {l : ℕ} {f : Lp ℝ 2 μ} :
    f ∈ partialWaveSubmodule μ l ↔
      ∀ i : I, i.1 ≠ l → partialWaveTransform μ f i = 0 := by
  classical
  have hsum (u : Fin (2 * l + 1) → Lp ℝ 2 dr) (i : I) :
      partialWaveTransform μ (∑ m, partialWaveEmbedding μ ⟨l, m⟩ (u m)) i =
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
    refine ⟨fun m ↦ partialWaveTransform μ f ⟨l, m⟩, (partialWaveTransform μ).injective ?_⟩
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
      ⋂ (i : I) (_ : i.1 ≠ l), {f | partialWaveTransform μ f i = 0} := by
    ext f
    simp [mem_partialWaveSubmodule_iff_partialWaveTransform]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  exact (lp.evalCLM ℝ (fun _ : I ↦ Lp ℝ 2 dr) 2 i).continuous.comp
    (partialWaveTransform μ).continuous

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

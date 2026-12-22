/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.SphericalHarmonics.HilbertBasis
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Subtype
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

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
`L²`.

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
local notation "dr" => (volume.comap ((↑) : R → ℝ))

variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The polar-coordinate isometric equivalence sends a Cartesian function `f` to the
function `(ω, r) ↦ f (r • ω)` in `L²(S² × (0, ∞), dω r² dr)`. -/
noncomputable def partialWavePolarEquiv :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
  have hnull : μ.restrict ({0}ᶜ : Set V) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  let e := (homeomorphUnitSphereProd V).toMeasurableEquiv
  have he : MeasurePreserving e (μ.comap ((↑) : ({0}ᶜ : Set V) → V))
      (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa [e] using μ.measurePreserving_homeomorphUnitSphereProd
  exact ((TauCeti.castLpₗᵢ (𝕜 := ℝ) hnull.symm).trans
    (comapSubtypeEquivₗᵢ ℝ μ (measurableSet_singleton (0 : V)).compl)).trans
    (compMeasurePreservingₗᵢEquiv ℝ (he.symm e) he (by simp))

/-- The polar change of coordinates acts on representatives by evaluating at `r • ω`. -/
theorem coeFn_partialWavePolarEquiv (f : Lp ℝ 2 μ) :
    partialWavePolarEquiv μ f =ᵐ[μ.toSphere.prod (Measure.volumeIoiPow 2)]
      fun q : S × R ↦ f (q.2.val • q.1.val) := by
  simp only [partialWavePolarEquiv, LinearIsometryEquiv.trans_apply]
  refine (coeFn_compMeasurePreservingₗᵢEquiv _ _ _ _ _).trans ?_
  have he : MeasurePreserving (homeomorphUnitSphereProd V)
      (μ.comap ((↑) : ({0}ᶜ : Set V) → V))
      (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa using μ.measurePreserving_homeomorphUnitSphereProd
  have hnull : μ = μ.restrict ({0}ᶜ : Set V) :=
    (Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)).symm
  have hpres := he.symm (homeomorphUnitSphereProd V).toMeasurableEquiv
  have h := hpres.quasiMeasurePreserving.ae_eq_comp
    (coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) (measurableSet_singleton (0 : V)).compl
      (TauCeti.castLpₗᵢ (𝕜 := ℝ) hnull f))
  filter_upwards [h] with q hq
  simpa [Function.comp_def] using hq

/-- The isometry `R ↦ r * R` from the radial space with measure `r² dr` to the space with
Lebesgue measure `dr` on the positive half-line. -/
noncomputable def radialAmplitudeEquiv :
    Lp ℝ 2 (Measure.volumeIoiPow 2) ≃ₗᵢ[ℝ] Lp ℝ 2 dr :=
  TauCeti.weightL2Isometry ℝ dr (fun r : R ↦ r.val ^ 2)
    (ae_of_all _ fun r ↦ pow_pos r.property 2) (by fun_prop)

/-- The radial isometry multiplies by the radius. -/
theorem coeFn_radialAmplitudeEquiv (f : Lp ℝ 2 (Measure.volumeIoiPow 2)) :
    radialAmplitudeEquiv f =ᵐ[dr] fun r : R ↦ r.val * f r := by
  have h := TauCeti.coeFn_weightL2Isometry ℝ dr (fun r : R ↦ r.val ^ 2)
    (ae_of_all _ fun r ↦ pow_pos r.property 2) (by fun_prop) f
  refine h.trans (.of_forall fun r ↦ ?_)
  simp only [Real.sqrt_sq (le_of_lt r.property), smul_eq_mul]
  -- The two measures are definitionally equal by `Measure.volumeIoiPow`.
  rfl

/-- The inverse radial isometry divides by the positive radius. -/
theorem coeFn_radialAmplitudeEquiv_symm (f : Lp ℝ 2 dr) :
    radialAmplitudeEquiv.symm f =ᵐ[Measure.volumeIoiPow 2] fun r : R ↦ f r / r.val := by
  have h := TauCeti.coeFn_weightL2Isometry_symm ℝ dr (fun r : R ↦ r.val ^ 2)
    (ae_of_all _ fun r ↦ pow_pos r.property 2) (by fun_prop) f
  refine (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).trans
    (.of_forall fun r ↦ ?_)
  simp only [Real.sqrt_sq (le_of_lt r.property), smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The embedding of an `r`-weighted radial amplitude into the partial wave indexed by a
spherical harmonic. -/
noncomputable def partialWaveEmbedding (i : I) :
    Lp ℝ 2 dr →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (partialWavePolarEquiv μ).symm.toLinearIsometry.comp <|
    ({ (prodMulL ℝ (sphericalHarmonicLp μ i)).toLinearMap with
        norm_map' := fun f ↦ by
          simp [(orthonormal_sphericalHarmonicLp μ).norm_eq_one i] } :
      Lp ℝ 2 (Measure.volumeIoiPow 2) →ₗᵢ[ℝ] _).comp radialAmplitudeEquiv.symm.toLinearIsometry

/-- In polar coordinates a single partial wave is the product of the selected spherical harmonic
and the unweighted radial amplitude. -/
@[simp]
theorem partialWavePolarEquiv_embedding (i : I) (f : Lp ℝ 2 dr) :
    partialWavePolarEquiv μ (partialWaveEmbedding μ i f) =
      prodMul (sphericalHarmonicLp μ i) (radialAmplitudeEquiv.symm f) := by
  simp [partialWaveEmbedding]

/-- The polar representative of a single partial wave is `Yᵢ(ω) u(r) / r`. -/
theorem coeFn_partialWavePolarEquiv_embedding (i : I) (f : Lp ℝ 2 dr) :
    partialWavePolarEquiv μ (partialWaveEmbedding μ i f) =ᵐ[
      μ.toSphere.prod (Measure.volumeIoiPow 2)]
      fun q : S × R ↦ sphericalHarmonic μ i q.1 * (f q.2 / q.2.val) := by
  rw [partialWavePolarEquiv_embedding]
  filter_upwards [coeFn_prodMul (sphericalHarmonicLp μ i) (radialAmplitudeEquiv.symm f),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_sphericalHarmonicLp μ i),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_radialAmplitudeEquiv_symm f)]
    with q hq hy hf
  exact hq.trans (congrArg₂ (· * ·) hy hf)

/-- Partial waves are orthogonal whenever their spherical harmonic indices differ. -/
theorem orthogonalFamily_partialWaveEmbedding :
    OrthogonalFamily ℝ (fun _ : I ↦ Lp ℝ 2 dr)
      (partialWaveEmbedding μ) := by
  intro i j hij f g
  rw [← (partialWavePolarEquiv μ).inner_map_map, partialWavePolarEquiv_embedding,
    partialWavePolarEquiv_embedding, inner_prodMul,
    (orthonormal_sphericalHarmonicLp μ).2 hij, zero_mul]

/-- The partial-wave subspaces together span a dense subspace of `L²` of three-space. -/
theorem topologicalClosure_iSup_range_partialWaveEmbedding :
    (⨆ i, LinearMap.range (partialWaveEmbedding μ i).toLinearMap).topologicalClosure = ⊤ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 (Measure.volumeIoiPow 2))
  let B := (sphericalHarmonicHilbertBasis μ).prod b
  let W := (⨆ i, LinearMap.range (partialWaveEmbedding μ i).toLinearMap)
  have hle : Submodule.span ℝ (Set.range B) ≤ W.map (partialWavePolarEquiv μ).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨partialWaveEmbedding μ i (radialAmplitudeEquiv (b j)), ?_, ?_⟩
    · exact (le_iSup (fun i ↦ LinearMap.range (partialWaveEmbedding μ i).toLinearMap) i)
        ⟨radialAmplitudeEquiv (b j), rfl⟩
    · simp [B]
  have hdense : (W.map (partialWavePolarEquiv μ).toLinearMap).topologicalClosure = ⊤ :=
    top_unique (B.dense_span ▸ Submodule.topologicalClosure_mono hle)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hdense ⊢
  exact (partialWavePolarEquiv μ).toHomeomorph.isDenseEmbedding.dense_image.mp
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

/-- The partial-wave subspaces of all orbital angular momenta are complete. -/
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
theorem partialWaveTransform_embedding (i : I) (f : Lp ℝ 2 dr) :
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
    ← partialWaveTransform_embedding μ, (partialWaveTransform μ).inner_map_map]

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
    simp only [partialWaveTransform_embedding]
    exact map_sum (lp.evalₗ (𝕜 := ℝ) (fun _ : I ↦ Lp ℝ 2 dr) 2 i) _ _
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

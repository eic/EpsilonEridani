/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Lattice.Ioffe.Spacelike
public import EpsilonEridani.QFT.Lattice.Quasi.SelfEnergy

/-!
# Reduced Ioffe-time distributions

The ratio scheme divides the primary spacelike Ioffe-time amplitude at `(ν,s)` by the
amplitude at `(0,s)`, where `s = z² < 0`. A straight-link multiplicative renormalization
factor, independent of the hadron momentum and depending on the separation through
`√(-s)`, cancels at equal invariant separation. This includes the mass counterterm and the
common wave-function factor. The argument applies to families of matrix elements with a fixed
Dirac channel, colour representation, scale, spatial extent and renormalization prescription.
A continuum limit of the ratio follows when the renormalized amplitudes converge and the
limiting zero-Ioffe-time amplitude is nonzero.

Additive corrections, including higher-twist contributions, enter both numerator and
denominator. Their effect is an exact difference of two terms divided by the full
zero-Ioffe-time amplitude, giving a power bound when both additive corrections are small
and the denominator is bounded away from zero.

## References

* A. V. Radyushkin, *Quasi-parton distribution functions, momentum distributions, and
  pseudo-parton distribution functions*, Phys. Rev. D 96 (2017) 034025.
* A. V. Radyushkin, *Nonperturbative evolution of parton quasi-distributions*,
  Phys. Lett. B 767 (2017) 314–320.
* K. Orginos, A. Radyushkin, J. Karpie and S. Zafeiropoulos, *Lattice QCD exploration of
  parton pseudo-distribution functions*, Phys. Rev. D 96 (2017) 094503.
* T. Ishikawa, Y.-Q. Ma, J.-W. Qiu and S. Yoshida, Phys. Rev. D 96 (2017) 094019.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Ioffe

open Filter Quasi
open scoped InnerProductSpace Topology

/-- The reduced Ioffe-time distribution in the ratio scheme, with the denominator taken
at the same strictly spacelike invariant separation. Division is total in `ℂ`, while
the physical normalization requires a nonzero denominator. -/
def reducedIoffeTimeDistribution (A : ℝ → Set.Iio (0 : ℝ) → ℂ)
    (ν : ℝ) (s : Set.Iio (0 : ℝ)) : ℂ :=
  A ν s / A 0 s

theorem reducedIoffeTimeDistribution_def (A : ℝ → Set.Iio (0 : ℝ) → ℂ)
    (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    reducedIoffeTimeDistribution A ν s = A ν s / A 0 s := (rfl)

/-- The second normalization uses a reference reduced amplitude, for example the
corresponding free-field calculation. Both zero-Ioffe-time amplitudes and the reference
reduced amplitude must be nonzero for the physical double ratio. -/
def doubleReducedIoffeTimeDistribution (A reference : ℝ → Set.Iio (0 : ℝ) → ℂ)
    (ν : ℝ) (s : Set.Iio (0 : ℝ)) : ℂ :=
  reducedIoffeTimeDistribution A ν s / reducedIoffeTimeDistribution reference ν s

theorem doubleReducedIoffeTimeDistribution_def
    (A reference : ℝ → Set.Iio (0 : ℝ) → ℂ) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    doubleReducedIoffeTimeDistribution A reference ν s =
      reducedIoffeTimeDistribution A ν s / reducedIoffeTimeDistribution reference ν s := (rfl)

variable {A B R : ℝ → Set.Iio (0 : ℝ) → ℂ} {ν : ℝ} {s : Set.Iio (0 : ℝ)}

/-- A nonzero normalization amplitude gives unit reduced amplitude at zero Ioffe time. -/
@[simp]
theorem reducedIoffeTimeDistribution_zero (h : A 0 s ≠ 0) :
    reducedIoffeTimeDistribution A 0 s = 1 := by
  simp [reducedIoffeTimeDistribution_def, h]

/-- Reduction vanishes exactly when either sampled amplitude vanishes. -/
@[simp]
theorem reducedIoffeTimeDistribution_eq_zero_iff :
    reducedIoffeTimeDistribution A ν s = 0 ↔ A ν s = 0 ∨ A 0 s = 0 := by
  simp [reducedIoffeTimeDistribution_def]

/-- Both sampled amplitudes must be nonzero for the reduced amplitude to be nonzero. -/
theorem reducedIoffeTimeDistribution_ne_zero_iff :
    reducedIoffeTimeDistribution A ν s ≠ 0 ↔ A ν s ≠ 0 ∧ A 0 s ≠ 0 := by
  simp [reducedIoffeTimeDistribution_def]

/-- The double ratio also has unit normalization at zero Ioffe time. -/
@[simp]
theorem doubleReducedIoffeTimeDistribution_zero (hA : A 0 s ≠ 0) (hB : B 0 s ≠ 0) :
    doubleReducedIoffeTimeDistribution A B 0 s = 1 := by
  simp [doubleReducedIoffeTimeDistribution_def, hA, hB]

/-- The double ratio vanishes exactly when any of its four sampled amplitudes vanishes. -/
@[simp]
theorem doubleReducedIoffeTimeDistribution_eq_zero_iff :
    doubleReducedIoffeTimeDistribution A B ν s = 0 ↔
      A ν s = 0 ∨ A 0 s = 0 ∨ B ν s = 0 ∨ B 0 s = 0 := by
  simp [doubleReducedIoffeTimeDistribution_def, or_assoc]

/-- The double ratio is nonzero exactly when all four matrix elements are nonzero. -/
theorem doubleReducedIoffeTimeDistribution_ne_zero_iff :
    doubleReducedIoffeTimeDistribution A B ν s ≠ 0 ↔
      A ν s ≠ 0 ∧ A 0 s ≠ 0 ∧ B ν s ≠ 0 ∧ B 0 s ≠ 0 := by
  simp [doubleReducedIoffeTimeDistribution_def, and_assoc]

/-- A unit reference amplitude leaves the sampled amplitude unchanged under reduction. -/
theorem reducedIoffeTimeDistribution_eq_apply_of_apply_zero_eq_one (h : A 0 s = 1) :
    reducedIoffeTimeDistribution A ν s = A ν s := by
  simp [reducedIoffeTimeDistribution_def, h]

/-- Dividing a nonzero reduced amplitude by itself gives one. -/
@[simp]
theorem doubleReducedIoffeTimeDistribution_self (hν : A ν s ≠ 0) (h0 : A 0 s ≠ 0) :
    doubleReducedIoffeTimeDistribution A A ν s = 1 := by
  rw [doubleReducedIoffeTimeDistribution_def,
    div_self (reducedIoffeTimeDistribution_ne_zero_iff.mpr ⟨hν, h0⟩)]

/-- A nonzero common factor at the sampled invariant separation cancels in the ratio.
The two factorization hypotheses concern the numerator and its zero-Ioffe-time reference. -/
theorem reducedIoffeTimeDistribution_eq_of_mul {Z : ℂ} (hZ : Z ≠ 0)
    (hν : A ν s = Z * B ν s) (h0 : A 0 s = Z * B 0 s) :
    reducedIoffeTimeDistribution A ν s = reducedIoffeTimeDistribution B ν s := by
  rw [reducedIoffeTimeDistribution_def, reducedIoffeTimeDistribution_def, hν, h0]
  exact mul_div_mul_left _ _ hZ

/-- Independent multiplicative factors in the physical and reference amplitudes both
cancel in the double ratio, at equal separation in each ratio. -/
theorem doubleReducedIoffeTimeDistribution_eq_of_mul
    {reference referenceRen : ℝ → Set.Iio (0 : ℝ) → ℂ} {Z Zref : ℂ}
    (hZ : Z ≠ 0) (hZref : Zref ≠ 0)
    (hν : A ν s = Z * B ν s) (h0 : A 0 s = Z * B 0 s)
    (hrν : reference ν s = Zref * referenceRen ν s)
    (hr0 : reference 0 s = Zref * referenceRen 0 s) :
    doubleReducedIoffeTimeDistribution A reference ν s =
      doubleReducedIoffeTimeDistribution B referenceRen ν s := by
  simp only [doubleReducedIoffeTimeDistribution_def,
    reducedIoffeTimeDistribution_eq_of_mul hZ hν h0,
    reducedIoffeTimeDistribution_eq_of_mul hZref hrν hr0]

section VectorBilocal

open Lorentz Lorentz.Vector SpacelikeKinematics

variable {d : ℕ} [NeZero d] {M : ℝ}
  {bare ren : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}

/-- A multiplicative relation on the contracted matrix elements with factor depending only
on the invariant separation induces the same relation on their primary rest-frame amplitudes. -/
theorem ioffeTimeDistribution_eq_mul (hM : 0 < M) {Z : ℝ → ℂ}
    (h : ∀ (K : SpacelikeKinematics d M) w, bare K w = Z K.separationSq * ren K w)
    (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    ioffeTimeDistribution bare hM ν s = Z s.val * ioffeTimeDistribution ren hM ν s := by
  simp only [ioffeTimeDistribution_def, vectorIoffeTimeAmplitudes_def,
    h, separationSq_ofInvariants, mul_div_assoc]

/-- A straight-link multiplicative relation on the contracted vector matrix elements induces
the same relation on their primary rest-frame amplitudes. `Z` contains the common wave-function
factor and any additional dependence on the invariant separation, and `δm` is the mass
counterterm, at fixed scale and regulator parameters. -/
theorem ioffeTimeDistribution_eq_straightLinkMassFactor_mul (hM : 0 < M)
    (Z : ℝ → ℂ) (δm : ℝ)
    (h : ∀ (K : SpacelikeKinematics d M) w,
      bare K w = (Z K.separationSq * (straightLinkMassFactor δm (√(-K.separationSq)) : ℂ)) *
        ren K w)
    (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    ioffeTimeDistribution bare hM ν s =
      (Z s.val * (straightLinkMassFactor δm (√(-s.val)) : ℂ)) *
        ioffeTimeDistribution ren hM ν s :=
  ioffeTimeDistribution_eq_mul hM
    (Z := fun t => Z t * (straightLinkMassFactor δm (√(-t)) : ℂ)) h ν s

/-- A nonzero common separation-dependent factor cancels from the ratio of rest-frame
amplitudes when the multiplicative relation holds throughout spacelike kinematics. -/
theorem reducedIoffeTimeDistribution_ioffeTimeDistribution_eq_of_mul (hM : 0 < M)
    {Z : ℝ → ℂ} (hZ : Z s.val ≠ 0)
    (h : ∀ (K : SpacelikeKinematics d M) w, bare K w = Z K.separationSq * ren K w) :
    reducedIoffeTimeDistribution (ioffeTimeDistribution bare hM) ν s =
      reducedIoffeTimeDistribution (ioffeTimeDistribution ren hM) ν s :=
  reducedIoffeTimeDistribution_eq_of_mul hZ (ioffeTimeDistribution_eq_mul hM h ν s)
    (ioffeTimeDistribution_eq_mul hM h 0 s)

variable {K K' : SpacelikeKinematics d M} {w w' : Vector d}

/-- At equal invariant separation, a common nonzero factor cancels from the ratio of two
normalized vector contractions. Only the renormalized matrix element needs Lorentz covariance.
In particular the bare matrix elements can be sampled at equal time with temporal insertions. -/
theorem div_eq_reducedIoffeTimeDistribution_of_mul (hM : 0 < M)
    (hCov : IsLorentzCovariant ren) (hs : K.separationSq = K'.separationSq)
    (hν' : K'.ioffeTime = 0)
    (hp : ⟪K.p, w⟫ₘ = 1 / 2) (hz : ⟪K.z, w⟫ₘ = 0)
    (hp' : ⟪K'.p, w'⟫ₘ = 1 / 2) (hz' : ⟪K'.z, w'⟫ₘ = 0)
    {Z : ℝ → ℂ} (hZ : Z K.separationSq ≠ 0)
    (hν : bare K w = Z K.separationSq * ren K w)
    (h0 : bare K' w' = Z K'.separationSq * ren K' w') :
    bare K w / bare K' w' =
      reducedIoffeTimeDistribution (ioffeTimeDistribution ren hM) K.ioffeTime
        ⟨K.separationSq, K.separationSq_neg⟩ := by
  have hs' : (⟨K.separationSq, K.separationSq_neg⟩ : Set.Iio (0 : ℝ)) =
      ⟨K'.separationSq, K'.separationSq_neg⟩ := Subtype.ext hs
  rw [hν, h0, ← hs, mul_div_mul_left _ _ hZ,
    hCov.apply_eq_ioffeTimeDistribution K hM hp hz,
    hCov.apply_eq_ioffeTimeDistribution K' hM hp' hz', hν', ← hs',
    reducedIoffeTimeDistribution_def]

/-- The straight-link factor, including the mass counterterm and the common wave-function
factor, cancels between two physical vector matrix elements at equal invariant separation. -/
theorem div_eq_reducedIoffeTimeDistribution_of_straightLinkMassFactor (hM : 0 < M)
    (hCov : IsLorentzCovariant ren) (hs : K.separationSq = K'.separationSq)
    (hν' : K'.ioffeTime = 0)
    (hp : ⟪K.p, w⟫ₘ = 1 / 2) (hz : ⟪K.z, w⟫ₘ = 0)
    (hp' : ⟪K'.p, w'⟫ₘ = 1 / 2) (hz' : ⟪K'.z, w'⟫ₘ = 0)
    {Z : ℝ → ℂ} (δm : ℝ) (hZ : Z K.separationSq ≠ 0)
    (hν : bare K w =
      (Z K.separationSq * (straightLinkMassFactor δm (√(-K.separationSq)) : ℂ)) * ren K w)
    (h0 : bare K' w' =
      (Z K'.separationSq * (straightLinkMassFactor δm (√(-K'.separationSq)) : ℂ)) * ren K' w') :
    bare K w / bare K' w' =
      reducedIoffeTimeDistribution (ioffeTimeDistribution ren hM) K.ioffeTime
        ⟨K.separationSq, K.separationSq_neg⟩ :=
  div_eq_reducedIoffeTimeDistribution_of_mul hM hCov hs hν' hp hz hp' hz'
    (Z := fun t => Z t * (straightLinkMassFactor δm (√(-t)) : ℂ))
    (mul_ne_zero hZ (by exact_mod_cast straightLinkMassFactor_ne_zero δm (√(-K.separationSq))))
    hν h0

end VectorBilocal

/-- At fixed physical invariant separation, the bare ratio converges if its renormalized
amplitudes converge and the limiting denominator is nonzero. The common multiplicative factor
need only be eventually nonzero along the filter, which may describe the continuum limit. -/
theorem tendsto_reducedIoffeTimeDistribution_of_mul
    {ι : Type*} {l : Filter ι} {bare ren : ι → ℝ → Set.Iio (0 : ℝ) → ℂ} {Z : ι → ℂ}
    (hZ : ∀ᶠ a in l, Z a ≠ 0)
    (hν : ∀ᶠ a in l, bare a ν s = Z a * ren a ν s)
    (h0 : ∀ᶠ a in l, bare a 0 s = Z a * ren a 0 s)
    (hνlim : Tendsto (fun a => ren a ν s) l (𝓝 (A ν s)))
    (h0lim : Tendsto (fun a => ren a 0 s) l (𝓝 (A 0 s))) (hA : A 0 s ≠ 0) :
    Tendsto (fun a => reducedIoffeTimeDistribution (bare a) ν s)
      l (𝓝 (reducedIoffeTimeDistribution A ν s)) := by
  rw [reducedIoffeTimeDistribution_def]
  apply (hνlim.div h0lim hA).congr'
  filter_upwards [hZ, hν, h0] with a ha hνa h0a
  simpa only [reducedIoffeTimeDistribution_def, Pi.div_apply] using
    (reducedIoffeTimeDistribution_eq_of_mul ha hνa h0a).symm

section VectorContinuum

open Lorentz Lorentz.Vector SpacelikeKinematics

variable {d : ℕ} [NeZero d] {M : ℝ} {K K' : SpacelikeKinematics d M} {w w' : Vector d}
  {ι : Type*} {l : Filter ι}
  {bare ren : ι → SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}

/-- The physical ratio at fixed kinematics converges when the renormalized invariant amplitudes
converge, with a nonzero limiting reference amplitude and eventual cancellation of the
common factor. The kinematics and insertions may be those of equal-time lattice samples. -/
theorem tendsto_div_nhds_reducedIoffeTimeDistribution_of_mul (hM : 0 < M)
    (hs : K.separationSq = K'.separationSq) (hν' : K'.ioffeTime = 0)
    (hp : ⟪K.p, w⟫ₘ = 1 / 2) (hz : ⟪K.z, w⟫ₘ = 0)
    (hp' : ⟪K'.p, w'⟫ₘ = 1 / 2) (hz' : ⟪K'.z, w'⟫ₘ = 0)
    {Z : ι → ℝ → ℂ} (hZ : ∀ᶠ a in l, Z a K.separationSq ≠ 0)
    (hCov : ∀ᶠ a in l, IsLorentzCovariant (ren a))
    (hν : ∀ᶠ a in l, bare a K w = Z a K.separationSq * ren a K w)
    (h0 : ∀ᶠ a in l, bare a K' w' = Z a K'.separationSq * ren a K' w')
    (hνlim : Tendsto (fun a => ioffeTimeDistribution (ren a) hM K.ioffeTime
      ⟨K.separationSq, K.separationSq_neg⟩) l
      (𝓝 (A K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩)))
    (h0lim : Tendsto (fun a => ioffeTimeDistribution (ren a) hM 0
      ⟨K.separationSq, K.separationSq_neg⟩) l (𝓝 (A 0 ⟨K.separationSq, K.separationSq_neg⟩)))
    (hA : A 0 ⟨K.separationSq, K.separationSq_neg⟩ ≠ 0) :
    Tendsto (fun a => bare a K w / bare a K' w') l
      (𝓝 (reducedIoffeTimeDistribution A K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩)) := by
  rw [reducedIoffeTimeDistribution_def]
  apply (hνlim.div h0lim hA).congr'
  filter_upwards [hZ, hCov, hν, h0] with a hZa hCova hνa h0a
  exact (div_eq_reducedIoffeTimeDistribution_of_mul hM hCova hs hν' hp hz hp' hz'
    hZa hνa h0a).symm

/-- Continuum cancellation for straight-link vector matrix elements at fixed physical
invariant separation. The wave-function factor and the mass counterterm may depend on the
cutoff, with the lattice continuum limit given by the filter `𝓝[>] 0`. -/
theorem tendsto_div_nhds_reducedIoffeTimeDistribution_of_straightLinkMassFactor (hM : 0 < M)
    (hs : K.separationSq = K'.separationSq) (hν' : K'.ioffeTime = 0)
    (hp : ⟪K.p, w⟫ₘ = 1 / 2) (hz : ⟪K.z, w⟫ₘ = 0)
    (hp' : ⟪K'.p, w'⟫ₘ = 1 / 2) (hz' : ⟪K'.z, w'⟫ₘ = 0)
    {Z : ι → ℝ → ℂ} (δm : ι → ℝ) (hZ : ∀ᶠ a in l, Z a K.separationSq ≠ 0)
    (hCov : ∀ᶠ a in l, IsLorentzCovariant (ren a))
    (hν : ∀ᶠ a in l, bare a K w =
      (Z a K.separationSq * (straightLinkMassFactor (δm a) (√(-K.separationSq)) : ℂ)) * ren a K w)
    (h0 : ∀ᶠ a in l, bare a K' w' =
      (Z a K'.separationSq * (straightLinkMassFactor (δm a) (√(-K'.separationSq)) : ℂ)) *
        ren a K' w')
    (hνlim : Tendsto (fun a => ioffeTimeDistribution (ren a) hM K.ioffeTime
      ⟨K.separationSq, K.separationSq_neg⟩) l
      (𝓝 (A K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩)))
    (h0lim : Tendsto (fun a => ioffeTimeDistribution (ren a) hM 0
      ⟨K.separationSq, K.separationSq_neg⟩) l (𝓝 (A 0 ⟨K.separationSq, K.separationSq_neg⟩)))
    (hA : A 0 ⟨K.separationSq, K.separationSq_neg⟩ ≠ 0) :
    Tendsto (fun a => bare a K w / bare a K' w') l
      (𝓝 (reducedIoffeTimeDistribution A K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩)) :=
  tendsto_div_nhds_reducedIoffeTimeDistribution_of_mul hM hs hν' hp hz hp' hz'
    (Z := fun a t => Z a t * (straightLinkMassFactor (δm a) (√(-t)) : ℂ))
    (hZ.mono fun a ha =>
      mul_ne_zero ha (by exact_mod_cast straightLinkMassFactor_ne_zero (δm a) (√(-K.separationSq))))
    hCov hν h0 hνlim h0lim hA

end VectorContinuum

/-- The exact correction from a remainder in the full amplitude. A correction at zero
Ioffe time also changes the normalization. -/
theorem reducedIoffeTimeDistribution_sub_eq_of_add
    (hν : A ν s = B ν s + R ν s) (h0 : A 0 s = B 0 s + R 0 s)
    (hA : A 0 s ≠ 0) (hB : B 0 s ≠ 0) :
    reducedIoffeTimeDistribution A ν s - reducedIoffeTimeDistribution B ν s =
      (R ν s - reducedIoffeTimeDistribution B ν s * R 0 s) / A 0 s := by
  simp only [reducedIoffeTimeDistribution_def, hν, h0]
  rw [h0] at hA
  field_simp [hA, hB]
  ring

/-- Bounds on the two additive corrections imply a bound on the error in the reduced
amplitude, with the full zero-Ioffe-time amplitude controlling the normalization. -/
theorem norm_reducedIoffeTimeDistribution_sub_le_of_add
    (hν : A ν s = B ν s + R ν s) (h0 : A 0 s = B 0 s + R 0 s)
    (hA : A 0 s ≠ 0) (hB : B 0 s ≠ 0)
    {εν ε0 : ℝ} (hRν : ‖R ν s‖ ≤ εν) (hR0 : ‖R 0 s‖ ≤ ε0) :
    ‖reducedIoffeTimeDistribution A ν s - reducedIoffeTimeDistribution B ν s‖ ≤
      (εν + ‖reducedIoffeTimeDistribution B ν s‖ * ε0) / ‖A 0 s‖ := by
  rw [reducedIoffeTimeDistribution_sub_eq_of_add hν h0 hA hB, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖R ν s‖ + ‖reducedIoffeTimeDistribution B ν s * R 0 s‖ := norm_sub_le _ _
    _ ≤ εν + ‖reducedIoffeTimeDistribution B ν s‖ * ε0 := by
      rw [norm_mul]
      exact add_le_add hRν (mul_le_mul_of_nonneg_left hR0 (norm_nonneg _))

/-- If the additive corrections at both Ioffe times are of order `(-s) Λ²`, their effect
in the reduced amplitude has that power bound with the displayed normalization factor.
The leading amplitude may contain short-distance logarithms. -/
theorem norm_reducedIoffeTimeDistribution_sub_le_of_add_power
    (hν : A ν s = B ν s + R ν s) (h0 : A 0 s = B 0 s + R 0 s)
    (hA : A 0 s ≠ 0) (hB : B 0 s ≠ 0)
    {Cν C0 Λ : ℝ} (hRν : ‖R ν s‖ ≤ Cν * (-s.val * Λ ^ 2))
    (hR0 : ‖R 0 s‖ ≤ C0 * (-s.val * Λ ^ 2)) :
    ‖reducedIoffeTimeDistribution A ν s - reducedIoffeTimeDistribution B ν s‖ ≤
      (Cν + ‖reducedIoffeTimeDistribution B ν s‖ * C0) * (-s.val * Λ ^ 2) / ‖A 0 s‖ := by
  simpa only [add_mul, mul_assoc] using
    norm_reducedIoffeTimeDistribution_sub_le_of_add hν h0 hA hB hRν hR0

/-- A model with a normalized leading logarithm and a power correction retains both terms
under reduction. The coefficients vanish at zero Ioffe time, so the model has unit
zero-Ioffe-time amplitude. -/
theorem reducedIoffeTimeDistribution_log_add_power (c r : ℝ → ℂ) (hc : c 0 = 0)
    (hr : r 0 = 0) (μ Λ ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    reducedIoffeTimeDistribution (fun w t =>
      1 + c w * (Real.log (-t.val * μ ^ 2) : ℂ) + r w * (-t.val * Λ ^ 2 : ℝ)) ν s =
      1 + c ν * (Real.log (-s.val * μ ^ 2) : ℂ) + r ν * (-s.val * Λ ^ 2 : ℝ) := by
  apply reducedIoffeTimeDistribution_eq_apply_of_apply_zero_eq_one
  simp [hc, hr]

/-- The reduced amplitude of a unit-charge plane-wave model retains its Ioffe-time phase. -/
theorem reducedIoffeTimeDistribution_planeWave (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    reducedIoffeTimeDistribution (fun w _ => Complex.exp (Complex.I * w)) ν s =
      Complex.exp (Complex.I * ν) := by
  apply reducedIoffeTimeDistribution_eq_apply_of_apply_zero_eq_one
  simp

end EpsilonEridani.QFT.Lattice.Ioffe

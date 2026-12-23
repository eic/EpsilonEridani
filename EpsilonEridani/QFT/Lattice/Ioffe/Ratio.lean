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

* K. Orginos, A. Radyushkin, J. Karpie and S. Zafeiropoulos, *Lattice QCD exploration of
  parton pseudo-distribution functions*, Phys. Rev. D 96 (2017) 094503.
* T. Ishikawa, Y.-Q. Ma, J.-W. Qiu and S. Yoshida, Phys. Rev. D 96 (2017) 094019.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Ioffe

open Filter Quasi
open scoped Topology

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

/-- Both sampled amplitudes must be nonzero for the reduced amplitude to be nonzero. -/
@[simp]
theorem reducedIoffeTimeDistribution_ne_zero_iff :
    reducedIoffeTimeDistribution A ν s ≠ 0 ↔ A ν s ≠ 0 ∧ A 0 s ≠ 0 := by
  simp [reducedIoffeTimeDistribution_def]

/-- The double ratio also has unit normalization at zero Ioffe time. -/
@[simp]
theorem doubleReducedIoffeTimeDistribution_zero (hA : A 0 s ≠ 0) (hB : B 0 s ≠ 0) :
    doubleReducedIoffeTimeDistribution A B 0 s = 1 := by
  simp [doubleReducedIoffeTimeDistribution_def, hA, hB]

/-- The double ratio is nonzero exactly when all four matrix elements are nonzero. -/
@[simp]
theorem doubleReducedIoffeTimeDistribution_ne_zero_iff :
    doubleReducedIoffeTimeDistribution A B ν s ≠ 0 ↔
      A ν s ≠ 0 ∧ A 0 s ≠ 0 ∧ B ν s ≠ 0 ∧ B 0 s ≠ 0 := by
  simp [doubleReducedIoffeTimeDistribution_def, and_assoc]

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

open Lorentz SpacelikeKinematics

variable {d : ℕ} [NeZero d] {M : ℝ}
  {bare ren : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}

/-- A straight-link multiplicative relation on the contracted vector matrix elements induces
the same relation on their primary Ioffe-time amplitudes. `Z` contains the common wave-function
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
        ioffeTimeDistribution ren hM ν s := by
  simp only [ioffeTimeDistribution_def, vectorIoffeTimeAmplitudes_def,
    h, separationSq_ofInvariants, mul_div_assoc]

/-- The ratio of the two bare vector amplitudes at equal spacelike separation equals the
renormalized ratio. The straight-link hypothesis applies to the actual matrix elements.
Lorentz covariance makes their rest-frame amplitudes the invariant amplitudes. -/
theorem div_ioffeTimeDistribution_eq_reduced_of_straightLinkMassFactor (hM : 0 < M)
    {Z : ℝ → ℂ} (δm : ℝ)
    (h : ∀ (K : SpacelikeKinematics d M) w,
      bare K w = (Z K.separationSq * (straightLinkMassFactor δm (√(-K.separationSq)) : ℂ)) *
        ren K w)
    (ν : ℝ) {s t : Set.Iio (0 : ℝ)} (hst : s = t) (hZ : Z s.val ≠ 0) :
    ioffeTimeDistribution bare hM ν s / ioffeTimeDistribution bare hM 0 t =
      reducedIoffeTimeDistribution (ioffeTimeDistribution ren hM) ν s := by
  subst t
  rw [← reducedIoffeTimeDistribution_def]
  exact reducedIoffeTimeDistribution_eq_of_mul
    (mul_ne_zero hZ (by exact_mod_cast straightLinkMassFactor_ne_zero δm (√(-s.val))))
    (ioffeTimeDistribution_eq_straightLinkMassFactor_mul hM Z δm h ν s)
    (ioffeTimeDistribution_eq_straightLinkMassFactor_mul hM Z δm h 0 s)

end VectorBilocal

/-- At fixed physical invariant separation, the bare ratio has a finite continuum limit if
its renormalized amplitudes converge and the limiting denominator is nonzero. The common
multiplicative factor is allowed to vanish or diverge in the limit itself. -/
theorem tendsto_reducedIoffeTimeDistribution_of_mul
    {bare ren : ℝ → ℝ → Set.Iio (0 : ℝ) → ℂ} {Z : ℝ → ℂ}
    (hZ : ∀ᶠ a in 𝓝[>] (0 : ℝ), Z a ≠ 0)
    (hν : ∀ᶠ a in 𝓝[>] (0 : ℝ), bare a ν s = Z a * ren a ν s)
    (h0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), bare a 0 s = Z a * ren a 0 s)
    (hνlim : Tendsto (fun a => ren a ν s) (𝓝[>] 0) (𝓝 (A ν s)))
    (h0lim : Tendsto (fun a => ren a 0 s) (𝓝[>] 0) (𝓝 (A 0 s))) (hA : A 0 s ≠ 0) :
    Tendsto (fun a => reducedIoffeTimeDistribution (bare a) ν s)
      (𝓝[>] 0) (𝓝 (reducedIoffeTimeDistribution A ν s)) := by
  rw [reducedIoffeTimeDistribution_def]
  apply (hνlim.div h0lim hA).congr'
  filter_upwards [hZ, hν, h0] with a ha hνa h0a
  simpa only [reducedIoffeTimeDistribution_def, Pi.div_apply] using
    (reducedIoffeTimeDistribution_eq_of_mul ha hνa h0a).symm

section VectorContinuum

open Lorentz SpacelikeKinematics

variable {d : ℕ} [NeZero d] {M : ℝ}

/-- Continuum cancellation for straight-link vector matrix elements at fixed physical `s`.
The wave-function factor and the mass counterterm may depend on the cutoff. The continuum
amplitudes and their normalization are hypotheses on the renormalized matrix elements. -/
theorem tendsto_reducedIoffeTimeDistribution_of_straightLinkMassFactor
    {bare ren : ℝ → SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}
    (hM : 0 < M) {Z : ℝ → ℝ → ℂ} (δm : ℝ → ℝ)
    (hZ : ∀ᶠ a in 𝓝[>] (0 : ℝ), Z a s.val ≠ 0)
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (K : SpacelikeKinematics d M) w,
      bare a K w =
        (Z a K.separationSq * (straightLinkMassFactor (δm a) (√(-K.separationSq)) : ℂ)) * ren a K w)
    (hνlim : Tendsto (fun a => ioffeTimeDistribution (ren a) hM ν s) (𝓝[>] 0) (𝓝 (A ν s)))
    (h0lim : Tendsto (fun a => ioffeTimeDistribution (ren a) hM 0 s) (𝓝[>] 0) (𝓝 (A 0 s)))
    (hA : A 0 s ≠ 0) :
    Tendsto (fun a => reducedIoffeTimeDistribution (ioffeTimeDistribution (bare a) hM) ν s)
      (𝓝[>] 0) (𝓝 (reducedIoffeTimeDistribution A ν s)) := by
  apply tendsto_reducedIoffeTimeDistribution_of_mul
    (Z := fun a => Z a s.val * (straightLinkMassFactor (δm a) (√(-s.val)) : ℂ))
    _ _ _ hνlim h0lim hA
  · filter_upwards [hZ] with a ha
    exact mul_ne_zero ha (by exact_mod_cast straightLinkMassFactor_ne_zero (δm a) (√(-s.val)))
  · exact h.mono fun a ha => ioffeTimeDistribution_eq_straightLinkMassFactor_mul hM _ _ ha ν s
  · exact h.mono fun a ha => ioffeTimeDistribution_eq_straightLinkMassFactor_mul hM _ _ ha 0 s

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

/-- If the additive corrections at both Ioffe times are of order `(-s) Λ²`, their effect
in the reduced amplitude has that power bound with the displayed normalization factor.
The leading amplitude may contain short-distance logarithms. -/
theorem norm_reducedIoffeTimeDistribution_sub_le_of_add
    (hν : A ν s = B ν s + R ν s) (h0 : A 0 s = B 0 s + R 0 s)
    (hA : A 0 s ≠ 0) (hB : B 0 s ≠ 0)
    {Cν C0 Λ : ℝ} (hRν : ‖R ν s‖ ≤ Cν * (-s.val * Λ ^ 2))
    (hR0 : ‖R 0 s‖ ≤ C0 * (-s.val * Λ ^ 2)) :
    ‖reducedIoffeTimeDistribution A ν s - reducedIoffeTimeDistribution B ν s‖ ≤
      (Cν + ‖reducedIoffeTimeDistribution B ν s‖ * C0) * (-s.val * Λ ^ 2) / ‖A 0 s‖ := by
  rw [reducedIoffeTimeDistribution_sub_eq_of_add hν h0 hA hB, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖R ν s‖ + ‖reducedIoffeTimeDistribution B ν s * R 0 s‖ := norm_sub_le _ _
    _ ≤ Cν * (-s.val * Λ ^ 2) +
        ‖reducedIoffeTimeDistribution B ν s‖ * (C0 * (-s.val * Λ ^ 2)) := by
      rw [norm_mul]
      exact add_le_add hRν (mul_le_mul_of_nonneg_left hR0 (norm_nonneg _))
    _ = _ := by ring

/-- A model with a normalized leading logarithm and a power correction retains both terms
under reduction. The coefficients vanish at zero Ioffe time, so the model has unit
zero-Ioffe-time amplitude. -/
theorem reducedIoffeTimeDistribution_log_add_power (c r : ℝ → ℂ) (hc : c 0 = 0)
    (hr : r 0 = 0) (μ Λ ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    reducedIoffeTimeDistribution (fun w t =>
      1 + c w * (Real.log (-t.val * μ ^ 2) : ℂ) + r w * (-t.val * Λ ^ 2 : ℝ)) ν s =
      1 + c ν * (Real.log (-s.val * μ ^ 2) : ℂ) + r ν * (-s.val * Λ ^ 2 : ℝ) := by
  simp [reducedIoffeTimeDistribution_def, hc, hr]

/-- The reduced amplitude of a unit-charge plane-wave model retains its Ioffe-time phase. -/
theorem reducedIoffeTimeDistribution_planeWave (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    reducedIoffeTimeDistribution (fun w _ => Complex.exp (Complex.I * w)) ν s =
      Complex.exp (Complex.I * ν) := by
  simp [reducedIoffeTimeDistribution_def]

/-- Normalizing the unit-charge plane-wave model by its own reference gives one. -/
theorem doubleReducedIoffeTimeDistribution_planeWave (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    doubleReducedIoffeTimeDistribution (fun w _ => Complex.exp (Complex.I * w))
      (fun w _ => Complex.exp (Complex.I * w)) ν s = 1 := by
  simp [doubleReducedIoffeTimeDistribution_def, reducedIoffeTimeDistribution_planeWave,
    Complex.exp_ne_zero]

end EpsilonEridani.QFT.Lattice.Ioffe

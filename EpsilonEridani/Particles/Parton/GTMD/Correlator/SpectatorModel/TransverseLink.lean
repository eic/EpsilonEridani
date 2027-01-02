/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.AtCutoff
public import EpsilonEridani.Relativity.LightConeBasis
import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.GaugePotential

/-!
# The transverse staple link in the spectator correlator

The model uses `TMD.LinkPath.staplePathAtCutoff` with the minus-coordinate form and its
normalized direction `ofLightFront 0 1 0`. Both legs end at minus coordinate `Λ`. Since the
two field points are on the light front, the far segment is purely transverse. The Wilson link
along that segment converges pointwise to `transverseLinkAtFutureInfinity` at each spectator
position.
The two longitudinal links are trivial in the original spectator representative, which is in
light-cone gauge. Deleting the far segment in that representative gives the same correlator as
setting the link parameter `q` to zero, with the original fields and target states. The correlators
for the common-minus-cutoff staple and the equal-leg-length staple converge to the same complex
value in each spin channel
(`tendsto_correlatorAtMinusCutoff` and `tendsto_correlator`).

The potential satisfies the Lorenz condition (`divergence_gaugePotential`), and the segment
links are Wilson phases (`gaugeLink_apply_eq_exp_neg_integral`). The same representative therefore
provides the full covariant-gauge correlator. By `GTMD.SpectatorModel.tendsto_correlator`, the
surviving phase shifts the limiting transverse Gaussian by `-q`. The real part of a diagonal
correlator is strictly smaller in the limit when the shift increases the squared distance to
the Gaussian centre and the diagonal spectator amplitude is nonzero. At the target's transverse
momentum a nonzero `q` always increases that squared distance.

## Reference

* *Final state interactions and gauge invariant parton distributions*, Nucl. Phys. B 656
  (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open Fermion Fermion.Dirac Filter Gaussian LightFront Lorentz.Vector MeasureTheory Topology
open LinearMap.BilinForm.LightConeBasis
open scoped InnerProductSpace

local notation "E[" i "," j "]" =>
  Matrix.toLin chiralBasis chiralBasis (Matrix.single i j (1 : ℂ))

local notation "minusCutoffEndpoint" =>
  Module.Dual.cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0)

local notation "minusCutoffStaple" =>
  TMD.LinkPath.staplePathAtCutoff (minus (minkowskiAxis 2)) (ofLightFront 0 1 0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem transverseLink_atMinusCutoff_eq_stapleLink (q : Transverse) (Λ : ℝ)
    (zT : Transverse) :
    gaugeLink q (ofLightFront 0 Λ (-((2 : ℝ)⁻¹ • zT)))
      (ofLightFront 0 Λ ((2 : ℝ)⁻¹ • zT)) = stapleLink q Λ (0, zT) := by
  have hshift (kT : Transverse) :
      ofLightFront 0 0 kT + Λ • ofLightFront 0 1 0 = ofLightFront 0 Λ kT := by
    simpa only [sub_zero] using ofLightFront_add_smul_minus 0 0 Λ kT
  simpa only [zero_div, neg_zero, hshift] using (stapleLink_eq_gaugeLink q Λ (0, zT)).symm

private theorem pathLink_staplePathAtMinusCutoff (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) :
    (gaugeLink q).pathLink (minusCutoffStaple Λ
      (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))) = stapleLink q Λ (0, z.2) := by
  rw [TMD.LinkPath.pathLink_staplePathAtCutoff_of_isAxialGauge
    (isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)),
    cutoffEndpoint_ofLightFront_minus, cutoffEndpoint_ofLightFront_minus,
    transverseLink_atMinusCutoff_eq_stapleLink]

/-- At each spectator position, the Wilson link along the transverse segment at common minus
coordinate `Λ` tends to the model's transverse link at infinity. -/
theorem tendsto_transverseLink_atMinusCutoff (q zT : Transverse) (s : ℝ × Transverse) :
    Tendsto (fun Λ => gaugeLink q (ofLightFront 0 Λ (-((2 : ℝ)⁻¹ • zT)))
      (ofLightFront 0 Λ ((2 : ℝ)⁻¹ • zT)) s) atTop (𝓝 (transverseLinkAtFutureInfinity q zT)) := by
  simpa only [transverseLink_atMinusCutoff_eq_stapleLink] using tendsto_stapleLink q (0, zT) s

/-- The forward spectator profile using the staple whose two far endpoints have minus
coordinate `Λ`. Its far segment is purely transverse because the fields lie on the light front. -/
def minusCutoffStapleProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) : ℝ × Transverse → ℂ :=
  quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
    (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val

theorem minusCutoffStapleProfile_def (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    minusCutoffStapleProfile q p u A Λ α β =
      quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
        (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (targetState p α).val (targetState p β).val := (rfl)

private theorem continuous_integral_stapleLink_zero_minus (q : Transverse) (Λ : ℝ) :
    Continuous fun z : ℝ × Transverse => ∫ s : ℝ × Transverse,
      (stapleLink q Λ (0, z.2) s : ℂ) * prodGaussian 2 s :=
  (continuous_integral_stapleLink q Λ).comp (continuous_const.prodMk continuous_snd)

private theorem integrable_minusCutoffStapleProfile_single (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (Λ : ℝ) (α β : ι) (i j : Fin 4) :
    Integrable (minusCutoffStapleProfile q p u E[i,j] Λ α β) := by
  rw [minusCutoffStapleProfile]
  apply integrable_quarkLightFrontProfileOfLink_single p u (α, i) (β, j)
  simpa only [pathLink_staplePathAtMinusCutoff] using
    (continuous_integral_stapleLink_zero_minus q Λ).aestronglyMeasurable

/-- The profile of the common-minus-cutoff staple is integrable at every cutoff. -/
theorem integrable_minusCutoffStapleProfile (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    Integrable (minusCutoffStapleProfile q p u A Λ α β) := by
  rw [minusCutoffStapleProfile_def]
  apply (forall_integrable_quarkLightFrontProfileOfLink_iff phaseMul (quarkField p u) ()
    (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val).2 _ A
  intro i j
  simpa only [minusCutoffStapleProfile_def] using
    integrable_minusCutoffStapleProfile_single q p u Λ α β i j

/-- The forward correlator for the staple with both far endpoints at minus coordinate `Λ`. -/
def correlatorAtMinusCutoff (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT (minusCutoffStapleProfile q p u A Λ α β)

theorem correlatorAtMinusCutoff_def (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorAtMinusCutoff q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT (minusCutoffStapleProfile q p u A Λ α β) :=
  (rfl)

/-- The common-minus-cutoff correlator is invariant under a simultaneous gauge transformation
of the fields and the link. -/
theorem correlatorAtMinusCutoff_gaugeLink_smul (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse)
    (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle)) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    quarkCorrelatorFourier (x * plusComponent p) kT
      (quarkLightFrontProfileOfLink ρ ψΩ A ()
        (fun a b => (Ω • gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (targetState p α).val (targetState p β).val) =
      correlatorAtMinusCutoff q p u A Λ α β x kT := by
  rw [correlatorAtMinusCutoff_def, minusCutoffStapleProfile_def]
  simpa only [TMD.LinkPath.pathLink_staplePathAtCutoff_smul] using
    quarkCorrelatorFourier_profileOfLink_mul_mul_inv phaseMul (quarkField p u) A () Ω
      (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
      (targetState p α).val (targetState p β).val (x * plusComponent p) kT

/-- The common-minus-cutoff correlator converges to the same complex limit as the
equal-leg-length correlator in `tendsto_correlator`. -/
theorem tendsto_correlatorAtMinusCutoff (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => correlatorAtMinusCutoff q p u A Λ α β x kT) atTop
      (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
        ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
          (momentumDensity q p x kT * ⟪u (α, i), u (β, j)⟫_ℂ))) := by
  simp only [correlatorAtMinusCutoff_def, minusCutoffStapleProfile_def,
    ← lightFrontFourier_limitProfile q p u x kT]
  rw [← sum_mul_quarkCorrelatorFourier (x * plusComponent p) kT
    (fun i j : Fin 4 => LinearMap.toMatrix chiralBasis chiralBasis A i j)
    (fun i j z => limitProfile q p u z (α, i) (β, j))]
  refine tendsto_quarkCorrelatorFourier_profileOfLink phaseMul (quarkField p u) A ()
    (fun Λ a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val (fun _ => x * plusComponent p) (fun _ => kT) ?_ ?_
  · refine .of_forall fun Λ i j _ => ?_
    simpa only [minusCutoffStapleProfile_def] using
      integrable_minusCutoffStapleProfile_single q p u Λ α β i j
  · intro i j _
    simpa only [quarkCorrelatorFourier_def] using
      (tendsto_quarkCorrelatorFourier_single q p u (α, i) (β, j) x kT
        (link := fun Λ a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (.of_forall fun Λ => by
          simpa only [pathLink_staplePathAtMinusCutoff] using
            (continuous_integral_stapleLink_zero_minus q Λ).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          simpa only [pathLink_staplePathAtMinusCutoff] using
            tendsto_integral_stapleLink q (0, z.2)))

/-- The real part of the diagonal common-minus-cutoff correlator converges to the same limit as
the equal-leg-length correlator in `tendsto_re_correlator_diagonal`. -/
theorem tendsto_re_correlatorAtMinusCutoff_diagonal (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ =>
        (correlatorAtMinusCutoff q p u (chiralBasis.end (i, i)) Λ α α x kT).re) atTop
      (𝓝 ((16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * ‖u (α, i)‖ ^ 2))) := by
  rw [← re_diagonal_limit]
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_correlatorAtMinusCutoff q p u (chiralBasis.end (i, i)) α α x kT)

/-- The forward quark profile retaining the two common-minus-cutoff leg links in the
original light-cone-gauge representative. -/
def profileWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) : ℝ × Transverse → ℂ :=
  quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
    (fun a b => gaugeLink q a (minusCutoffEndpoint Λ a) * gaugeLink q (minusCutoffEndpoint Λ b) b)
    (targetState p α).val (targetState p β).val

/-- The forward quark correlator with the rung at common minus coordinate `Λ` omitted,
evaluated in the model's light-cone-gauge representative. It uses the two leg links with the
same Fourier normalization, field points and target states as the full correlator. Under a gauge
change, deleting the rung leaves residual gauge factors at the two far endpoints. They cancel
when the gauge transformation takes the same value at both far endpoints. -/
def correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT (profileWithoutTransverseLink q p u A Λ α β)

theorem correlatorWithoutTransverseLink_def (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT
        (profileWithoutTransverseLink q p u A Λ α β) :=
  (rfl)

/-- With the rung omitted, the two trivial legs give the profile of the model with zero link
parameter. -/
theorem profileWithoutTransverseLink_eq_profile_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    profileWithoutTransverseLink q p u A Λ α β =
      quarkLightFrontProfile (gaugeLink 0) phaseMul (quarkField p u) A ()
        TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β) := by
  rw [profileWithoutTransverseLink, quarkLightFrontProfile_eq_ofLink]
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  have hLink (a b : Lorentz.Vector) :
      gaugeLink q a (minusCutoffEndpoint Λ a) * gaugeLink q (minusCutoffEndpoint Λ b) b =
        (gaugeLink 0).pathLink
          (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ a b) := by
    obtain ⟨ha, hb⟩ := TMD.LinkPath.staplePathAtCutoff_legs_eq_one hAxial
      (minus (minkowskiAxis 2)) Λ a b
    rw [ha, hb, mul_one]
    simp [TMD.GaugeLink.pathLink_staplePath, TMD.GaugeLink.transverseLink_def, gaugeLink_zero_apply]
  simp only [hLink]

/-- The omitted-link profile is integrable at every cutoff. -/
theorem integrable_profileWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    Integrable (profileWithoutTransverseLink q p u A Λ α β) := by
  rw [profileWithoutTransverseLink_eq_profile_zero]
  exact (isCutoffLimit_stapleFuture 0 p u ()).integrable Λ α β A

/-- Omitting the rung at common minus coordinate `Λ` gives the equal-leg-length correlator
at link parameter zero, since both surviving leg links are trivial in the model's light-cone
gauge. -/
@[simp]
theorem correlatorWithoutTransverseLink_eq_correlator_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT = correlator 0 p u A Λ α β x kT := by
  rw [correlator_def, regularQuarkCorrelator_forward, correlatorWithoutTransverseLink_def,
    profileWithoutTransverseLink_eq_profile_zero]

/-- A gauge transformation agreeing on the far endpoints preserves the omitted-link correlator. -/
theorem correlatorWithoutTransverseLink_gaugeLink_smul (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse)
    (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle))
    (hΩ : ∀ a b, Ω (minusCutoffEndpoint Λ a) = Ω (minusCutoffEndpoint Λ b)) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    quarkCorrelatorFourier (x * plusComponent p) kT
      (quarkLightFrontProfileOfLink ρ ψΩ A ()
        (fun a b => (Ω • gaugeLink q) a (minusCutoffEndpoint Λ a) *
          (Ω • gaugeLink q) (minusCutoffEndpoint Λ b) b)
        (targetState p α).val (targetState p β).val) =
      correlatorWithoutTransverseLink q p u A Λ α β x kT := by
  rw [correlatorWithoutTransverseLink_def, profileWithoutTransverseLink]
  have hLegs (a b : Lorentz.Vector) :
      (Ω • gaugeLink q) a (minusCutoffEndpoint Λ a) *
        (Ω • gaugeLink q) (minusCutoffEndpoint Λ b) b =
      Ω a * (gaugeLink q a (minusCutoffEndpoint Λ a) *
        gaugeLink q (minusCutoffEndpoint Λ b) b) * (Ω b)⁻¹ := by
    rw [TMD.LinkPath.staplePathAtCutoff_leg_mul_leg_smul, hΩ a b, inv_mul_cancel, mul_one]
  simpa only [hLegs] using
    quarkCorrelatorFourier_profileOfLink_mul_mul_inv phaseMul (quarkField p u) A () Ω
      (fun a b => gaugeLink q a (minusCutoffEndpoint Λ a) * gaugeLink q (minusCutoffEndpoint Λ b) b)
      (targetState p α).val (targetState p β).val (x * plusComponent p) kT

private theorem exists_tendsto_re_correlatorAtMinusCutoff_lt
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    let A := chiralBasis.end (i, i)
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (correlator q p u A Λ α α x kT).re) atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorAtMinusCutoff q p u A Λ α α x kT).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α α x kT).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  refine ⟨_, _, tendsto_re_correlator_diagonal q p u α i x kT,
    tendsto_re_correlatorAtMinusCutoff_diagonal q p u α i x kT, ?_,
    re_diagonal_limit_lt_re_diagonal_limit_zero q p u α i hu x kT hk⟩
  simpa only [correlatorWithoutTransverseLink_eq_correlator_zero] using
    tendsto_re_correlator_diagonal 0 p u α i x kT

/-- The diagonal common-minus-cutoff correlator has strictly smaller real part than the
correlator with the transverse link omitted in the model's light-cone-gauge representative.
This holds at every sufficiently large cutoff when the shift increases the squared transverse
distance and the diagonal spectator amplitude is nonzero. -/
theorem eventually_re_correlatorAtMinusCutoff_lt_re_correlatorWithoutTransverseLink
    (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0) (x : ℝ) (kT : Transverse)
    (hk : ‖kT - transversePart p‖ ^ 2 < ‖kT - transversePart p + q‖ ^ 2) :
    let A := chiralBasis.end (i, i)
    ∀ᶠ Λ in atTop, (correlatorAtMinusCutoff q p u A Λ α α x kT).re <
      (correlatorWithoutTransverseLink q p u A Λ α α x kT).re := by
  obtain ⟨_, _, _, hFull, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlatorAtMinusCutoff_lt q p u α i hu x kT hk
  exact hFull.eventually_lt hOmitted hlt

/-- At the target transverse momentum in the diagonal channel `(α, i)`, the full staple with
equal leg lengths and the full staple with common minus cutoff have the same real-part limit.
Both full correlators can be evaluated in any gauge transform of the spectator representative.
Taking the identity transformation gives the full correlators in the original representative,
whose potential satisfies the Lorenz condition. Deleting the far segment from the
common-minus-cutoff staple in the original light-cone-gauge representative gives a strictly
larger real-part limit when
`q ≠ 0` and `u (α, i) ≠ 0`. -/
theorem gauge_link_transverse_not_removable {q : Transverse} (hq : q ≠ 0)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (hu : u (α, i) ≠ 0)
    (x : ℝ) (Ω : Lorentz.Vector → C(ℝ × Transverse, Circle)) :
    let ρ := phaseMul (E := E) (p := 2) (μ := volume)
    let ψΩ := fun f z =>
      (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (quarkField p u f z)
    let A := chiralBasis.end (i, i)
    let v := targetState p α
    ∃ full omitted : ℝ,
      Tendsto (fun Λ => (regularQuarkCorrelator (Ω • gaugeLink q) ρ ψΩ A ()
        TMD.LinkPath.stapleFuture Λ v v
        (integrable_quarkLightFrontProfile_gaugeLink_smul _ _ _ _ _ _ _ _ _
          ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α α A) Ω) x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (quarkCorrelatorFourier (x * plusComponent p) (transversePart p)
        (quarkLightFrontProfileOfLink ρ ψΩ A ()
          (fun a b => (Ω • gaugeLink q).pathLink (minusCutoffStaple Λ a b)) v.val v.val)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α α x (transversePart p)).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  have hk := norm_sub_sq_lt_norm_sub_add_sq_at_transversePart hq p
  obtain ⟨full, omitted, hFull, hTransverse, hOmitted, hlt⟩ :=
    exists_tendsto_re_correlatorAtMinusCutoff_lt q p u α i hu x (transversePart p) hk
  refine ⟨full, omitted, hFull.congr fun Λ => ?_, hTransverse.congr fun Λ => ?_, hOmitted, hlt⟩
  · rw [correlator_def]
    exact congrArg Complex.re (regularQuarkCorrelator_gaugeLink_smul (gaugeLink q)
      (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) (chiralBasis.end (i, i)) ()
      TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p α)
      ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α α _) Ω x (transversePart p)).symm
  · exact congrArg Complex.re
      (correlatorAtMinusCutoff_gaugeLink_smul q p u _ Λ α α x (transversePart p) Ω).symm

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

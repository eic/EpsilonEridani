/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel.Basic
public import EpsilonEridani.Relativity.LightConeBasis

/-!
# The transverse staple link in the spectator correlator

The staple `TMD.LinkPath.staplePathAtCutoff` cuts both legs at the same minus coordinate `Λ`.
Since the two field points are on the light front, its far segment is purely transverse.
The two longitudinal links are trivial in axial gauge. Deleting the far segment gives the
same correlator as setting the link parameter `q` to zero, with the original fields and
target states. The purely transverse staple and the staple cut at equal leg lengths
have the same complex limit in each spin channel (`tendsto_correlatorTransverseStaple` and
`tendsto_correlator`).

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

open Fermion Fermion.Dirac Filter LightFront Lorentz.Vector MeasureTheory Topology
open LinearMap.BilinForm.LightConeBasis
open scoped InnerProductSpace

local notation "E[" i "," j "]" =>
  Matrix.toLin chiralBasis chiralBasis (Matrix.single i j (1 : ℂ))

local notation "minusCutoffEndpoint" =>
  TMD.LinkPath.cutoffEndpoint (minus (minkowskiAxis 2)) (ofLightFront 0 1 0)

local notation "minusCutoffStaple" =>
  TMD.LinkPath.staplePathAtCutoff (minus (minkowskiAxis 2)) (ofLightFront 0 1 0)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem minusCutoffEndpoint_ofLightFront (Λ t : ℝ) (kT : Transverse) :
    minusCutoffEndpoint Λ (ofLightFront 0 t kT) = ofLightFront 0 Λ kT := by
  rw [TMD.LinkPath.cutoffEndpoint_def, minkowskiAxis_two_minus_eq_minusComponent,
    minusComponent_ofLightFront, ofLightFront_add_smul_minus]

private theorem pathLink_staplePathAtMinusCutoff (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) :
    (gaugeLink q).pathLink (minusCutoffStaple Λ
      (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))) = stapleLink q Λ (0, z.2) := by
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  rw [TMD.LinkPath.pathLink_staplePathAtCutoff_of_isAxialGauge hAxial,
    minusCutoffEndpoint_ofLightFront, minusCutoffEndpoint_ofLightFront,
    stapleLink_def, TMD.LinkPath.cutoffPath_stapleFuture,
    hAxial.pathLink_staplePath_sub_eq_transverseLink, TMD.GaugeLink.transverseLink_def]
  have hshift (kT : Transverse) :
      ofLightFront 0 0 kT + Λ • ofLightFront 0 1 0 = ofLightFront 0 Λ kT := by
    simpa only [sub_zero] using ofLightFront_add_smul_minus 0 0 Λ kT
  simp only [zero_div, neg_zero]
  rw [← hshift (-(2⁻¹ • z.2)), ← hshift (2⁻¹ • z.2)]
  abel_nf

/-- The forward spectator profile using the staple whose two far endpoints have minus
coordinate `Λ`. Its far segment is purely transverse because the fields lie on the light front. -/
def transverseStapleProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) : ℝ × Transverse → ℂ :=
  quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
    (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
    (targetState p α).val (targetState p β).val

theorem transverseStapleProfile_def (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    transverseStapleProfile q p u A Λ α β =
      quarkLightFrontProfileOfLink phaseMul (quarkField p u) A ()
        (fun a b => (gaugeLink q).pathLink (minusCutoffStaple Λ a b))
        (targetState p α).val (targetState p β).val := (rfl)

private theorem transverseStapleProfile_eq_sum_single (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (z : ℝ × Transverse) :
    transverseStapleProfile q p u A Λ α β z =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        transverseStapleProfile q p u E[i,j] Λ α β z := by
  simp only [transverseStapleProfile]
  exact quarkLightFrontProfileOfLink_eq_sum_single phaseMul (quarkField p u) A () _ _ _ z

private theorem integrable_transverseStapleProfile_single (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (Λ : ℝ) (α β : ι) (i j : Fin 4) :
    Integrable (transverseStapleProfile q p u E[i,j] Λ α β) := by
  rw [transverseStapleProfile]
  exact integrable_quarkLightFrontProfileOfLink_staple q p u Λ (α, i) (β, j)
    continuous_const (pathLink_staplePathAtMinusCutoff q Λ)

/-- The profile of the common-minus-cutoff staple is integrable at every cutoff. -/
theorem integrable_transverseStapleProfile (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) :
    Integrable (transverseStapleProfile q p u A Λ α β) := by
  rw [funext (transverseStapleProfile_eq_sum_single q p u A Λ α β)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_transverseStapleProfile_single q p u Λ α β i j).const_mul _

/-- The forward correlator for the staple with both far endpoints at minus coordinate `Λ`. -/
def correlatorTransverseStaple (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT (transverseStapleProfile q p u A Λ α β)

theorem correlatorTransverseStaple_def (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorTransverseStaple q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT (transverseStapleProfile q p u A Λ α β) :=
  (rfl)

/-- The common-minus-cutoff staple and the equal-leg-length staple have the same complex limit. -/
theorem tendsto_correlatorTransverseStaple (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => correlatorTransverseStaple q p u A Λ α β x kT) atTop
      (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
        ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
          (momentumDensity q p x kT * ⟪u (α, i), u (β, j)⟫_ℂ))) := by
  have hComponent (i j : Fin 4) :
      Tendsto (fun Λ => quarkCorrelatorFourier (x * plusComponent p) kT
        (transverseStapleProfile q p u E[i,j] Λ α β)) atTop
        (𝓝 (quarkCorrelatorFourier (x * plusComponent p) kT
          fun z => limitProfile q p u z (α, i) (β, j))) := by
    simp only [transverseStapleProfile_def]
    exact tendsto_quarkCorrelatorFourier_staple q p u (α, i) (β, j) x kT
      (r := fun _ => 0) continuous_const (pathLink_staplePathAtMinusCutoff q)
  have hSum (Λ : ℝ) : correlatorTransverseStaple q p u A Λ α β x kT =
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        quarkCorrelatorFourier (x * plusComponent p) kT
          (transverseStapleProfile q p u E[i,j] Λ α β) := by
    simp only [correlatorTransverseStaple_def, transverseStapleProfile_def]
    refine quarkCorrelatorFourier_profileOfLink_eq_sum_single phaseMul (quarkField p u) A ()
      _ _ _ _ _ ?_
    intro i j
    simpa only [transverseStapleProfile_def] using
      integrable_transverseStapleProfile_single q p u Λ α β i j
  simp only [hSum]
  have h := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (hComponent i j).const_mul (LinearMap.toMatrix chiralBasis chiralBasis A i j)
  simp only [quarkCorrelatorFourier_def, lightFrontFourier_limitProfile,
    Finset.mul_sum, mul_left_comm _ ((16 * (Real.pi : ℂ) ^ 3)⁻¹)] at h ⊢
  exact h

/-- The real part in a diagonal channel has the same limit for both cutoff prescriptions. -/
theorem tendsto_re_correlatorTransverseStaple (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ =>
        (correlatorTransverseStaple q p u (chiralBasis.end (i, i)) Λ α α x kT).re) atTop
      (𝓝 ((16 * Real.pi ^ 3)⁻¹ * (momentumDensity q p x kT * ‖u (α, i)‖ ^ 2))) := by
  have h := tendsto_correlatorTransverseStaple q p u (chiralBasis.end (i, i)) α α x kT
  rw [GPD.sum_toMatrix_chiralBasis_end_mul] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow] using h'

/-- The forward quark correlator with the link on the far staple segment omitted. This adapts
`GTMD.regularQuarkCorrelator_forward` and `GTMD.quarkLightFrontProfile` by using the product of
the two leg links, with the same Fourier normalization, field points and target states. -/
def correlatorWithoutTransverseLink (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  quarkCorrelatorFourier (x * plusComponent p) kT
    (quarkLightFrontProfileOfLink (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) A ()
      (fun a b =>
        gaugeLink q a (minusCutoffEndpoint Λ a) *
          gaugeLink q (minusCutoffEndpoint Λ b) b)
      (targetState p α).val (targetState p β).val)

theorem correlatorWithoutTransverseLink_def (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT =
      quarkCorrelatorFourier (x * plusComponent p) kT
        (quarkLightFrontProfileOfLink (phaseMul (E := E) (p := 2) (μ := volume))
          (quarkField p u) A ()
          (fun a b =>
            gaugeLink q a (minusCutoffEndpoint Λ a) *
              gaugeLink q (minusCutoffEndpoint Λ b) b)
          (targetState p α).val (targetState p β).val) := by
  rw [correlatorWithoutTransverseLink]

/-- Omitting the far-segment link gives the correlator with link parameter zero because both
surviving links are trivial in the model's light-cone gauge. -/
@[simp]
theorem correlatorWithoutTransverseLink_eq_correlator_zero (q : Transverse)
    (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlatorWithoutTransverseLink q p u A Λ α β x kT = correlator 0 p u A Λ α β x kT := by
  rw [correlator_def, regularQuarkCorrelator_forward, correlatorWithoutTransverseLink_def]
  have hAxial := isAxialGauge_gaugeLink q (n := ofLightFront 0 1 0) (by simp)
  have hLink (a b : Lorentz.Vector) :
      gaugeLink q a (minusCutoffEndpoint Λ a) *
          gaugeLink q (minusCutoffEndpoint Λ b) b =
        (gaugeLink 0).pathLink
          (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ a b) := by
    simp only [TMD.LinkPath.cutoffPath_stapleFuture, TMD.GaugeLink.pathLink_staplePath,
      TMD.GaugeLink.transverseLink_def, gaugeLink_zero_apply,
      TMD.LinkPath.cutoffEndpoint_def,
      hAxial.stapleLegs_mul_eq_one (Λ - (minkowskiAxis 2).minus a)
        (Λ - (minkowskiAxis 2).minus b) a b, mul_one]
  congr 2
  funext z
  rw [quarkLightFrontProfile_eq_ofLink]
  simp only [hLink]

/-- At the target transverse momentum in the diagonal channel `(α, i)`, the full staple with
equal leg lengths and the full staple with common minus cutoff have the same real-part limit.
The equal-leg-length correlator can be evaluated in any gauge transform of the spectator
representative, which itself satisfies the Lorenz condition. Deleting the far segment from the
common-minus-cutoff staple in light-cone gauge gives a strictly larger real-part limit when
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
      Tendsto (fun Λ => (correlatorTransverseStaple q p u A Λ α α x (transversePart p)).re)
        atTop (𝓝 full) ∧
      Tendsto (fun Λ => (correlatorWithoutTransverseLink q p u A Λ α α x (transversePart p)).re)
        atTop (𝓝 omitted) ∧ full < omitted := by
  have hk := (momentumDensity_lt_momentumDensity_zero_iff _ _ _ _).1
    (momentumDensity_lt_momentumDensity_zero_at_transversePart hq p x)
  have hComparison := exists_tendsto_re_correlator_lt_re_correlator_zero q p u α i hu x
    (transversePart p) hk
  obtain ⟨full, omitted, hFull, hOmitted, hlt⟩ := hComparison
  have hOmitted' : Tendsto (fun Λ =>
      (correlatorWithoutTransverseLink q p u (chiralBasis.end (i, i)) Λ α α x
        (transversePart p)).re)
      atTop (𝓝 omitted) := by
    simpa only [correlatorWithoutTransverseLink_eq_correlator_zero] using hOmitted
  have hSame := tendsto_nhds_unique hFull
    (tendsto_re_correlator_diagonal q p u α i x (transversePart p))
  have hTransverse := tendsto_re_correlatorTransverseStaple q p u α i x (transversePart p)
  rw [← hSame] at hTransverse
  refine ⟨full, omitted, hFull.congr fun Λ => ?_, hTransverse, hOmitted', hlt⟩
  rw [correlator_def]
  exact congrArg Complex.re (regularQuarkCorrelator_gaugeLink_smul (gaugeLink q)
    (phaseMul (E := E) (p := 2) (μ := volume)) (quarkField p u) (chiralBasis.end (i, i)) ()
    TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p α)
    ((isCutoffLimit_stapleFuture q p u ()).integrable Λ α α _) Ω x (transversePart p)).symm

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

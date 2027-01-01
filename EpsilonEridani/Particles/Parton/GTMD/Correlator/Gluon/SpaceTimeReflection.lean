/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Gluon.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Space-time reflection of gluon correlators

The antiunitary space-time inversion (`PT`) preserves the light-front hyperplane and
four-momenta, and exchanges the two directions of each staple. In a colour basis in which
the antiunitary colour action is complex conjugation, the field-strength amplitudes
`F^{+i}` transform by negative complex conjugation at the reflected point. The two minus
signs cancel in the gluon bilocal. Both gauge links transform by complex conjugation,
so the colour trace is conjugated and the topology (Weizsäcker–Williams or dipole) is
preserved. The transformation of the separation and the antiunitarity together leave the
Fourier arguments unchanged.

As for the regular quark correlator, the field, state and straight-link transformation laws
are inputs in the finite-cutoff field model. The resulting constraint relates the original
and reflected backgrounds, and specializes to a relation within one background when it
is invariant under the reflection. The transverse contraction also conjugates the
polarization coefficients, so imaginary antisymmetric and real symmetric projections
have opposite conjugation signs.

## References

* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark
  and gluon for a spin-1/2 target*, JHEP 09 (2013) 138, arXiv:1307.4497, §3.
* `GTMD.quarkLightFrontProfile_spaceTimeReflection` and
  `GTMD.regularQuarkCorrelator_spaceTimeReflection` give the corresponding quark laws.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector LightFront Matrix
open scoped ComplexConjugate Matrix PauliMatrix

variable {c H G : Type*} [Fintype c] [DecidableEq c] [AddCommGroup H] [Module ℂ H] [Group G]
  {W W' : TMD.GaugeLink Lorentz.Vector G} (ρ : G →* unitaryGroup c ℂ)
  {F F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ} (L : GluonLinkTopology)
  {θ : G →* G} (hρ : ∀ g, (ρ (θ g) : Matrix c c ℂ) = (ρ g : Matrix c c ℂ).map (starRingEnd ℂ))
  (hW : ∀ a b, W' (-a) (-b) = θ (W a b))
  {Θ : H →ₗ⋆[ℂ] H}
  (hF : ∀ a i w, F' (-a) i (Θ w) = -(F a i w).map (starRingEnd ℂ))

include hρ hW hF

/-- Space-time reflection conjugates the colour trace and reverses the two staples. -/
theorem gluonBilocal_spaceTimeReflection (n : Lorentz.Vector) (Λ : ℝ)
    (a b : Lorentz.Vector) (i j : Fin 2) (v u : H) :
    gluonBilocal W' ρ F' L.reverse n Λ (-a) (-b) i j (Θ v) (Θ u) =
      conj (gluonBilocal W ρ F L n Λ a b i j v u) := by
  rw [gluonBilocal_def, gluonBilocal_def, GluonLinkTopology.firstPath_reverse,
    GluonLinkTopology.secondPath_reverse,
    TMD.LinkPath.pathLink_cutoffPath_reverse_of_map_neg W W' θ hW,
    TMD.LinkPath.pathLink_cutoffPath_reverse_of_map_neg W W' θ hW, hF, hF, hρ, hρ]
  simp only [conjTranspose_neg, neg_mul, mul_neg, neg_neg]
  rw [AddMonoidHom.map_trace (starRingEnd ℂ)]
  simp only [Matrix.map_mul, Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl)]

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (hΘ : ∀ a w, T (Multiplicative.ofAdd a) (Θ w) = Θ (T (Multiplicative.ofAdd (-a)) w))
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

/-- The reflected light-front profile is the conjugate of the original profile at the
opposite separation, with both staples reversed and the transverse indices unchanged. -/
theorem gluonLightFrontProfile_spaceTimeReflection (i j : Fin 2) (z : ℝ × Transverse) :
    gluonLightFrontProfile W' ρ F' L.reverse Λ (v.mapAntilinear Θ hΘ)
        (u.mapAntilinear Θ hΘ) i j z =
      conj (gluonLightFrontProfile W ρ F L Λ v u i j (-z)) := by
  simpa only [gluonLightFrontProfile_def, MomentumEigenstate.val_mapAntilinear, Prod.fst_neg,
    Prod.snd_neg, neg_div, neg_neg, _root_.smul_neg, ofLightFront_zero_left_neg] using
    gluonBilocal_spaceTimeReflection ρ L hρ hW hF (ofLightFront 0 1 0) Λ
      (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))
      (-ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) i j v.val u.val

/-- Space-time reflection preserves integrability of the light-front profile. -/
theorem integrable_gluonLightFrontProfile_spaceTimeReflection {i j : Fin 2}
    (h : Integrable (gluonLightFrontProfile W ρ F L Λ v u i j)) :
    Integrable (gluonLightFrontProfile W' ρ F' L.reverse Λ (v.mapAntilinear Θ hΘ)
      (u.mapAntilinear Θ hΘ) i j) := by
  have : (volume : Measure (ℝ × Transverse)).IsNegInvariant := TauCeti.isNegInvariant_volume_prod
  exact h.of_eq_conj_neg
    (gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ v u i j)

/-- Under space-time reflection, reversing both staples conjugates the regular gluon
correlator at the same `x` and `kT`, with unchanged external four-momenta. -/
theorem regularGluonCorrelator_spaceTimeReflection {i j : Fin 2}
    (h : Integrable (gluonLightFrontProfile W ρ F L Λ v u i j)) (x : ℝ) (kT : Transverse) :
    regularGluonCorrelator W' ρ F' L.reverse Λ (v.mapAntilinear Θ hΘ) (u.mapAntilinear Θ hΘ)
        i j (integrable_gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ v u h)
        x kT =
      conj (regularGluonCorrelator W ρ F L Λ v u i j h x kT) :=
  regularGluonCorrelator_eq_conj_of_profile_eq_conj_neg W ρ F L Λ v u h _ rfl
    (Filter.Eventually.of_forall
      (gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ v u i j)) x kT

variable {ι κ : Type*}

/-- The space-time reflection law for the full hadron-helicity matrix, retaining the two
transverse field-strength indices. -/
theorem regularGluonCorrelatorMatrix_spaceTimeReflection
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorMatrix W' ρ F' L.reverse Λ (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) i j
        (fun a b => integrable_gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ
          (vs a) (us b) (h a b)) x kT =
      (regularGluonCorrelatorMatrix W ρ F L Λ vs us i j h x kT).map (starRingEnd ℂ) := by
  ext a b
  simp only [regularGluonCorrelatorMatrix_apply, Matrix.map_apply]
  exact regularGluonCorrelator_spaceTimeReflection ρ L hρ hW hF hΘ Λ (vs a) (us b) (h a b) x kT

/-- Combining the reflection law with hermiticity gives a transpose relation, exchanging
both external hadrons and the two transverse indices in the original correlator. -/
theorem regularGluonCorrelatorMatrix_spaceTimeReflection_eq_transpose
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorMatrix W' ρ F' L.reverse Λ (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) i j
        (fun a b => integrable_gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ
          (vs a) (us b) (h a b)) x kT =
      (regularGluonCorrelatorMatrix W ρ F L Λ us vs j i
        (fun b a => integrable_gluonLightFrontProfile_swap W ρ F L Λ (vs a) (us b) (h a b))
        x kT)ᵀ := by
  rw [regularGluonCorrelatorMatrix_spaceTimeReflection ρ L hρ hW hF hΘ Λ vs us i j h x kT,
    regularGluonCorrelatorMatrix_swap W ρ F L Λ vs us i j h x kT]
  ext a b
  simp [Matrix.conjTranspose_apply]

/-- Reversing both Weizsäcker–Williams staples under space-time reflection conjugates
the hadron-helicity matrix. -/
theorem weizsaeckerWilliamsCorrelator_spaceTimeReflection
    (future : Bool) (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (i j : Fin 2) (h : ∀ a b, Integrable
      (gluonLightFrontProfile W ρ F (.weizsaeckerWilliams future) Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    weizsaeckerWilliamsCorrelator W' ρ F' Λ (!future) (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) i j
        (fun a b => by
          simpa only [GluonLinkTopology.reverse_weizsaeckerWilliams] using
            integrable_gluonLightFrontProfile_spaceTimeReflection ρ
              (.weizsaeckerWilliams future) hρ hW hF hΘ Λ (vs a) (us b) (h a b)) x kT =
      (weizsaeckerWilliamsCorrelator W ρ F Λ future vs us i j h x kT).map (starRingEnd ℂ) := by
  simp only [weizsaeckerWilliamsCorrelator_def]
  convert regularGluonCorrelatorMatrix_spaceTimeReflection ρ (.weizsaeckerWilliams future)
    hρ hW hF hΘ Λ vs us i j h x kT using 2
  rw [GluonLinkTopology.reverse_weizsaeckerWilliams]

/-- Space-time reflection and hermiticity relate Weizsäcker–Williams correlators with
opposite staple orientations by transposition and exchange of the hadrons and transverse indices. -/
theorem weizsaeckerWilliamsCorrelator_spaceTimeReflection_eq_transpose
    (future : Bool) (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (i j : Fin 2) (h : ∀ a b, Integrable
      (gluonLightFrontProfile W ρ F (.weizsaeckerWilliams future) Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    weizsaeckerWilliamsCorrelator W' ρ F' Λ (!future) (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) i j
        (fun a b => by
          simpa only [GluonLinkTopology.reverse_weizsaeckerWilliams] using
            integrable_gluonLightFrontProfile_spaceTimeReflection ρ
              (.weizsaeckerWilliams future) hρ hW hF hΘ Λ (vs a) (us b) (h a b)) x kT =
      (weizsaeckerWilliamsCorrelator W ρ F Λ future us vs j i
        (fun b a => integrable_gluonLightFrontProfile_swap W ρ F (.weizsaeckerWilliams future)
          Λ (vs a) (us b) (h a b)) x kT)ᵀ := by
  simp only [weizsaeckerWilliamsCorrelator_def]
  convert regularGluonCorrelatorMatrix_spaceTimeReflection_eq_transpose ρ
    (.weizsaeckerWilliams future) hρ hW hF hΘ Λ vs us i j h x kT using 2
  rw [GluonLinkTopology.reverse_weizsaeckerWilliams]

/-- Reversing both dipole staples under space-time reflection conjugates
the hadron-helicity matrix. -/
theorem dipoleCorrelator_spaceTimeReflection
    (future : Bool) (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (i j : Fin 2) (h : ∀ a b, Integrable
      (gluonLightFrontProfile W ρ F (.dipole future) Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    dipoleCorrelator W' ρ F' Λ (!future) (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) i j
        (fun a b => by
          simpa only [GluonLinkTopology.reverse_dipole] using
            integrable_gluonLightFrontProfile_spaceTimeReflection ρ
              (.dipole future) hρ hW hF hΘ Λ (vs a) (us b) (h a b)) x kT =
      (dipoleCorrelator W ρ F Λ future vs us i j h x kT).map (starRingEnd ℂ) := by
  simp only [dipoleCorrelator_def]
  convert regularGluonCorrelatorMatrix_spaceTimeReflection ρ (.dipole future) hρ hW hF hΘ Λ
    vs us i j h x kT using 2
  rw [GluonLinkTopology.reverse_dipole]

/-- Space-time reflection and hermiticity relate dipole correlators with opposite first-staple
orientations by transposition and exchange of the hadrons and transverse indices. -/
theorem dipoleCorrelator_spaceTimeReflection_eq_transpose
    (future : Bool) (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (i j : Fin 2) (h : ∀ a b, Integrable
      (gluonLightFrontProfile W ρ F (.dipole future) Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    dipoleCorrelator W' ρ F' Λ (!future) (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) i j
        (fun a b => by
          simpa only [GluonLinkTopology.reverse_dipole] using
            integrable_gluonLightFrontProfile_spaceTimeReflection ρ
              (.dipole future) hρ hW hF hΘ Λ (vs a) (us b) (h a b)) x kT =
      (dipoleCorrelator W ρ F Λ future us vs j i
        (fun b a => integrable_gluonLightFrontProfile_swap W ρ F (.dipole future)
          Λ (vs a) (us b) (h a b)) x kT)ᵀ := by
  simp only [dipoleCorrelator_def]
  convert regularGluonCorrelatorMatrix_spaceTimeReflection_eq_transpose ρ (.dipole future)
    hρ hW hF hΘ Λ vs us i j h x kT using 2
  rw [GluonLinkTopology.reverse_dipole]

/-- Reflection of a polarized gluon correlator conjugates the polarization coefficients
as well as the helicity matrix. -/
theorem regularGluonCorrelatorContract_spaceTimeReflection
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L.reverse Λ (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) (A.map (starRingEnd ℂ))
        (fun i j a b => integrable_gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ
          (vs a) (us b) (h i j a b)) x kT =
      (regularGluonCorrelatorContract W ρ F L Λ vs us A h x kT).map (starRingEnd ℂ) := by
  ext a b
  simp only [regularGluonCorrelatorContract_def, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, regularGluonCorrelatorMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [regularGluonCorrelator_spaceTimeReflection ρ L hρ hW hF hΘ Λ
    (vs a) (us b) (h i j a b) x kT]

/-- The unpolarized trace conjugates under the reversal of both staples. -/
theorem regularGluonCorrelatorContract_one_spaceTimeReflection
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L.reverse Λ (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) 1
        (fun i j a b => integrable_gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ
          (vs a) (us b) (h i j a b)) x kT =
      (regularGluonCorrelatorContract W ρ F L Λ vs us 1 h x kT).map (starRingEnd ℂ) := by
  simpa only [Matrix.map_one _ (map_zero _) (map_one _)] using
    regularGluonCorrelatorContract_spaceTimeReflection ρ L hρ hW hF hΘ Λ vs us 1 h x kT

/-- The gluon helicity projection acquires a minus sign under space-time reflection,
relative to the conjugate of the original projection. -/
theorem regularGluonCorrelatorContract_σ2_spaceTimeReflection
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L.reverse Λ (fun a => (vs a).mapAntilinear Θ hΘ)
        (fun b => (us b).mapAntilinear Θ hΘ) σ2
        (fun i j a b => integrable_gluonLightFrontProfile_spaceTimeReflection ρ L hρ hW hF hΘ Λ
          (vs a) (us b) (h i j a b)) x kT =
      -(regularGluonCorrelatorContract W ρ F L Λ vs us σ2 h x kT).map (starRingEnd ℂ) := by
  have he := regularGluonCorrelatorContract_spaceTimeReflection ρ L hρ hW hF hΘ Λ
    vs us σ2 h x kT
  rw [PauliMatrix.map_starRingEnd_σ2, regularGluonCorrelatorContract_neg] at he
  exact neg_eq_iff_eq_neg.mp he

end EpsilonEridani.Particles.Parton.GTMD

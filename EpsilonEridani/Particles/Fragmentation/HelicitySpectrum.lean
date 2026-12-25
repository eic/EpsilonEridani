/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Function.AEEqOfIntegralExtensions
public import EpsilonEridani.Particles.Fragmentation.Collinear
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Positivity of the fragmentation helicity matrix from the final-state sum

For the fragmentation of a quark into a hadron with spin, the amplitudes
`A_{Λλ}(X) = ⟨0| ψ_λ |h_Λ X⟩` of `EpsilonEridani.Particles.Fragmentation.FragCorrelator` depend on
a helicity label `a = (Λ, λ)`: the helicity `Λ` of the observed hadron and the helicity `λ` of the
good quark-field component. The helicity matrix is the final-state sum of the products of these
amplitudes,

`ρ_{ab} = ∑_X ⟨A_a(X), A_b(X)⟩`,

with the spin-colour pairing of the projected amplitudes. Every term is a rank-one positive
semidefinite matrix, so the sum is positive semidefinite. This is the field-theoretic origin of the
positivity which `EpsilonEridani.Particles.Parton.PDF.SpinDensityC` takes as a field, and from
which `EpsilonEridani.Particles.Fragmentation.Positivity` derives `|G₁L| ≤ D₁` and the Soffer-type
bound `2 ‖H₁‖ ≤ D₁ + G₁L` in the helicity basis `idxPP, idxPM, idxMP, idxMM` (`ι = Fin 4`).

The amplitudes are labelled by an arbitrary type `ι`, and the final states form a measure space
`(X, μ)` as in `FragCorrelator.spectralMeasure`. Restricting the final-state sum to the states whose
momentum fraction `z = 1 / ((P_h + P_X) · n)` lies in a set `t`, with the collinear quark weight
`z ^ 3` of `FragCorrelator.collinearDensity`, gives the matrix
`FragCorrelator.helicityFractionMatrix t`. It is positive semidefinite for every `t`
(`FragCorrelator.posSemidef_helicityFractionMatrix`), and its diagonal entries are the weights of
`FragCorrelator.collinearDensity` of the single helicity amplitudes
(`FragCorrelator.helicityFractionMatrix_apply_self`).

The helicity matrix at a single momentum fraction is a density `ρ(z)` of these matrices on `(0, 1]`.
At almost every `z` it is positive semidefinite
(`FragCorrelator.ae_posSemidef_of_setIntegral_eq_helicityFractionMatrix`), by the matrix analogue
`MeasureTheory.ae_posSemidef_of_forall_setIntegral_posSemidef` of the recovery of the sign of a
function from its set integrals. Its diagonal entries are almost everywhere the collinear densities
of the single helicity amplitudes (`FragCorrelator.ae_eq_collinearDensity_of_setIntegral_eq`).
The existence of the density, that is the absolute continuity of the matrix-valued spectrum, is an
analytic hypothesis, as it is for `FragCorrelator.collinearDensity`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 12.
* A. Bacchetta, M. Boglione, A. Henneman and P. J. Mulders, *Bounds on transverse momentum
  dependent distribution and fragmentation functions*, Phys. Rev. Lett. **85** (2000) 712
  (arXiv:hep-ph/9912490).
* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. **91** (2016)
  136–202, arXiv:1607.02521, §2.
-/

public section

noncomputable section

open MeasureTheory Set Matrix Lorentz.Vector
open scoped InnerProductSpace ComplexOrder

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

variable {Hadron Flavor X ι E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    (K : FragCorrelator Hadron Flavor) (μ : Measure X) (r : X → Lorentz.Vector)
    (A : ι → FragCorrelator Hadron Flavor → ℝ → X → E)

/-- The helicity matrix of the final states whose momentum fraction lies in `t`: the entry at
`(a, b)` is the final-state sum of `z ^ 3 ⟪A_a, A_b⟫` over the states with fraction `z ∈ t`, where
`A_a` is the amplitude with helicity label `a` at the origin. The weight `z ^ 3` is the collinear
quark weight of `collinearDensity`. -/
def helicityFractionMatrix (t : Set ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => ∫ x in (fun x => K.fraction (r x)) ⁻¹' t,
    (K.fraction (r x) : ℂ) ^ 3 * ⟪A a K 0 x, A b K 0 x⟫_ℂ ∂μ

/-- The entries of the helicity matrix as final-state sums. -/
theorem helicityFractionMatrix_apply (t : Set ℝ) (a b : ι) :
    K.helicityFractionMatrix μ r A t a b = ∫ x in (fun x => K.fraction (r x)) ⁻¹' t,
      (K.fraction (r x) : ℂ) ^ 3 * ⟪A a K 0 x, A b K 0 x⟫_ℂ ∂μ := (rfl)

/-- The diagonal entries of the helicity matrix are the `z ^ 3`-weighted final-state sums of the
squared single-helicity amplitudes, the weights of `collinearDensity`. -/
theorem helicityFractionMatrix_apply_self (t : Set ℝ) (a : ι) :
    K.helicityFractionMatrix μ r A t a a = ((∫ x in (fun x => K.fraction (r x)) ⁻¹' t,
      K.fraction (r x) ^ 3 * ‖A a K 0 x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [helicityFractionMatrix_apply, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K]

/-- The `z ^ 3`-weighted pairing of two square-integrable amplitudes is integrable over the final
states, since the momentum fraction of every physical final state lies in `(0, 1]`. -/
theorem integrable_fraction_pow_three_mul_inner (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x)) {a b : ι} (ha : MemLp (A a K 0) 2 μ)
    (hb : MemLp (A b K 0) 2 μ) :
    Integrable (fun x => (K.fraction (r x) : ℂ) ^ 3 * ⟪A a K 0 x, A b K 0 x⟫_ℂ) μ := by
  have hinner : Integrable (fun x => ⟪A a K 0 x, A b K 0 x⟫_ℂ) μ :=
    (L2.integrable_inner (𝕜 := ℂ) ha.toLp hb.toLp).congr <| by
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hxa hxb
      rw [hxa, hxb]
  have hmeas : Measurable fun x => (K.fraction (r x) : ℂ) ^ 3 :=
    (Complex.measurable_ofReal.comp (K.measurable_fraction_comp hr)).pow_const 3
  refine hinner.bdd_mul (c := 1) hmeas.aestronglyMeasurable ?_
  filter_upwards [hX] with x hx
  have hz := K.fraction_mem_Ioc hx
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz.1.le]
  exact pow_le_one₀ hz.1.le hz.2

/-- **The final-state sum makes the helicity matrix positive semidefinite.** For square-integrable
helicity amplitudes and a spectrum of physical final states, the helicity matrix of the states with
momentum fraction in any set `t` is positive semidefinite: it is the integral of the rank-one Gram
matrices of the amplitudes of the single final states, with the non-negative weight `z ^ 3`. -/
theorem posSemidef_helicityFractionMatrix (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x)) (hA : ∀ a, MemLp (A a K 0) 2 μ) (t : Set ℝ) :
    (K.helicityFractionMatrix μ r A t).PosSemidef := by
  refine TauCeti.posSemidef_integral
    (M := fun x => ((K.fraction (r x) : ℂ) ^ 3) • gram ℂ fun a => A a K 0 x) ?_
    fun a b => (K.integrable_fraction_pow_three_mul_inner μ r A hr hX (hA a) (hA b)).restrict
  refine ae_restrict_of_ae ?_
  filter_upwards [hX] with x hx
  exact (posSemidef_gram ℂ _).smul
    (by exact_mod_cast pow_nonneg (K.fraction_mem_Ioc hx).1.le 3)

/-- **The helicity matrix at a single momentum fraction is positive semidefinite.** If `ρ` is a
density on `(0, 1]` of the helicity matrices of the final-state sum, in the sense that its
entrywise integral over `t ∩ (0, 1]` is `helicityFractionMatrix t` for every measurable `t`, then
`ρ z` is positive semidefinite for almost every `z ∈ (0, 1]`. -/
theorem ae_posSemidef_of_setIntegral_eq_helicityFractionMatrix [Finite ι]
    (hr : Measurable fun x => K.frequency (r x)) (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    (hA : ∀ a, MemLp (A a K 0) 2 μ) {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : ∀ a b, IntegrableOn (fun z => ρ z a b) (Ioc 0 1))
    (hdens : ∀ t, MeasurableSet t → ∀ a b,
      ∫ z in t ∩ Ioc 0 1, ρ z a b = K.helicityFractionMatrix μ r A t a b) :
    ∀ᵐ z ∂volume.restrict (Ioc 0 1), (ρ z).PosSemidef := by
  refine ae_posSemidef_of_forall_setIntegral_posSemidef hρ fun t ht _ => ?_
  convert K.posSemidef_helicityFractionMatrix μ r A hr hX hA t using 1
  ext a b
  rw [Matrix.of_apply, Measure.restrict_restrict ht, hdens t ht]

/-- **The diagonal of the helicity density is the collinear density of the single helicity
amplitudes.** If `ρ` is a density on `(0, 1]` of the helicity matrices of the final-state sum at the
diagonal entry `(a, a)`, then that entry agrees almost everywhere on `(0, 1]` with
`collinearDensity` of the amplitude `A a`, whenever the fraction spectrum of `A a` has a density. -/
theorem ae_eq_collinearDensity_of_setIntegral_eq (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x)) {a : ι} (ha : MemLp (A a K 0) 2 μ)
    [SigmaFinite (K.fractionMeasure μ r (A a))]
    (hac : K.fractionMeasure μ r (A a) ≪ volume.restrict (Ioc (0 : ℝ) 1))
    {ρ : ℝ → Matrix ι ι ℂ} (hρ : IntegrableOn (fun z => ρ z a a) (Ioc 0 1))
    (hdens : ∀ t, MeasurableSet t →
      ∫ z in t ∩ Ioc 0 1, ρ z a a = K.helicityFractionMatrix μ r A t a a) :
    (fun z => ρ z a a) =ᵐ[volume.restrict (Ioc 0 1)]
      fun z => (K.collinearDensity μ r (A a) z : ℂ) := by
  have hfrac := K.measurable_fraction_comp hr
  have hw : AEMeasurable (K.stateWeight (A a)) μ :=
    (ha.aestronglyMeasurable.nnNorm.aemeasurable.pow_const 2).congr
      (ae_of_all _ fun x => (K.stateWeight_def (A a) x).symm)
  -- The `z ^ 3`-weighted squared amplitude is integrable over the final states.
  have hint : Integrable (fun x => ‖A a K 0 x‖ ^ 2 * K.fraction (r x) ^ 3) μ :=
    (K.integrable_fraction_pow_three_mul_inner μ r A hr hX ha ha).re.congr
      (ae_of_all _ fun x => by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, mul_comm])
  have hD : IntegrableOn (K.collinearDensity μ r (A a)) (Ioc 0 1) := by
    simpa using (K.integrableOn_collinearDensity_smul_iff μ r (A a) hr hw hac
      (f := fun _ => (1 : ℝ)) aestronglyMeasurable_const).2 (by simpa using hint)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hρ hD.ofReal fun t ht _ => ?_
  rw [Measure.restrict_restrict ht, hdens t ht, helicityFractionMatrix_apply_self,
    integral_complex_ofReal]
  congr 1
  -- Both sides are the final-state sum over the states with fraction in `t`.
  have hind := K.setIntegral_collinearDensity_smul μ r (A a) hr hw hac
    (f := t.indicator fun _ => (1 : ℝ)) (measurable_const.indicator ht).aestronglyMeasurable
  symm
  calc ∫ z in t ∩ Ioc 0 1, K.collinearDensity μ r (A a) z
      = ∫ z in Ioc 0 1, K.collinearDensity μ r (A a) z • t.indicator (fun _ => (1 : ℝ)) z := by
        rw [inter_comm, ← setIntegral_indicator ht]
        congr with z
        by_cases hz : z ∈ t <;> simp [hz]
    _ = ∫ x, ‖A a K 0 x‖ ^ 2 • K.fraction (r x) ^ 3 •
          t.indicator (fun _ => (1 : ℝ)) (K.fraction (r x)) ∂μ := hind
    _ = _ := by
        rw [← integral_indicator (hfrac ht)]
        congr with x
        by_cases hx : K.fraction (r x) ∈ t <;> simp [hx, mul_comm]

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation

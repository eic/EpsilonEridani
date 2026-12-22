/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import EpsilonEridani.Mathematics.Analysis.Fourier.Parity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ZeroAtInfty
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Equal-time quark profiles and quasi-distributions

In a frame with spatial quantization axis `i`, the straight-link bilocal has fields at
`-(z/2) eᵢ` and `(z/2) eᵢ`. The insertion `A` includes the Dirac matrix and the chosen
kinematic normalization. For a vector current contracted with a vector `w` this is
`γ⁰ γ·w / (2 P·w)`, expressed by `vectorSpinInsertion` on the rescaled vector. The temporal
and longitudinal choices of `w` give the two usual vector channels. The external colour link
and its representation are those of `GPD.quarkBilocal`; the field and link data are supplied
at the chosen regularization and renormalization parameters.

For a normalized matrix-element profile `m(z)` at longitudinal momentum `P`, the momentum
fraction is Fourier conjugate to the signed dimensionless separation `-P z`, with phase
`exp(-i x P z)` in agreement with the light-cone phase `exp(i x (P·z))`. In Mathlib's frequency
convention this is the Fourier transform of `m(2π t/P)`. The Jacobian in the separation
integral is `|P|/(2π)`. The integral over the full momentum-fraction line recovers `m(0)`
under Fourier inversion hypotheses. A Gaussian separation profile gives an explicit example
with support on the full real line at every nonzero finite longitudinal momentum.

## References

* X. Ji, *Parton physics on a Euclidean lattice*, Phys. Rev. Lett. 110 (2013) 262002.
* X. Ji, Y.-S. Liu, Y. Liu, J.-H. Zhang and Y. Zhao, *Large-momentum effective theory*,
  Rev. Mod. Phys. 93 (2021) 035005, Sections II and III.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Quasi

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac Filter
open scoped FourierTransform SchwartzMap ComplexConjugate Topology

section Bilocal

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : Particles.Parton.TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] Particles.Parton.QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor) {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
  {p : Lorentz.Vector} (u : MomentumEigenstate T p) (i : Fin 3)

/-- Forward straight-link quark matrix element at symmetric equal-time endpoints separated by
`z` in spatial direction `i`. The normalization of the chosen Dirac insertion is included in
`A`. The state `u` has hadron momentum `p`. -/
def quarkEqualTimeProfile (z : ℝ) : ℂ :=
  Particles.Parton.GPD.quarkBilocal W ρ ψ A f (-(z / 2) • basis (Sum.inr i))
    ((z / 2) • basis (Sum.inr i)) u.val u.val

/-- The equal-time profile in terms of the straight-link bilocal. -/
theorem quarkEqualTimeProfile_def (z : ℝ) :
    quarkEqualTimeProfile W ρ ψ A f u i z =
      Particles.Parton.GPD.quarkBilocal W ρ ψ A f (-(z / 2) • basis (Sum.inr i))
        ((z / 2) • basis (Sum.inr i)) u.val u.val := (rfl)

/-- At zero separation the straight link is the identity and the forward matrix element is
local, independent of the chosen separation direction. -/
@[simp]
theorem quarkEqualTimeProfile_zero :
    quarkEqualTimeProfile W ρ ψ A f u i 0 =
      Particles.Parton.GPD.quarkBilocalOfLink ρ ψ A f 1 0 0 u.val u.val := by
  simp [quarkEqualTimeProfile_def, Particles.Parton.GPD.quarkBilocal_def]

/-- Exchanging the equal-time endpoints and taking the chiral adjoint conjugates the profile. -/
theorem quarkEqualTimeProfile_swap (z : ℝ) :
    quarkEqualTimeProfile W ρ ψ (chiralAdjoint A) f u i (-z) =
      conj (quarkEqualTimeProfile W ρ ψ A f u i z) := by
  simpa only [quarkEqualTimeProfile_def, neg_div, neg_neg] using
    Particles.Parton.GPD.quarkBilocal_swap W ρ ψ A f
      (-(z / 2) • basis (Sum.inr i)) ((z / 2) • basis (Sum.inr i)) u.val u.val

/-- A self-adjoint spin insertion gives a Hermitian profile in the separation variable. -/
theorem quarkEqualTimeProfile_neg_eq_conj (hA : chiralAdjoint A = A) (z : ℝ) :
    quarkEqualTimeProfile W ρ ψ A f u i (-z) = conj (quarkEqualTimeProfile W ρ ψ A f u i z) := by
  simpa only [hA] using quarkEqualTimeProfile_swap W ρ ψ A f u i z

/-- Rescaling the spin insertion rescales the equal-time profile. -/
@[simp]
theorem quarkEqualTimeProfile_smul_spin (c : ℂ) (z : ℝ) :
    quarkEqualTimeProfile W ρ ψ (c • A) f u i z =
      c * quarkEqualTimeProfile W ρ ψ A f u i z := by
  simp [quarkEqualTimeProfile_def]

/-- The forward equal-time profile is invariant under a simultaneous gauge transformation of
its fields and straight link. -/
@[simp]
theorem quarkEqualTimeProfile_gaugeLink_smul (Ω : Lorentz.Vector → G) (z : ℝ) :
    quarkEqualTimeProfile (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f u i z = quarkEqualTimeProfile W ρ ψ A f u i z := by
  simp [quarkEqualTimeProfile_def]

end Bilocal

/-- Quasi-distribution of a normalized equal-time matrix-element profile `m` at longitudinal
momentum `P`. Its physical use is at nonzero `P` with an integrable profile. The variable
`x` is the signed momentum fraction. -/
def quasiDistribution (P : ℝ) (m : ℝ → ℂ) : ℝ → ℂ :=
  𝓕 (fun t : ℝ => m ((2 * Real.pi / P) * t))

/-- The quasi-distribution is the Fourier transform in dimensionless separation. -/
theorem quasiDistribution_def (P : ℝ) (m : ℝ → ℂ) :
    quasiDistribution P m = 𝓕 (fun t : ℝ => m ((2 * Real.pi / P) * t)) := (rfl)

/-- The momentum-dependent normalization converts the ordinary Fourier transform in physical
separation to the transform in momentum fraction. -/
theorem quasiDistribution_eq_fourier (P : ℝ) (m : ℝ → ℂ) (x : ℝ) :
    quasiDistribution P m x = (|P| / (2 * Real.pi) : ℝ) • 𝓕 m (P * x / (2 * Real.pi)) := by
  rw [quasiDistribution_def]
  have h := TauCeti.fourier_comp_smul m (2 * Real.pi / P) x
  simpa only [smul_eq_mul, Module.finrank_self, pow_one, abs_div,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), inv_div, div_mul_eq_mul_div] using h

/-- In physical separation the Fourier phase is `exp(-i x P z)` and the measure carries the
Jacobian `|P|/(2π)`. -/
theorem quasiDistribution_eq_integral (P : ℝ) (m : ℝ → ℂ) (x : ℝ) :
    quasiDistribution P m x = (|P| / (2 * Real.pi) : ℝ) •
      ∫ z : ℝ, Complex.exp (↑(-(x * P * z)) * Complex.I) * m z := by
  rw [quasiDistribution_eq_fourier, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  have hphase : -2 * Real.pi * z * (P * x / (2 * Real.pi)) = -(x * P * z) := by
    field_simp [Real.pi_ne_zero]
  rw [hphase]

variable {P : ℝ} {m : ℝ → ℂ}

/-- The quasi-distribution is additive on integrable profiles. -/
theorem quasiDistribution_add {n : ℝ → ℂ} (hm : Integrable m) (hn : Integrable n) :
    quasiDistribution P (m + n) = quasiDistribution P m + quasiDistribution P n := by
  ext x
  simp only [quasiDistribution_eq_fourier, hm.fourier_add hn, Pi.add_apply, _root_.smul_add]

/-- Scalar multiplication of the profile rescales the quasi-distribution. -/
@[simp]
theorem quasiDistribution_smul (c : ℂ) :
    quasiDistribution P (c • m) = c • quasiDistribution P m :=
  Real.fourier_const_smul c (fun t : ℝ => m ((2 * Real.pi / P) * t))

/-- Negating the profile negates the quasi-distribution. -/
@[simp]
theorem quasiDistribution_neg : quasiDistribution P (-m) = -quasiDistribution P m :=
  Real.fourier_neg (fun t : ℝ => m ((2 * Real.pi / P) * t))

/-- The quasi-distribution of a difference of integrable profiles is the difference of their
quasi-distributions. -/
theorem quasiDistribution_sub {n : ℝ → ℂ} (hm : Integrable m) (hn : Integrable n) :
    quasiDistribution P (m - n) = quasiDistribution P m - quasiDistribution P n := by
  ext x
  simp only [quasiDistribution_eq_fourier, hm.fourier_sub hn, Pi.sub_apply, _root_.smul_sub]

private theorem integrable_rescaledProfile (hp : P ≠ 0) (hm : Integrable m) :
    Integrable (fun t : ℝ => m ((2 * Real.pi / P) * t)) :=
  hm.comp_mul_left' (div_ne_zero (by positivity) hp)

/-- At nonzero momentum, the quasi-distribution is integrable exactly when the physical
separation Fourier transform is integrable. -/
theorem integrable_quasiDistribution_iff (hp : P ≠ 0) :
    Integrable (quasiDistribution P m) ↔ Integrable (𝓕 m) := by
  have hq : quasiDistribution P m = fun x : ℝ =>
      (|P| / (2 * Real.pi) : ℝ) • 𝓕 m (P * x / (2 * Real.pi)) :=
    funext (quasiDistribution_eq_fourier P m)
  rw [hq, integrable_fun_smul_iff (div_ne_zero (abs_ne_zero.mpr hp) (by positivity))]
  have he : (fun x : ℝ => 𝓕 m (P * x / (2 * Real.pi))) =
      fun x : ℝ => 𝓕 m ((P / (2 * Real.pi)) * x) := by
    funext x
    rw [div_mul_eq_mul_div]
  rw [he, integrable_comp_mul_left_iff _ (div_ne_zero hp (by positivity))]

/-- The quasi-distribution is continuous in the momentum fraction. -/
theorem continuous_quasiDistribution : Continuous (quasiDistribution P m) :=
  (Real.uniformContinuous_fourier _).continuous

/-- The regular quasi-distribution vanishes at large absolute momentum fraction, by the
Riemann–Lebesgue lemma. -/
theorem tendsto_quasiDistribution_cocompact (P : ℝ) (m : ℝ → ℂ) :
    Tendsto (quasiDistribution P m) (cocompact ℝ) (𝓝 0) := by
  rw [quasiDistribution_def]
  exact Real.zero_at_infty_fourier _

/-- Reflecting the momentum fraction is equivalent to reflecting the separation profile. -/
theorem quasiDistribution_neg_apply (x : ℝ) :
    quasiDistribution P m (-x) = quasiDistribution P (fun z => m (-z)) x := by
  rw [quasiDistribution_def, fourier_neg_apply, quasiDistribution_def]
  simp only [mul_neg]

/-- Conjugating a quasi-distribution corresponds to conjugating and reflecting its profile. -/
theorem conj_quasiDistribution (x : ℝ) :
    conj (quasiDistribution P m x) = quasiDistribution P (fun z => conj (m (-z))) x := by
  rw [← quasiDistribution_neg_apply (m := fun z => conj (m z))]
  rw [quasiDistribution_def, quasiDistribution_def]
  simpa only [neg_neg, Pi.star_def, starRingEnd_apply] using
    (Real.fourier_star_apply (fun t : ℝ => m ((2 * Real.pi / P) * t)) (-x)).symm

/-- Hermiticity in separation gives a real-valued quasi-distribution. -/
theorem conj_quasiDistribution_eq_self (hm : ∀ z, m (-z) = conj (m z)) (x : ℝ) :
    conj (quasiDistribution P m x) = quasiDistribution P m x := by
  rw [conj_quasiDistribution, show (fun z => conj (m (-z))) = m from by
    funext z
    rw [hm, RCLike.conj_conj]]

/-- An even separation profile gives an even quasi-distribution. -/
theorem even_quasiDistribution (hm : Function.Even m) : Function.Even (quasiDistribution P m) :=
  fourier_even (hm.comp_odd (fun t => mul_neg _ t))

/-- An odd separation profile gives an odd quasi-distribution. -/
theorem odd_quasiDistribution (hm : Function.Odd m) : Function.Odd (quasiDistribution P m) :=
  fourier_odd (hm.comp_odd (fun t => mul_neg _ t))

/-- A regular quasi-distribution as a tempered distribution, constructed by Fourier transforming
its integrable rescaled equal-time profile. -/
def temperedQuasiDistribution (hp : P ≠ 0) (hm : Integrable m) : 𝓢'(ℝ, ℂ) :=
  𝓕 (Lp.toTemperedDistribution ((memLp_one_iff_integrable.mpr
    (integrable_rescaledProfile hp hm)).toLp
      (fun t : ℝ => m ((2 * Real.pi / P) * t))))

/-- The tempered quasi-distribution acts by integrating its regular Fourier density against
Schwartz test functions. -/
theorem temperedQuasiDistribution_apply (hp : P ≠ 0) (hm : Integrable m) (φ : 𝓢(ℝ, ℂ)) :
    temperedQuasiDistribution hp hm φ = ∫ x, φ x * quasiDistribution P m x := by
  have h : Integrable (fun t : ℝ => m ((2 * Real.pi / P) * t)) :=
    integrable_rescaledProfile hp hm
  rw [temperedQuasiDistribution, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ t : ℝ, (𝓕 φ) t * m ((2 * Real.pi / P) * t) := by
      apply integral_congr_ae
      filter_upwards [(memLp_one_iff_integrable.mpr h).coeFn_toLp] with t ht
      rw [ht, smul_eq_mul]
    _ = _ := by
      simpa only [SchwartzMap.fourier_coe, ContinuousLinearMap.mul_apply', quasiDistribution_def]
        using (φ.integrable (μ := volume)).integral_bilin_fourier_eq h
          (ContinuousLinearMap.mul ℂ ℂ)

/-- Fourier inversion recovers the normalized matrix element at each continuity point, when
both the matrix element and its quasi-distribution are integrable. -/
theorem fourierInv_quasiDistribution (hp : P ≠ 0) (hm : Integrable m)
    (hq : Integrable (quasiDistribution P m)) {z : ℝ} (hz : ContinuousAt m z) :
    𝓕⁻ (quasiDistribution P m) (P * z / (2 * Real.pi)) = m z := by
  have hc : (2 * Real.pi / P) * (P * z / (2 * Real.pi)) = z := by
    field_simp [hp, Real.pi_ne_zero]
  have h : Integrable (fun t : ℝ => m ((2 * Real.pi / P) * t)) :=
    integrable_rescaledProfile hp hm
  have hcont : ContinuousAt (fun t : ℝ => m ((2 * Real.pi / P) * t))
      (P * z / (2 * Real.pi)) := by
    have hg : ContinuousAt (fun t : ℝ => (2 * Real.pi / P) * t)
        (P * z / (2 * Real.pi)) := by fun_prop
    have hmz : ContinuousAt m ((2 * Real.pi / P) * (P * z / (2 * Real.pi))) := by
      rw [hc]
      exact hz
    exact hmz.comp hg
  rw [quasiDistribution_def] at hq ⊢
  rw [h.fourierInv_fourier_eq hq hcont, hc]

/-- The quasi-distribution sum rule: integrating over all momentum fractions gives the local,
normalized matrix element at zero separation, at any nonzero longitudinal momentum. -/
theorem integral_quasiDistribution (hp : P ≠ 0) (hm : Integrable m)
    (hq : Integrable (quasiDistribution P m)) (h0 : ContinuousAt m 0) :
    ∫ x, quasiDistribution P m x = m 0 := by
  simpa only [mul_zero, zero_div, Real.fourierInv_apply_zero] using
    (fourierInv_quasiDistribution hp hm hq h0)

/-- The Gaussian model `m(z) = exp(-π z²)` has a Gaussian quasi-distribution whose width in
momentum fraction is inversely proportional to the magnitude of the hadron momentum. -/
theorem quasiDistribution_gaussian (P x : ℝ) :
    quasiDistribution P (fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2)) x =
      (|P| / (2 * Real.pi) : ℝ) •
      Complex.exp (-(Real.pi : ℂ) * (↑(P * x / (2 * Real.pi)) : ℂ) ^ 2) := by
  rw [quasiDistribution_eq_fourier]
  simpa using congrArg (fun g : ℝ → ℂ => (|P| / (2 * Real.pi) : ℝ) •
    g (P * x / (2 * Real.pi))) (fourier_gaussian_pi (b := 1) (by simp))

/-- The Gaussian profile and its quasi-distribution satisfy the sum rule with normalization
one at every nonzero longitudinal momentum. -/
theorem integral_quasiDistribution_gaussian (hp : P ≠ 0) :
    ∫ x, quasiDistribution P (fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2)) x = 1 := by
  have h : Integrable (fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2)) :=
    integrable_cexp_neg_mul_sq (by simp [Real.pi_pos])
  have hf : 𝓕 (fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2)) =
      fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2) := by
    simpa using fourier_gaussian_pi (b := 1) (by simp)
  have hq := (integrable_quasiDistribution_iff (m := _) hp).2 (hf.symm ▸ h)
  simpa using integral_quasiDistribution hp h hq (by fun_prop)

/-- The Gaussian model has full momentum-fraction support for every nonzero longitudinal
momentum, including outside `[-1, 1]`. -/
theorem support_quasiDistribution_gaussian (hp : P ≠ 0) :
    Function.support (quasiDistribution P (fun z : ℝ => Complex.exp (-(Real.pi : ℂ) * z ^ 2))) =
      Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Function.mem_support]
  rw [quasiDistribution_gaussian]
  simp [hp, Real.pi_ne_zero, Complex.exp_ne_zero]

section Quark

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : Particles.Parton.TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] Particles.Parton.QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor) {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
  {p : Lorentz.Vector} (u : MomentumEigenstate T p) (i : Fin 3)

/-- For the quark profile, the quasi-distribution's phase is the Minkowski pairing of the
hadron momentum with the equal-time separation, multiplied by the momentum fraction. -/
theorem quasiDistribution_quarkEqualTimeProfile_eq_integral (x : ℝ) :
    quasiDistribution (p (Sum.inr i)) (quarkEqualTimeProfile W ρ ψ A f u i) x =
      (|p (Sum.inr i)| / (2 * Real.pi) : ℝ) • ∫ z : ℝ,
        Complex.exp (↑(x * ⟪p, z • basis (Sum.inr i)⟫ₘ) * Complex.I) *
          quarkEqualTimeProfile W ρ ψ A f u i z := by
  rw [quasiDistribution_eq_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hphase : x * ⟪p, z • basis (Sum.inr i)⟫ₘ = -(x * p (Sum.inr i) * z) := by
    simp [map_smul]
    ring
  simp only [hphase]

/-- Conjugating the forward quark quasi-distribution takes the chiral adjoint of the insertion. -/
theorem conj_quasiDistribution_quarkEqualTimeProfile (x : ℝ) :
    conj (quasiDistribution (p (Sum.inr i)) (quarkEqualTimeProfile W ρ ψ A f u i) x) =
      quasiDistribution (p (Sum.inr i))
        (quarkEqualTimeProfile W ρ ψ (chiralAdjoint A) f u i) x := by
  rw [conj_quasiDistribution]
  congr 1
  funext z
  simpa only [neg_neg] using (quarkEqualTimeProfile_swap W ρ ψ A f u i (-z)).symm

/-- A forward quark quasi-distribution is real for a self-adjoint spin insertion, in particular
for the temporal or spatial vector insertions `vectorSpinInsertion w`. -/
theorem conj_quasiDistribution_quarkEqualTimeProfile_eq_self (hA : chiralAdjoint A = A) (x : ℝ) :
    conj (quasiDistribution (p (Sum.inr i)) (quarkEqualTimeProfile W ρ ψ A f u i) x) =
      quasiDistribution (p (Sum.inr i)) (quarkEqualTimeProfile W ρ ψ A f u i) x := by
  simpa only [hA] using conj_quasiDistribution_quarkEqualTimeProfile W ρ ψ A f u i x

/-- The quark quasi-distribution sum rule gives the local forward bilocal with trivial link.
The insertion carries the current normalization, including the factor `1/(2 P·w)` for a
vector current contracted with `w`. -/
theorem integral_quasiDistribution_quarkEqualTimeProfile (hp : p (Sum.inr i) ≠ 0)
    (hm : Integrable (quarkEqualTimeProfile W ρ ψ A f u i))
    (hq : Integrable (quasiDistribution (p (Sum.inr i)) (quarkEqualTimeProfile W ρ ψ A f u i)))
    (h0 : ContinuousAt (quarkEqualTimeProfile W ρ ψ A f u i) 0) :
    ∫ x, quasiDistribution (p (Sum.inr i)) (quarkEqualTimeProfile W ρ ψ A f u i) x =
      Particles.Parton.GPD.quarkBilocalOfLink ρ ψ A f 1 0 0 u.val u.val := by
  rw [integral_quasiDistribution hp hm hq h0, quarkEqualTimeProfile_zero]

end Quark

end EpsilonEridani.QFT.Lattice.Quasi

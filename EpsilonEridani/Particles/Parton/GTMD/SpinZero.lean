/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.TwoDimExtensions
import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.Gram.RigidityExtensions
public import EpsilonEridani.Mathematics.InnerProductSpace.Orientation
public import EpsilonEridani.Particles.Parton.GTMD.Transverse

/-!
# The leading-twist GTMDs of a spin-zero hadron

For a spin-zero hadron the helicity matrix of the off-forward quark correlator is one-by-one, and
at leading twist the correlator has three projections, onto the Dirac structures `γ⁺`, `γ⁺γ⁵` and
`iσ^{t+}γ⁵` (`EpsilonEridani.Particles.Parton.GTMD.leadingTwistProjections`). At fixed momentum
fraction, skewness, link path and scale they are functions of the two transverse vectors of
`GTMD.Kinematics`, the parton momentum `kT` and the momentum transfer `ΔT`:

* the vector projection `W^[γ⁺](kT, ΔT)`,
* the axial projection `W^[γ⁺γ⁵](kT, ΔT)`,
* the tensor projection `W^[iσ^{t+}γ⁵](kT, ΔT)`, which is linear in the transverse direction `t`.

Transverse rotations and light-front parity, the reflection of the transverse plane, act on both
transverse vectors at once. For a spin-zero hadron in a theory invariant under them, the vector
projection is invariant, the axial projection is a pseudoscalar (it changes sign under a
reflection) and the tensor projection is a pseudovector:

* `W^[γ⁺](R kT, R ΔT) = W^[γ⁺](kT, ΔT)`,
* `W^[γ⁺γ⁵](R kT, R ΔT) = det R • W^[γ⁺γ⁵](kT, ΔT)`,
* `W^[iσ^{R t+}γ⁵](R kT, R ΔT) = det R • W^[iσ^{t+}γ⁵](kT, ΔT)`,

for every linear isometry `R` of the transverse plane. These laws are the hypotheses of this
module; for the field-theoretic correlator they are what the transverse covariance theorem
`GTMD.regularQuarkCorrelator_transverseIsometry` gives in an invariant background, once the
spin representatives of `R` are fixed, which is not done here.

The laws alone force the parametrization of Meissner, Metz, Schlegel and Goeke,

* `W^[γ⁺] = F₁`,
* `W^[γ⁺γ⁵] = (i ε_T^{ij} kT^i ΔT^j / M²) G₁tilde`,
* `W^[iσ^{j+}γ⁵] = (i ε_T^{ij} kT^i / M) H₁^k + (i ε_T^{ij} ΔT^i / M) H₁^Δ`,

with four complex amplitudes `F₁`, `G₁tilde` (the paper's G-tilde), `H₁^k`, `H₁^Δ` depending on the
transverse vectors only through the invariants `(kT², ΔT², kT · ΔT)`
(`exists_spinZero_leadingTwist_amplitudes`), and the amplitudes are determined by the correlator
wherever `kT` and `ΔT` are not collinear (`spinZero_leadingTwist_amplitudes_eq`). The
antisymmetric tensor is the area form of the standard orientation of `Transverse`,
`ε_T^{ij} u^i v^j = u₀ v₁ - u₁ v₀` (`EuclideanSpace.areaForm_orientation_apply`): the paper's
`ε_T^{ij} = ε^{-+ij}` with `ε^{0123} = 1` and `a^± = (a⁰ ± a³)/√2` has `ε_T^{12} = 1`. The tensor
projection is contracted with the direction `t` through Clifford multiplication, which in the
signature `(+,-,-,-)` is `gammaMatrix t = t⁰ γ⁰ - tʲ γʲ`, so for transverse `t`
`W^[iσ^{t+}γ⁵] = -tʲ W^[iσ^{j+}γ⁵]`. This is the overall minus sign in the tensor structures of
the theorems, with which `H₁k` and `H₁Δ` are the paper's `H₁^k` and `H₁^Δ`, and
`ε_T^{ij} kT^i t^j` is the area form of `kT` and `t`. The count of four is the count of
leading-twist GTMDs of a spin-zero hadron. On collinear `kT` and `ΔT` the axial structure
vanishes and the two tensor structures are proportional, so there only `F₁` and at most one
combination of `H₁^k` and `H₁^Δ` are determined by the correlator.

## Main statements

* `exists_spinZero_leadingTwist_amplitudes`: three leading-twist projections with the
  transformation laws above are given by four amplitudes of the invariants.
* `spinZero_leadingTwist_amplitudes_eq`: at non-collinear `kT` and `ΔT`, the axial and tensor
  amplitudes are determined by the axial and tensor projections.

## References

* S. Meissner, A. Metz, M. Schlegel and K. Goeke, *Generalized parton correlation functions for a
  spin-0 hadron*, JHEP 08 (2008) 038, arXiv:0805.3165, §3, Eqs. (22)–(24).
-/

public section

open Complex
open scoped EuclideanSpace RealInnerProductSpace

namespace EpsilonEridani.Particles.Parton.GTMD

/-- **The leading-twist decomposition for a spin-zero hadron.** Vector, axial and tensor
projections of the quark correlator, as functions of the transverse parton momentum `kT` and the
transverse momentum transfer `ΔT`, that are respectively invariant, pseudoscalar and pseudovector
under the linear isometries of the transverse plane, are given by four amplitudes `F₁`,
`G₁tilde`, `H₁k`, `H₁Δ` of the invariants `(kT², ΔT², kT · ΔT)`, in the parametrization of
Meissner, Metz, Schlegel and Goeke with hadron mass `M`: they are the paper's `F₁`, G-tilde
`G₁`, `H₁^k` and `H₁^Δ`, the minus sign of the tensor structures coming from
`W^[iσ^{t+}γ⁵] = -tʲ W^[iσ^{j+}γ⁵]` (see the module docstring). -/
theorem exists_spinZero_leadingTwist_amplitudes {M : ℝ} (hM : M ≠ 0)
    (vector axial : Transverse → Transverse → ℂ)
    (tensor : Transverse → Transverse → Transverse →ₗ[ℝ] ℂ)
    (hvector : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT ΔT, vector (R kT) (R ΔT) = vector kT ΔT)
    (haxial : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT ΔT,
      axial (R kT) (R ΔT) = LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) •
        axial kT ΔT)
    (htensor : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT ΔT t,
      tensor (R kT) (R ΔT) (R t) = LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) •
        tensor kT ΔT t) :
    ∃ F₁ G₁tilde H₁k H₁Δ : ℝ × ℝ × ℝ → ℂ, ∀ kT ΔT : Transverse,
      vector kT ΔT = F₁ (‖kT‖ ^ 2, ‖ΔT‖ ^ 2, ⟪kT, ΔT⟫) ∧
      axial kT ΔT = I * (EuclideanSpace.orientation (Fin 2)).areaForm kT ΔT / M ^ 2 *
        G₁tilde (‖kT‖ ^ 2, ‖ΔT‖ ^ 2, ⟪kT, ΔT⟫) ∧
      ∀ t, tensor kT ΔT t =
        -(I * (EuclideanSpace.orientation (Fin 2)).areaForm kT t / M *
            H₁k (‖kT‖ ^ 2, ‖ΔT‖ ^ 2, ⟪kT, ΔT⟫) +
          I * (EuclideanSpace.orientation (Fin 2)).areaForm ΔT t / M *
            H₁Δ (‖kT‖ ^ 2, ‖ΔT‖ ^ 2, ⟪kT, ΔT⟫)) := by
  set o := EuclideanSpace.orientation (Fin 2)
  obtain ⟨F₁, hF₁⟩ := TauCeti.exists_forall_eq_apply_norm_sq_inner hvector
  obtain ⟨g, hg⟩ := o.exists_forall_eq_areaForm_smul haxial
  obtain ⟨a, b, hab⟩ := o.exists_forall_eq_areaForm_smul_add_areaForm_smul htensor
  -- Rescale the coefficients of the area forms by the normalisations `i / M²` and `-i / M`.
  have hI : I ≠ 0 := I_ne_zero
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
  refine ⟨F₁, fun p => (M : ℂ) ^ 2 / I * g p, fun p => -(M / I * a p), fun p => -(M / I * b p),
    fun kT ΔT => ⟨hF₁ kT ΔT, ?_, fun t => ?_⟩⟩
  · rw [hg, real_smul]
    field_simp
  · rw [hab, real_smul, real_smul]
    field_simp
    ring

/-- **Uniqueness of the spin-zero leading-twist amplitudes.** At transverse momenta `kT` and
`ΔT` that are not collinear, the values of the axial amplitude `G₁tilde` and of the two tensor
amplitudes `H₁k`, `H₁Δ` are determined by the axial and tensor projections of the correlator,
in the parametrization of `exists_spinZero_leadingTwist_amplitudes`. -/
theorem spinZero_leadingTwist_amplitudes_eq {M : ℝ} (hM : M ≠ 0) {kT ΔT : Transverse}
    (h : (EuclideanSpace.orientation (Fin 2)).areaForm kT ΔT ≠ 0)
    {G₁tilde G₁tilde' H₁k H₁k' H₁Δ H₁Δ' : ℂ}
    (haxial : I * (EuclideanSpace.orientation (Fin 2)).areaForm kT ΔT / M ^ 2 * G₁tilde =
      I * (EuclideanSpace.orientation (Fin 2)).areaForm kT ΔT / M ^ 2 * G₁tilde')
    (htensor : ∀ t : Transverse,
      -(I * (EuclideanSpace.orientation (Fin 2)).areaForm kT t / M * H₁k +
          I * (EuclideanSpace.orientation (Fin 2)).areaForm ΔT t / M * H₁Δ) =
        -(I * (EuclideanSpace.orientation (Fin 2)).areaForm kT t / M * H₁k' +
          I * (EuclideanSpace.orientation (Fin 2)).areaForm ΔT t / M * H₁Δ')) :
    G₁tilde = G₁tilde' ∧ H₁k = H₁k' ∧ H₁Δ = H₁Δ' := by
  set o := EuclideanSpace.orientation (Fin 2)
  have hc : I / M ≠ 0 := div_ne_zero I_ne_zero (ofReal_ne_zero.2 hM)
  refine ⟨mul_left_cancel₀ ?_ haxial, ?_⟩
  · exact div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 h)) (pow_ne_zero 2
      (ofReal_ne_zero.2 hM))
  -- Strip the common factor `i / M` and apply the uniqueness of the area-form coefficients.
  have hab := o.eq_and_eq_of_areaForm_ne_zero_of_areaForm_smul_add_areaForm_smul_eq h
    (a := I / M * H₁k) (b := I / M * H₁Δ) (a' := I / M * H₁k') (b' := I / M * H₁Δ') fun t => by
      simp only [real_smul]
      linear_combination -htensor t
  exact ⟨mul_left_cancel₀ hc hab.1, mul_left_cancel₀ hc hab.2⟩

end EpsilonEridani.Particles.Parton.GTMD

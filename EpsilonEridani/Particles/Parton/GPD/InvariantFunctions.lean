/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.ChiralEven
public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.SpinorStates

/-!
# The chiral-even GPDs of the quark correlator

The straight-link quark correlator between the states `|p, u⟩` and `|p', v⟩` of a spin-half target
is a sesquilinear form in the spinors `v` and `u` (`quarkCorrelatorForm`). Below the
minimum-transfer boundary and at nonzero mass, every such form is a unique combination of two vector
and two axial structures (`onShellGpdDecomposition`). The generalized parton distributions `gpdH`
and `gpdE` are twice the coefficients of the vector structures in the correlator with insertion
`/n̂`. Likewise `gpdHtilde` and `gpdEtilde` are twice the coefficients of the axial structures in
the correlator with insertion `/n̂ γ⁵`, where `gpdEtilde` is taken relative to the structure
`-(ξ / M) γ⁵`.

The coefficients exist for every correlator. That they give the whole correlator needs parity: a
vector correlator could otherwise contain axial structures. The reflection in the hyperplane spanned
by `p`, `p'` and the light-cone direction `n̂` fixes the kinematics. Suppose that the states and the
quark field on the light cone are covariant under it, with a map `κ` of the space `C` that preserves
the inner product and commutes with the links along the light cone. Then

* `½ vbar [/n̂ H + i σ^{n̂Δ} E / (2M)] u` is the vector correlator
  (`regularQuarkCorrelator_vector_eq`);
* `½ vbar [/n̂ γ⁵ Htilde - (ξ / M) γ⁵ Etilde] u` is the axial correlator at `ξ ≠ 0`
  (`regularQuarkCorrelator_axial_eq`), and at every skewness it is `½ vbar [/n̂ γ⁵ Htilde + γ⁵ b] u`
  for some `b` (`regularQuarkCorrelator_axial_eq_unscaledAxialGpdVertex`).

With or without parity, no other functions satisfy the equation for `H` and `E`
(`gpdH_gpdE_eq_of_forall`) or, at `ξ ≠ 0`, the one for `Htilde` and `Etilde`
(`gpdHtilde_gpdEtilde_eq_of_forall`). The function `gpdHtilde` is characterised at every skewness,
by the coefficient of `/n̂ γ⁵` (`gpdHtilde_eq_of_forall`).

The covariance is used only at points of the light-cone line through the origin, which the
reflection fixes. The normal `e` need not be a unit vector: the spin matrix `/e γ⁵` acts on the
spinors of the states and on the quark field alike, so its normalisation cancels. The map `κ` is
the action on the space `C`, which besides colour carries the state left behind by the annihilated
quark. The links it has to commute with are those between the points `-(s / 2) n̂` and
`(s / 2) n̂`.

The correlators are functions of the momentum fraction here, so the light-cone profiles are assumed
integrable. The values of the GPDs are complex: that they are real uses hermiticity and
time reversal, which are not imposed. At `ξ = 0` the structure multiplying `Etilde` vanishes, and
`gpdEtilde` has the value zero by convention (`gpdEtilde_of_skewness_eq_zero`).

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac spaceTime
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)
  {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H} (K : OffForwardKinematics 3 M)
  (Φ' : SpinorStates T K.pPrime M) (Φ : SpinorStates T K.p M)

/-! ### The correlator as a form in the target spinors -/

/-- The quark correlator at momentum fraction `x` between the states `|p', v⟩` and `|p, u⟩` of a
spin-half target, as a sesquilinear form in the spinors `v` and `u`. -/
def quarkCorrelatorForm
    (h : ∀ v u, Integrable (quarkLightConeProfile W ρ ψ A f K (Φ'.state v) (Φ.state u))) (x : ℝ) :
    diracSolutionSpace K.pPrime M →ₗ⋆[ℂ] diracSolutionSpace K.p M →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v u => regularQuarkCorrelator W ρ ψ A f K (Φ'.state v) (Φ.state u) (h v u) x)
    (fun v v' u =>
      regularQuarkCorrelator_add_bra W ρ ψ A f K (by simp) (h v u) (h v' u) (h (v + v') u) x)
    (fun c v u => regularQuarkCorrelator_smul_bra W ρ ψ A f K (by simp) (h v u) (h (c • v) u) x)
    (fun v u u' =>
      regularQuarkCorrelator_add_ket W ρ ψ A f K (by simp) (h v u) (h v u') (h v (u + u')) x)
    (fun c v u => regularQuarkCorrelator_smul_ket W ρ ψ A f K (by simp) (h v u) (h v (c • u)) x)

@[simp]
theorem quarkCorrelatorForm_apply
    (h : ∀ v u, Integrable (quarkLightConeProfile W ρ ψ A f K (Φ'.state v) (Φ.state u))) (x : ℝ)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    quarkCorrelatorForm W ρ ψ A f K Φ' Φ h x v u =
      regularQuarkCorrelator W ρ ψ A f K (Φ'.state v) (Φ.state u) (h v u) x := (rfl)

/-! ### The invariant functions -/

variable (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)

/-- The correlator with any insertion is the sum of its vector and its axial part, with the
coefficients extracted by `onShellGpdDecomposition`. No symmetry is assumed. -/
theorem regularQuarkCorrelator_eq_diracBilinear_add_diracBilinear
    (h : ∀ v u, Integrable (quarkLightConeProfile W ρ ψ A f K (Φ'.state v) (Φ.state u))) (x : ℝ)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    regularQuarkCorrelator W ρ ψ A f K (Φ'.state v) (Φ.state u) (h v u) x =
      diracBilinear v (vectorGpdVertex K ((onShellGpdDecomposition K hm ht).symm
          (quarkCorrelatorForm W ρ ψ A f K Φ' Φ h x)).1) u +
        diracBilinear v (unscaledAxialGpdVertex K ((onShellGpdDecomposition K hm ht).symm
          (quarkCorrelatorForm W ρ ψ A f K Φ' Φ h x)).2) u := by
  rw [← onShellGpdDecomposition_apply K hm ht, LinearEquiv.apply_symm_apply,
    quarkCorrelatorForm_apply]

variable
  (hV : ∀ v u, Integrable (quarkLightConeProfile W ρ ψ
    (vectorSpinInsertion K.normalizedLightConeDirection) f K (Φ'.state v) (Φ.state u)))
  (hA : ∀ v u, Integrable (quarkLightConeProfile W ρ ψ
    (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K
      (Φ'.state v) (Φ.state u)))

/-- The GPD `H(x)` of a spin-half target at fixed kinematics: twice the coefficient of `/n̂` in the
quark correlator with the vector insertion `/n̂`. -/
def gpdH (x : ℝ) : ℂ :=
  2 * ((onShellGpdDecomposition K hm ht).symm
    (quarkCorrelatorForm W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K Φ' Φ hV x)).1.1

/-- The GPD `E(x)` of a spin-half target at fixed kinematics: twice the coefficient of the Pauli
structure `i σ^{n̂Δ} / (2M)` in the quark correlator with the vector insertion `/n̂`. -/
def gpdE (x : ℝ) : ℂ :=
  2 * ((onShellGpdDecomposition K hm ht).symm
    (quarkCorrelatorForm W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K Φ' Φ hV x)).1.2

/-- The GPD `Htilde(x)` of a spin-half target at fixed kinematics: twice the coefficient of `/n̂ γ⁵`
in the quark correlator with the axial insertion `/n̂ γ⁵`. -/
def gpdHtilde (x : ℝ) : ℂ :=
  2 * ((onShellGpdDecomposition K hm ht).symm
    (quarkCorrelatorForm W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection * gamma5)
      f K Φ' Φ hA x)).2.1

/-- The GPD `Etilde(x)` of a spin-half target at fixed kinematics: twice the coefficient of the
pseudoscalar structure `-(ξ / M) γ⁵` in the quark correlator with the axial insertion `/n̂ γ⁵`. That
structure vanishes at `ξ = 0`, where the value is zero by convention. -/
def gpdEtilde (x : ℝ) : ℂ :=
  2 * ((onShellGpdDecomposition K hm ht).symm
    (quarkCorrelatorForm W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection * gamma5)
      f K Φ' Φ hA x)).2.2 / (-(K.skewness : ℂ) / (M : ℂ))

/-- The vector coefficients of the vector correlator are half the pair `(H, E)`. -/
theorem onShellGpdDecomposition_symm_quarkCorrelatorForm_vector_fst (x : ℝ) :
    ((onShellGpdDecomposition K hm ht).symm (quarkCorrelatorForm W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K Φ' Φ hV x)).1 =
      (1 / 2 : ℂ) • (gpdH W ρ ψ f K Φ' Φ hm ht hV x, gpdE W ρ ψ f K Φ' Φ hm ht hV x) := by
  ext <;> simp [gpdH, gpdE]

/-- At zero skewness the pseudoscalar structure vanishes, and `Etilde` is zero by convention. -/
@[simp]
theorem gpdEtilde_of_skewness_eq_zero (hξ : K.skewness = 0) (x : ℝ) :
    gpdEtilde W ρ ψ f K Φ' Φ hm ht hA x = 0 := by
  simp [gpdEtilde, hξ]

/-- The coefficient of `/n̂ γ⁵` in the axial correlator is half of `Htilde`, at every skewness. -/
theorem onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_snd_fst (x : ℝ) :
    ((onShellGpdDecomposition K hm ht).symm (quarkCorrelatorForm W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K Φ' Φ hA x)).2.1 =
      1 / 2 * gpdHtilde W ρ ψ f K Φ' Φ hm ht hA x := by
  simp [gpdHtilde]

/-- At nonzero skewness the axial coefficients of the axial correlator are half the pair
`(Htilde, -(ξ / M) Etilde)`. -/
theorem onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_snd (hξ : K.skewness ≠ 0) (x : ℝ) :
    ((onShellGpdDecomposition K hm ht).symm (quarkCorrelatorForm W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K Φ' Φ hA x)).2 =
      (1 / 2 : ℂ) • (gpdHtilde W ρ ψ f K Φ' Φ hm ht hA x,
        gpdEtilde W ρ ψ f K Φ' Φ hm ht hA x * (-(K.skewness : ℂ) / (M : ℂ))) := by
  ext
  · simp [onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_snd_fst]
  · simp only [gpdEtilde, div_mul_cancel₀ _ (neg_skewness_div_mass_ne_zero K hm hξ),
      Prod.smul_snd, smul_eq_mul]
    ring

/-! ### Uniqueness -/

/-- **Uniqueness of `H` and `E`.** Coefficients that represent the vector correlator by the vector
and Pauli structures for all target spinors are the GPDs `H` and `E`. -/
theorem gpdH_gpdE_eq_of_forall {x : ℝ} {c : ℂ × ℂ}
    (h : ∀ v u, regularQuarkCorrelator W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection) f K (Φ'.state v) (Φ.state u) (hV v u) x =
        1 / 2 * diracBilinear v (vectorGpdVertex K c) u) :
    (gpdH W ρ ψ f K Φ' Φ hm ht hV x, gpdE W ρ ψ f K Φ' Φ hm ht hV x) = c := by
  have hB : quarkCorrelatorForm W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection)
      f K Φ' Φ hV x = onShellGpdDecomposition K hm ht ((1 / 2 : ℂ) • c, 0) := by
    ext v u
    simp [h, -one_div, -vectorGpdVertex_apply]
  refine smul_right_injective _ (one_div_ne_zero (two_ne_zero (α := ℂ))) ?_
  dsimp only
  rw [← onShellGpdDecomposition_symm_quarkCorrelatorForm_vector_fst, hB,
    LinearEquiv.symm_apply_apply]

/-- An axial correlator that is represented by the axial and unscaled pseudoscalar structures for
all target spinors has half their coefficients. -/
private theorem onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_eq_of_forall {x : ℝ}
    {c : ℂ × ℂ} (h : ∀ v u, regularQuarkCorrelator W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K (Φ'.state v) (Φ.state u)
        (hA v u) x = 1 / 2 * diracBilinear v (unscaledAxialGpdVertex K c) u) :
    (onShellGpdDecomposition K hm ht).symm (quarkCorrelatorForm W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K Φ' Φ hA x) =
        (0, (1 / 2 : ℂ) • c) := by
  rw [LinearEquiv.symm_apply_eq]
  ext v u
  rw [quarkCorrelatorForm_apply, h, onShellGpdDecomposition_apply, map_zero, map_smul,
    diracBilinear_zero, diracBilinear_smul, zero_add]

/-- **Uniqueness of `Htilde`.** At every skewness, if coefficients represent the axial correlator by
the axial and unscaled pseudoscalar structures for all target spinors, then the coefficient of
`/n̂ γ⁵` is the GPD `Htilde`. -/
theorem gpdHtilde_eq_of_forall {x : ℝ} {c : ℂ × ℂ}
    (h : ∀ v u, regularQuarkCorrelator W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K (Φ'.state v) (Φ.state u)
        (hA v u) x = 1 / 2 * diracBilinear v (unscaledAxialGpdVertex K c) u) :
    gpdHtilde W ρ ψ f K Φ' Φ hm ht hA x = c.1 := by
  have h1 := onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_snd_fst
    W ρ ψ f K Φ' Φ hm ht hA x
  rw [onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_eq_of_forall
    W ρ ψ f K Φ' Φ hm ht hA h] at h1
  exact (mul_left_cancel₀ (one_div_ne_zero two_ne_zero) h1).symm

/-- **Uniqueness of `Htilde` and `Etilde`.** At nonzero skewness, coefficients that represent the
axial correlator by the axial and pseudoscalar structures for all target spinors are the GPDs
`Htilde` and `Etilde`. -/
theorem gpdHtilde_gpdEtilde_eq_of_forall (hξ : K.skewness ≠ 0) {x : ℝ} {c : ℂ × ℂ}
    (h : ∀ v u, regularQuarkCorrelator W ρ ψ
      (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K (Φ'.state v) (Φ.state u)
        (hA v u) x = 1 / 2 * diracBilinear v (axialGpdVertex K c) u) :
    (gpdHtilde W ρ ψ f K Φ' Φ hm ht hA x, gpdEtilde W ρ ψ f K Φ' Φ hm ht hA x) = c := by
  simp only [axialGpdVertex_eq_unscaledAxialGpdVertex] at h
  have h1 := gpdHtilde_eq_of_forall W ρ ψ f K Φ' Φ hm ht hA h
  refine Prod.ext h1 ?_
  have h2 := onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_snd
    W ρ ψ f K Φ' Φ hm ht hA hξ x
  rw [onShellGpdDecomposition_symm_quarkCorrelatorForm_axial_eq_of_forall
    W ρ ψ f K Φ' Φ hm ht hA h] at h2
  have h3 := smul_right_injective _ (one_div_ne_zero (two_ne_zero (α := ℂ))) h2
  exact (mul_right_cancel₀ (neg_skewness_div_mass_ne_zero K hm hξ) (congrArg Prod.snd h3)).symm

/-! ### Existence in a parity-invariant theory -/

section Parity

variable {e : Lorentz.Vector} (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
  (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (U : H → H) (κ : C → C)
  (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪c, d⟫_ℂ)
  (hW : ∀ (s : ℝ) (c : C), ρ (W (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection)) (κ c) =
      κ (ρ (W (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection)) c))
  (hψ : ∀ (s : ℝ) (w : H) (ℓ : Module.Dual ℂ Dirac),
    ψ f (s • K.normalizedLightConeDirection) (U w) ℓ =
      κ (QuarkSpinor.endLift (reflectionSpin e) (ψ f (s • K.normalizedLightConeDirection) w) ℓ))
  (hΦ' : ∀ v, Φ'.toLinearMap (diracReflectionSolution hp' M v) = U (Φ'.toLinearMap v))
  (hΦ : ∀ u, Φ.toLinearMap (diracReflectionSolution hp M u) = U (Φ.toLinearMap u))

include hκ hW hψ hΦ' hΦ

/-- **Reflection covariance of the correlator.** Suppose that the states and the quark field on the
light cone are covariant under the reflection with normal `e`, which fixes the kinematics, with a
map `κ` of `C` that preserves the inner product and commutes with the links along the light cone. If
congruence by the spin matrix of the reflection multiplies the insertion `A` by `c`, then reflecting
both target spinors multiplies the correlator by `c`. -/
theorem quarkCorrelatorForm_diracReflectionSolution
    (h : ∀ v u, Integrable (quarkLightConeProfile W ρ ψ A f K (Φ'.state v) (Φ.state u))) {c : ℂ}
    (hc : chiralAdjoint (reflectionSpin e) * (A * reflectionSpin e) = c • A) (x : ℝ)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    quarkCorrelatorForm W ρ ψ A f K Φ' Φ h x (diracReflectionSolution hp' M v)
        (diracReflectionSolution hp M u) =
      c * quarkCorrelatorForm W ρ ψ A f K Φ' Φ h x v u := by
  simp only [quarkCorrelatorForm_apply, regularQuarkCorrelator_def]
  rw [← momentumFractionFourier_smul]
  congr 1
  ext s
  rw [quarkLightConeProfile_eq_of_endLift W ρ ψ A f K (Φ'.state v) (Φ.state u) (reflectionSpin e)
    κ hκ hW (fun s ℓ => by rw [SpinorStates.val_state, SpinorStates.val_state, hΦ', hψ])
    (fun s ℓ => by rw [SpinorStates.val_state, SpinorStates.val_state, hΦ, hψ]), hc,
    quarkLightConeProfile_smul_spin, Pi.smul_apply, smul_eq_mul]

variable (he : e ≠ 0)

include he hn

/-- **The chiral-even decomposition of the vector correlator.** For a massive spin-half target
strictly below the minimum-transfer boundary, suppose that the states, the quark field and the links
along the light cone are covariant under the reflection that fixes the kinematics, in the sense of
`quarkCorrelatorForm_diracReflectionSolution`. Then the quark correlator with insertion `/n̂`
between the states `|p, u⟩` and `|p', v⟩` is `½ vbar [/n̂ H + i σ^{n̂Δ} E / (2M)] u`. -/
theorem regularQuarkCorrelator_vector_eq (x : ℝ) (v : diracSolutionSpace K.pPrime M)
    (u : diracSolutionSpace K.p M) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection) f K
        (Φ'.state v) (Φ.state u) (hV v u) x =
      1 / 2 * diracBilinear v (vectorGpdVertex K
        (gpdH W ρ ψ f K Φ' Φ hm ht hV x, gpdE W ρ ψ f K Φ' Φ hm ht hV x)) u := by
  have h0 := onShellGpdDecomposition_symm_snd_eq_zero K hm ht he hp hp' hn
    (quarkCorrelatorForm_diracReflectionSolution W ρ ψ _ f K Φ' Φ hp hp' U κ hκ hW hψ hΦ' hΦ hV
      (reflectionSpin_congr_vectorSpinInsertion_of_orthogonal hn) x)
  rw [regularQuarkCorrelator_eq_diracBilinear_add_diracBilinear W ρ ψ _ f K Φ' Φ hm ht hV, h0,
    map_zero, diracBilinear_zero, add_zero,
    onShellGpdDecomposition_symm_quarkCorrelatorForm_vector_fst, map_smul, diracBilinear_smul]

/-- **The axial correlator at every skewness.** Under the assumptions of
`regularQuarkCorrelator_axial_eq`, but with no condition on the skewness, the quark correlator with
insertion `/n̂ γ⁵` between the states `|p, u⟩` and `|p', v⟩` is `½ vbar [/n̂ γ⁵ Htilde + γ⁵ b] u`,
where `b` is twice the coefficient of `γ⁵`. -/
theorem regularQuarkCorrelator_axial_eq_unscaledAxialGpdVertex (x : ℝ)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K
        (Φ'.state v) (Φ.state u) (hA v u) x =
      1 / 2 * diracBilinear v (unscaledAxialGpdVertex K
        (gpdHtilde W ρ ψ f K Φ' Φ hm ht hA x,
          2 * ((onShellGpdDecomposition K hm ht).symm (quarkCorrelatorForm W ρ ψ
            (vectorSpinInsertion K.normalizedLightConeDirection * gamma5)
              f K Φ' Φ hA x)).2.2)) u := by
  have h0 := onShellGpdDecomposition_symm_fst_eq_zero K hm ht he hp hp' hn
    (quarkCorrelatorForm_diracReflectionSolution W ρ ψ _ f K Φ' Φ hp hp' U κ hκ hW hψ hΦ' hΦ hA
      (reflectionSpin_congr_vectorSpinInsertion_mul_gamma5_of_orthogonal hn) x)
  rw [regularQuarkCorrelator_eq_diracBilinear_add_diracBilinear W ρ ψ _ f K Φ' Φ hm ht hA, h0,
    map_zero, diracBilinear_zero, zero_add, ← diracBilinear_smul, ← map_smul]
  congr 2
  ext <;> simp [gpdHtilde]

/-- **The chiral-even decomposition of the axial correlator.** For a massive spin-half target
strictly below the minimum-transfer boundary and at nonzero skewness, suppose that the states, the
quark field and the links along the light cone are covariant under the reflection that fixes the
kinematics, in the sense of `quarkCorrelatorForm_diracReflectionSolution`. Then the quark correlator
with insertion `/n̂ γ⁵` between the states `|p, u⟩` and `|p', v⟩` is
`½ vbar [/n̂ γ⁵ Htilde - (ξ / M) γ⁵ Etilde] u`. -/
theorem regularQuarkCorrelator_axial_eq (hξ : K.skewness ≠ 0) (x : ℝ)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    regularQuarkCorrelator W ρ ψ (vectorSpinInsertion K.normalizedLightConeDirection * gamma5) f K
        (Φ'.state v) (Φ.state u) (hA v u) x =
      1 / 2 * diracBilinear v (axialGpdVertex K
        (gpdHtilde W ρ ψ f K Φ' Φ hm ht hA x, gpdEtilde W ρ ψ f K Φ' Φ hm ht hA x)) u := by
  rw [regularQuarkCorrelator_axial_eq_unscaledAxialGpdVertex W ρ ψ f K Φ' Φ hm ht hA hp hp' hn
    U κ hκ hW hψ hΦ' hΦ he, axialGpdVertex_eq_unscaledAxialGpdVertex, gpdEtilde,
    div_mul_cancel₀ _ (neg_skewness_div_mass_ne_zero K hm hξ)]

end Parity

end EpsilonEridani.Particles.Parton.GPD

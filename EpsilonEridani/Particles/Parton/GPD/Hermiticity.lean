/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.AxialDecomposition
public import EpsilonEridani.Particles.Parton.GPD.VectorDecomposition

/-!
# Hermiticity of the chiral-even GPDs

Exchanging the incoming and outgoing hadrons of a quark correlator and taking the adjoint of the
spin insertion conjugates the correlator (`GPD.regularQuarkCorrelator_swap`, and
`GPD.regularQuarkCorrelator_vector_swap` for the vector insertion). The exchange reverses the
skewness and keeps the momentum transfer (`OffForwardKinematics.skewness_swap`,
`OnShellPair.tMom_swap`). Read through the light-cone decompositions of
`EpsilonEridani.Particles.Parton.GPD.VectorDecomposition` and
`EpsilonEridani.Particles.Parton.GPD.AxialDecomposition`, this gives the hermiticity relations of
the chiral-even distributions at fixed flavour, momentum fraction and scale:

```text
H(x, -ξ, t) = H(x, ξ, t)*,    E(x, -ξ, t) = E(x, ξ, t)*,
Htilde(x, -ξ, t) = Htilde(x, ξ, t)*,    Etilde(x, -ξ, t) = Etilde(x, ξ, t)*.
```

So the real parts are even in the skewness and the imaginary parts odd, and at a given `(ξ, t)`
a distribution is real exactly when it takes the same value at `-ξ`. In particular `H` and
`Htilde` are real at zero skewness for `t ≤ 0`, and `E` for `t < 0`. `Etilde` is not fixed at
zero skewness, where the pseudoscalar structure drops out of the axial vertex.

## Setting

The distributions are complex coefficient functions of `(ξ, t)`. The matrix element
`Φ K v u` of the correlator at the off-forward kinematics `K` is a function of the on-shell
spinors `v` of the outgoing and `u` of the incoming hadron. The theorems take two
hypotheses on `Φ`. The first is the decomposition `Φ K v u = (1/2) ubar(p') Γ u(p)`, with the
vertex `Γ` built from the coefficients at `(K.skewness, K.tMom)`. The second is the hermiticity
relation `Φ K.swap u v = (Φ K v u)*`. The coefficients are identified where the decomposition
determines them: strictly below the minimum-transfer boundary `t < t₀(ξ)`, and for the axial
pair also at nonzero skewness.

## Main results

* `vectorGpd_neg_skewness_eq_star`: `H(-ξ, t) = H(ξ, t)*` and `E(-ξ, t) = E(ξ, t)*`.
* `axialGpd_neg_skewness_eq_star`: the same for `Htilde` and `Etilde`, at `ξ ≠ 0`.
* `vectorGpd_zero_skewness_im_eq_zero`: `H(0, t)` is real for every `t ≤ 0`, including the
  forward limit.
* `vectorGpd_zero_skewness_pauli_im_eq_zero`: `E(0, t)` is real for `t < 0`.
* `axialGpd_zero_skewness_im_eq_zero`: `Htilde(0, t)` is real for every `t ≤ 0`, including the
  forward limit.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2 (hermiticity of the
  correlator and the resulting relations at `-ξ`).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac.Slash

variable {M : ℝ}

/-- A decomposition of hermitian matrix elements into a vertex family `V` with coefficient
function `c` makes the bilinear at the exchanged kinematics the conjugate of the original one. -/
private theorem diracBilinear_swap_eq_star
    {V : OffForwardKinematics 3 M → ℂ × ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    {c : ℝ → ℝ → ℂ × ℂ} {Φ : OffForwardKinematics 3 M → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hΦ : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K v u = diracBilinear v (V K (c K.skewness K.tMom)) u / 2)
    (hherm : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K.swap u v = star (Φ K v u))
    (K : OffForwardKinematics 3 M) (v u : Fin 4 → ℂ) (hv : slash K.pPrime *ᵥ v = (M : ℂ) • v)
    (hu : slash K.p *ᵥ u = (M : ℂ) • u) :
    diracBilinear u (V K.swap (c (-K.skewness) K.tMom)) v =
      star (diracBilinear v (V K (c K.skewness K.tMom)) u) := by
  have h := hherm K v u hv hu
  rw [hΦ K v u hv hu, hΦ K.swap u v (by simpa using hu) (by simpa using hv)] at h
  simpa using h

/-- A coefficient that equals its conjugate under reversal of zero skewness is real. -/
private lemma im_eq_zero_of_neg_zero_eq_star {F : ℝ → ℝ → ℂ} {t : ℝ}
    (h : F (-0) t = star (F 0 t)) : (F 0 t).im = 0 := by
  rw [neg_zero, eq_comm, Complex.star_def, Complex.conj_eq_iff_im] at h
  exact h

/-- **Hermiticity of `H` and `E`.** If the vector matrix elements `Φ` decompose with the
coefficient functions `H` and `E` and are hermitian under exchange of the hadrons, then
`H(-ξ, t) = H(ξ, t)*` and `E(-ξ, t) = E(ξ, t)*` at nonzero mass, for `|ξ| < 1` and `t < t₀(ξ)`.
The hypothesis `hherm` is the spinor-level form of the hermiticity relation that
`GPD.regularQuarkCorrelator_vector_swap` proves for the correlator's momentum eigenstates; it is
assumed here, not derived from the correlator. -/
theorem vectorGpd_neg_skewness_eq_star {H E : ℝ → ℝ → ℂ}
    {Φ : OffForwardKinematics 3 M → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hΦ : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K v u =
        diracBilinear v (vectorGpdVertex K (H K.skewness K.tMom, E K.skewness K.tMom)) u / 2)
    (hherm : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K.swap u v = star (Φ K v u))
    (hm : M ≠ 0) {ξ t : ℝ} (hξ : |ξ| < 1) (ht : t < tZero M ξ) :
    H (-ξ) t = star (H ξ t) ∧ E (-ξ) t = star (E ξ t) := by
  obtain ⟨K, rfl, rfl⟩ := OffForwardKinematics.exists_of_mem_physicalRegion (d := 3)
    (M := M) (by norm_num) (q := (ξ, t)) ((mem_physicalRegion_iff M _).2 ⟨hξ, ht.le⟩)
  have h := vectorGpdVertex_swap_coeff_eq_star K hm ht
    (diracBilinear_swap_eq_star (V := vectorGpdVertex) (c := fun ξ t => (H ξ t, E ξ t))
      hΦ hherm K)
  simpa only [Prod.ext_iff, Prod.fst_star, Prod.snd_star] using h

/-- **Hermiticity of `Htilde` and `Etilde`.** If the axial matrix elements `Φ` decompose with
the coefficient functions `Ht` and `Et` and are hermitian under exchange of the hadrons, then
`Ht(-ξ, t) = Ht(ξ, t)*` and `Et(-ξ, t) = Et(ξ, t)*` at nonzero mass, for `0 < |ξ| < 1` and
`t < t₀(ξ)`. -/
theorem axialGpd_neg_skewness_eq_star {Ht Et : ℝ → ℝ → ℂ}
    {Φ : OffForwardKinematics 3 M → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hΦ : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K v u =
        diracBilinear v (axialGpdVertex K (Ht K.skewness K.tMom, Et K.skewness K.tMom)) u / 2)
    (hherm : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K.swap u v = star (Φ K v u))
    (hm : M ≠ 0) {ξ t : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| < 1) (ht : t < tZero M ξ) :
    Ht (-ξ) t = star (Ht ξ t) ∧ Et (-ξ) t = star (Et ξ t) := by
  obtain ⟨K, rfl, rfl⟩ := OffForwardKinematics.exists_of_mem_physicalRegion (d := 3)
    (M := M) (by norm_num) (q := (ξ, t)) ((mem_physicalRegion_iff M _).2 ⟨hξ, ht.le⟩)
  have h := axialGpdVertex_swap_coeff_eq_star K hm hξ0 ht
    (diracBilinear_swap_eq_star (V := axialGpdVertex) (c := fun ξ t => (Ht ξ t, Et ξ t))
      hΦ hherm K)
  simpa only [Prod.ext_iff, Prod.fst_star, Prod.snd_star] using h

/-- **Reality of `H` at zero skewness.** Under the hypotheses of
`vectorGpd_neg_skewness_eq_star`, `H(0, t)` is real for every `t ≤ 0`. This includes the
forward limit `t = 0`, where the Pauli structure drops out. -/
theorem vectorGpd_zero_skewness_im_eq_zero {H E : ℝ → ℝ → ℂ}
    {Φ : OffForwardKinematics 3 M → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hΦ : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K v u =
        diracBilinear v (vectorGpdVertex K (H K.skewness K.tMom, E K.skewness K.tMom)) u / 2)
    (hherm : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K.swap u v = star (Φ K v u))
    (hm : M ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    (H 0 t).im = 0 := by
  obtain ⟨K, hξ, rfl⟩ := OffForwardKinematics.exists_of_mem_physicalRegion (d := 3)
    (M := M) (by norm_num) (q := (0, t))
    ((mem_physicalRegion_iff M _).2 ⟨by simp, by simpa using ht⟩)
  have hherm' := diracBilinear_swap_eq_star (V := vectorGpdVertex)
    (c := fun ξ t => (H ξ t, E ξ t)) hΦ hherm K
  have h : H (-K.skewness) K.tMom = star (H K.skewness K.tMom) := by
    rcases ht.lt_or_eq with ht | ht
    · exact congrArg Prod.fst
        (vectorGpdVertex_swap_coeff_eq_star K hm (by simpa [hξ] using ht) hherm')
    · exact vectorGpdVertex_swap_fst_eq_star_of_tMom_eq_zero K hm ht hherm'
  rw [hξ] at h
  exact im_eq_zero_of_neg_zero_eq_star h

/-- **Reality of `E` at zero skewness.** Under the hypotheses of
`vectorGpd_neg_skewness_eq_star`, `E(0, t)` is real for every `t < 0`. -/
theorem vectorGpd_zero_skewness_pauli_im_eq_zero {H E : ℝ → ℝ → ℂ}
    {Φ : OffForwardKinematics 3 M → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hΦ : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K v u =
        diracBilinear v (vectorGpdVertex K (H K.skewness K.tMom, E K.skewness K.tMom)) u / 2)
    (hherm : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K.swap u v = star (Φ K v u))
    (hm : M ≠ 0) {t : ℝ} (ht : t < 0) :
    (E 0 t).im = 0 := by
  exact im_eq_zero_of_neg_zero_eq_star
    (vectorGpd_neg_skewness_eq_star hΦ hherm hm (ξ := 0) (by simp) (by simpa using ht)).2

/-- **Reality of `Htilde` at zero skewness.** If the axial matrix elements `Φ` decompose with
the coefficient functions `Ht` and `Et` and are hermitian under exchange of the hadrons, then
`Ht(0, t)` is real for every `t ≤ 0`, at any mass. This includes the forward limit `t = 0`. -/
theorem axialGpd_zero_skewness_im_eq_zero {Ht Et : ℝ → ℝ → ℂ}
    {Φ : OffForwardKinematics 3 M → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    (hΦ : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K v u =
        diracBilinear v (axialGpdVertex K (Ht K.skewness K.tMom, Et K.skewness K.tMom)) u / 2)
    (hherm : ∀ K v u, slash K.pPrime *ᵥ v = (M : ℂ) • v → slash K.p *ᵥ u = (M : ℂ) • u →
      Φ K.swap u v = star (Φ K v u))
    {t : ℝ} (ht : t ≤ 0) :
    (Ht 0 t).im = 0 := by
  obtain ⟨K, hξ, rfl⟩ := OffForwardKinematics.exists_of_mem_physicalRegion (d := 3)
    (M := M) (by norm_num) (q := (0, t))
    ((mem_physicalRegion_iff M _).2 ⟨by simp, by simpa using ht⟩)
  have h := axialGpdVertex_swap_fst_eq_star_of_skewness_eq_zero K hξ
    (diracBilinear_swap_eq_star (V := axialGpdVertex) (c := fun ξ t => (Ht ξ t, Et ξ t))
      hΦ hherm K)
  simp only [hξ] at h
  exact im_eq_zero_of_neg_zero_eq_star h

end EpsilonEridani.Particles.Parton.GPD

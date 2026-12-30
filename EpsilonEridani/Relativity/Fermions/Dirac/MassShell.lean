/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.Slash
import EpsilonEridani.Mathematics.LinearAlgebra.FreeModule.Finite.MatrixExtensions
import EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors

/-!
# Dirac bilinears on the mass shell

For an on-shell momentum `p` the numerator `/p + m` maps every spinor to a solution of
`/p u = m u` (`diracSlash_mulVec_diracMassShellNumerator`) and acts by `2m` on that solution space
(`diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq`), so at nonzero mass `(2m)⁻¹ (/p + m)`,
which is idempotent (`isIdempotentElem_smul_diracMassShellNumerator`), projects on it. Consequently,
at nonzero mass, bilinears restricted to the two solution spaces are determined exactly by their
matrices sandwiched between the outgoing and incoming numerators; in particular a matrix whose
sandwich is `c` times that of the identity has `c` times its bilinears
(`diracBilinear_eq_mul_of_diracMassShellNumerator_mul_eq_smul`).

Next to an on-shell spinor of momentum `p` in a bilinear, `/p` acts as `m`
(`diracBilinear_diracSlash_mul_of_diracSlash_mulVec_eq`,
`diracBilinear_mul_diracSlash_of_diracSlash_mulVec_eq`), and a slash times the numerator of the
off-shell momentum `p ± k` splits into a scalar term and a term with the two slashes `/w` and `/k`
(`diracBilinear_diracSlash_mul_diracMassShellNumerator_add_mul`,
`diracBilinear_mul_diracMassShellNumerator_sub_mul_diracSlash`), as in the emission of a photon from
an external leg.

Between the numerators of masses `m` and `m'` the transfer slash `/p' - /p` acts as `m' - m`, so
it vanishes at equal masses, the slash of the sum `/p + /p'` acts as `m' + m`
(`diracMassShellNumerator_mul_diracSlash_add_mul_diracMassShellNumerator`), and the Gordon identity
(`diracMassShellNumerator_mul_I_smul_endEquivMatrix_sigmaMatrix_mul_diracMassShellNumerator`)
trades the spin tensor `i σ^{wΔ}` for `m' + m` times the slash `/w` and the identity; at equal
momenta a sandwiched slash is the pairing with the momentum
(`diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator_self`), and a sandwiched
numerator is again a multiple of the outer one
(`diracMassShellNumerator_mul_diracMassShellNumerator_mul_self`). The traces of the
sandwiched identity and slash, alone and against a further slash, are computed in closed form
for independent incoming and outgoing masses, the first also on the mass shell in terms of the
transfer; unless `(p' - p)² = (m' + m)²` that trace is nonzero, so the sandwiched identity does
not vanish (`diracMassShellNumerator_mul_diracMassShellNumerator_ne_zero`).

## References

* W. Gordon, *Der Strom der Diracschen Elektronentheorie*, Z. Phys. **50** (1928) 630.
-/

public section

noncomputable section

namespace EpsilonEridani

open Lorentz Lorentz.Vector Matrix spaceTime Fermion.Dirac.Slash

/-- The Dirac numerator `/p + m`. On the mass shell it has image in
the solution space of the Dirac equation. -/
def diracMassShellNumerator (p : Vector 3) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  slash p + (m : ℂ) • 1

theorem diracMassShellNumerator_def (p : Vector 3) (m : ℝ) :
    diracMassShellNumerator p m = slash p + (m : ℂ) • 1 := (rfl)

/-- The numerator is fixed by the Dirac adjoint. -/
@[simp]
theorem diracBar_diracMassShellNumerator (p : Vector 3) (m : ℝ) :
    diracBar (diracMassShellNumerator p m) = diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, diracBar_add, diracBar_smul,
    diracBar_diracSlash, diracBar_one, Complex.star_def, Complex.conj_ofReal]

/-- Clifford multiplication acts by `m` on the image of the numerator on shell. -/
theorem diracSlash_mul_diracMassShellNumerator {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) :
    slash p * diracMassShellNumerator p m = (m : ℂ) • diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, mul_add, mul_smul_comm, mul_one,
    diracSlash_mul_self, hp, Complex.ofReal_pow]
  module

/-- The numerator commutes with the slash and the product equals `m` times the numerator. -/
theorem diracMassShellNumerator_mul_diracSlash {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) :
    diracMassShellNumerator p m * slash p = (m : ℂ) • diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, add_mul, smul_mul_assoc, one_mul,
    diracSlash_mul_self, hp, Complex.ofReal_pow]
  module

/-- On shell the numerator squares to `2m` times itself, `(/p + m)² = 2m (/p + m)`. -/
theorem diracMassShellNumerator_mul_self {p : Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) :
    diracMassShellNumerator p m * diracMassShellNumerator p m =
      (2 * (m : ℂ)) • diracMassShellNumerator p m := by
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, diracSlash_mul_self, hp, Complex.ofReal_pow]
  module

/-- On shell and at nonzero mass `(2m)⁻¹ (/p + m)` is idempotent. Its image is the solution space of
`/p u = m u`, by `diracSlash_mulVec_diracMassShellNumerator` and
`diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq`. -/
theorem isIdempotentElem_smul_diracMassShellNumerator {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hm : m ≠ 0) :
    IsIdempotentElem ((2 * (m : ℂ))⁻¹ • diracMassShellNumerator p m) := by
  have hm' : 2 * (m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hm)
  rw [IsIdempotentElem, smul_mul_smul_comm, diracMassShellNumerator_mul_self hp, smul_smul,
    mul_assoc, inv_mul_cancel₀ hm', mul_one]

/-- Every image of the numerator solves the momentum-space Dirac equation on shell. -/
theorem diracSlash_mulVec_diracMassShellNumerator {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (u : Fin 4 → ℂ) :
    slash p *ᵥ (diracMassShellNumerator p m *ᵥ u) =
      (m : ℂ) • (diracMassShellNumerator p m *ᵥ u) := by
  rw [mulVec_mulVec, diracSlash_mul_diracMassShellNumerator hp, smul_mulVec]

/-- The numerator acts by `2m` on a solution of the Dirac equation. -/
theorem diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq {p : Vector 3} {m : ℝ}
    {u : Fin 4 → ℂ} (hu : slash p *ᵥ u = (m : ℂ) • u) :
    diracMassShellNumerator p m *ᵥ u = (2 * (m : ℂ)) • u := by
  simp only [diracMassShellNumerator_def, add_mulVec, smul_mulVec, one_mulVec, hu,
    mul_smul, two_smul]

/-- The slash of `p` next to a solution `v` of the Dirac equation at `p` on the left of a bilinear
acts as the mass: `\bar{v} /p X u = m \bar{v} X u`. -/
theorem diracBilinear_diracSlash_mul_of_diracSlash_mulVec_eq {p : Vector 3} {m : ℝ}
    {v : Fin 4 → ℂ} (hv : slash p *ᵥ v = (m : ℂ) • v) (X : Matrix (Fin 4) (Fin 4) ℂ)
    (u : Fin 4 → ℂ) : diracBilinear v (slash p * X) u = m * diracBilinear v X u := by
  have h := diracBilinear_mulVec_left v u X (slash p)
  rw [diracBar_diracSlash, hv, diracBilinear_smul_left, Complex.star_def, Complex.conj_ofReal] at h
  exact h.symm

/-- The slash of `p` next to a solution `u` of the Dirac equation at `p` on the right of a bilinear
acts as the mass: `\bar{v} X /p u = m \bar{v} X u`. -/
theorem diracBilinear_mul_diracSlash_of_diracSlash_mulVec_eq {p : Vector 3} {m : ℝ}
    {u : Fin 4 → ℂ} (hu : slash p *ᵥ u = (m : ℂ) • u) (X : Matrix (Fin 4) (Fin 4) ℂ)
    (v : Fin 4 → ℂ) : diracBilinear v (X * slash p) u = m * diracBilinear v X u := by
  rw [← diracBilinear_mulVec_right, hu, diracBilinear_smul_right]

/-- Next to a solution `v` of the Dirac equation at `p` on the left,
`\bar{v} /w (/p + /k + m) = 2 (p·w) \bar{v} + \bar{v} /w /k`: the numerator of a propagator of
momentum `p + k` splits into a scalar and a spin term. -/
theorem diracBilinear_diracSlash_mul_diracMassShellNumerator_add_mul {p : Vector 3} {m : ℝ}
    {v : Fin 4 → ℂ} (hv : slash p *ᵥ v = (m : ℂ) • v) (w k : Vector 3)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → ℂ) :
    diracBilinear v (slash w * diracMassShellNumerator (p + k) m * Γ) u =
      2 * (⟪p, w⟫ₘ : ℂ) * diracBilinear v Γ u +
        diracBilinear v (slash w * slash k * Γ) u := by
  have h : slash w * diracMassShellNumerator (p + k) m * Γ =
      (2 * (⟪p, w⟫ₘ : ℂ)) • Γ - slash p * (slash w * Γ) + (m : ℂ) • (slash w * Γ) +
        slash w * slash k * Γ := by
    have ha := congrArg (· * Γ) (eq_sub_of_add_eq' (diracSlash_anticomm p w))
    simp only [sub_mul, smul_mul_assoc, one_mul] at ha
    rw [diracMassShellNumerator_def, Fermion.Dirac.Slash.slash_add, ← mul_assoc (slash p), ← ha]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    abel
  rw [h, diracBilinear_add, diracBilinear_add, diracBilinear_sub,
    diracBilinear_diracSlash_mul_of_diracSlash_mulVec_eq hv, diracBilinear_smul, diracBilinear_smul]
  ring

/-- Next to a solution `u` of the Dirac equation at `p` on the right,
`(/p - /k + m) /w u = 2 (p·w) u - /k /w u`: the numerator of a propagator of momentum `p - k`
splits into a scalar and a spin term. -/
theorem diracBilinear_mul_diracMassShellNumerator_sub_mul_diracSlash {p : Vector 3} {m : ℝ}
    {u : Fin 4 → ℂ} (hu : slash p *ᵥ u = (m : ℂ) • u) (w k : Vector 3)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    diracBilinear v (Γ * diracMassShellNumerator (p - k) m * slash w) u =
      2 * (⟪p, w⟫ₘ : ℂ) * diracBilinear v Γ u -
        diracBilinear v (Γ * slash k * slash w) u := by
  have h : Γ * diracMassShellNumerator (p - k) m * slash w =
      (2 * (⟪p, w⟫ₘ : ℂ)) • Γ - Γ * slash w * slash p + (m : ℂ) • (Γ * slash w) -
        Γ * slash k * slash w := by
    have ha := congrArg (Γ * ·) (eq_sub_of_add_eq (diracSlash_anticomm p w))
    simp only [mul_sub, mul_smul_comm, mul_one] at ha
    rw [diracMassShellNumerator_def, diracSlash_sub, mul_assoc Γ (slash w), ← ha]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      mul_assoc]
    abel
  rw [h, diracBilinear_sub, diracBilinear_add, diracBilinear_sub,
    diracBilinear_mul_diracSlash_of_diracSlash_mulVec_eq hu, diracBilinear_smul, diracBilinear_smul]
  ring

/-- Equality of Dirac bilinears on the two on-shell solution spaces implies equality of
the sandwiched matrices, even at zero mass. -/
theorem diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v →
      slash p *ᵥ u = (m : ℂ) • u → diracBilinear v A u = diracBilinear v B u) :
    diracMassShellNumerator p' m * A * diracMassShellNumerator p m =
      diracMassShellNumerator p' m * B * diracMassShellNumerator p m := by
  have he (v u : Fin 4 → ℂ) := h _ _ (diracSlash_mulVec_diracMassShellNumerator hp' v)
    (diracSlash_mulVec_diracMassShellNumerator hp u)
  simp only [diracBilinear_mulVec_left, diracBilinear_mulVec_right,
    diracBar_diracMassShellNumerator, ← mul_assoc] at he
  simp only [diracBilinear_def] at he
  have hm : γ0 * (diracMassShellNumerator p' m * A * diracMassShellNumerator p m) =
      γ0 * (diracMassShellNumerator p' m * B * diracMassShellNumerator p m) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    apply dotProduct_eq
    intro v
    rw [dotProduct_comm _ v, dotProduct_comm _ v]
    simpa only [star_star, mul_assoc] using he (star v) u
  simpa only [← mul_assoc, γ0_mul_γ0, one_mul] using congrArg (γ0 * ·) hm

/-- At nonzero mass, equality of sandwiched matrices is equivalent to equality of all
on-shell Dirac bilinears. -/
theorem diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hm : m ≠ 0)
    {A B : Matrix (Fin 4) (Fin 4) ℂ} :
    diracMassShellNumerator p' m * A * diracMassShellNumerator p m =
        diracMassShellNumerator p' m * B * diracMassShellNumerator p m ↔
      ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v →
        slash p *ᵥ u = (m : ℂ) • u → diracBilinear v A u = diracBilinear v B u := by
  refine ⟨?_, diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq hp hp'⟩
  intro h v u hv hu
  have he : diracBilinear (diracMassShellNumerator p' m *ᵥ v) A
      (diracMassShellNumerator p m *ᵥ u) =
      diracBilinear (diracMassShellNumerator p' m *ᵥ v) B
        (diracMassShellNumerator p m *ᵥ u) := by
    simp only [diracBilinear_mulVec_left, diracBilinear_mulVec_right,
      diracBar_diracMassShellNumerator, ← mul_assoc, h]
  simp only [diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq hv,
    diracMassShellNumerator_mulVec_of_diracSlash_mulVec_eq hu, diracBilinear_smul_left,
    diracBilinear_smul_right, star_mul, star_ofNat, Complex.star_def, Complex.conj_ofReal,
    ← mul_assoc] at he
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hmC) hmC) two_ne_zero) he

/-- Between the mass-shell numerators of masses `m` (incoming) and `m'` (outgoing) the slash of
the transfer is the mass difference, `(/p' + m') (/p' - /p) (/p + m) = (m' - m) (/p' + m')(/p + m)`:
`ū' /Δ u = (m' - m) ū' u`, which vanishes at equal masses (conservation of the vector
current). -/
theorem diracMassShellNumerator_mul_diracSlash_sub_mul_diracMassShellNumerator
    {p p' : Vector 3} {m m' : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m' ^ 2) :
    diracMassShellNumerator p' m' * slash (p' - p) * diracMassShellNumerator p m =
      ((m' : ℂ) - m) • (diracMassShellNumerator p' m' * diracMassShellNumerator p m) := by
  simp only [diracSlash_sub, mul_sub, sub_mul, diracMassShellNumerator_mul_diracSlash hp',
    mul_assoc _ (slash p), diracSlash_mul_diracMassShellNumerator hp, smul_mul_assoc,
    mul_smul_comm, sub_smul]

/-- Between the mass-shell numerators of masses `m` (incoming) and `m'` (outgoing) the slash of
the sum of the momenta is the sum of the masses,
`(/p' + m') (/p + /p') (/p + m) = (m' + m) (/p' + m')(/p + m)`. -/
theorem diracMassShellNumerator_mul_diracSlash_add_mul_diracMassShellNumerator
    {p p' : Vector 3} {m m' : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m' ^ 2) :
    diracMassShellNumerator p' m' * slash (p + p') * diracMassShellNumerator p m =
      ((m' : ℂ) + m) • (diracMassShellNumerator p' m' * diracMassShellNumerator p m) := by
  simp only [Fermion.Dirac.Slash.slash_add, mul_add, add_mul,
    diracMassShellNumerator_mul_diracSlash hp', mul_assoc _ (slash p),
    diracSlash_mul_diracMassShellNumerator hp, smul_mul_assoc, mul_smul_comm]
  module

/-- **The Gordon identity** between the mass-shell numerators: for `p` on the mass shell of `m`
and `p'` on that of `m'`, with `Δ = p' - p`,

  `(/p' + m') i σ^{wΔ} (/p + m) = (m' + m) (/p' + m') /w (/p + m) - (p + p')·w (/p' + m')(/p + m)`.

Between on-shell spinors it reads `ū' i σ^{wΔ} u = (m' + m) ū' /w u - (p + p')·w ū' u`. -/
theorem diracMassShellNumerator_mul_I_smul_endEquivMatrix_sigmaMatrix_mul_diracMassShellNumerator
    {p p' : Vector 3} {m m' : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m' ^ 2)
    (w : Vector 3) :
    diracMassShellNumerator p' m' *
        (Complex.I • Fermion.Dirac.endEquivMatrix (sigmaMatrix w (p' - p))) *
        diracMassShellNumerator p m =
      ((m' : ℂ) + m) • (diracMassShellNumerator p' m' * slash w * diracMassShellNumerator p m) -
        (⟪p + p', w⟫ₘ : ℂ) • (diracMassShellNumerator p' m' * diracMassShellNumerator p m) := by
  have hN := diracSlash_mul_diracMassShellNumerator hp
  have hN' := diracMassShellNumerator_mul_diracSlash hp'
  have h1 := diracSlash_anticomm p w
  have h2 := diracSlash_anticomm w p'
  have hsum : (⟪p + p', w⟫ₘ : ℂ) = ⟪p, w⟫ₘ + ⟪w, p'⟫ₘ := by
    simp only [map_add, _root_.add_apply, minkowskiProduct_symm w p', Complex.ofReal_add]
  -- `/Δ /w - /w /Δ = 2 (/p' /w + /w /p) - 2 (p + p')·w`, from the two anticommutators
  have he : slash (p' - p) * slash w - slash w * slash (p' - p) =
      (2 : ℂ) • (slash p' * slash w + slash w * slash p) -
        (2 * (⟪p + p', w⟫ₘ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [diracSlash_sub, mul_sub, sub_mul, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, hsum]
    module
  rw [I_smul_endEquivMatrix_sigmaMatrix, he]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    ← mul_assoc, hN']
  simp only [mul_assoc, hN, mul_smul_comm]
  module

/-- **The forward Gordon identity**: a slash between two numerators of the same on-shell
momentum is the pairing with that momentum, `(/p + m) /u (/p + m) = 2 (p·u) (/p + m)`. Between
on-shell spinors of equal momentum it reads `ū' /u u = (p·u / m) ū' u` at nonzero mass. -/
theorem diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator_self {p : Vector 3}
    {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (u : Vector 3) :
    diracMassShellNumerator p m * slash u * diracMassShellNumerator p m =
      (2 * (⟪p, u⟫ₘ : ℂ)) • diracMassShellNumerator p m := by
  have h := diracSlash_anticomm p u
  have hN := diracMassShellNumerator_mul_diracSlash hp
  -- `/u (/p + m) = 2 (p·u) - (/p - m) /u`, and `(/p + m)(/p - m) = 0` on shell
  have hu : slash u * diracMassShellNumerator p m =
      (2 * (⟪p, u⟫ₘ : ℂ)) • 1 - (slash p - (m : ℂ) • 1) * slash u := by
    rw [diracMassShellNumerator_def, ← h]
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  rw [mul_assoc, hu]
  simp only [mul_sub, sub_mul, mul_smul_comm, mul_one, ← mul_assoc, hN]
  module

/-- A Dirac numerator between two numerators of an on-shell momentum is a multiple of the latter,
`(/p + m)(/q + m')(/p + m) = (2 p·q + 2 m m') (/p + m)`. -/
theorem diracMassShellNumerator_mul_diracMassShellNumerator_mul_self {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (q : Vector 3) (m' : ℝ) :
    diracMassShellNumerator p m * diracMassShellNumerator q m' * diracMassShellNumerator p m =
      ((2 * ⟪p, q⟫ₘ + 2 * m * m' : ℝ) : ℂ) • diracMassShellNumerator p m := by
  rw [diracMassShellNumerator_def q, mul_add, add_mul,
    diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator_self hp, mul_smul_comm,
    mul_one, smul_mul_assoc, diracMassShellNumerator_mul_self hp]
  push_cast
  module

/-- A linear family of vertices between the outgoing and incoming Dirac numerators. -/
def diracMassShellSandwich {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (p p' : Vector 3) (m : ℝ) (V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) :
    C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.mulLeftRight ℂ (diracMassShellNumerator p' m,
    diracMassShellNumerator p m)).comp V

@[simp]
theorem diracMassShellSandwich_apply {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (p p' : Vector 3) (m : ℝ) (V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) (c : C) :
    diracMassShellSandwich p p' m V c =
      diracMassShellNumerator p' m * V c * diracMassShellNumerator p m := (rfl)

/-- Conjugating a Dirac numerator by chirality negates the numerator with the opposite mass. -/
theorem gamma5_mul_diracMassShellNumerator_mul_gamma5 (p : Vector 3) (m : ℝ) :
    γ5 * (diracMassShellNumerator p m * γ5) = -diracMassShellNumerator p (-m) := by
  rw [← mul_assoc]
  simp [diracMassShellNumerator_def, gamma5_mul_diracSlash, mul_add, add_mul, mul_assoc,
    add_comm]

/-- An injective sandwiched vertex family has unique coefficients on the physical spinor spaces. -/
theorem diracMassShellSandwich_coeff_eq {C : Type*} [AddCommMonoid C] [Module ℂ C]
    {p p' : Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    {V : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ}
    (hi : Function.Injective (diracMassShellSandwich p p' m V)) {c c' : C}
    (h : ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v →
      slash p *ᵥ u = (m : ℂ) • u → diracBilinear v (V c) u = diracBilinear v (V c') u) :
    c = c' := by
  apply hi
  simp only [diracMassShellSandwich_apply]
  exact diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq hp hp' h

/-- Sandwiched vertices related by hermiticity agree. Suppose the Dirac bar carries the vertex
family `V` to `V'` with conjugated coefficients, `\bar{V(c)} = V'(c*)`. If the on-shell bilinears
of `V'(c')` with the roles of `p` and `p'` exchanged are the complex conjugates of those of
`V(c)`, `\bar{u} V'(c') v = (\bar{v} V(c) u)*`, then `V'(c')` and `V'(c*)` agree between
incoming `p'` and outgoing `p`. -/
theorem diracMassShellSandwich_eq_apply_star {C : Type*} [AddCommMonoid C] [Module ℂ C]
    [Star C] {p p' : Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    {V V' : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hV : ∀ c, diracBar (V c) = V' (star c))
    {c c' : C}
    (h : ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v → slash p *ᵥ u = (m : ℂ) • u →
      diracBilinear u (V' c') v = star (diracBilinear v (V c) u)) :
    diracMassShellSandwich p' p m V' c' = diracMassShellSandwich p' p m V' (star c) := by
  simp only [diracMassShellSandwich_apply]
  exact diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq hp' hp fun u v hu hv => by
    rw [h v u hv hu, star_diracBilinear, hV]

/-- Coefficients related by hermiticity are complex conjugate: under the hypotheses of
`diracMassShellSandwich_eq_apply_star`, if the sandwiched family `V'` between incoming `p'` and
outgoing `p` is injective, then `c' = c*`. -/
theorem diracMassShellSandwich_coeff_eq_star {C : Type*} [AddCommMonoid C] [Module ℂ C]
    [Star C] {p p' : Vector 3} {m : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2)
    {V V' : C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ} (hV : ∀ c, diracBar (V c) = V' (star c))
    (hi : Function.Injective (diracMassShellSandwich p' p m V')) {c c' : C}
    (h : ∀ (v u : Fin 4 → ℂ), slash p' *ᵥ v = (m : ℂ) • v → slash p *ᵥ u = (m : ℂ) • u →
      diracBilinear u (V' c') v = star (diracBilinear v (V c) u)) :
    c' = star c :=
  hi (diracMassShellSandwich_eq_apply_star hp hp' hV h)

/-- Expansion of a trace probe of a vertex between two Dirac numerators, with
independent incoming and outgoing masses. -/
theorem trace_mul_diracMassShellNumerator_mul_mul_diracMassShellNumerator
    (p p' : Vector 3) (m m' : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    trace (A * (diracMassShellNumerator p' m' * B * diracMassShellNumerator p m)) =
      trace (A * slash p' * B * slash p) +
        (m : ℂ) * trace (A * slash p' * B) +
        (m' : ℂ) * trace (A * B * slash p) +
        (m' : ℂ) * (m : ℂ) * trace (A * B) := by
  simp only [diracMassShellNumerator_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one, trace_add, trace_smul, smul_eq_mul, ← mul_assoc]
  ring

/-- The trace of a Dirac numerator, `tr(/p + m) = 4 m`. -/
@[simp]
theorem trace_diracMassShellNumerator (p : Vector 3) (m : ℝ) :
    trace (diracMassShellNumerator p m) = 4 * (m : ℂ) := by
  simp [diracMassShellNumerator_def, trace_diracSlash, mul_comm]

open Fermion.Dirac in
/-- The Dirac numerator of a nonzero on-shell momentum has a two-dimensional image,
including at zero mass. -/
theorem rank_diracMassShellNumerator {p : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (h0 : p ≠ 0) : (diracMassShellNumerator p m).rank = 2 := by
  have hshell : ⟪p, p⟫ₘ = (-m) ^ 2 := by simpa only [neg_sq] using hp
  let D : Module.End ℂ Fermion.Dirac := gammaMatrix p + (m : ℂ) • 1
  have hD : gammaMatrix p - (-m) • 1 = D := by
    apply LinearMap.ext
    intro ψ
    simp only [D, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, Complex.coe_smul, _root_.neg_smul, sub_neg_eq_add]
  have hker : Module.finrank ℂ (LinearMap.ker D) = 2 := by
    rw [← hD]
    exact finrank_ker_gammaMatrix_sub_smul_one_eq_two hshell h0
  have hdim := D.finrank_range_add_finrank_ker
  rw [hker, finrank_eq_four] at hdim
  have hmat : diracMassShellNumerator p m = endEquivMatrix D := by
    simp only [D, diracMassShellNumerator_def, Fermion.Dirac.Slash.slash, map_add, map_smul,
      map_one]
  rw [hmat, rank_endEquivMatrix]
  omega

/-- For nonzero incoming and outgoing on-shell momenta, the space of all sandwiched vertex matrices
has dimension four. -/
theorem finrank_range_mulLeftRight_diracMassShellNumerator {p p' : Vector 3} {m m' : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m' ^ 2)
    (h0 : p ≠ 0) (h0' : p' ≠ 0) :
    Module.finrank ℂ (LinearMap.range (LinearMap.mulLeftRight ℂ
      (diracMassShellNumerator p' m', diracMassShellNumerator p m))) = 4 := by
  rw [finrank_range_mulLeftRight_matrix, rank_diracMassShellNumerator hp h0,
    rank_diracMassShellNumerator hp' h0']

/-- The trace of the product of two Dirac numerators,
`tr((/p' + m')(/p + m)) = 4 (p'·p + m'm)`. -/
theorem trace_diracMassShellNumerator_mul_diracMassShellNumerator (p p' : Vector 3) (m m' : ℝ) :
    trace (diracMassShellNumerator p' m' * diracMassShellNumerator p m) =
      4 * ((⟪p', p⟫ₘ : ℂ) + (m' : ℂ) * m) := by
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_add, trace_smul, trace_diracSlash_mul_diracSlash, trace_diracSlash,
    trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- The trace of a slash between two Dirac numerators,
`tr((/p' + m') /w (/p + m)) = 4 (m p'·w + m' p·w)`. -/
theorem trace_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator
    (p p' w : Vector 3) (m m' : ℝ) :
    trace (diracMassShellNumerator p' m' * slash w * diracMassShellNumerator p m) =
      4 * ((m : ℂ) * ⟪p', w⟫ₘ + (m' : ℂ) * ⟪p, w⟫ₘ) := by
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_add, trace_smul, trace_diracSlash_mul_diracSlash_mul_diracSlash,
    trace_diracSlash_mul_diracSlash, trace_diracSlash, smul_eq_mul, minkowskiProduct_symm w p]
  ring

/-- On the mass shells of `m` and `m'` the trace of the product of two Dirac numerators is fixed
by the transfer, `tr((/p' + m')(/p + m)) = 2 ((m' + m)² - (p' - p)²)`. -/
theorem trace_diracMassShellNumerator_mul_diracMassShellNumerator_of_minkowskiProduct_self_eq
    {p p' : Vector 3} {m m' : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m' ^ 2) :
    trace (diracMassShellNumerator p' m' * diracMassShellNumerator p m) =
      2 * (((m' : ℂ) + m) ^ 2 - (⟪p' - p, p' - p⟫ₘ : ℂ)) := by
  rw [trace_diracMassShellNumerator_mul_diracMassShellNumerator, minkowskiProduct_sub_self, hp,
    hp']
  push_cast
  ring

/-- For momenta on the mass shells of `m` and `m'` whose transfer satisfies
`(p' - p)² ≠ (m' + m)²`, the product `(/p' + m')(/p + m)` of the Dirac numerators is nonzero: its
trace is `2 ((m' + m)² - (p' - p)²)`. -/
theorem diracMassShellNumerator_mul_diracMassShellNumerator_ne_zero {p p' : Vector 3}
    {m m' : ℝ} (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m' ^ 2)
    (ht : ⟪p' - p, p' - p⟫ₘ ≠ (m' + m) ^ 2) :
    diracMassShellNumerator p' m' * diracMassShellNumerator p m ≠ 0 := by
  intro h
  have h1 := congrArg trace h
  rw [trace_diracMassShellNumerator_mul_diracMassShellNumerator_of_minkowskiProduct_self_eq hp hp',
    trace_zero] at h1
  have h2 : 2 * ((m' + m) ^ 2 - ⟪p' - p, p' - p⟫ₘ) = 0 := by exact_mod_cast h1
  exact ht (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).symm

/-- The trace of a slash times the product of two Dirac numerators,
`tr(/u (/p' + m')(/p + m)) = 4 (m u·p' + m' u·p)`. -/
theorem trace_diracSlash_mul_diracMassShellNumerator_mul_diracMassShellNumerator
    (p p' u : Vector 3) (m m' : ℝ) :
    trace (slash u * (diracMassShellNumerator p' m' * diracMassShellNumerator p m)) =
      4 * ((m : ℂ) * ⟪u, p'⟫ₘ + (m' : ℂ) * ⟪u, p⟫ₘ) := by
  have h := trace_mul_diracMassShellNumerator_mul_mul_diracMassShellNumerator p p' m m' (slash u) 1
  simp only [mul_one, trace_diracSlash_mul_diracSlash_mul_diracSlash,
    trace_diracSlash_mul_diracSlash, trace_diracSlash] at h
  rw [h]
  ring

/-- The trace of two slashes interleaved with two Dirac numerators,
`tr(/u (/p' + m') /w (/p + m)) = 4 ((u·p')(w·p) - (u·w)(p'·p) + (u·p)(p'·w)) + 4 m'm (u·w)`. -/
theorem trace_diracSlash_mul_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator
    (p p' u w : Vector 3) (m m' : ℝ) :
    trace (slash u * (diracMassShellNumerator p' m' * slash w * diracMassShellNumerator p m)) =
      4 * ((⟪u, p'⟫ₘ : ℂ) * ⟪w, p⟫ₘ - (⟪u, w⟫ₘ : ℂ) * ⟪p', p⟫ₘ + (⟪u, p⟫ₘ : ℂ) * ⟪p', w⟫ₘ) +
        4 * (m' : ℂ) * m * ⟪u, w⟫ₘ := by
  simp only [trace_mul_diracMassShellNumerator_mul_mul_diracMassShellNumerator,
    trace_diracSlash_mul_diracSlash_mul_diracSlash_mul_diracSlash,
    trace_diracSlash_mul_diracSlash_mul_diracSlash, trace_diracSlash_mul_diracSlash]
  ring

/-- At nonzero mass, a matrix whose mass-shell sandwich is `c` times that of the identity has
`c` times the bilinear of the identity on every pair of physical spinors. -/
theorem diracBilinear_eq_mul_of_diracMassShellNumerator_mul_eq_smul {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hm : m ≠ 0)
    {A : Matrix (Fin 4) (Fin 4) ℂ} {c : ℂ}
    (h : diracMassShellNumerator p' m * A * diracMassShellNumerator p m =
      c • (diracMassShellNumerator p' m * diracMassShellNumerator p m))
    {v u : Fin 4 → ℂ} (hv : slash p' *ᵥ v = (m : ℂ) • v)
    (hu : slash p *ᵥ u = (m : ℂ) • u) : diracBilinear v A u = c * diracBilinear v 1 u := by
  rw [← diracBilinear_smul]
  refine (diracMassShellNumerator_mul_eq_iff_forall_diracBilinear_eq hp hp' hm).mp ?_ v u hv hu
  rw [h, mul_smul_comm, mul_one, smul_mul_assoc]

/-- At nonzero mass a matrix with vanishing mass-shell sandwich has zero bilinear on every
pair of physical spinors. -/
theorem diracBilinear_eq_zero_of_diracMassShellNumerator_mul_eq_zero {p p' : Vector 3} {m : ℝ}
    (hp : ⟪p, p⟫ₘ = m ^ 2) (hp' : ⟪p', p'⟫ₘ = m ^ 2) (hm : m ≠ 0)
    {A : Matrix (Fin 4) (Fin 4) ℂ}
    (h : diracMassShellNumerator p' m * A * diracMassShellNumerator p m = 0)
    {v u : Fin 4 → ℂ} (hv : slash p' *ᵥ v = (m : ℂ) • v)
    (hu : slash p *ᵥ u = (m : ℂ) • u) : diracBilinear v A u = 0 := by
  rw [diracBilinear_eq_mul_of_diracMassShellNumerator_mul_eq_smul hp hp' hm
    (h.trans (zero_smul ℂ _).symm) hv hu, zero_mul]

end EpsilonEridani

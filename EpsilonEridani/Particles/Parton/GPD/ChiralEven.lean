/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.AxialDecomposition
public import EpsilonEridani.Particles.Parton.GPD.VectorDecomposition
import EpsilonEridani.Mathematics.Algebra.Ring.Regular

/-!
# Reflection-parity criteria for the chiral-even GPD ranges

The reflection normal to a spacelike vector orthogonal to the two hadron momenta and
the light-cone direction fixes the kinematics. Its spin representative is proportional
to `/e γ⁵`. The sandwiched vector structures are even and the sandwiched axial structures
are odd. At nonzero mass and strict transfer, the parity conditions characterize membership
in the corresponding ranges, with nonzero skewness required for the axial criterion.
A correlator admits the corresponding decomposition once its sandwiched matrix is shown
to have that parity under these hypotheses.

The proof fills the four-dimensional space of sandwiched matrices with two independent
structures of each parity. For the dimension argument the pseudoscalar structure is
used without its skewness prefactor, so the vector existence theorem also applies at
zero skewness.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §§3.2 and 3.5.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac.Slash
open OnShellPair LinearMap Module

variable {M : ℝ} (K : OffForwardKinematics 3 M)

local notation "N" => slash K.normalizedLightConeDirection
local notation "S₁" => diracMassShellNumerator K.pPrime M
local notation "S₂" => diracMassShellNumerator K.p M
local notation "R[" e "]" => slash e * γ5

local instance : HasUniqueDiv (Matrix (Fin 4) (Fin 4) ℂ) := .of_isTorsionFree ℂ _

/-- The on-shell vector structures commute with the spin reflection fixing the kinematics. -/
theorem commute_diracSlash_mul_gamma5_vectorGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    Commute R[e] (vectorGpdSandwich K c) := by
  have hΔ : ⟪e, K.delta⟫ₘ = 0 := by simp [K.delta_def, hp, hp']
  have hN := commute_diracSlash_mul_gamma5_diracSlash hn
  have hd := commute_diracSlash_mul_gamma5_diracSlash hΔ
  have hv := (hN.smul_right c.1).add_right
    (((hd.mul_right hN).sub_right (hN.mul_right hd)).smul_right (c.2 / (4 * (M : ℂ))))
  rw [vectorGpdSandwich_apply, vectorGpdVertex_eq_commutator]
  exact ((commute_diracSlash_mul_gamma5_diracMassShellNumerator hp' M).mul_right hv).mul_right
    (commute_diracSlash_mul_gamma5_diracMassShellNumerator hp M)

private def axialBasisSandwich : (ℂ × ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  diracMassShellSandwich K.p K.pPrime M
    ((LinearMap.fst ℂ ℂ ℂ).smulRight (N * γ5) + (LinearMap.snd ℂ ℂ ℂ).smulRight γ5)

private theorem axialBasisSandwich_apply (c : ℂ × ℂ) :
    axialBasisSandwich K c = S₁ * ((c.1 • N + c.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * γ5) * S₂ := by
  simp [axialBasisSandwich, add_mul]

private theorem axialBasisSandwich_injective (ht : K.tMom < tZero M K.skewness) :
    Function.Injective (axialBasisSandwich K) := by
  apply (injective_iff_map_eq_zero (axialBasisSandwich K)).2
  intro c hc
  have h := congrArg (· * γ5) hc
  rw [axialBasisSandwich_apply] at h
  simp only [mul_assoc, gamma5_mul_diracMassShellNumerator_mul_gamma5, mul_neg,
    neg_eq_zero, zero_mul] at h
  rw [← mul_assoc] at h
  obtain ⟨h₁, h₂⟩ := (K.diracMassShellNumerator_mul_slash_add_mul_neg_eq_zero_iff ht c.1 c.2).mp h
  exact Prod.ext h₁ h₂

private theorem diracSlash_mul_gamma5_mul_axialBasisSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    R[e] * axialBasisSandwich K c = -(axialBasisSandwich K c * R[e]) := by
  have hmiddle := ((commute_diracSlash_mul_gamma5_diracSlash hn).smul_right c.1).add_right
    ((Commute.one_right R[e]).smul_right c.2)
  have hg : SemiconjBy R[e] γ5 (-γ5) := by
    rw [SemiconjBy, neg_mul]
    simp only [← mul_assoc, gamma5_mul_diracSlash, neg_mul, neg_neg]
  have h₁ : SemiconjBy R[e] S₁ S₁ := commute_diracSlash_mul_gamma5_diracMassShellNumerator hp' M
  have h₂ : SemiconjBy R[e] S₂ S₂ := commute_diracSlash_mul_gamma5_diracMassShellNumerator hp M
  have h := (h₁.mul_right (SemiconjBy.mul_right hmiddle hg)).mul_right h₂
  rw [axialBasisSandwich_apply]
  simpa only [mul_neg, neg_mul] using h.eq

private theorem axialGpdSandwich_eq_axialBasisSandwich (c : ℂ × ℂ) :
    axialGpdSandwich K c =
      axialBasisSandwich K (c.1, c.2 * (-(K.skewness : ℂ) / (M : ℂ))) := by
  simp [axialBasisSandwich_apply, add_mul, smul_smul]

/-- The on-shell axial structures anticommute with the spin reflection fixing the kinematics. -/
theorem diracSlash_mul_gamma5_mul_axialGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    R[e] * axialGpdSandwich K c = -(axialGpdSandwich K c * R[e]) := by
  rw [axialGpdSandwich_eq_axialBasisSandwich]
  exact diracSlash_mul_gamma5_mul_axialBasisSandwich K hp hp' hn _

private theorem exists_vector_add_axial (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ c d : ℂ × ℂ, vectorGpdSandwich K c + axialBasisSandwich K d = S₁ * A * S₂ := by
  let f := (vectorGpdSandwich K).coprod (axialBasisSandwich K)
  let g := LinearMap.mulLeftRight ℂ (S₁, S₂)
  have heval (c d : ℂ × ℂ) : f (c, d) = vectorGpdSandwich K c + axialBasisSandwich K d :=
    LinearMap.coprod_apply _ _ _
  have hle : range f ≤ range g := by
    rintro B ⟨⟨c, d⟩, rfl⟩
    refine ⟨vectorGpdVertex K c +
      ((d.1 • N + d.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * γ5), ?_⟩
    simp [heval, g, axialBasisSandwich_apply, mul_add, add_mul]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    rintro ⟨c, d⟩ h
    rw [heval] at h
    have hy := (commute_diracSlash_mul_gamma5_vectorGpdSandwich K hp hp' hn c).symm
    have hx : axialBasisSandwich K d * R[e] = -(R[e] * axialBasisSandwich K d) := by
      rw [diracSlash_mul_gamma5_mul_axialBasisSandwich K hp hp' hn d, neg_neg]
    have hsplit := (isUnit_diracSlash_mul_gamma5 he).isRegular.left
      |>.mul_add_eq_zero_iff_of_commute_of_anticommute (Commute.one_left _) hy hx
    obtain ⟨hc, hd⟩ := hsplit.mp (by simpa only [one_mul] using h)
    simp only [one_mul] at hc hd
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (vectorGpdSandwich_injective K hm ht) _ hc)
      ((injective_iff_map_eq_zero _).1 (axialBasisSandwich_injective K ht) _ hd)
  have hrange : range f = range g := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_range_of_inj hinj, finrank_range_mulLeftRight_diracMassShellNumerator
      K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self hm hm]
    simp [Module.finrank_prod]
  obtain ⟨⟨c, d⟩, h⟩ : g A ∈ range f := hrange ▸ mem_range_self g A
  exact ⟨c, d, h⟩

/-- At strict transfer a massive on-shell vertex has a vector GPD decomposition exactly
when its sandwiched matrix is even under a spin reflection fixing the kinematics. -/
theorem mem_range_vectorGpdSandwich_iff_commute (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    S₁ * A * S₂ ∈ range (vectorGpdSandwich K) ↔ Commute R[e] (S₁ * A * S₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact commute_diracSlash_mul_gamma5_vectorGpdSandwich K hp hp' hn c
  · intro h
    have hs := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
    obtain ⟨c, d, hcd⟩ := exists_vector_add_axial K hm ht hs hp hp' hn A
    have hy := ((commute_diracSlash_mul_gamma5_vectorGpdSandwich K hp hp' hn c).sub_right h).symm
    have hx : axialBasisSandwich K d * R[e] = -(R[e] * axialBasisSandwich K d) := by
      rw [diracSlash_mul_gamma5_mul_axialBasisSandwich K hp hp' hn d, neg_neg]
    have hsplit := (isUnit_diracSlash_mul_gamma5 hs).isRegular.left
      |>.mul_add_eq_zero_iff_of_commute_of_anticommute (Commute.one_left _) hy hx
    have hd := (hsplit.mp (by
      rw [one_mul, sub_add_eq_add_sub, hcd, sub_self])).2
    rw [one_mul] at hd
    exact ⟨c, by simpa [hd] using hcd⟩

/-- At strict transfer and nonzero skewness a massive on-shell vertex has an axial
GPD decomposition exactly when its sandwiched matrix is odd under a spin reflection
fixing the kinematics. Nonzero skewness makes the pseudoscalar prefactor invertible. -/
theorem mem_range_axialGpdSandwich_iff_anticommute (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    S₁ * A * S₂ ∈ range (axialGpdSandwich K) ↔
      R[e] * (S₁ * A * S₂) = -((S₁ * A * S₂) * R[e]) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact diracSlash_mul_gamma5_mul_axialGpdSandwich K hp hp' hn c
  · intro h
    have hs := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
    obtain ⟨c, d, hcd⟩ := exists_vector_add_axial K hm ht hs hp hp' hn A
    have hy := (commute_diracSlash_mul_gamma5_vectorGpdSandwich K hp hp' hn c).symm
    have hx : (axialBasisSandwich K d - S₁ * A * S₂) * R[e] =
        -(R[e] * (axialBasisSandwich K d - S₁ * A * S₂)) := by
      rw [sub_mul, mul_sub, diracSlash_mul_gamma5_mul_axialBasisSandwich K hp hp' hn d, h,
        neg_sub_neg, neg_sub]
    have hsplit := (isUnit_diracSlash_mul_gamma5 hs).isRegular.left
      |>.mul_add_eq_zero_iff_of_commute_of_anticommute (Commute.one_left _) hy hx
    have hc := (hsplit.mp (by rw [one_mul, ← add_sub_assoc, hcd, sub_self])).1
    rw [one_mul] at hc
    let k := -(K.skewness : ℂ) / (M : ℂ)
    have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hξ)) (ofReal_ne_zero.mpr hm)
    refine ⟨(d.1, d.2 / k), ?_⟩
    rw [axialGpdSandwich_eq_axialBasisSandwich]
    have hk' : (d.2 / k) * (-(K.skewness : ℂ) / (M : ℂ)) = d.2 := div_mul_cancel₀ _ hk
    simpa only [Prod.fst, Prod.snd, hk', Prod.mk.eta, hc, zero_add] using hcd

end EpsilonEridani.Particles.Parton.GPD

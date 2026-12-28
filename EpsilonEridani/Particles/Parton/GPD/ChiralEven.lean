/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.AxialDecomposition
public import EpsilonEridani.Particles.Parton.GPD.VectorDecomposition
public import EpsilonEridani.Relativity.Fermions.Dirac.DiscreteSymmetry
import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

/-!
# Reflection-parity criteria for the chiral-even GPD ranges

The reflection normal to a spacelike vector orthogonal to the two hadron momenta and
the light-cone direction fixes the kinematics. Its spin representative is proportional
to `/e γ⁵`. The sandwiched vector structures are even and the sandwiched axial structures
are odd. At nonzero mass and strict transfer, the parity conditions characterize membership
in the vector and unscaled axial ranges, including at zero skewness. At nonzero skewness
the physical axial sandwich has the same range as the unscaled one.
A correlator admits the corresponding decomposition once its sandwiched matrix is shown
to have that parity under these hypotheses.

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

/-- The on-shell vector structures commute with the spin reflection fixing the kinematics. -/
theorem commute_diracReflection_vectorGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    Commute (diracReflection e) (vectorGpdSandwich K c) := by
  have hΔ : ⟪e, K.delta⟫ₘ = 0 := by simp [K.delta_def, hp, hp']
  have hN := commute_diracReflection_diracSlash hn
  have hd := commute_diracReflection_diracSlash hΔ
  have hv := (hN.smul_right c.1).add_right
    (((hd.mul_right hN).sub_right (hN.mul_right hd)).smul_right (c.2 / (4 * (M : ℂ))))
  rw [vectorGpdSandwich_apply, vectorGpdVertex_eq_commutator]
  exact semiconjBy_diracReflection_massShellSandwich hp hp' hv

/-- The unscaled axial structures anticommute with the spin reflection fixing the kinematics,
including at zero skewness. -/
theorem diracReflection_mul_unscaledAxialGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    diracReflection e * unscaledAxialGpdSandwich K c =
      -(unscaledAxialGpdSandwich K c * diracReflection e) := by
  have hmiddle := ((commute_diracReflection_diracSlash hn).smul_right c.1).add_right
    ((Commute.one_right (diracReflection e)).smul_right c.2)
  have hg : SemiconjBy (diracReflection e) γ5 (-γ5) := by
    rw [SemiconjBy, neg_mul]
    exact diracReflection_mul_γ5 e
  have h := semiconjBy_diracReflection_massShellSandwich (m := M) hp hp'
    (SemiconjBy.mul_right hmiddle hg)
  rw [unscaledAxialGpdSandwich_apply]
  simpa only [mul_neg, neg_mul] using h.eq

/-- The on-shell axial structures anticommute with the spin reflection fixing the kinematics. -/
theorem diracReflection_mul_axialGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    diracReflection e * axialGpdSandwich K c = -(axialGpdSandwich K c * diracReflection e) := by
  rw [axialGpdSandwich_eq_unscaledAxialGpdSandwich]
  exact diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn _

/-- At nonzero mass and strict transfer, every on-shell sandwich is a sum of vector and
unscaled axial structures. -/
theorem exists_vectorGpdSandwich_add_unscaledAxialGpdSandwich_eq (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ c d : ℂ × ℂ,
      vectorGpdSandwich K c + unscaledAxialGpdSandwich K d = S₁ * A * S₂ := by
  obtain ⟨e, he, hpe, horth⟩ :=
    exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero (by decide)
      (by rw [K.minkowskiProduct_p_self]; positivity) ![K.normalizedLightConeDirection, K.pPrime]
  have hp : ⟪e, K.p⟫ₘ = 0 := (minkowskiProduct_symm _ _).trans hpe
  have hp' : ⟪e, K.pPrime⟫ₘ = 0 := (minkowskiProduct_symm _ _).trans (horth 1)
  have hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0 := (minkowskiProduct_symm _ _).trans (horth 0)
  have hs : ⟪e, e⟫ₘ ≠ 0 := by simp [he]
  let f := (vectorGpdSandwich K).coprod (unscaledAxialGpdSandwich K)
  let g := LinearMap.mulLeftRight ℂ (S₁, S₂)
  have heval (c d : ℂ × ℂ) : f (c, d) = vectorGpdSandwich K c + unscaledAxialGpdSandwich K d :=
    LinearMap.coprod_apply _ _ _
  have hle : range f ≤ range g := by
    rintro B ⟨⟨c, d⟩, rfl⟩
    refine ⟨vectorGpdVertex K c +
      ((d.1 • N + d.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * γ5), ?_⟩
    simp [heval, g, mul_add, add_mul]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    rintro ⟨c, d⟩ h
    rw [heval] at h
    obtain ⟨hc, hd⟩ := eq_zero_and_eq_zero_of_reflection_parity hs
      (commute_diracReflection_vectorGpdSandwich K hp hp' hn c)
      (diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn d) h
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (vectorGpdSandwich_injective K hm ht) _ hc)
      ((injective_iff_map_eq_zero _).1 (unscaledAxialGpdSandwich_injective K ht) _ hd)
  have hrange : range f = range g := by
    have h0 {p : Vector 3} (hp : ⟪p, p⟫ₘ = M ^ 2) : p ≠ 0 := by
      rintro rfl
      exact hm (sq_eq_zero_iff.mp (by simpa using hp.symm))
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_range_of_inj hinj, finrank_range_mulLeftRight_diracMassShellNumerator
      K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self
      (h0 K.minkowskiProduct_p_self) (h0 K.minkowskiProduct_pPrime_self)]
    simp [Module.finrank_prod]
  obtain ⟨⟨c, d⟩, h⟩ : g A ∈ range f := hrange ▸ mem_range_self g A
  exact ⟨c, d, by rw [← heval, h, LinearMap.mulLeftRight_apply]⟩

/-- At strict transfer a massive on-shell vertex has a vector GPD decomposition exactly
when its sandwiched matrix is even under a spin reflection fixing the kinematics. -/
theorem mem_range_vectorGpdSandwich_iff_commute (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    S₁ * A * S₂ ∈ range (vectorGpdSandwich K) ↔ Commute (diracReflection e) (S₁ * A * S₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact commute_diracReflection_vectorGpdSandwich K hp hp' hn c
  · intro h
    have hs := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
    obtain ⟨c, d, hcd⟩ := exists_vectorGpdSandwich_add_unscaledAxialGpdSandwich_eq K hm ht A
    have hd := (eq_zero_and_eq_zero_of_reflection_parity hs
      ((commute_diracReflection_vectorGpdSandwich K hp hp' hn c).sub_right h)
      (diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn d)
      (by rw [sub_add_eq_add_sub, hcd, sub_self])).2
    exact ⟨c, by simpa [hd] using hcd⟩

/-- At strict transfer the sandwich of a massive on-shell vertex lies in the unscaled axial
range exactly when it is odd under a spin reflection fixing the kinematics. -/
theorem mem_range_unscaledAxialGpdSandwich_iff_anticommute (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    S₁ * A * S₂ ∈ range (unscaledAxialGpdSandwich K) ↔
      diracReflection e * (S₁ * A * S₂) = -((S₁ * A * S₂) * diracReflection e) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn c
  · intro h
    have hs := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
    obtain ⟨c, d, hcd⟩ := exists_vectorGpdSandwich_add_unscaledAxialGpdSandwich_eq K hm ht A
    have hy : diracReflection e * (unscaledAxialGpdSandwich K d - S₁ * A * S₂) =
        -((unscaledAxialGpdSandwich K d - S₁ * A * S₂) * diracReflection e) := by
      rw [mul_sub, sub_mul, diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn d, h,
        neg_sub_neg, neg_sub]
    have hc := (eq_zero_and_eq_zero_of_reflection_parity hs
      (commute_diracReflection_vectorGpdSandwich K hp hp' hn c) hy
      (by rw [← add_sub_assoc, hcd, sub_self])).1
    exact ⟨d, by simpa only [hc, zero_add] using hcd⟩

/-- At nonzero mass and strict transfer, a pair of sandwiches lies in the product range of the
vector and unscaled axial GPD maps exactly when the first is reflection-even and the second is
reflection-odd. -/
theorem mem_range_vectorGpdSandwich_prodMap_unscaledAxialGpdSandwich_iff {e : Vector 3}
    (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) (he : e ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (B C : Matrix (Fin 4) (Fin 4) ℂ) :
    (S₁ * B * S₂, S₁ * C * S₂) ∈ range
      ((vectorGpdSandwich K).prodMap (unscaledAxialGpdSandwich K)) ↔
      Commute (diracReflection e) (S₁ * B * S₂) ∧
        diracReflection e * (S₁ * C * S₂) = -((S₁ * C * S₂) * diracReflection e) := by
  rw [range_prodMap, Submodule.mem_prod,
    mem_range_vectorGpdSandwich_iff_commute K hm ht he hp hp' hn B,
    mem_range_unscaledAxialGpdSandwich_iff_anticommute K hm ht he hp hp' hn C]

/-- At strict transfer and nonzero skewness a massive on-shell vertex has an axial
GPD decomposition exactly when its sandwiched matrix is odd under a spin reflection
fixing the kinematics. Nonzero skewness makes the pseudoscalar prefactor invertible. -/
theorem mem_range_axialGpdSandwich_iff_anticommute (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    S₁ * A * S₂ ∈ range (axialGpdSandwich K) ↔
      diracReflection e * (S₁ * A * S₂) = -((S₁ * A * S₂) * diracReflection e) := by
  rw [range_axialGpdSandwich_eq_range_unscaledAxialGpdSandwich K hm hξ]
  exact mem_range_unscaledAxialGpdSandwich_iff_anticommute K hm ht he hp hp' hn A

end EpsilonEridani.Particles.Parton.GPD

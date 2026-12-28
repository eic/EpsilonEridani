/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.AxialDecomposition
public import EpsilonEridani.Particles.Parton.GPD.VectorDecomposition
public import EpsilonEridani.Relativity.Fermions.Dirac.SolutionSpace
import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

/-!
# Reflection-parity criteria for the chiral-even GPD ranges

The reflection normal to a spacelike vector orthogonal to the two hadron momenta and
the light-cone direction fixes the kinematics. Its spin representative is proportional
to `/e γ⁵`. The sandwiched vector structures are even and the sandwiched axial structures
are odd. At nonzero mass and strict transfer, the parity conditions characterize membership
in the vector and unscaled axial ranges, including at zero skewness. At nonzero skewness
the physical axial sandwich has the same range as the unscaled one.
The matrix elements of an operator between spin-half states are sesquilinear forms on the
on-shell spinors. Under the same hypotheses each such form is a unique combination of the two
vector and the two axial structures (`onShellGpdDecomposition`). A form that the reflection
multiplies by `-e²` has only the vector part (`onShellGpdDecomposition_symm_snd_eq_zero`), and one
that it multiplies by `e²` only the axial part (`onShellGpdDecomposition_symm_fst_eq_zero`).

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

/-- The vector structures commute with the spin reflection fixing the kinematics. -/
theorem commute_diracReflection_vectorGpdVertex {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    Commute (diracReflection e) (vectorGpdVertex K c) := by
  have hΔ : ⟪e, K.delta⟫ₘ = 0 := by simp [K.delta_def, hp, hp']
  have hN := commute_diracReflection_diracSlash hn
  have hd := commute_diracReflection_diracSlash hΔ
  rw [vectorGpdVertex_eq_commutator]
  exact (hN.smul_right c.1).add_right
    (((hd.mul_right hN).sub_right (hN.mul_right hd)).smul_right (c.2 / (4 * (M : ℂ))))

/-- The on-shell vector structures commute with the spin reflection fixing the kinematics. -/
theorem commute_diracReflection_vectorGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    Commute (diracReflection e) (vectorGpdSandwich K c) := by
  rw [vectorGpdSandwich_apply]
  exact semiconjBy_diracReflection_massShellSandwich hp hp'
    (commute_diracReflection_vectorGpdVertex K hp hp' hn c)

/-- The unscaled axial structures anticommute with the spin reflection fixing the light-cone
direction. -/
theorem semiconjBy_diracReflection_unscaledAxialGpdVertex {e : Vector 3}
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    SemiconjBy (diracReflection e) (unscaledAxialGpdVertex K c)
      (-unscaledAxialGpdVertex K c) := by
  have hN := (commute_diracReflection_diracSlash hn).eq
  have hg := diracReflection_mul_γ5 e
  simp only [SemiconjBy, unscaledAxialGpdVertex_apply, mul_add, neg_add_rev, add_mul, neg_mul,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc, hN]
  simp only [mul_assoc, hg, mul_neg, _root_.smul_neg]
  abel

/-- The unscaled axial structures anticommute with the spin reflection fixing the kinematics,
including at zero skewness. -/
theorem diracReflection_mul_unscaledAxialGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    diracReflection e * unscaledAxialGpdSandwich K c =
      -(unscaledAxialGpdSandwich K c * diracReflection e) := by
  have h := semiconjBy_diracReflection_massShellSandwich (m := M) hp hp'
    (semiconjBy_diracReflection_unscaledAxialGpdVertex K hn c)
  rw [unscaledAxialGpdSandwich_apply]
  simpa only [mul_neg, neg_mul] using h.eq

/-- The on-shell axial structures anticommute with the spin reflection fixing the kinematics. -/
theorem diracReflection_mul_axialGpdSandwich {e : Vector 3}
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (c : ℂ × ℂ) :
    diracReflection e * axialGpdSandwich K c = -(axialGpdSandwich K c * diracReflection e) := by
  rw [axialGpdSandwich_eq_unscaledAxialGpdSandwich]
  exact diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn _

/-- At nonzero mass there is a unit spacelike vector orthogonal to the two hadron momenta and the
light-cone direction. The reflection normal to it fixes the kinematics. -/
theorem exists_minkowskiProduct_self_eq_neg_one_orthogonal (hm : M ≠ 0) :
    ∃ e : Vector 3, ⟪e, e⟫ₘ = -1 ∧ ⟪e, K.p⟫ₘ = 0 ∧ ⟪e, K.pPrime⟫ₘ = 0 ∧
      ⟪e, K.normalizedLightConeDirection⟫ₘ = 0 := by
  obtain ⟨e, he, hpe, horth⟩ :=
    exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero (by decide)
      (by rw [K.minkowskiProduct_p_self]; positivity) ![K.normalizedLightConeDirection, K.pPrime]
  exact ⟨e, he, (minkowskiProduct_symm _ _).trans hpe, (minkowskiProduct_symm _ _).trans (horth 1),
    (minkowskiProduct_symm _ _).trans (horth 0)⟩

/-- At nonzero mass and strict transfer the two vector and the two unscaled axial structures are
independent on the mass shell. -/
theorem vectorGpdSandwich_coprod_unscaledAxialGpdSandwich_injective (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) :
    Function.Injective ((vectorGpdSandwich K).coprod (unscaledAxialGpdSandwich K)) := by
  obtain ⟨e, he, hp, hp', hn⟩ := exists_minkowskiProduct_self_eq_neg_one_orthogonal K hm
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨c, d⟩ h
  rw [LinearMap.coprod_apply] at h
  obtain ⟨hc, hd⟩ := eq_zero_and_eq_zero_of_reflection_parity (by simp [he])
    (commute_diracReflection_vectorGpdSandwich K hp hp' hn c)
    (diracReflection_mul_unscaledAxialGpdSandwich K hp hp' hn d) h
  exact Prod.ext ((injective_iff_map_eq_zero _).1 (vectorGpdSandwich_injective K hm ht) _ hc)
    ((injective_iff_map_eq_zero _).1 (unscaledAxialGpdSandwich_injective K ht) _ hd)

/-- At nonzero mass and strict transfer, every on-shell sandwich is a sum of vector and
unscaled axial structures. -/
theorem exists_vectorGpdSandwich_add_unscaledAxialGpdSandwich_eq (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ c d : ℂ × ℂ,
      vectorGpdSandwich K c + unscaledAxialGpdSandwich K d = S₁ * A * S₂ := by
  let f := (vectorGpdSandwich K).coprod (unscaledAxialGpdSandwich K)
  let g := LinearMap.mulLeftRight ℂ (S₁, S₂)
  have heval (c d : ℂ × ℂ) : f (c, d) = vectorGpdSandwich K c + unscaledAxialGpdSandwich K d :=
    LinearMap.coprod_apply _ _ _
  have hle : range f ≤ range g := by
    rintro B ⟨⟨c, d⟩, rfl⟩
    refine ⟨vectorGpdVertex K c + unscaledAxialGpdVertex K d, ?_⟩
    rw [heval, vectorGpdSandwich_apply, unscaledAxialGpdSandwich_apply,
      LinearMap.mulLeftRight_apply, mul_add, add_mul]
  have hrange : range f = range g := by
    have h0 {p : Vector 3} (hp : ⟪p, p⟫ₘ = M ^ 2) : p ≠ 0 := by
      rintro rfl
      exact hm (sq_eq_zero_iff.mp (by simpa using hp.symm))
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_range_of_inj
        (vectorGpdSandwich_coprod_unscaledAxialGpdSandwich_injective K hm ht),
      finrank_range_mulLeftRight_diracMassShellNumerator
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

/-! ### Decomposition of matrix elements between spin-half states -/

/-- **The four on-shell structures.** At nonzero mass and strict transfer every sesquilinear form
on the outgoing and incoming on-shell spinors is `vbar (V + A) u` for a unique combination `V` of
the vector structures (`vectorGpdVertex`) and a unique combination `A` of the axial and
pseudoscalar structures (`unscaledAxialGpdVertex`). No symmetry of the form is assumed. The
equivalence sends the two coefficient pairs to the form, and its inverse extracts them. -/
def onShellGpdDecomposition (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) :
    ((ℂ × ℂ) × (ℂ × ℂ)) ≃ₗ[ℂ]
      (diracSolutionSpace K.pPrime M →ₗ⋆[ℂ] diracSolutionSpace K.p M →ₗ[ℂ] ℂ) :=
  LinearEquiv.ofBijective ((diracBilinearForm K.p K.pPrime M).comp
    ((vectorGpdVertex K).coprod (unscaledAxialGpdVertex K))) <| by
    have hiff (Γ Γ' : Matrix (Fin 4) (Fin 4) ℂ) := diracBilinearForm_eq_iff (Γ := Γ) (Γ' := Γ')
      K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self hm
    refine ⟨fun a b h => ?_, fun B => ?_⟩
    · refine vectorGpdSandwich_coprod_unscaledAxialGpdSandwich_injective K hm ht ?_
      simpa only [LinearMap.coprod_apply, vectorGpdSandwich_apply,
        unscaledAxialGpdSandwich_apply, mul_add, add_mul] using (hiff _ _).1 h
    · obtain ⟨Γ, rfl⟩ := diracBilinearForm_surjective K.minkowskiProduct_p_self
        K.minkowskiProduct_pPrime_self hm B
      obtain ⟨c, d, h⟩ := exists_vectorGpdSandwich_add_unscaledAxialGpdSandwich_eq K hm ht Γ
      refine ⟨(c, d), (hiff _ _).2 ?_⟩
      simpa only [LinearMap.coprod_apply, vectorGpdSandwich_apply,
        unscaledAxialGpdSandwich_apply, mul_add, add_mul] using h

/-- The form with given coefficients is the Dirac bilinear of the sum of the two vertices. -/
@[simp]
theorem onShellGpdDecomposition_apply (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    (c : (ℂ × ℂ) × (ℂ × ℂ)) (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    onShellGpdDecomposition K hm ht c v u =
      diracBilinear v (vectorGpdVertex K c.1) u +
        diracBilinear v (unscaledAxialGpdVertex K c.2) u := by
  rw [← diracBilinear_add]
  exact diracBilinearForm_apply _ v u

/-- Reflecting both spinors in the hyperplane that contains the kinematics multiplies the vector
part of a form by `-e²` and its axial part by `e²`. -/
theorem onShellGpdDecomposition_diracReflectionSolution (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) {e : Vector 3} (hp : ⟪e, K.p⟫ₘ = 0)
    (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0)
    (c : (ℂ × ℂ) × (ℂ × ℂ)) (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    onShellGpdDecomposition K hm ht c (diracReflectionSolution hp' M v)
        (diracReflectionSolution hp M u) =
      onShellGpdDecomposition K hm ht ((-(⟪e, e⟫ₘ : ℂ)) • c.1, (⟪e, e⟫ₘ : ℂ) • c.2) v u := by
  simp only [onShellGpdDecomposition_apply, coe_diracReflectionSolution_apply,
    diracBilinear_diracReflection_mulVec,
    (commute_diracReflection_vectorGpdVertex K hp hp' hn _).eq,
    (semiconjBy_diracReflection_unscaledAxialGpdVertex K hn _).eq, neg_mul, mul_assoc,
    diracReflection_mul_self, map_smul, mul_smul_comm, mul_one, diracBilinear_neg,
    diracBilinear_smul, neg_neg]

/-- If a reflection fixing the kinematics multiplies a form by `a`, then scaling the vector
coefficients of the form by `-e²` and the axial ones by `e²` scales all of them by `a`. -/
private theorem smul_onShellGpdDecomposition_symm_eq (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0)
    {B : diracSolutionSpace K.pPrime M →ₗ⋆[ℂ] diracSolutionSpace K.p M →ₗ[ℂ] ℂ} {a : ℂ}
    (hB : ∀ v u, B (diracReflectionSolution hp' M v) (diracReflectionSolution hp M u) =
      a * B v u) :
    ((-(⟪e, e⟫ₘ : ℂ)) • ((onShellGpdDecomposition K hm ht).symm B).1,
      (⟪e, e⟫ₘ : ℂ) • ((onShellGpdDecomposition K hm ht).symm B).2) =
        a • (onShellGpdDecomposition K hm ht).symm B := by
  obtain ⟨c, rfl⟩ := (onShellGpdDecomposition K hm ht).surjective B
  rw [LinearEquiv.symm_apply_apply]
  apply (onShellGpdDecomposition K hm ht).injective
  ext v u
  rw [← onShellGpdDecomposition_diracReflectionSolution K hm ht hp hp' hn, hB, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

/-- A form that a reflection fixing the kinematics multiplies by `-e²`, as for the matrix elements
of a vector operator in a parity-invariant theory, has no axial part. -/
theorem onShellGpdDecomposition_symm_snd_eq_zero (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0)
    {B : diracSolutionSpace K.pPrime M →ₗ⋆[ℂ] diracSolutionSpace K.p M →ₗ[ℂ] ℂ}
    (hB : ∀ v u, B (diracReflectionSolution hp' M v) (diracReflectionSolution hp M u) =
      -(⟪e, e⟫ₘ : ℂ) * B v u) :
    ((onShellGpdDecomposition K hm ht).symm B).2 = 0 := by
  have hs := ofReal_ne_zero.2 (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
  have h := congrArg Prod.snd (smul_onShellGpdDecomposition_symm_eq K hm ht hp hp' hn hB)
  exact self_eq_neg.1 (smul_right_injective _ hs (by simpa using h))

/-- A form that a reflection fixing the kinematics multiplies by `e²`, as for the matrix elements
of an axial-vector operator in a parity-invariant theory, has no vector part. -/
theorem onShellGpdDecomposition_symm_fst_eq_zero (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {e : Vector 3} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
    (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0)
    {B : diracSolutionSpace K.pPrime M →ₗ⋆[ℂ] diracSolutionSpace K.p M →ₗ[ℂ] ℂ}
    (hB : ∀ v u, B (diracReflectionSolution hp' M v) (diracReflectionSolution hp M u) =
      (⟪e, e⟫ₘ : ℂ) * B v u) :
    ((onShellGpdDecomposition K hm ht).symm B).1 = 0 := by
  have hs := ofReal_ne_zero.2 (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
  have h := congrArg Prod.fst (smul_onShellGpdDecomposition_symm_eq K hm ht hp hp' hn hB)
  exact self_eq_neg.1 (smul_right_injective _ hs (by simpa using h.symm))

end EpsilonEridani.Particles.Parton.GPD

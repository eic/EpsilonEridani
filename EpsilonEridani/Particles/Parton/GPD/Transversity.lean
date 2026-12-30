/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.ChiralEven
public import EpsilonEridani.Particles.Parton.GPD.TensorDecomposition
import Mathlib.Algebra.Ring.Semiconj

/-!
# Reflection criterion for the chiral-odd quark GPD decomposition

At nonzero mass and strict transfer, including zero skewness, a linear tensor vertex has
unique on-shell coefficients `H_T`, `E_T`, `Htilde_T` and `Etilde_T` exactly when its
sandwiched longitudinal projection vanishes and its sandwiched projections along vectors
orthogonal to the normalized light-cone direction are covariant under the reflection fixing that
direction and the two hadron momenta. This gives a criterion for the on-shell tensor
correlator to admit the chiral-odd GPD decomposition.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac.Slash
open OnShellPair LinearMap

variable {M : ℝ} (K : OffForwardKinematics 3 M)

local notation "n̂" => K.normalizedLightConeDirection
local notation "P" => K.avgMomentum
local notation "w" => K.deltaOrthN
local notation "S₁" => diracMassShellNumerator K.pPrime M
local notation "S₂" => diracMassShellNumerator K.p M
local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

/-- Under a reflection fixing the momenta and null direction, the tensor vertex transforms
by reflecting its second projection vector. -/
theorem semiconjBy_diracReflection_tensorGpdVertex {e : Vector 3} (he : ⟪e, e⟫ₘ ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, n̂⟫ₘ = 0)
    (a : Vector 3) (c : Fin 4 → ℂ) :
    SemiconjBy (diracReflection e) (tensorGpdVertex K a c)
      (tensorGpdVertex K (LinearMap.BilinForm.reflection η e a) c) := by
  let r := LinearMap.BilinForm.reflection η e
  have hP : ⟪e, P⟫ₘ = 0 := by simp [K.avgMomentum_def, hp, hp']
  have hΔ : ⟪e, K.delta⟫ₘ = 0 := by simp [K.delta_def, hp, hp']
  have hPr : ⟪P, r a⟫ₘ = ⟪P, a⟫ₘ := by
    simpa only [reflection_apply_of_orthogonal hP] using
      minkowskiProduct_reflection_reflection e P a
  have hΔr : ⟪K.delta, r a⟫ₘ = ⟪K.delta, a⟫ₘ := by
    simpa only [reflection_apply_of_orthogonal hΔ] using
      minkowskiProduct_reflection_reflection e K.delta a
  have hN := commute_diracReflection_diracSlash hn
  have hA : SemiconjBy (diracReflection e) (slash a) (slash (r a)) :=
    diracReflection_mul_diracSlash he a
  rw [tensorGpdVertex_apply, tensorGpdVertex_apply, hPr, hΔr,
    I_smul_endEquivMatrix_sigmaMatrix, I_smul_endEquivMatrix_sigmaMatrix]
  have hσ := SemiconjBy.smul_right
    (SemiconjBy.sub_right (hA.mul_right hN) (SemiconjBy.mul_right hN hA)) (2⁻¹ : ℂ)
  have hE := SemiconjBy.smul_right
    (SemiconjBy.sub_right (hN.smul_right (⟪K.delta, a⟫ₘ : ℂ))
      (hA.smul_right (⟪K.delta, n̂⟫ₘ : ℂ))) (1 / (2 * (M : ℂ)))
  have hS := (Commute.one_right (diracReflection e)).smul_right
    (((⟪K.delta, a⟫ₘ : ℂ) - (⟪P, a⟫ₘ : ℂ) * (⟪K.delta, n̂⟫ₘ : ℂ)) / (M : ℂ) ^ 2)
  have hT := SemiconjBy.smul_right (SemiconjBy.sub_right (hN.smul_right (⟪P, a⟫ₘ : ℂ)) hA)
    (1 / (M : ℂ))
  exact SemiconjBy.add_right (SemiconjBy.add_right
    (SemiconjBy.add_right (hσ.smul_right (c 0)) (hE.smul_right (c 1)))
    (hS.smul_right (c 2))) (hT.smul_right (c 3))

private def tensorGpdSandwichPair (e : Vector 3) : (Fin 4 → ℂ) →ₗ[ℂ] Mat × Mat :=
  (diracMassShellSandwich K.p K.pPrime M (tensorGpdVertex K w)).prod
    (diracMassShellSandwich K.p K.pPrime M (tensorGpdVertex K e))

private theorem tensorGpdSandwich_eq_of_projections {e a : Vector 3} {c : Fin 4 → ℂ}
    {A : Vector 3 →ₗ[ℝ] Mat} (ht : K.tMom < tZero M K.skewness) (hee : ⟪e, e⟫ₘ ≠ 0)
    (hne : ⟪n̂, e⟫ₘ = 0) (hwe : ⟪w, e⟫ₘ = 0) (ha : ⟪n̂, a⟫ₘ = 0)
    (hzero : S₁ * A n̂ * S₂ = 0)
    (hw : S₁ * tensorGpdVertex K w c * S₂ = S₁ * A w * S₂)
    (he : S₁ * tensorGpdVertex K e c * S₂ = S₁ * A e * S₂) :
    S₁ * tensorGpdVertex K a c * S₂ = S₁ * A a * S₂ := by
  obtain ⟨b, d, j, rfl⟩ := K.exists_eq_smul_add_smul_deltaOrthN_add_smul ht hne hwe hee ha
  simp only [tensorGpdVertex_add, tensorGpdVertex_smul,
    tensorGpdVertex_normalizedLightConeDirection, map_add, map_smul, ← Complex.coe_smul,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_zero, Matrix.zero_mul,
    hzero, hw, he]

private theorem tensorGpdSandwichPair_injective {e : Vector 3} (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (hee : ⟪e, e⟫ₘ ≠ 0)
    (hne : ⟪n̂, e⟫ₘ = 0) (hwe : ⟪w, e⟫ₘ = 0) :
    Function.Injective (tensorGpdSandwichPair K e) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  have hwc : S₁ * tensorGpdVertex K w c * S₂ = 0 := by
    simpa [tensorGpdSandwichPair, diracMassShellSandwich_apply] using congrArg Prod.fst hc
  have hec : S₁ * tensorGpdVertex K e c * S₂ = 0 := by
    simpa [tensorGpdSandwichPair, diracMassShellSandwich_apply] using congrArg Prod.snd hc
  -- The transverse evaluations detect all coefficients because the null evaluation vanishes.
  apply (injective_iff_map_eq_zero _).1 (tensorGpdSandwich_injective K hm ht)
  funext a
  rw [tensorGpdSandwich_apply, Pi.zero_apply]
  simpa only [LinearMap.zero_apply, Matrix.mul_zero, Matrix.zero_mul] using
    tensorGpdSandwich_eq_of_projections K (A := 0) ht hee hne hwe a.property
      (by simp) (by simpa using hwc) (by simpa using hec)

private theorem range_tensorGpdSandwichPair {e : Vector 3}
    (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) (he : e ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, n̂⟫ₘ = 0) :
    range (tensorGpdSandwichPair K e) =
      range ((vectorGpdSandwich K).prodMap (unscaledAxialGpdSandwich K)) := by
  have hee := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
  have hew : ⟪e, w⟫ₘ = 0 := by
    simp [K.deltaOrthN_def, K.delta_def, K.avgMomentum_def, hp, hp']
  -- The evaluations along the transfer and the normal land in the even and odd spaces.
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨c, rfl⟩
    simp only [tensorGpdSandwichPair, LinearMap.prod_apply, Function.prod_apply,
      diracMassShellSandwich_apply]
    rw [mem_range_vectorGpdSandwich_prodMap_unscaledAxialGpdSandwich_iff K hm ht he hp hp' hn]
    constructor
    · apply semiconjBy_diracReflection_massShellSandwich hp hp'
      simpa only [reflection_apply_of_orthogonal hew] using
        semiconjBy_diracReflection_tensorGpdVertex K hee hp hp' hn w c
    · have h := semiconjBy_diracReflection_massShellSandwich (m := M) hp hp'
        (semiconjBy_diracReflection_tensorGpdVertex K hee hp hp' hn e c)
      have hneg : tensorGpdVertex K (-e) c = -tensorGpdVertex K e c := by
        rw [← neg_one_smul ℝ e, tensorGpdVertex_smul]
        simp
      simpa [SemiconjBy, reflection_apply_self hee, hneg] using h
  · rw [finrank_range_of_inj (tensorGpdSandwichPair_injective K hm ht hee
      ((minkowskiProduct_symm _ _).trans hn) ((minkowskiProduct_symm _ _).trans hew))]
    simpa [Module.finrank_prod] using
      ((vectorGpdSandwich K).prodMap (unscaledAxialGpdSandwich K)).finrank_range_le

/-- At nonzero mass and strict transfer, the on-shell projections of a tensor vertex along vectors
orthogonal to the normalized light-cone direction belong to the tensor GPD range exactly when its
on-shell longitudinal projection vanishes and those projections are covariant under the reflection
fixing the two momenta and the light-cone direction. -/
theorem mem_range_tensorGpdSandwich_iff {e : Vector 3} (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (he : e ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, n̂⟫ₘ = 0)
    (A : Vector 3 →ₗ[ℝ] Mat) :
    (fun a : {a : Vector 3 // ⟪n̂, a⟫ₘ = 0} => S₁ * A a * S₂) ∈ range (tensorGpdSandwich K) ↔
      (S₁ * A n̂ * S₂ = 0 ∧ ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
        SemiconjBy (diracReflection e) (S₁ * A a * S₂)
          (S₁ * A (LinearMap.BilinForm.reflection η e a) * S₂)) := by
  have hee := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
  constructor
  · rintro ⟨c, hc⟩
    have h (a : Vector 3) (ha : ⟪n̂, a⟫ₘ = 0) :
        S₁ * tensorGpdVertex K a c * S₂ = S₁ * A a * S₂ := by
      simpa only [tensorGpdSandwich_apply] using congrFun hc ⟨a, ha⟩
    refine ⟨by simpa using (h n̂ K.minkowskiProduct_normalizedLightConeDirection_self).symm, ?_⟩
    intro a ha
    have hr : ⟪n̂, LinearMap.BilinForm.reflection η e a⟫ₘ = 0 := by
      simpa only [reflection_apply_of_orthogonal hn, ha] using
        minkowskiProduct_reflection_reflection e n̂ a
    rw [← h a ha, ← h _ hr]
    exact semiconjBy_diracReflection_massShellSandwich hp hp'
      (semiconjBy_diracReflection_tensorGpdVertex K hee hp hp' hn a c)
  · rintro ⟨hzero, href⟩
    have hne := (minkowskiProduct_symm _ _).trans hn
    have hew : ⟪e, w⟫ₘ = 0 := by
      simp [K.deltaOrthN_def, K.delta_def, K.avgMomentum_def, hp, hp']
    have hA : (S₁ * A w * S₂, S₁ * A e * S₂) ∈ range (tensorGpdSandwichPair K e) := by
      rw [range_tensorGpdSandwichPair K hm ht he hp hp' hn]
      rw [mem_range_vectorGpdSandwich_prodMap_unscaledAxialGpdSandwich_iff K hm ht he hp hp' hn]
      constructor
      · simpa only [Commute, SemiconjBy, reflection_apply_of_orthogonal hew] using
          href w K.minkowskiProduct_normalizedLightConeDirection_deltaOrthN_eq_zero
      · simpa [SemiconjBy, reflection_apply_self hee] using href e hne
    obtain ⟨c, hc⟩ := hA
    simp only [tensorGpdSandwichPair, LinearMap.prod_apply, Function.prod_apply,
      diracMassShellSandwich_apply] at hc
    have hwc : S₁ * tensorGpdVertex K w c * S₂ = S₁ * A w * S₂ := congrArg Prod.fst hc
    have hec : S₁ * tensorGpdVertex K e c * S₂ = S₁ * A e * S₂ := congrArg Prod.snd hc
    refine ⟨c, funext fun a => ?_⟩
    rw [tensorGpdSandwich_apply]
    exact tensorGpdSandwich_eq_of_projections K ht hee hne
      ((minkowskiProduct_symm _ _).trans hew) a.property hzero hwc hec

/-- At nonzero mass and strict transfer, a tensor vertex has a unique chiral-odd decomposition
on shell exactly when its on-shell longitudinal projection vanishes and its on-shell
projections along vectors orthogonal to the light-cone direction are covariant under the reflection
fixing that direction and the two momenta. -/
theorem existsUnique_tensorGpdSandwich_iff {e : Vector 3} (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (he : e ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, n̂⟫ₘ = 0)
    (A : Vector 3 →ₗ[ℝ] Mat) :
    (∃! c : Fin 4 → ℂ, ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
      S₁ * A a * S₂ = S₁ * tensorGpdVertex K a c * S₂) ↔
      (S₁ * A n̂ * S₂ = 0 ∧ ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
        SemiconjBy (diracReflection e) (S₁ * A a * S₂)
          (S₁ * A (LinearMap.BilinForm.reflection η e a) * S₂)) := by
  rw [← mem_range_tensorGpdSandwich_iff K hm ht he hp hp' hn A]
  refine (existsUnique_congr fun c => ?_).trans
    (tensorGpdSandwich_injective K hm ht).mem_range_iff_existsUnique.symm
  constructor
  · intro hc
    funext a
    simpa only [tensorGpdSandwich_apply] using (hc a a.property).symm
  · intro hc a ha
    simpa only [tensorGpdSandwich_apply] using (congrFun hc ⟨a, ha⟩).symm

end EpsilonEridani.Particles.Parton.GPD

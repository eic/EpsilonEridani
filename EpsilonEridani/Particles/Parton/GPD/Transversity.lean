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

A tensor vertex projected onto the normalized null direction is linear in its second
projection and vanishes on the longitudinal direction. At strict transfer, the two
transverse projections can be taken along the orthogonalized transfer and a common normal
to the momenta and the null direction. A reflection in that normal fixes the first
projection and reverses the second. On shell each reflection parity leaves two independent
matrix structures, as in the chiral-even range criteria. The four tensor coefficients
therefore suffice, and the existing on-shell injectivity makes the decomposition unique.
The criterion also applies at zero skewness, as long as the transfer is strict.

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

private theorem exists_tensor_projection_coords {e : Vector 3} (hne : ⟪n̂, e⟫ₘ = 0)
    (hnw : ⟪n̂, w⟫ₘ = 0) (hwe : ⟪w, e⟫ₘ = 0) (he : ⟪e, e⟫ₘ ≠ 0) (hw : ⟪w, w⟫ₘ ≠ 0)
    {a : Vector 3} (ha : ⟪n̂, a⟫ₘ = 0) :
    ∃ b d f : ℝ, a = b • n̂ + d • w + f • e := by
  let v : Fin 4 → Vector 3 := ![n̂, w, e, P]
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h : c 0 • n̂ + c 1 • w + c 2 • e + c 3 • P = 0 := by
      simpa [v, Fin.sum_univ_four, add_assoc] using hc
    have hP : c 3 = 0 := by
      simpa [hne, hnw] using congrArg (fun q => ⟪n̂, q⟫ₘ) h
    have hz : c 0 • n̂ + c 1 • w + c 2 • e = 0 := by simpa [hP] using h
    have h1 : c 1 = 0 := by
      have hmul : c 1 * ⟪w, w⟫ₘ = 0 := by
        simpa [minkowskiProduct_symm w n̂, hnw, hwe] using congrArg (fun q => ⟪w, q⟫ₘ) hz
      exact (mul_eq_zero.mp hmul).resolve_right hw
    have h2 : c 2 = 0 := by
      simpa [minkowskiProduct_symm e n̂, minkowskiProduct_symm e w, hne, hwe, he] using
        congrArg (fun q => ⟪e, q⟫ₘ) hz
    have h0 : c 0 = 0 := by
      simpa [h1, h2] using congrArg (fun q => ⟪P, q⟫ₘ) hz
    intro i
    fin_cases i <;> assumption
  have htop := hi.span_eq_top_of_card_eq_finrank (by simp [Lorentz.Vector.finrank_eq])
  have hmem : a ∈ Submodule.span ℝ (Set.range v) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have ha' : c 0 • n̂ + c 1 • w + c 2 • e + c 3 • P = a := by
    simpa [v, Fin.sum_univ_four, add_assoc] using hc
  have h3 : c 3 = 0 := by simpa [hne, hnw, ha] using congrArg (fun q => ⟪n̂, q⟫ₘ) ha'
  exact ⟨c 0, c 1, c 2, by simpa [h3] using ha'.symm⟩

private theorem exists_tensorGpdSandwich_of_reflection {e : Vector 3}
    (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) (he : e ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, n̂⟫ₘ = 0)
    (A : Vector 3 →ₗ[ℝ] Mat) (hzero : S₁ * A n̂ * S₂ = 0)
    (href : ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
      SemiconjBy (diracReflection e) (S₁ * A a * S₂)
        (S₁ * A (LinearMap.BilinForm.reflection η e a) * S₂)) :
    ∃ c : Fin 4 → ℂ, ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
      S₁ * A a * S₂ = S₁ * tensorGpdVertex K a c * S₂ := by
  have hee := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
  have hne := (minkowskiProduct_symm _ _).trans hn
  have hnw : ⟪n̂, w⟫ₘ = 0 := by
    simp [K.normalizedLightConeDirection_def, K.minkowskiProduct_n_deltaOrthN_eq_zero]
  have hew : ⟪e, w⟫ₘ = 0 := by
    simp [K.deltaOrthN_def, K.delta_def, K.avgMomentum_def, hp, hp']
  have hww : ⟪w, w⟫ₘ ≠ 0 := by
    rw [K.minkowskiProduct_deltaOrthN_self_eq]
    exact ((lt_tZero_iff M K.abs_skewness_lt_one K.tMom).mp ht).ne
  have coords {a : Vector 3} (ha : ⟪n̂, a⟫ₘ = 0) : ∃ b d j : ℝ, a = b • n̂ + d • w + j • e :=
    exists_tensor_projection_coords K hne hnw ((minkowskiProduct_symm _ _).trans hew) hee hww ha
  -- The two evaluations land in the product of the even and odd on-shell spaces.
  let f := (diracMassShellSandwich K.p K.pPrime M (tensorGpdVertex K w)).prod
    (diracMassShellSandwich K.p K.pPrime M (tensorGpdVertex K e))
  let g := (vectorGpdSandwich K).prodMap (unscaledAxialGpdSandwich K)
  have hf (c : Fin 4 → ℂ) : f c =
      (S₁ * tensorGpdVertex K w c * S₂, S₁ * tensorGpdVertex K e c * S₂) := by
    simp [f, diracMassShellSandwich_apply]
  have hmem (B C : Mat) (hB : Commute (diracReflection e) (S₁ * B * S₂))
      (hC : diracReflection e * (S₁ * C * S₂) = -((S₁ * C * S₂) * diracReflection e)) :
      (S₁ * B * S₂, S₁ * C * S₂) ∈ range g := by
    obtain ⟨b, hb⟩ := (mem_range_vectorGpdSandwich_iff_commute K hm ht he hp hp' hn B).2 hB
    obtain ⟨c, hc⟩ :=
      (mem_range_unscaledAxialGpdSandwich_iff_anticommute K hm ht he hp hp' hn C).2 hC
    exact ⟨(b, c), Prod.ext hb hc⟩
  have hle : range f ≤ range g := by
    rintro _ ⟨c, rfl⟩
    rw [hf]
    have hSand {B C : Mat} (h : SemiconjBy (diracReflection e) B C) :
        SemiconjBy (diracReflection e) (S₁ * B * S₂) (S₁ * C * S₂) := by
      have hStart :=
        SemiconjBy.mul_right (commute_diracMassShellNumerator_diracReflection hp' M).symm h
      exact hStart.mul_right (commute_diracMassShellNumerator_diracReflection hp M).symm
    apply hmem
    · exact hSand (by simpa only [reflection_apply_of_orthogonal hew] using
        semiconjBy_diracReflection_tensorGpdVertex K hee hp hp' hn w c)
    · have h := hSand (semiconjBy_diracReflection_tensorGpdVertex K hee hp hp' hn e c)
      have hneg : tensorGpdVertex K (-e) c = -tensorGpdVertex K e c := by
        rw [← neg_one_smul ℝ e, tensorGpdVertex_smul]
        simp
      simpa [SemiconjBy, reflection_apply_self hee, hneg] using h
  -- The transverse evaluations detect all coefficients because the null evaluation vanishes.
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).2
    intro c hc
    rw [hf] at hc
    have hwc : S₁ * tensorGpdVertex K w c * S₂ = 0 := congrArg Prod.fst hc
    have hec : S₁ * tensorGpdVertex K e c * S₂ = 0 := congrArg Prod.snd hc
    apply (injective_iff_map_eq_zero _).1 (tensorGpdSandwich_injective K hm ht)
    funext a
    obtain ⟨b, d, j, h⟩ := coords a.property
    simp [tensorGpdSandwich_apply, h, mul_add, add_mul, hwc, hec]
  have hrange : range f = range g := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_range_of_inj hinj]
    simpa [Module.finrank_prod] using g.finrank_range_le
  have hA : (S₁ * A w * S₂, S₁ * A e * S₂) ∈ range g := by
    apply hmem
    · simpa only [Commute, SemiconjBy, reflection_apply_of_orthogonal hew] using href w hnw
    · simpa [SemiconjBy, reflection_apply_self hee] using href e hne
  obtain ⟨c, hc⟩ := hrange ▸ hA
  rw [hf] at hc
  have hwc : S₁ * A w * S₂ = S₁ * tensorGpdVertex K w c * S₂ := (congrArg Prod.fst hc).symm
  have hec : S₁ * A e * S₂ = S₁ * tensorGpdVertex K e c * S₂ := (congrArg Prod.snd hc).symm
  refine ⟨c, fun a ha => ?_⟩
  obtain ⟨b, d, j, rfl⟩ := coords ha
  simp [mul_add, add_mul, hzero, hwc, hec]

/-- At nonzero mass and strict transfer, the on-shell restriction of a tensor vertex has
a unique chiral-odd decomposition exactly when the longitudinal projection vanishes
and the vertex is covariant under the reflection fixing the kinematics. -/
theorem existsUnique_tensorGpdSandwich_iff {e : Vector 3} (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (he : e ≠ 0)
    (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, n̂⟫ₘ = 0)
    (A : Vector 3 →ₗ[ℝ] Mat) :
    (∃! c : Fin 4 → ℂ, ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
      S₁ * A a * S₂ = S₁ * tensorGpdVertex K a c * S₂) ↔
      (S₁ * A n̂ * S₂ = 0 ∧ ∀ a : Vector 3, ⟪n̂, a⟫ₘ = 0 →
        SemiconjBy (diracReflection e) (S₁ * A a * S₂)
          (S₁ * A (LinearMap.BilinForm.reflection η e a) * S₂)) := by
  constructor
  · rintro ⟨c, hc, _⟩
    refine ⟨by simpa using hc n̂ K.minkowskiProduct_normalizedLightConeDirection_self, ?_⟩
    intro a ha
    have hr : ⟪n̂, LinearMap.BilinForm.reflection η e a⟫ₘ = 0 := by
      simpa only [reflection_apply_of_orthogonal hn, ha] using
        minkowskiProduct_reflection_reflection e n̂ a
    rw [hc a ha, hc _ hr]
    have hV := semiconjBy_diracReflection_tensorGpdVertex K
      (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne hp hp' hn a c
    have hStart :=
      SemiconjBy.mul_right (commute_diracMassShellNumerator_diracReflection hp' M).symm hV
    exact hStart.mul_right (commute_diracMassShellNumerator_diracReflection hp M).symm
  · rintro ⟨hzero, href⟩
    obtain ⟨c, hc⟩ := exists_tensorGpdSandwich_of_reflection K hm ht he hp hp' hn A hzero href
    refine ⟨c, hc, fun d hd => tensorGpdSandwich_injective K hm ht ?_⟩
    funext a
    simpa only [tensorGpdSandwich_apply] using (hd a a.property).symm.trans (hc a a.property)

end EpsilonEridani.Particles.Parton.GPD

/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Existence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.CharP.Invertible

/-!
# Counting spin-half gravitational form factors

At an elastic transition, the on-shell matrix elements are represented by vertices sandwiched
between the two mass-shell numerators. This representation identifies vertices with the same
on-shell matrix elements by `SpinHalf.vertexSandwich_eq_iff_forall_diracBilinear_eq`.

The space of symmetric energy-momentum matrix elements has dimension four over `ℝ` at nonzero
transfer. The contraction with the transfer has a three-dimensional kernel there. At exactly
zero transfer, the `B` and `C` structures vanish and the contraction is identically zero, so both
spaces have dimension two. These are counts at one transition. In particular, conservation at
exactly zero transfer gives no constraint on the forward value of `Cbar`.

The fifth form factor in the general spin-half decomposition multiplies an antisymmetric
structure (Cotogno, Lorcé, Lowdon and Morales, arXiv:1912.08749, §II). This vertex obeys
reflection covariance, hermiticity and space-time reflection. At nonzero transfer its
sandwich lies outside the symmetric space. The antisymmetric form factor itself belongs to
the study of the Jaffe–Manohar decomposition.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Hadron.GravitationalFormFactors.SpinHalf

open Lorentz Lorentz.Vector

variable {T : Target} (K : ElasticKinematics T 3)

local notation "Vertex" => Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ

/-- The four unit-coefficient sandwiches, in the order `A, B, C, Cbar`. -/
private def unitSandwich : Fin 4 → Vertex :=
  ![formFactorSandwich K 1 0 0 0, formFactorSandwich K 0 1 0 0,
    formFactorSandwich K 0 0 1 0, formFactorSandwich K 0 0 0 1]

private def coefficientMap : (Fin 4 → ℝ) →ₗ[ℝ] Vertex :=
  Fintype.linearCombination ℝ (unitSandwich K)

private theorem coefficientMap_apply (x : Fin 4 → ℝ) :
    coefficientMap K x = formFactorSandwich K (x 0) (x 1) (x 2) (x 3) := by
  apply LinearMap.ext₂
  intro v w
  simp only [coefficientMap, Fintype.linearCombination_apply, Fin.sum_univ_four, unitSandwich,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, LinearMap.add_apply, LinearMap.smul_apply,
    smul_formFactorSandwich, add_formFactorSandwich, mul_one, mul_zero, add_zero, zero_add]

/-- The span of the four unit-coefficient sandwiches at the transition `K`. For a spin-half
target these are exactly the sandwiches of vertices with the energy-momentum symmetries. -/
def formFactorSpace : Submodule ℝ Vertex := Submodule.span ℝ (Set.range (unitSandwich K))

private theorem formFactorSpace_eq_range : formFactorSpace K = LinearMap.range (coefficientMap K) :=
  (Fintype.range_linearCombination ℝ (unitSandwich K)).symm

instance : Module.Finite ℝ (formFactorSpace K) := by
  rw [formFactorSpace_eq_range]
  infer_instance

/-- Membership in the symmetric space is expansion in the four sandwiched structures. -/
theorem mem_formFactorSpace_iff {X : Vertex} :
    X ∈ formFactorSpace K ↔ ∃ A B C Cbar : ℝ, formFactorSandwich K A B C Cbar = X := by
  simp only [formFactorSpace_eq_range, LinearMap.mem_range, coefficientMap_apply]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x 0, x 1, x 2, x 3, hx⟩
  · rintro ⟨A, B, C, Cbar, rfl⟩
    refine ⟨![A, B, C, Cbar], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Every sandwiched spin-half decomposition belongs to the symmetric space. -/
@[simp]
theorem formFactorSandwich_mem_formFactorSpace (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar ∈ formFactorSpace K :=
  (mem_formFactorSpace_iff K).mpr ⟨A, B, C, Cbar, rfl⟩

/-- At a spin-half transition, the symmetric space consists exactly of the on-shell values of
families obeying Lorentz covariance, parity, time reversal, hermiticity and index symmetry. -/
theorem mem_formFactorSpace_iff_exists_vertexSandwich (hT : T.twiceSpin = 1) {X : Vertex} :
    X ∈ formFactorSpace K ↔ ∃ Γ : ElasticKinematics T 3 → Vertex,
      HasEnergyMomentumSymmetries Γ ∧ vertexSandwich K (Γ K) = X := by
  rw [mem_formFactorSpace_iff]
  constructor
  · rintro ⟨A, B, C, Cbar, rfl⟩
    exact ⟨fun L => formFactorVertex L A B C Cbar,
      hasEnergyMomentumSymmetries_formFactorVertex hT
        (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => Cbar),
      (formFactorSandwich_def K A B C Cbar).symm⟩
  · rintro ⟨Γ, hΓ, rfl⟩
    obtain ⟨A, B, C, Cbar, h⟩ := hΓ.exists_forall_diracBilinear_eq_formFactorVertex
    exact ⟨A K.Q2, B K.Q2, C K.Q2, Cbar K.Q2,
      (formFactorSandwich_def K (A K.Q2) (B K.Q2) (C K.Q2) (Cbar K.Q2)).trans
        ((vertexSandwich_eq_iff_forall_diracBilinear_eq K).mpr (h K)).symm⟩

/-- Every on-shell structure in the symmetric space is invariant under exchange of its two
Lorentz slots, so its antisymmetric part vanishes. -/
theorem apply_comm_of_mem_formFactorSpace {X : Vertex} (hX : X ∈ formFactorSpace K)
    (v w : Vector 3) : X v w = X w v := by
  obtain ⟨A, B, C, Cbar, rfl⟩ := (mem_formFactorSpace_iff K).mp hX
  exact formFactorSandwich_comm K A B C Cbar v w

/-- The symmetric on-shell structures whose contraction with the transfer `Δ` vanishes. -/
def conservedFormFactorSpace : Submodule ℝ Vertex :=
  formFactorSpace K ⊓ LinearMap.ker (LinearMap.applyₗ (R := ℝ) K.delta)

instance : Module.Finite ℝ (conservedFormFactorSpace K) := by
  rw [conservedFormFactorSpace]
  exact Submodule.finiteDimensional_inf_left (K := ℝ) (V := Vertex) (formFactorSpace K) _

/-- A conserved structure belongs to the symmetric space and vanishes on contraction with `Δ`. -/
@[simp]
theorem mem_conservedFormFactorSpace_iff {X : Vertex} :
    X ∈ conservedFormFactorSpace K ↔ X ∈ formFactorSpace K ∧ X K.delta = 0 := by
  simp [conservedFormFactorSpace]

/-- The `A`, `B` and `C` structures are conserved at every transfer. -/
theorem formFactorSandwich_mem_conservedFormFactorSpace (A B C : ℝ) :
    formFactorSandwich K A B C 0 ∈ conservedFormFactorSpace K := by
  simp

private theorem coefficientMap_injective (hQ : K.Q2 ≠ 0) :
    Function.Injective (coefficientMap K) := by
  intro x y h
  simp only [coefficientMap_apply, LinearMap.ext_iff₂] at h
  obtain ⟨h0, h3, h12⟩ := (forall_formFactorSandwich_eq_iff K).mp h
  obtain ⟨h1, h2⟩ := h12 hQ
  funext i
  fin_cases i <;> assumption

/-- At nonzero transfer the symmetric on-shell space has four independent real structures. -/
theorem finrank_formFactorSpace_of_Q2_ne_zero (hQ : K.Q2 ≠ 0) :
    Module.finrank ℝ (formFactorSpace K) = 4 := by
  rw [formFactorSpace_eq_range, LinearMap.finrank_range_of_inj (coefficientMap_injective K hQ),
    Module.finrank_fin_fun]

private def conservedCoefficientMap : (Fin 3 → ℝ) →ₗ[ℝ] Vertex :=
  coefficientMap K ∘ₗ LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, 0]

private theorem conservedCoefficientMap_apply (x : Fin 3 → ℝ) :
    conservedCoefficientMap K x = formFactorSandwich K (x 0) (x 1) (x 2) 0 := by
  simp [conservedCoefficientMap, coefficientMap_apply]

/-- At nonzero transfer the conserved space consists of the combinations of `A`, `B` and `C`. -/
theorem mem_conservedFormFactorSpace_iff_of_Q2_ne_zero (hQ : K.Q2 ≠ 0) {X : Vertex} :
    X ∈ conservedFormFactorSpace K ↔ ∃ A B C : ℝ, formFactorSandwich K A B C 0 = X := by
  constructor
  · rw [mem_conservedFormFactorSpace_iff, mem_formFactorSpace_iff]
    rintro ⟨⟨A, B, C, Cbar, rfl⟩, h⟩
    obtain rfl := (formFactorSandwich_apply_delta_left_eq_zero_iff K hQ A B C Cbar).mp h
    exact ⟨A, B, C, rfl⟩
  · rintro ⟨A, B, C, rfl⟩
    exact formFactorSandwich_mem_conservedFormFactorSpace K A B C

/-- At nonzero transfer the conserved on-shell space has three independent real structures. -/
theorem finrank_conservedFormFactorSpace_of_Q2_ne_zero (hQ : K.Q2 ≠ 0) :
    Module.finrank ℝ (conservedFormFactorSpace K) = 3 := by
  have hrange : conservedFormFactorSpace K = LinearMap.range (conservedCoefficientMap K) := by
    ext X
    simp only [mem_conservedFormFactorSpace_iff_of_Q2_ne_zero K hQ, LinearMap.mem_range,
      conservedCoefficientMap_apply]
    constructor
    · rintro ⟨A, B, C, h⟩
      exact ⟨![A, B, C], by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] using h⟩
    · rintro ⟨x, h⟩
      exact ⟨x 0, x 1, x 2, h⟩
  have hinj : Function.Injective (conservedCoefficientMap K) := by
    intro x y h
    simp only [conservedCoefficientMap_apply, LinearMap.ext_iff₂] at h
    obtain ⟨h0, -, h12⟩ := (forall_formFactorSandwich_eq_iff K).mp h
    obtain ⟨h1, h2⟩ := h12 hQ
    funext i
    fin_cases i <;> assumption
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private def forwardCoefficientMap : (Fin 2 → ℝ) →ₗ[ℝ] Vertex :=
  coefficientMap K ∘ₗ LinearMap.pi ![LinearMap.proj 0, 0, 0, LinearMap.proj 1]

private theorem forwardCoefficientMap_apply (x : Fin 2 → ℝ) :
    forwardCoefficientMap K x = formFactorSandwich K (x 0) 0 0 (x 1) := by
  simp [forwardCoefficientMap, coefficientMap_apply]

/-- At zero transfer the symmetric space consists of the combinations of `A` and `Cbar`. -/
theorem mem_formFactorSpace_iff_of_Q2_eq_zero (hQ : K.Q2 = 0) {X : Vertex} :
    X ∈ formFactorSpace K ↔ ∃ A Cbar : ℝ, formFactorSandwich K A 0 0 Cbar = X := by
  rw [mem_formFactorSpace_iff]
  constructor
  · rintro ⟨A, B, C, Cbar, rfl⟩
    exact ⟨A, Cbar, LinearMap.ext₂ fun v w =>
      (forall_formFactorSandwich_eq_iff K).mpr ⟨rfl, rfl, fun h => (h hQ).elim⟩ v w⟩
  · rintro ⟨A, Cbar, rfl⟩
    exact ⟨A, 0, 0, Cbar, rfl⟩

/-- At zero transfer the symmetric on-shell space has two independent real structures. -/
theorem finrank_formFactorSpace_of_Q2_eq_zero (hQ : K.Q2 = 0) :
    Module.finrank ℝ (formFactorSpace K) = 2 := by
  have hrange : formFactorSpace K = LinearMap.range (forwardCoefficientMap K) := by
    ext X
    simp only [mem_formFactorSpace_iff_of_Q2_eq_zero K hQ, LinearMap.mem_range,
      forwardCoefficientMap_apply]
    constructor
    · rintro ⟨A, Cbar, rfl⟩
      exact ⟨![A, Cbar], by simp⟩
    · rintro ⟨x, h⟩
      exact ⟨x 0, x 1, h⟩
  have hinj : Function.Injective (forwardCoefficientMap K) := by
    intro x y h
    simp only [forwardCoefficientMap_apply, LinearMap.ext_iff₂,
      forall_formFactorSandwich_eq_iff, and_true, implies_true] at h
    obtain ⟨h0, h1⟩ := h
    funext i
    fin_cases i <;> assumption
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- At zero transfer the contraction vanishes throughout the symmetric on-shell space. -/
theorem conservedFormFactorSpace_eq_of_Q2_eq_zero (hQ : K.Q2 = 0) :
    conservedFormFactorSpace K = formFactorSpace K := by
  have hΔ := K.delta_eq_zero_iff.mpr (K.Q2_eq_zero_iff.mp hQ)
  ext X
  simp [hΔ]

/-- At zero transfer the conserved on-shell space has two independent real structures. -/
theorem finrank_conservedFormFactorSpace_of_Q2_eq_zero (hQ : K.Q2 = 0) :
    Module.finrank ℝ (conservedFormFactorSpace K) = 2 := by
  rw [conservedFormFactorSpace_eq_of_Q2_eq_zero K hQ, finrank_formFactorSpace_of_Q2_eq_zero K hQ]

/-! ### The antisymmetric structure -/

section Antisymmetric

open Complex spaceTime Fermion.Dirac Fermion.Dirac.Slash
open ElasticKinematics Particles.OnShellPair

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))
local notation "ρ" => LinearMap.BilinForm.reflection η

/-- The vertex `P^μ γ^ν - P^ν γ^μ` for the antisymmetric tensor structure. -/
def antisymmetricVertex : Vertex :=
  let L : Vertex := ((LinearMap.lsmul ℝ _).compl₂ slashLinear).comp
    (minkowskiProduct K.avgMomentum).toLinearMap
  L - L.flip

theorem antisymmetricVertex_apply (v w : Vector 3) :
    antisymmetricVertex K v w =
      (⟪K.avgMomentum, v⟫ₘ : ℂ) • slash w - (⟪K.avgMomentum, w⟫ₘ : ℂ) • slash v := by
  simp only [antisymmetricVertex, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.lsmul_apply, slashLinear_apply, Complex.coe_smul,
    ContinuousLinearMap.coe_coe]

/-- Exchanging the Lorentz slots negates the antisymmetric vertex. -/
theorem antisymmetricVertex_swap (v w : Vector 3) :
    antisymmetricVertex K w v = -antisymmetricVertex K v w := by
  simp only [antisymmetricVertex_apply, neg_sub]

/-- The antisymmetric vertex is covariant under reflections in space-like vectors. -/
theorem diracReflection_mul_antisymmetricVertex_mul_diracReflection {e : Vector 3}
    (he : ⟪e, e⟫ₘ < 0) (v w : Vector 3) :
    diracReflection e * antisymmetricVertex (K.reflect e he) (ρ e v) (ρ e w) *
        diracReflection e = (-(⟪e, e⟫ₘ : ℂ)) • antisymmetricVertex K v w := by
  simp only [antisymmetricVertex_apply, toOnShellPair_reflect, avgMomentum_reflect,
    minkowskiProduct_reflection_reflection, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    diracReflection_mul_diracSlash_reflection he.ne,
    mul_assoc, diracReflection_mul_self, mul_one]
  module

/-- The Dirac bar of the antisymmetric vertex is the vertex of the exchanged transition. -/
theorem diracBar_antisymmetricVertex (v w : Vector 3) :
    diracBar (antisymmetricVertex K v w) = antisymmetricVertex K.swap v w := by
  simp only [antisymmetricVertex_apply, toOnShellPair_swap, avgMomentum_swap, diracBar_sub,
    diracBar_smul, diracBar_diracSlash, Complex.star_def, Complex.conj_ofReal]

/-- The antisymmetric vertex is invariant under the space-time reflection. -/
theorem spaceTimeReflectionConj_antisymmetricVertex (v w : Vector 3) :
    spaceTimeReflectionConj (antisymmetricVertex K v w) = antisymmetricVertex K v w := by
  simp only [antisymmetricVertex_apply, map_sub, map_smulₛₗ, Complex.conj_ofReal,
    spaceTimeReflectionConj_diracSlash]

/-- At nonzero transfer the antisymmetric vertex has a nonzero on-shell sandwich. -/
theorem vertexSandwich_antisymmetricVertex_ne_zero (hQ : K.Q2 ≠ 0) :
    vertexSandwich K (antisymmetricVertex K) ≠ 0 := by
  obtain ⟨e, hPe, hΔe, he⟩ := K.exists_spectator (by decide)
  have h : vertexSandwich K (antisymmetricVertex K) K.avgMomentum e =
      (2 : ℂ) • formFactorSandwich K 1 0 0 0 K.avgMomentum e := by
    simp only [vertexSandwich_apply, antisymmetricVertex_apply, formFactorSandwich_apply,
      formFactorVertex_apply, hPe, ofReal_zero, zero_smul, add_zero, sub_zero, zero_div,
      zero_mul, mul_smul_comm, smul_mul_assoc]
    push_cast
    module
  intro hz
  rw [hz, LinearMap.zero_apply, LinearMap.zero_apply] at h
  have hs := (smul_eq_zero.mp h.symm).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0)
  exact formFactorSandwich_avgMomentum_spectator_ne_zero K hPe hΔe he.ne hQ hs

/-- Symmetry of the Lorentz slots excludes the antisymmetric vertex at nonzero transfer. -/
theorem vertexSandwich_antisymmetricVertex_notMem_formFactorSpace (hQ : K.Q2 ≠ 0) :
    vertexSandwich K (antisymmetricVertex K) ∉ formFactorSpace K := by
  intro h
  apply vertexSandwich_antisymmetricVertex_ne_zero K hQ
  apply LinearMap.ext₂
  intro v w
  have hneg : vertexSandwich K (antisymmetricVertex K) w v =
      -vertexSandwich K (antisymmetricVertex K) v w := by
    simp only [vertexSandwich_apply, antisymmetricVertex_swap K v w, mul_neg, neg_mul]
  have hself := (apply_comm_of_mem_formFactorSpace K h v w).trans hneg
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  exact TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := ℂ) hself

end Antisymmetric

end EpsilonEridani.Particles.Hadron.GravitationalFormFactors.SpinHalf

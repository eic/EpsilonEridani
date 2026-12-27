/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Spin.Half.Existence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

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
structure (Cotogno, Lorcé, Lowdon and Morales, arXiv:1912.08749, §II). Symmetry annihilates this
part by `SpinHalf.formFactorSpace_apply_comm`. The antisymmetric structure belongs to the study
of the Jaffe–Manohar decomposition.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Hadron.GravitationalFormFactors.SpinHalf

open Lorentz Lorentz.Vector

variable {T : Target} (K : ElasticKinematics T 3)

local notation "Vertex" => Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ

/-- Linear combination of the four sandwiched structures, in the order `A, B, C, Cbar`. -/
private def coefficientMap : (Fin 4 → ℝ) →ₗ[ℝ] Vertex where
  toFun x := formFactorSandwich K (x 0) (x 1) (x 2) (x 3)
  map_add' x y := LinearMap.ext₂ fun v w => (add_formFactorSandwich K
    (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) v w).symm
  map_smul' c x := LinearMap.ext₂ fun v w => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply,
      formFactorSandwich_apply, formFactorVertex_apply, ← Complex.coe_smul]
    push_cast
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module

/-- The on-shell symmetric energy-momentum structures at the transition `K`. For a spin-half
target these are exactly the sandwiches of vertices with the energy-momentum symmetries. -/
def formFactorSpace : Submodule ℝ Vertex := LinearMap.range (coefficientMap K)

instance : Module.Finite ℝ (formFactorSpace K) := by
  rw [formFactorSpace]
  infer_instance

/-- Membership in the symmetric space is expansion in the four sandwiched structures. -/
theorem mem_formFactorSpace_iff {X : Vertex} :
    X ∈ formFactorSpace K ↔ ∃ A B C Cbar : ℝ, formFactorSandwich K A B C Cbar = X := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨x 0, x 1, x 2, x 3, hx⟩
  · rintro ⟨A, B, C, Cbar, rfl⟩
    exact ⟨![A, B, C, Cbar], rfl⟩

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
theorem formFactorSpace_apply_comm {X : Vertex} (hX : X ∈ formFactorSpace K) (v w : Vector 3) :
    X v w = X w v := by
  obtain ⟨A, B, C, Cbar, rfl⟩ := (mem_formFactorSpace_iff K).mp hX
  exact formFactorSandwich_comm K A B C Cbar v w

/-- The symmetric on-shell structures whose contraction with the transfer `Δ` vanishes. -/
def conservedFormFactorSpace : Submodule ℝ Vertex :=
  formFactorSpace K ⊓ LinearMap.ker (LinearMap.applyₗ (R := ℝ) K.delta)

instance : Module.Finite ℝ (conservedFormFactorSpace K) := by
  exact Submodule.finiteDimensional_of_le (K := ℝ) (V := Vertex)
    (S₁ := conservedFormFactorSpace K) (S₂ := formFactorSpace K) (by
      rw [conservedFormFactorSpace]
      exact inf_le_left)

/-- A conserved structure belongs to the symmetric space and vanishes on contraction with `Δ`. -/
theorem mem_conservedFormFactorSpace_iff {X : Vertex} :
    X ∈ conservedFormFactorSpace K ↔ X ∈ formFactorSpace K ∧ X K.delta = 0 := by
  simp [conservedFormFactorSpace]

/-- The `A`, `B` and `C` structures are conserved at every transfer. -/
@[simp]
theorem formFactorSandwich_mem_conservedFormFactorSpace (A B C : ℝ) :
    formFactorSandwich K A B C 0 ∈ conservedFormFactorSpace K := by
  simp [mem_conservedFormFactorSpace_iff, LinearMap.ext_iff]

/-- At nonzero transfer the symmetric on-shell space has four independent real structures. -/
theorem finrank_formFactorSpace_of_Q2_ne_zero (hQ : K.Q2 ≠ 0) :
    Module.finrank ℝ (formFactorSpace K) = 4 := by
  have hinj : Function.Injective (coefficientMap K) := by
    intro x y h
    rw [LinearMap.ext_iff₂] at h
    obtain ⟨h0, h3, h12⟩ := (forall_formFactorSandwich_eq_iff K).mp h
    obtain ⟨h1, h2⟩ := h12 hQ
    funext i
    fin_cases i <;> assumption
  rw [formFactorSpace, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- The conserved coefficient map omits the `Cbar` structure. -/
private def conservedCoefficientMap : (Fin 3 → ℝ) →ₗ[ℝ] Vertex :=
  (coefficientMap K).comp (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, 0])

private theorem conservedCoefficientMap_apply (x : Fin 3 → ℝ) :
    conservedCoefficientMap K x = formFactorSandwich K (x 0) (x 1) (x 2) 0 := (rfl)

/-- Off the forward direction the contraction detects exactly the `Cbar` coefficient. -/
private theorem formFactorSandwich_apply_delta_eq_zero_iff (hQ : K.Q2 ≠ 0) (A B C Cbar : ℝ) :
    formFactorSandwich K A B C Cbar K.delta = 0 ↔ Cbar = 0 := by
  calc
    _ ↔ ∀ w, vertexSandwich K (formFactorVertex K A B C Cbar) K.delta w =
        vertexSandwich K 0 K.delta w := by simp [formFactorSandwich_def, LinearMap.ext_iff]
    _ ↔ Cbar = 0 := by
      simpa only [vertexSandwich_apply_eq_iff_forall_diracBilinear_eq, LinearMap.zero_apply,
        spaceTime.diracBilinear_zero] using
        forall_diracBilinear_formFactorVertex_delta_left_eq_zero_iff K
          (fun h => hQ (K.Q2_eq_zero_iff.mpr h)) A B C Cbar

/-- At nonzero transfer the conserved space consists of the combinations of `A`, `B` and `C`. -/
theorem mem_conservedFormFactorSpace_iff_of_Q2_ne_zero (hQ : K.Q2 ≠ 0) {X : Vertex} :
    X ∈ conservedFormFactorSpace K ↔ ∃ A B C : ℝ, formFactorSandwich K A B C 0 = X := by
  constructor
  · rw [mem_conservedFormFactorSpace_iff, mem_formFactorSpace_iff]
    rintro ⟨⟨A, B, C, Cbar, rfl⟩, h⟩
    obtain rfl := (formFactorSandwich_apply_delta_eq_zero_iff K hQ A B C Cbar).mp h
    exact ⟨A, B, C, rfl⟩
  · rintro ⟨A, B, C, rfl⟩
    exact formFactorSandwich_mem_conservedFormFactorSpace K A B C

/-- At nonzero transfer the conserved on-shell space has three independent real structures. -/
theorem finrank_conservedFormFactorSpace_of_Q2_ne_zero (hQ : K.Q2 ≠ 0) :
    Module.finrank ℝ (conservedFormFactorSpace K) = 3 := by
  have hrange : conservedFormFactorSpace K = LinearMap.range (conservedCoefficientMap K) := by
    ext X
    rw [mem_conservedFormFactorSpace_iff_of_Q2_ne_zero K hQ, LinearMap.mem_range]
    exact ⟨fun ⟨A, B, C, h⟩ => ⟨![A, B, C], h⟩, fun ⟨x, h⟩ => ⟨x 0, x 1, x 2, h⟩⟩
  have hinj : Function.Injective (conservedCoefficientMap K) := by
    intro x y h
    simp only [conservedCoefficientMap_apply, LinearMap.ext_iff₂,
      forall_formFactorSandwich_eq_iff, true_and] at h
    obtain ⟨h0, h12⟩ := h
    obtain ⟨h1, h2⟩ := h12 hQ
    funext i
    fin_cases i <;> assumption
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- The two structures visible at zero transfer are `A` and `Cbar`. -/
private def forwardCoefficientMap : (Fin 2 → ℝ) →ₗ[ℝ] Vertex :=
  (coefficientMap K).comp (LinearMap.pi ![LinearMap.proj 0, 0, 0, LinearMap.proj 1])

private theorem forwardCoefficientMap_apply (x : Fin 2 → ℝ) :
    forwardCoefficientMap K x = formFactorSandwich K (x 0) 0 0 (x 1) := (rfl)

/-- At zero transfer the symmetric on-shell space has only the `A` and `Cbar` structures. -/
theorem finrank_formFactorSpace_of_Q2_eq_zero (hQ : K.Q2 = 0) :
    Module.finrank ℝ (formFactorSpace K) = 2 := by
  have hrange : formFactorSpace K = LinearMap.range (forwardCoefficientMap K) := by
    ext X
    rw [mem_formFactorSpace_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨A, B, C, Cbar, rfl⟩
      exact ⟨![A, Cbar], LinearMap.ext₂ fun v w =>
        (forall_formFactorSandwich_eq_iff K).mpr ⟨rfl, rfl, fun h => (h hQ).elim⟩ v w⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x 0, 0, 0, x 1, rfl⟩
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
  simp [mem_conservedFormFactorSpace_iff, hΔ]

end EpsilonEridani.Particles.Hadron.GravitationalFormFactors.SpinHalf

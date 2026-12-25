/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic
public import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.SlopeExtensions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Sachs form factors of a spin-one-half hadron

The elastic matrix element of the electromagnetic current between states of a spin-one-half
hadron of mass `M` carries two form factors, the Dirac form factor `F₁` and the Pauli form
factor `F₂`, functions of the invariant momentum transfer `t = (p' - p)²`:

  `⟨p'| J^μ |p⟩ = ū(p') [γ^μ F₁(t) + i σ^{μν} (p' - p)_ν / (2M) F₂(t)] u(p)`.

`F₁(0)` is the charge and `F₂(0)` the anomalous magnetic moment. Here `F₁` and `F₂` enter as
functions of `t`; the spinor decomposition that defines them is not formalised. The *Sachs*
electric and magnetic form factors are the combinations

  `G_E(t) = F₁(t) + t / (4M²) F₂(t)`,   `G_M(t) = F₁(t) + F₂(t)`

(`ElectromagneticFormFactor.sachsElectric`, `ElectromagneticFormFactor.sachsMagnetic`), which in
the Breit frame are the time and space components of the current and in which the elastic cross
section has no interference term. The relation is linear in `(F₁, F₂)` at each `t`, with matrix
`ElectromagneticFormFactor.sachsMatrix M t = !![1, t / (4M²); 1, 1]` and determinant
`1 - t / (4M²)` (`ElectromagneticFormFactor.det_sachsMatrix`). In the spacelike region `t ≤ 0` the
determinant is at least `1` (`ElectromagneticFormFactor.one_le_det_sachsMatrix`), so the relation is
invertible there (`ElectromagneticFormFactor.det_sachsMatrix_ne_zero_of_nonpos`), with the inverse
given explicitly by `ElectromagneticFormFactor.diracOfSachs` and
`ElectromagneticFormFactor.pauliOfSachs` (`ElectromagneticFormFactor.inv_sachsMatrix_mulVec`). For
`M ≠ 0` it degenerates exactly at the timelike point `t = 4M²`
(`ElectromagneticFormFactor.det_sachsMatrix_eq_zero_iff`), where `G_E = G_M`
(`ElectromagneticFormFactor.sachsElectric_four_mul_sq_eq_sachsMagnetic`).

## Radii

The squared charge radius is six times the slope at zero, `chargeRadiusSq` of
`EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic`, applied to `G_E`, which has
`G_E(0) = F₁(0)`, the charge. It differs from `chargeRadiusSq F₁`, six times the Dirac slope, by the
*Foldy term* `3 F₂(0) / (2M²)` (`ElectromagneticFormFactor.chargeRadiusSq_sachsElectric`), which
needs only continuity of `F₂` at `t = 0`. The squared magnetic radius is six times the slope of
`G_M`, normalised by the magnetic moment `G_M(0) = F₁(0) + F₂(0)`
(`ElectromagneticFormFactor.magneticRadiusSq`), and it is six times the sum of the Dirac and Pauli
slopes, divided by the magnetic moment `F₁(0) + F₂(0)`
(`ElectromagneticFormFactor.magneticRadiusSq_sachsMagnetic`).

## References

* F. J. Ernst, R. G. Sachs and K. C. Wali, *Electromagnetic form factors of the nucleon*,
  Phys. Rev. 119 (1960) 1105: the electric and magnetic combinations.
* C. F. Perdrisat, V. Punjabi and M. Vanderhaeghen, *Nucleon electromagnetic form factors*,
  Prog. Part. Nucl. Phys. 59 (2007) 694, §2: the Dirac, Pauli and Sachs bases and the radii.
* L. L. Foldy, *Neutron-electron interaction*, Rev. Mod. Phys. 30 (1958) 471: the term
  `3 κ / (2M²)` in the charge radius.
-/

public section

namespace EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor

open Set Matrix

variable (M : ℝ) (F₁ F₂ : ℝ → ℝ)

/-! ### The Sachs form factors -/

/-- The Sachs electric form factor `G_E(t) = F₁(t) + t / (4M²) F₂(t)` of a spin-one-half hadron of
mass `M` with Dirac form factor `F₁` and Pauli form factor `F₂`. -/
noncomputable def sachsElectric : ℝ → ℝ := fun t => F₁ t + t / (4 * M ^ 2) * F₂ t

/-- The Sachs magnetic form factor `G_M(t) = F₁(t) + F₂(t)` of a spin-one-half hadron with Dirac
form factor `F₁` and Pauli form factor `F₂`. -/
def sachsMagnetic : ℝ → ℝ := F₁ + F₂

/-- `sachsElectric M F₁ F₂ t` unfolds to `F₁ t + t / (4 * M ^ 2) * F₂ t`. -/
theorem sachsElectric_apply (t : ℝ) :
    sachsElectric M F₁ F₂ t = F₁ t + t / (4 * M ^ 2) * F₂ t := (rfl)

/-- `sachsMagnetic F₁ F₂` unfolds to the sum `F₁ + F₂`. -/
theorem sachsMagnetic_def : sachsMagnetic F₁ F₂ = F₁ + F₂ := (rfl)

/-- `sachsMagnetic F₁ F₂ t` unfolds to `F₁ t + F₂ t`. -/
theorem sachsMagnetic_apply (t : ℝ) : sachsMagnetic F₁ F₂ t = F₁ t + F₂ t := (rfl)

/-- At zero momentum transfer the Sachs electric form factor is the charge `F₁(0)`. -/
@[simp]
theorem sachsElectric_zero : sachsElectric M F₁ F₂ 0 = F₁ 0 := by
  simp [sachsElectric_apply]

/-- At zero momentum transfer the Sachs magnetic form factor is the magnetic moment
`F₁(0) + F₂(0)`, the charge plus the anomalous magnetic moment. -/
@[simp]
theorem sachsMagnetic_zero : sachsMagnetic F₁ F₂ 0 = F₁ 0 + F₂ 0 := (rfl)

/-! ### The linear relation and its determinant -/

/-- The matrix taking `(F₁(t), F₂(t))` to `(G_E(t), G_M(t))`. -/
noncomputable def sachsMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t / (4 * M ^ 2); 1, 1]

/-- `sachsMatrix M t` unfolds to `!![1, t / (4 * M ^ 2); 1, 1]`. -/
theorem sachsMatrix_def (t : ℝ) : sachsMatrix M t = !![1, t / (4 * M ^ 2); 1, 1] := (rfl)

/-- The top-left entry of `sachsMatrix M t` is `1`. -/
@[simp]
theorem sachsMatrix_apply_zero_zero (t : ℝ) : sachsMatrix M t 0 0 = 1 := (rfl)

/-- The top-right entry of `sachsMatrix M t` is `t / (4 * M ^ 2)`. -/
@[simp]
theorem sachsMatrix_apply_zero_one (t : ℝ) : sachsMatrix M t 0 1 = t / (4 * M ^ 2) := (rfl)

/-- The bottom-left entry of `sachsMatrix M t` is `1`. -/
@[simp]
theorem sachsMatrix_apply_one_zero (t : ℝ) : sachsMatrix M t 1 0 = 1 := (rfl)

/-- The bottom-right entry of `sachsMatrix M t` is `1`. -/
@[simp]
theorem sachsMatrix_apply_one_one (t : ℝ) : sachsMatrix M t 1 1 = 1 := (rfl)

/-- The Sachs form factors are the image of the Dirac and Pauli form factors under
`sachsMatrix M t`. Not a `simp` lemma: `Matrix.mulVec_fin_two` unfolds the left-hand side
out of simp normal form, so the rewrite must be requested explicitly. -/
theorem sachsMatrix_mulVec (t : ℝ) :
    sachsMatrix M t *ᵥ ![F₁ t, F₂ t] = ![sachsElectric M F₁ F₂ t, sachsMagnetic F₁ F₂ t] := by
  ext i
  fin_cases i <;> simp [sachsMatrix_def, sachsElectric_apply, sachsMagnetic_apply, mul_comm]

/-- The determinant of the relation is `1 - t / (4M²)`. -/
@[simp]
theorem det_sachsMatrix (t : ℝ) : (sachsMatrix M t).det = 1 - t / (4 * M ^ 2) := by
  simp [sachsMatrix_def, Matrix.det_fin_two_of]

/-- In the spacelike region `t ≤ 0` the determinant of the relation is at least `1`, so the
relation between the Dirac–Pauli and the Sachs bases degenerates nowhere there. -/
theorem one_le_det_sachsMatrix {t : ℝ} (ht : t ≤ 0) : 1 ≤ (sachsMatrix M t).det := by
  rw [det_sachsMatrix, le_sub_self_iff]
  exact div_nonpos_of_nonpos_of_nonneg ht (by positivity)

/-- In the spacelike region `t ≤ 0` the determinant of the relation is nonzero. -/
theorem det_sachsMatrix_ne_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : (sachsMatrix M t).det ≠ 0 :=
  (zero_lt_one.trans_le (one_le_det_sachsMatrix M ht)).ne'

/-- For nonzero mass the relation degenerates exactly at the timelike point `t = 4M²`. -/
theorem det_sachsMatrix_eq_zero_iff {M : ℝ} (hM : M ≠ 0) (t : ℝ) :
    (sachsMatrix M t).det = 0 ↔ t = 4 * M ^ 2 := by
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  rw [det_sachsMatrix, sub_eq_zero, eq_comm, div_eq_one_iff_eq h4]

/-- At the degenerate point `t = 4M²` the two Sachs form factors coincide, so they carry only the
sum `F₁ + F₂` there. -/
theorem sachsElectric_four_mul_sq_eq_sachsMagnetic {M : ℝ} (hM : M ≠ 0) :
    sachsElectric M F₁ F₂ (4 * M ^ 2) = sachsMagnetic F₁ F₂ (4 * M ^ 2) := by
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  rw [sachsElectric_apply, sachsMagnetic_apply, div_self h4, one_mul]

/-! ### The inverse relation -/

/-- The Dirac form factor recovered from the Sachs form factors,
`F₁(t) = (G_E(t) - t / (4M²) G_M(t)) / (1 - t / (4M²))`, which recovers `F₁(t)` wherever
`1 - t / (4M²) ≠ 0`, in particular in the spacelike region `t ≤ 0`; for `M ≠ 0`, at the
degenerate point `t = 4M²` this is `0` by the convention of division by zero. -/
noncomputable def diracOfSachs (GE GM : ℝ → ℝ) : ℝ → ℝ :=
  fun t => (GE t - t / (4 * M ^ 2) * GM t) / (1 - t / (4 * M ^ 2))

/-- The Pauli form factor recovered from the Sachs form factors,
`F₂(t) = (G_M(t) - G_E(t)) / (1 - t / (4M²))`, which recovers `F₂(t)` wherever
`1 - t / (4M²) ≠ 0`, in particular in the spacelike region `t ≤ 0`; for `M ≠ 0`, at the
degenerate point `t = 4M²` this is `0` by the convention of division by zero. -/
noncomputable def pauliOfSachs (GE GM : ℝ → ℝ) : ℝ → ℝ :=
  fun t => (GM t - GE t) / (1 - t / (4 * M ^ 2))

/-- `diracOfSachs M GE GM t` unfolds to its defining quotient. -/
theorem diracOfSachs_apply (GE GM : ℝ → ℝ) (t : ℝ) :
    diracOfSachs M GE GM t = (GE t - t / (4 * M ^ 2) * GM t) / (1 - t / (4 * M ^ 2)) := (rfl)

/-- `pauliOfSachs M GE GM t` unfolds to its defining quotient. -/
theorem pauliOfSachs_apply (GE GM : ℝ → ℝ) (t : ℝ) :
    pauliOfSachs M GE GM t = (GM t - GE t) / (1 - t / (4 * M ^ 2)) := (rfl)

variable {M} {t : ℝ}

/-- Where the relation is non-degenerate, `diracOfSachs` recovers the Dirac form factor from the
Sachs form factors. -/
theorem diracOfSachs_sachsElectric_sachsMagnetic (h : (sachsMatrix M t).det ≠ 0) :
    diracOfSachs M (sachsElectric M F₁ F₂) (sachsMagnetic F₁ F₂) t = F₁ t := by
  rw [det_sachsMatrix] at h
  rw [diracOfSachs_apply, sachsElectric_apply, sachsMagnetic_apply, div_eq_iff h]
  ring

/-- Where the relation is non-degenerate, `pauliOfSachs` recovers the Pauli form factor from the
Sachs form factors. -/
theorem pauliOfSachs_sachsElectric_sachsMagnetic (h : (sachsMatrix M t).det ≠ 0) :
    pauliOfSachs M (sachsElectric M F₁ F₂) (sachsMagnetic F₁ F₂) t = F₂ t := by
  rw [det_sachsMatrix] at h
  rw [pauliOfSachs_apply, sachsElectric_apply, sachsMagnetic_apply, div_eq_iff h]
  ring

variable {F₁ F₂}

/-- Where the relation is non-degenerate, every pair `(G_E, G_M)` is the Sachs electric form factor
of the recovered Dirac and Pauli form factors. -/
theorem sachsElectric_diracOfSachs_pauliOfSachs {GE GM : ℝ → ℝ}
    (h : (sachsMatrix M t).det ≠ 0) :
    sachsElectric M (diracOfSachs M GE GM) (pauliOfSachs M GE GM) t = GE t := by
  rw [det_sachsMatrix] at h
  rw [sachsElectric_apply, diracOfSachs_apply, pauliOfSachs_apply]
  generalize t / (4 * M ^ 2) = a at h ⊢
  field_simp
  ring

/-- Where the relation is non-degenerate, every pair `(G_E, G_M)` is the Sachs magnetic form factor
of the recovered Dirac and Pauli form factors. -/
theorem sachsMagnetic_diracOfSachs_pauliOfSachs {GE GM : ℝ → ℝ}
    (h : (sachsMatrix M t).det ≠ 0) :
    sachsMagnetic (diracOfSachs M GE GM) (pauliOfSachs M GE GM) t = GM t := by
  rw [det_sachsMatrix] at h
  rw [sachsMagnetic_apply, diracOfSachs_apply, pauliOfSachs_apply]
  generalize t / (4 * M ^ 2) = a at h ⊢
  field_simp
  ring

/-- Where the relation is non-degenerate, the inverse of `sachsMatrix M t` maps the Sachs pair
`![G_E t, G_M t]` to the recovered Dirac and Pauli pair. -/
theorem inv_sachsMatrix_mulVec {GE GM : ℝ → ℝ} (h : (sachsMatrix M t).det ≠ 0) :
    (sachsMatrix M t)⁻¹ *ᵥ ![GE t, GM t] = ![diracOfSachs M GE GM t, pauliOfSachs M GE GM t] := by
  refine mulVec_injective_of_det_ne_zero h ?_
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), one_mulVec, sachsMatrix_mulVec,
    sachsElectric_diracOfSachs_pauliOfSachs h, sachsMagnetic_diracOfSachs_pauliOfSachs h]

/-- Where the relation is non-degenerate, the Sachs form factors at `t` determine the Dirac and
Pauli form factors at `t`. -/
theorem sachsElectric_eq_and_sachsMagnetic_eq_iff {F₁' F₂' : ℝ → ℝ}
    (h : (sachsMatrix M t).det ≠ 0) :
    sachsElectric M F₁ F₂ t = sachsElectric M F₁' F₂' t ∧
        sachsMagnetic F₁ F₂ t = sachsMagnetic F₁' F₂' t ↔
      F₁ t = F₁' t ∧ F₂ t = F₂' t := by
  have := (mulVec_injective_of_det_ne_zero h).eq_iff (a := ![F₁ t, F₂ t]) (b := ![F₁' t, F₂' t])
  simpa only [sachsMatrix_mulVec, Matrix.vecCons_inj, and_true] using this

/-! ### The radii -/

/-- The Sachs magnetic form factor has the sum of the Dirac and Pauli derivatives as its
derivative. -/
theorem hasDerivWithinAt_sachsMagnetic {s : Set ℝ} {x F₁' F₂' : ℝ}
    (h₁ : HasDerivWithinAt F₁ F₁' s x) (h₂ : HasDerivWithinAt F₂ F₂' s x) :
    HasDerivWithinAt (sachsMagnetic F₁ F₂) (F₁' + F₂') s x := by
  rw [sachsMagnetic_def]
  exact h₁.add h₂

/-- The slope at zero of the Sachs electric form factor within a set `s` is the slope of the Dirac
form factor plus `F₂(0) / (4M²)`. Only continuity of the Pauli form factor at zero is needed. -/
theorem hasDerivWithinAt_sachsElectric_zero {s : Set ℝ} {F₁' : ℝ}
    (h₁ : HasDerivWithinAt F₁ F₁' s 0) (h₂ : ContinuousWithinAt F₂ s 0) :
    HasDerivWithinAt (sachsElectric M F₁ F₂) (F₁' + F₂ 0 / (4 * M ^ 2)) s 0 := by
  have hE : sachsElectric M F₁ F₂ = F₁ + fun y => 1 / (4 * M ^ 2) * (y - 0) • F₂ y := by
    funext t
    simp only [sachsElectric_apply, Pi.add_apply, sub_zero, smul_eq_mul]
    ring
  rw [hE]
  exact (h₁.add (HasDerivWithinAt.const_mul _ h₂.hasDerivWithinAt_sub_smul)).congr_deriv (by ring)

/-- **The Foldy term.** `chargeRadiusSq` (six times the slope at zero) of the Sachs electric form
factor is that of the Dirac form factor plus `3 F₂(0) / (2M²)`. As `G_E(0) = F₁(0)` is the charge,
for a hadron of unit charge the left side is the squared charge radius, and for the neutron, of
charge `0`, it is `3 κ / (2M²)` plus `chargeRadiusSq F₁`, six times the Dirac slope, with
`κ = F₂(0)` the anomalous magnetic moment. Only
continuity of the Pauli form factor at zero is needed. -/
theorem chargeRadiusSq_sachsElectric (h₁ : DifferentiableWithinAt ℝ F₁ (Iic 0) 0)
    (h₂ : ContinuousWithinAt F₂ (Iic 0) 0) :
    chargeRadiusSq (sachsElectric M F₁ F₂) = chargeRadiusSq F₁ + 3 * F₂ 0 / (2 * M ^ 2) := by
  rw [chargeRadiusSq_eq (hasDerivWithinAt_sachsElectric_zero h₁.hasDerivWithinAt h₂),
    chargeRadiusSq_eq h₁.hasDerivWithinAt]
  ring

/-- The squared magnetic radius of a magnetic form factor `G`: six times its slope at zero within
the physical region `t ≤ 0`, divided by the magnetic moment `G 0`. Unlike the charge radius of a
neutral hadron, the magnetic radius of the nucleon is always normalised, its magnetic moment
being nonzero; for `G 0 = 0` this is `0` by the convention of division by zero. -/
noncomputable def magneticRadiusSq (G : ℝ → ℝ) : ℝ := chargeRadiusSq G / G 0

/-- `magneticRadiusSq G` unfolds to `chargeRadiusSq G / G 0`. -/
theorem magneticRadiusSq_def (G : ℝ → ℝ) : magneticRadiusSq G = chargeRadiusSq G / G 0 := (rfl)

/-- `magneticRadiusSq G = 6 G' / G(0)` for a form factor whose slope at zero within the physical
region `t ≤ 0` is `G'`. -/
theorem magneticRadiusSq_eq {G : ℝ → ℝ} {G' : ℝ} (h : HasDerivWithinAt G G' (Iic 0) 0) :
    magneticRadiusSq G = 6 * G' / G 0 := by
  rw [magneticRadiusSq_def, chargeRadiusSq_eq h]

/-- The squared magnetic radius of the Sachs magnetic form factor is six times the sum of the Dirac
and Pauli slopes, divided by the magnetic moment `F₁(0) + F₂(0)`,
`⟨r_M²⟩ = (6 F₁'(0) + 6 F₂'(0)) / (F₁(0) + F₂(0))`. -/
theorem magneticRadiusSq_sachsMagnetic (h₁ : DifferentiableWithinAt ℝ F₁ (Iic 0) 0)
    (h₂ : DifferentiableWithinAt ℝ F₂ (Iic 0) 0) :
    magneticRadiusSq (sachsMagnetic F₁ F₂) =
      (chargeRadiusSq F₁ + chargeRadiusSq F₂) / (F₁ 0 + F₂ 0) := by
  rw [magneticRadiusSq_eq (hasDerivWithinAt_sachsMagnetic h₁.hasDerivWithinAt h₂.hasDerivWithinAt),
    chargeRadiusSq_eq h₁.hasDerivWithinAt, chargeRadiusSq_eq h₂.hasDerivWithinAt,
    sachsMagnetic_zero]
  ring

end EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor

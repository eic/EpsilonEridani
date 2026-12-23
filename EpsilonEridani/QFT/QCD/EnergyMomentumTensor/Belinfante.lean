/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Canonical.Basic
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.SpinCurrent
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Total
public import EpsilonEridani.Mathematics.Calculus.Tensor.DivergenceIntegral
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic

/-!
# The QCD Belinfante superpotential

The gauge-field and spin-current improvements combine into a single superpotential
`B_{κμν} = -Σ_a F^a_{κμ} A^a_ν + S_{κμν} / 2`. It is antisymmetric in its first two
indices, and the difference between the symmetric and canonical QCD energy-momentum tensors
is its ordinary divergence on solutions of the Dirac and Yang–Mills equations.
On a constant-time slice, the divergence gives a spatial boundary term, so the two tensors
yield equal charges when the canonical charge density, superpotential and its spatial
derivatives are integrable.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex

variable {n m ι : Type*} [Fintype m] [Fintype ι]

/-- The Belinfante superpotential with lowered indices, viewed for each last index as a
matrix on the first two indices. -/
def belinfanteSuperpotential (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (ν : n) : Matrix n n ℝ :=
  of fun κ μ => gluonSuperpotential F A ν κ μ + quarkSpinCurrent β γ ψ κ μ ν / 2

@[simp]
lemma belinfanteSuperpotential_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (ν κ μ : n) :
    belinfanteSuperpotential β γ ψ F A ν κ μ =
      gluonSuperpotential F A ν κ μ + quarkSpinCurrent β γ ψ κ μ ν / 2 := (rfl)

/-- The superpotential is antisymmetric in its first two indices if the field strength is
antisymmetric and the corresponding gamma anticommutators commute with the last gamma matrix,
as holds by the Clifford relation. -/
theorem transpose_belinfanteSuperpotential
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (ψ : m → ℂ) (F : ι → Matrix n n ℝ) (A : n → ι → ℝ)
    (hF : ∀ a, (F a)ᵀ = -F a) (ν : n)
    (hcomm : ∀ κ μ, Commute (γ μ * γ κ + γ κ * γ μ) (γ ν)) :
    (belinfanteSuperpotential β γ ψ F A ν)ᵀ = -belinfanteSuperpotential β γ ψ F A ν := by
  ext κ μ
  have hg := Matrix.apply_eq_neg_of_transpose_eq_neg (transpose_gluonSuperpotential F A hF ν) κ μ
  simp only [transpose_apply, Matrix.neg_apply, belinfanteSuperpotential_apply, hg,
    quarkSpinCurrent_swap_first ψ κ μ ν (hcomm κ μ)]
  ring

/-- The line derivative of the superpotential, by the product rule for the gauge-field term
and the Dirac-self-adjoint spin-current bilinear. -/
theorem hasLineDerivAt_belinfanteSuperpotential_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ} {ψ : E → m → ℂ}
    {F : E → ι → Matrix n n ℝ} {A : E → n → ι → ℝ} {x v : E}
    {dψ : m → ℂ} {dF : ι → Matrix n n ℝ} {dA : n → ι → ℝ} {ν κ μ : n}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (hβ : β.IsHermitian) (hβγκ : (β * γ κ).IsHermitian)
    (hβγμ : (β * γ μ).IsHermitian) (hβγν : (β * γ ν).IsHermitian)
    (hdF : ∀ a, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF a κ μ) x v)
    (hdA : ∀ a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ν a) x v) :
    HasLineDerivAt ℝ (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν κ μ)
      (gluonSuperpotential dF (A x) ν κ μ + gluonSuperpotential (F x) dA ν κ μ +
        (I * (star (ψ x) ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
          (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ dψ)).re / 4 / 2) x v := by
  have hG := hasLineDerivAt_gluonSuperpotential_apply hdF hdA
  have hS := hasLineDerivAt_quarkSpinCurrent_apply hψ hβ hβγκ hβγμ hβγν
  simp only [HasLineDerivAt] at hG hS ⊢
  simpa only [belinfanteSuperpotential_apply] using hG.fun_add (hS.div_const 2)

variable [Fintype n] [DecidableEq n] [DecidableEq m]

/-- On the equations of motion, the symmetric QCD tensor equals the canonical tensor plus the
ordinary divergence of the combined gauge-field and spin-current superpotential. Here the
connection is represented by the same colour generators in both improvements. -/
theorem total_eq_canonical_add_divergence {g : Matrix n n ℝ} (hg : g.IsSymm)
    (hdet : IsUnit g.det) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (hβ : β.IsHermitian) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (M : Matrix m m ℂ) (hM : (β * M).IsHermitian)
    (hMγ : ∀ μ ν, Commute M (γ μ * γ ν - γ ν * γ μ))
    (T : ι → Matrix m m ℂ)
    (hTβ : ∀ a, (β * T a)ᴴ = -(β * T a))
    (hTγ : ∀ a μ, Commute (T a) (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {F : (n → ℝ) → ι → Matrix n n ℝ}
    {A : (n → ℝ) → n → ι → ℝ} {x : n → ℝ}
    {dψ : n → m → ℂ} {dF : n → ι → Matrix n n ℝ} {dA : n → n → ι → ℝ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    (hdF : ∀ ρ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1))
    {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ)
    (hbracket : ∀ ν ρ, ω ν *ᵥ A x ρ = -(ω ρ *ᵥ A x ν))
    (hcurv : F x = gluonCurvature (A x) dA ω)
    {DF : n → ι → Matrix n n ℝ} (hDF : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    (hdirac : diracOpApply g γ (quarkCovariantDeriv T (ψ x) dψ (A x)) = M *ᵥ ψ x)
    (hYM : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = quarkColorCurrent β γ T (ψ x) a) :
    total g β γ (ψ x) (quarkCovariantDeriv T (ψ x) dψ (A x)) (F x) =
      canonical g β γ M T (ψ x) dψ (A x) dA ω +
      of (fun μ ν => tensorDivergence g
        (tensorPartialDeriv (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν) x) μ) := by
  let C (ρ : n) : Matrix m m ℂ := ∑ a, (A x ρ a : ℂ) • T a
  have hCβ (ρ : n) : (β * C ρ)ᴴ = -(β * C ρ) := by
    simp [C, Matrix.mul_sum, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, hTβ, ← Finset.sum_neg_distrib]
  have hCγ (ρ μ : n) : Commute (C ρ) (γ μ) :=
    Commute.sum_left _ _ _ (fun a _ => (hTγ a μ).smul_left _)
  have hK := quarkKinetic_add_gluonPart_eq_canonical_add_divergence hg β γ hβγ M T (ψ x)
    dψ hdF hdA hω hbracket hcurv hDF hdirac hYM
  have hS (μ ν : n) :=
    quarkPart_eq_quarkKinetic_add_tensorDivergence_tensorPartialDeriv_quarkSpinCurrent_div_two
      hdet hβ hβγ hcliff hM hψ hCβ hCγ
      (fun ρ => quarkCovariantDeriv_apply T (ψ x) dψ (A x) ρ) hdirac μ ν (hMγ μ ν)
  ext μ ν
  simp only [total_def, Matrix.add_apply, of_apply, hS]
  have hK' := congr_fun₂ hK μ ν
  simp only [Matrix.add_apply, of_apply] at hK'
  rw [add_right_comm, hK']
  -- The ordinary derivative of the combined superpotential is the sum of the two improvements.
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply, of_apply]
  have hd (ρ κ : n) :
      lineDeriv ℝ (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν κ μ)
          x (Pi.single ρ 1) =
        lineDeriv ℝ (fun y => gluonSuperpotential (F y) (A y) ν κ μ) x (Pi.single ρ 1) +
        lineDeriv ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν) x (Pi.single ρ 1) / 2 := by
    rw [(hasLineDerivAt_belinfanteSuperpotential_apply (hψ ρ)
      hβ (hβγ κ) (hβγ μ) (hβγ ν) (fun a => hdF ρ a κ μ) (hdA ρ ν)).lineDeriv,
      (hasLineDerivAt_gluonSuperpotential_apply (fun a => hdF ρ a κ μ) (hdA ρ ν)).lineDeriv,
      (hasLineDerivAt_quarkSpinCurrent_apply (hψ ρ) hβ (hβγ κ) (hβγ μ) (hβγ ν)).lineDeriv]
  simp only [hd, mul_add, mul_div_assoc, Finset.sum_add_distrib, Finset.sum_div]
  ring

section Charges

open MeasureTheory

variable {d : ℕ}

/-- Equality of the canonical and Belinfante QCD charges on the Dirac and Yang–Mills equations.
In normalized Minkowski coordinates the integrals are the components of the covariant
four-momentum. Integrability of the superpotential's spatial slice and its derivatives ensures
that the spatial boundary contribution vanishes. -/
theorem integral_total_timeComponent_eq_canonical {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hg : g.IsSymm) (htime : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    (hdet : IsUnit g.det) (β : Matrix m m ℂ) (γ : Fin (d + 1) → Matrix m m ℂ)
    (hβ : β.IsHermitian) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (M : Matrix m m ℂ) (hM : (β * M).IsHermitian)
    (hMγ : ∀ μ ν, Commute M (γ μ * γ ν - γ ν * γ μ))
    (T : ι → Matrix m m ℂ) (hTβ : ∀ a, (β * T a)ᴴ = -(β * T a))
    (hTγ : ∀ a μ, Commute (T a) (γ μ))
    {ψ : (Fin (d + 1) → ℝ) → m → ℂ}
    {F : (Fin (d + 1) → ℝ) → ι → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {A : (Fin (d + 1) → ℝ) → Fin (d + 1) → ι → ℝ}
    {dψ : (Fin (d + 1) → ℝ) → Fin (d + 1) → m → ℂ}
    {dF DF : (Fin (d + 1) → ℝ) → Fin (d + 1) → ι → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {dA : (Fin (d + 1) → ℝ) → Fin (d + 1) → Fin (d + 1) → ι → ℝ}
    {ω : (Fin (d + 1) → ℝ) → Fin (d + 1) → Matrix ι ι ℝ}
    (t : ℝ)
    (hψ : ∀ (y : Fin d → ℝ) ρ i, HasLineDerivAt ℝ (fun x => ψ x i)
      (dψ (Fin.cons t y) ρ i) (Fin.cons t y) (Pi.single ρ 1))
    (hdF : ∀ (y : Fin d → ℝ) ρ a κ μ, HasLineDerivAt ℝ (fun x => F x a κ μ)
      (dF (Fin.cons t y) ρ a κ μ) (Fin.cons t y) (Pi.single ρ 1))
    (hdA : ∀ (y : Fin d → ℝ) ρ ν a, HasLineDerivAt ℝ (fun x => A x ν a)
      (dA (Fin.cons t y) ρ ν a) (Fin.cons t y) (Pi.single ρ 1))
    (hω : ∀ (y : Fin d → ℝ) ρ, (ω (Fin.cons t y) ρ)ᵀ = -ω (Fin.cons t y) ρ)
    (hbracket : ∀ x ν ρ, ω x ν *ᵥ A x ρ = -(ω x ρ *ᵥ A x ν))
    (hcurv : ∀ x, F x = gluonCurvature (A x) (dA x) (ω x))
    (hDF : ∀ (y : Fin d → ℝ) ρ, DF (Fin.cons t y) ρ =
      dF (Fin.cons t y) ρ + gaugeRotate (ω (Fin.cons t y) ρ) (F (Fin.cons t y)))
    (hdirac : ∀ y : Fin d → ℝ, diracOpApply g γ
      (quarkCovariantDeriv T (ψ (Fin.cons t y)) (dψ (Fin.cons t y)) (A (Fin.cons t y))) =
      M *ᵥ ψ (Fin.cons t y))
    (hYM : ∀ (y : Fin d → ℝ) a, tensorDivergence g (fun ρ => DF (Fin.cons t y) ρ a) =
      quarkColorCurrent β γ T (ψ (Fin.cons t y)) a)
    (ν : Fin (d + 1))
    (hInt : ∀ κ, Integrable (fun y : Fin d → ℝ =>
      belinfanteSuperpotential β γ (ψ (Fin.cons t y)) (F (Fin.cons t y)) (A (Fin.cons t y)) ν κ 0))
    (hdInt : ∀ (i : Fin d) κ, Integrable (fun y : Fin d → ℝ =>
      tensorPartialDeriv (fun x => belinfanteSuperpotential β γ (ψ x) (F x) (A x) ν)
        (Fin.cons t y) i.succ κ 0))
    (hY : Integrable (fun y : Fin d → ℝ => canonical g β γ M T (ψ (Fin.cons t y))
      (dψ (Fin.cons t y)) (A (Fin.cons t y)) (dA (Fin.cons t y)) (ω (Fin.cons t y)) 0 ν)) :
    (∫ y : Fin d → ℝ, total g β γ (ψ (Fin.cons t y))
      (quarkCovariantDeriv T (ψ (Fin.cons t y)) (dψ (Fin.cons t y)) (A (Fin.cons t y)))
      (F (Fin.cons t y)) 0 ν) =
    ∫ y : Fin d → ℝ, canonical g β γ M T (ψ (Fin.cons t y))
      (dψ (Fin.cons t y)) (A (Fin.cons t y)) (dA (Fin.cons t y)) (ω (Fin.cons t y)) 0 ν := by
  let B x := belinfanteSuperpotential β γ (ψ x) (F x) (A x) ν
  have hB (x : Fin (d + 1) → ℝ) : B x 0 0 = 0 := by
    have hF (a : ι) : (F x a)ᵀ = -F x a := by
      rw [hcurv x]
      exact transpose_gluonCurvature (A x) (dA x) (ω x) (hbracket x) a
    have hcomm (κ μ : Fin (d + 1)) : Commute (γ μ * γ κ + γ κ * γ μ) (γ ν) := by
      rw [hcliff]
      exact (Commute.one_left _).smul_left _
    exact Matrix.diag_eq_zero_of_transpose_eq_neg
      (transpose_belinfanteSuperpotential β γ (ψ x) (F x) (A x) hF ν hcomm)
      (fun _ hz => add_self_eq_zero.mp hz) 0
  have hDiff (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :
      LineDifferentiableAt ℝ (fun x => B x κ 0) (Fin.cons t y) (Pi.single i.succ 1) :=
    (hasLineDerivAt_belinfanteSuperpotential_apply (hψ y i.succ)
      hβ (hβγ κ) (hβγ 0) (hβγ ν) (fun a => hdF y i.succ a κ 0)
      (hdA y i.succ ν)).lineDifferentiableAt
  apply integral_timeComponent_eq_of_add_superpotential_divergence htime
    (X := fun x => total g β γ (ψ x) (quarkCovariantDeriv T (ψ x) (dψ x) (A x)) (F x))
    (Y := fun x => canonical g β γ M T (ψ x) (dψ x) (A x) (dA x) (ω x))
    hB t ν hDiff hInt hdInt hY
  intro y
  let x : Fin (d + 1) → ℝ := Fin.cons t y
  have h := total_eq_canonical_add_divergence hg hdet β γ hβ hβγ hcliff M hM hMγ T hTβ hTγ
    (hψ y) (hdF y) (hdA y) (hω y) (hbracket x) (hcurv x) (hDF y) (hdirac y) (hYM y)
  simpa only [Matrix.add_apply, of_apply, x, B] using congr_fun₂ h 0 ν

end Charges

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

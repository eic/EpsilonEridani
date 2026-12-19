/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Canonical
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.SpinCurrent
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Total
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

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

variable [DecidableEq m] in
/-- Antisymmetry of the total superpotential in its two divergence indices follows from
antisymmetry of the field strength and the Clifford relation. -/
theorem transpose_belinfanteSuperpotential {g : Matrix n n ℝ}
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (hcliff : ∀ μ κ, γ μ * γ κ + γ κ * γ μ = (2 * g μ κ : ℂ) • 1)
    (ψ : m → ℂ) (F : ι → Matrix n n ℝ) (A : n → ι → ℝ)
    (hF : ∀ a, (F a)ᵀ = -F a) (ν : n) :
    (belinfanteSuperpotential β γ ψ F A ν)ᵀ = -belinfanteSuperpotential β γ ψ F A ν := by
  ext κ μ
  have hg := congr_fun₂ (transpose_gluonSuperpotential F A hF ν) κ μ
  simp only [transpose_apply, Matrix.neg_apply] at hg
  simp only [transpose_apply, Matrix.neg_apply, belinfanteSuperpotential_apply, hg,
    quarkSpinCurrent_swap_first_of_clifford ψ κ μ ν (hcliff μ κ)]
  ring

/-- The line derivative of the superpotential is the sum of the gauge-field derivative and
half the spin-current derivative. -/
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
      (lineDeriv ℝ (fun y => gluonSuperpotential (F y) (A y) ν κ μ) x v +
        lineDeriv ℝ (fun y => quarkSpinCurrent β γ (ψ y) κ μ ν) x v / 2) x v := by
  have hG := hasLineDerivAt_gluonSuperpotential_apply hdF hdA
  have hS := hasLineDerivAt_quarkSpinCurrent_apply hψ hβ hβγκ hβγμ hβγν
  rw [hG.lineDeriv, hS.lineDeriv]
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
  have hd (ρ κ : n) := (hasLineDerivAt_belinfanteSuperpotential_apply (hψ ρ)
    hβ (hβγ κ) (hβγ μ) (hβγ ν) (fun a => hdF ρ a κ μ) (hdA ρ ν)).lineDeriv
  simp only [hd, mul_add, mul_div_assoc, Finset.sum_add_distrib, Finset.sum_div]
  ring

section Charges

open MeasureTheory

variable {d : ℕ}

/-- Two tensors differing by a superpotential divergence have equal integrated time components
on a constant-time slice when the time coordinate is orthogonal to the spatial coordinates with
respect to the inverse metric. Only the vanishing entry `B_{00}` of the antisymmetric
superpotential is needed here. The last index of the superpotential is held fixed and suppressed. -/
theorem integral_timeComponent_eq_of_add_superpotential_divergence
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hg : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    {B X Y : (Fin (d + 1) → ℝ) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hB : ∀ x, B x 0 0 = 0) (t : ℝ) (ν : Fin (d + 1))
    (hDiff : ∀ (i : Fin d) κ (y : Fin d → ℝ),
      LineDifferentiableAt ℝ (fun x => B x κ 0) (Fin.cons t y) (Pi.single i.succ 1))
    (hInt : ∀ κ, Integrable (fun y : Fin d → ℝ => B (Fin.cons t y) κ 0))
    (hdInt : ∀ (i : Fin d) κ, Integrable (fun y : Fin d → ℝ =>
      tensorPartialDeriv B (Fin.cons t y) i.succ κ 0))
    (hY : Integrable (fun y : Fin d → ℝ => Y (Fin.cons t y) 0 ν))
    (hImprovement : ∀ y : Fin d → ℝ, X (Fin.cons t y) 0 ν =
      Y (Fin.cons t y) 0 ν + tensorDivergence g (tensorPartialDeriv B (Fin.cons t y)) 0) :
    (∫ y : Fin d → ℝ, X (Fin.cons t y) 0 ν) =
      ∫ y : Fin d → ℝ, Y (Fin.cons t y) 0 ν := by
  let b (κ : Fin (d + 1)) (y : Fin d → ℝ) := B (Fin.cons t y) κ 0
  let D (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :=
    tensorPartialDeriv B (Fin.cons t y) i.succ κ 0
  have hslice (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :
      HasLineDerivAt ℝ (b κ) (D i κ y) y (Pi.single i 1) := by
    have h := (hDiff i κ y).hasLineDerivAt
    rw [← tensorPartialDeriv_apply] at h
    have he (s : ℝ) : (Fin.cons t y : Fin (d + 1) → ℝ) +
        s • (Pi.single i.succ 1 : Fin (d + 1) → ℝ) =
          Fin.cons t (y + s • (Pi.single i 1 : Fin d → ℝ)) := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · by_cases hk : k = i <;> simp [hk, Pi.single_eq_of_ne]
    simp only [HasLineDerivAt, he] at h
    exact h
  have hdiv (y : Fin d → ℝ) : tensorDivergence g (tensorPartialDeriv B (Fin.cons t y)) 0 =
      ∑ i : Fin d, ∑ κ : Fin (d + 1), g⁻¹ i.succ κ * D i κ y := by
    simp only [tensorDivergence_apply, Matrix.mul_apply, Fin.sum_univ_succ (f := fun ρ =>
      ∑ κ, g⁻¹ ρ κ * tensorPartialDeriv B (Fin.cons t y) ρ κ 0), D]
    have htime : (∑ κ, g⁻¹ 0 κ * tensorPartialDeriv B (Fin.cons t y) 0 κ 0) = 0 := by
      simp [Fin.sum_univ_succ, hg, lineDeriv, hB]
    rw [htime, zero_add]
  -- Each spatial derivative integrates to zero by integration by parts against the constant 1.
  have hzero (i : Fin d) (κ : Fin (d + 1)) : (∫ y, D i κ y) = 0 := by
    simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (Fin d → ℝ))) (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
      (g := b κ) (g' := D i κ) (v := Pi.single i 1) (B := ContinuousLinearMap.mul ℝ ℝ)
      (by simp) (by simpa [D] using hdInt i κ) (by simpa [b] using hInt κ)
      (fun y _ => by simpa using (hasFDerivAt_const (1 : ℝ) y).hasLineDerivAt (Pi.single i 1))
      (fun y _ => hslice i κ y)
  have hint (i : Fin d) (κ : Fin (d + 1)) :
      Integrable (fun y => g⁻¹ i.succ κ * D i κ y) := (hdInt i κ).const_mul _
  have hs (i : Fin d) : Integrable (fun y => ∑ κ, g⁻¹ i.succ κ * D i κ y) :=
    integrable_finsetSum _ (fun κ _ => hint i κ)
  simp_rw [hImprovement, hdiv]
  rw [integral_add hY (integrable_finsetSum _ fun i _ => hs i),
    integral_finsetSum _ (fun i _ => hs i)]
  simp_rw [integral_finsetSum _ (fun κ _ => hint _ κ), integral_const_mul, hzero, mul_zero,
    Finset.sum_const_zero, add_zero]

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
    (hψ : ∀ x ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ x ρ i) x (Pi.single ρ 1))
    (hdF : ∀ x ρ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF x ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ x ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA x ρ ν a) x (Pi.single ρ 1))
    (hω : ∀ x ρ, (ω x ρ)ᵀ = -ω x ρ)
    (hbracket : ∀ x ν ρ, ω x ν *ᵥ A x ρ = -(ω x ρ *ᵥ A x ν))
    (hcurv : ∀ x, F x = gluonCurvature (A x) (dA x) (ω x))
    (hDF : ∀ x ρ, DF x ρ = dF x ρ + gaugeRotate (ω x ρ) (F x))
    (hdirac : ∀ x, diracOpApply g γ (quarkCovariantDeriv T (ψ x) (dψ x) (A x)) = M *ᵥ ψ x)
    (hYM : ∀ x a, tensorDivergence g (fun ρ => DF x ρ a) = quarkColorCurrent β γ T (ψ x) a)
    (t : ℝ) (ν : Fin (d + 1))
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
    have h := congr_fun₂ (transpose_belinfanteSuperpotential β γ hcliff (ψ x) (F x) (A x) hF ν)
      0 0
    simp only [transpose_apply, Matrix.neg_apply] at h
    dsimp only [B]
    linarith
  have hDiff (i : Fin d) (κ : Fin (d + 1)) (y : Fin d → ℝ) :
      LineDifferentiableAt ℝ (fun x => B x κ 0) (Fin.cons t y) (Pi.single i.succ 1) :=
    (hasLineDerivAt_belinfanteSuperpotential_apply (hψ (Fin.cons t y) i.succ)
      hβ (hβγ κ) (hβγ 0) (hβγ ν) (fun a => hdF (Fin.cons t y) i.succ a κ 0)
      (hdA (Fin.cons t y) i.succ ν)).lineDifferentiableAt
  apply integral_timeComponent_eq_of_add_superpotential_divergence htime
    (X := fun x => total g β γ (ψ x) (quarkCovariantDeriv T (ψ x) (dψ x) (A x)) (F x))
    (Y := fun x => canonical g β γ M T (ψ x) (dψ x) (A x) (dA x) (ω x))
    hB t ν hDiff hInt hdInt hY
  intro y
  let x : Fin (d + 1) → ℝ := Fin.cons t y
  have h := total_eq_canonical_add_divergence hg hdet β γ hβ hβγ hcliff M hM hMγ T hTβ hTγ
    (hψ x) (hdF x) (hdA x) (hω x) (hbracket x) (hcurv x) (hDF x) (hdirac x) (hYM x)
  simpa only [Matrix.add_apply, of_apply, x, B] using congr_fun₂ h 0 ν

end Charges

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

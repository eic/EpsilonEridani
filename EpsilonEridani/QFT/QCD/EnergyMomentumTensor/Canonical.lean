/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.GluonPart
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.QuarkPart
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The canonical QCD energy-momentum tensor and the gauge-field improvement

For the symmetrized Dirac Lagrangian and the Yang–Mills Lagrangian, the canonical Noether
current for translations has a quark term with ordinary partial derivatives and a gluon term
`-F_{μα}^a ∂_ν A^{aα} + g_{μν} F² / 4`. The quark Lagrangian also contributes `-g_{μν} L_q`,
which vanishes on the Dirac equation.

The gauge-field contribution to the Belinfante superpotential is
`B_{κμν} = -Σ_a F^a_{κμ} A^a_ν`. Its ordinary divergence differs from the difference between
the improved and canonical gluon tensors by a colour-current term. On the Yang–Mills equation
this term cancels the connection term from replacing the ordinary partial derivatives in the
canonical quark tensor with covariant derivatives. The resulting identity relates the canonical
tensor to the sum of the **kinetic** quark tensor and the improved gluon tensor. Symmetrizing the
kinetic quark tensor requires the fermionic spin-current improvement in addition.

All indices are lowered. The components `A ν a` are the colour coefficients of the connection
(with the coupling absorbed in the connection, as for `quarkColorCurrent`). The adjoint action
of `A ρ` is `ω ρ`, antisymmetric in an orthonormal colour basis, and the curvature convention is
`F_{νρ} = ∂_ν A_ρ - ∂_ρ A_ν - ω_ρ A_ν`. The same adjoint action occurs in the covariant derivative
of `F`.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235, for the canonical
  and kinetic tensors and the gauge-field superpotential.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex Electromagnetism

variable {n ι m : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype m]

/-- The canonical Yang–Mills energy-momentum tensor with the ordinary derivatives `dA ν ρ a`
of the potential. For a symmetric metric and antisymmetric field strengths the first term is
`-Σ_a F^a_{μα} ∂_ν A^{aα}`. -/
def gluonCanonicalPart (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ)
    (dA : n → n → ι → ℝ) : Matrix n n ℝ :=
  of fun μ ν => (∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => F a κ μ) ⬝ᵥ dA ν ρ)) +
    gluonFieldSq g F / 4 * g μ ν

@[simp]
lemma gluonCanonicalPart_apply (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ)
    (dA : n → n → ι → ℝ) (μ ν : n) :
    gluonCanonicalPart g F dA μ ν =
      (∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => F a κ μ) ⬝ᵥ dA ν ρ)) +
        gluonFieldSq g F / 4 * g μ ν := (rfl)

/-- The quark Lagrangian evaluated on the quark field and its covariant derivatives; the
real part implements the symmetrized Dirac Lagrangian when each `β * γ μ` and `β * M`
is Hermitian. -/
def quarkLagrangian (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (M : Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ) : ℝ :=
  (star ψ ⬝ᵥ β *ᵥ (diracOpApply g γ Dψ - M *ᵥ ψ)).re

lemma quarkLagrangian_def (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (M : Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkLagrangian g β γ M ψ Dψ =
      (star ψ ⬝ᵥ β *ᵥ (diracOpApply g γ Dψ - M *ᵥ ψ)).re := (rfl)

/-- The symmetrized Dirac Lagrangian vanishes on the Dirac equation. -/
lemma quarkLagrangian_eq_zero_of_diracEq (g : Matrix n n ℝ) (β : Matrix m m ℂ)
    (γ : n → Matrix m m ℂ) (M : Matrix m m ℂ) (ψ : m → ℂ) (Dψ : n → m → ℂ)
    (h : diracOpApply g γ Dψ = M *ᵥ ψ) : quarkLagrangian g β γ M ψ Dψ = 0 := by
  simp [quarkLagrangian_def, h]

/-- The canonical translation current of the classical Dirac–Yang–Mills Lagrangian, with
ordinary quark derivatives `dψ`, covariant quark derivatives `Dψ`, and ordinary connection
derivatives `dA`. The kinetic bilinear is taken with the ordinary derivatives for this current. -/
def canonical (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (M : Matrix m m ℂ) (ψ : m → ℂ) (dψ Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ)
    (dA : n → n → ι → ℝ) : Matrix n n ℝ :=
  quarkKinetic β γ ψ dψ + gluonCanonicalPart g F dA - quarkLagrangian g β γ M ψ Dψ • g

lemma canonical_def (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (M : Matrix m m ℂ) (ψ : m → ℂ) (dψ Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ)
    (dA : n → n → ι → ℝ) : canonical g β γ M ψ dψ Dψ F dA =
      quarkKinetic β γ ψ dψ + gluonCanonicalPart g F dA - quarkLagrangian g β γ M ψ Dψ • g :=
  (rfl)

/-- The gauge-field Belinfante superpotential `B_{κμν} = -Σ_a F^a_{κμ} A^a_ν`, viewed for each
last index as a matrix on the first two indices. -/
def gluonSuperpotential (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (ν : n) : Matrix n n ℝ :=
  of fun κ μ => -((fun a => F a κ μ) ⬝ᵥ A ν)

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma gluonSuperpotential_apply (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (ν κ μ : n) :
    gluonSuperpotential F A ν κ μ = -((fun a => F a κ μ) ⬝ᵥ A ν) := (rfl)

omit [Fintype n] [DecidableEq n] in
/-- The gauge-field superpotential is antisymmetric in its first two spacetime indices. -/
theorem transpose_gluonSuperpotential (F : ι → Matrix n n ℝ) (A : n → ι → ℝ)
    (hF : ∀ a, (F a)ᵀ = -F a) (ν : n) :
    (gluonSuperpotential F A ν)ᵀ = -gluonSuperpotential F A ν := by
  ext κ μ
  have h (a : ι) : F a μ κ = -F a κ μ := by
    simpa using congrFun (congrFun (hF a) κ) μ
  simp [gluonSuperpotential_apply, dotProduct, h]

omit [Fintype n] in
/-- The ordinary coordinate derivative of the superpotential, by the product rule. -/
theorem tensorPartialDeriv_gluonSuperpotential {F : (n → ℝ) → ι → Matrix n n ℝ}
    {A : (n → ℝ) → n → ι → ℝ} {x : n → ℝ} {dF : n → ι → Matrix n n ℝ}
    {dA : n → n → ι → ℝ} {ν ρ : n}
    (hdF : ∀ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1)) :
    tensorPartialDeriv (fun y => gluonSuperpotential (F y) (A y) ν) x ρ =
      gluonSuperpotential (dF ρ) (A x) ν + gluonSuperpotential (F x) (dA ρ) ν := by
  apply tensorPartialDeriv_eq_of_hasLineDerivAt
  intro κ μ
  -- The product rule is applied to each colour component along the coordinate line.
  simp only [HasLineDerivAt] at hdF hdA ⊢
  have h := (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    (hdF a κ μ).fun_mul (hdA a)).fun_neg
  simpa [dotProduct, Finset.sum_add_distrib, add_comm] using h

/-- The curvature expression for the improved gluon tensor in terms of the same contraction
as the canonical tensor. -/
private theorem gluonPart_eq_gluonCanonicalPart (g : Matrix n n ℝ) (hg : g.IsSymm)
    (F : ι → Matrix n n ℝ) (hF : ∀ a, (F a)ᵀ = -F a) :
    gluonPart g F = gluonCanonicalPart g F (fun ν ρ a => F a ν ρ) := by
  ext μ ν
  have h (a : ι) (κ : n) : F a μ κ = -F a κ μ := by
    simpa using congrFun (congrFun (hF a) κ) μ
  have hs (ρ κ : n) : g⁻¹ κ ρ = g⁻¹ ρ κ := by
    simpa using congrFun (congrFun hg.inv.eq ρ) κ
  simp only [gluonPart_apply, maxwellTensor_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, gluonCanonicalPart_apply,
    gluonFieldSq_def, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, h, neg_mul, Finset.sum_neg_distrib,
    neg_neg, hs, dotProduct, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun a _ => by ring

/-- The gauge-field improvement identity. The covariant divergence of the field strength is
`J`, and `ω` is the action of the colour connection in the adjoint representation. The curvature
formula and the skew-adjointness of `ω` turn the difference of the improved and canonical
Yang–Mills tensors into the ordinary divergence of `gluonSuperpotential` plus
`Σ_a J^a_μ A^a_ν`. -/
theorem gluonPart_eq_gluonCanonicalPart_add_divergence_add_current
    {g : Matrix n n ℝ} (hg : g.IsSymm)
    {F : (n → ℝ) → ι → Matrix n n ℝ} {A : (n → ℝ) → n → ι → ℝ} {x : n → ℝ}
    {dF : n → ι → Matrix n n ℝ} {dA : n → n → ι → ℝ}
    (hdF : ∀ ρ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1))
    (hF : ∀ a, (F x a)ᵀ = -F x a) {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ)
    (hcurv : ∀ ν ρ a, F x a ν ρ = dA ν ρ a - dA ρ ν a - (ω ρ *ᵥ A x ν) a)
    {DF : n → ι → Matrix n n ℝ} (hDF : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    {J : ι → n → ℝ} (hJ : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = J a) :
    gluonPart g (F x) = gluonCanonicalPart g (F x) dA +
      of (fun μ ν => tensorDivergence g
        (tensorPartialDeriv (fun y => gluonSuperpotential (F y) (A y) ν) x) μ) +
      of (fun μ ν => (fun a => J a μ) ⬝ᵥ A x ν) := by
  rw [gluonPart_eq_gluonCanonicalPart g hg (F x) hF]
  ext μ ν
  -- Moving the adjoint connection from one slot of the colour contraction to the other
  -- changes its sign. This is the cancellation of the two connection terms in ∂(F A).
  have hcov (ρ κ : n) : (fun a => DF ρ a κ μ) ⬝ᵥ A x ν =
      (fun a => dF ρ a κ μ) ⬝ᵥ A x ν -
        (fun a => F x a κ μ) ⬝ᵥ (ω ρ *ᵥ A x ν) := by
    have hrot : (fun a => DF ρ a κ μ) =
        (fun a => dF ρ a κ μ) + ω ρ *ᵥ (fun a => F x a κ μ) := by
      funext a
      simp [hDF, gaugeRotate_apply, Matrix.sum_apply, mulVec, dotProduct]
    have hskew := dotProduct_transpose_mulVec (ω ρ) (fun a => F x a κ μ) (A x ν)
    rw [hω, neg_mulVec, dotProduct_neg] at hskew
    rw [hrot, add_dotProduct, sub_eq_add_neg, hskew, dotProduct_comm (A x ν)]
  have hcurv' (ρ : n) : (fun a => F x a ν ρ) = dA ν ρ - dA ρ ν - ω ρ *ᵥ A x ν := by
    funext a
    exact hcurv ν ρ a
  have hcurrent : (fun a => J a μ) ⬝ᵥ A x ν =
      ∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => DF ρ a κ μ) ⬝ᵥ A x ν) := by
    have hJ' (a : ι) : J a μ = ∑ ρ, ∑ κ, g⁻¹ ρ κ * DF ρ a κ μ := by
      rw [← hJ a, tensorDivergence_apply]
      simp only [Matrix.mul_apply]
    simp only [dotProduct, hJ', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun a _ => by ring
  have hsum :
      (∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => F x a κ μ) ⬝ᵥ fun a => F x a ν ρ)) =
        (∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => F x a κ μ) ⬝ᵥ dA ν ρ)) +
        (∑ ρ, ∑ κ, g⁻¹ ρ κ *
          (-((fun a => dF ρ a κ μ) ⬝ᵥ A x ν) - ((fun a => F x a κ μ) ⬝ᵥ dA ρ ν))) +
        (∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => DF ρ a κ μ) ⬝ᵥ A x ν)) := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
    rw [hcurv' ρ, dotProduct_sub, dotProduct_sub, hcov]
    ring
  have hpartial (ρ : n) := tensorPartialDeriv_gluonSuperpotential (hdF ρ) (hdA ρ ν)
  simp only [gluonCanonicalPart_apply, Matrix.add_apply, of_apply, tensorDivergence_apply,
    Matrix.mul_apply, hpartial,
    gluonSuperpotential_apply, ← sub_eq_add_neg, hcurrent, hsum]
  ring

omit [Fintype n] [DecidableEq n] in
/-- Replacing the ordinary derivative of a quark field by its covariant derivative changes
the unsymmetrised quark tensor by `-Σ_a J^a_μ A^a_ν`, where `J` is the Yang–Mills quark current.
This term cancels the colour-current term of the gauge-field improvement. -/
theorem quarkKinetic_eq_sub_colorCurrent (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (hγ : ∀ μ, (β * γ μ).IsHermitian) (T : ι → Matrix m m ℂ) (ψ : m → ℂ)
    (A : n → ι → ℝ) {dψ Dψ : n → m → ℂ}
    (hDψ : ∀ ν, Dψ ν = dψ ν + (∑ a, (A ν a : ℂ) • T a) *ᵥ ψ) :
    quarkKinetic β γ ψ Dψ = quarkKinetic β γ ψ dψ -
      of (fun μ ν => (fun a => quarkColorCurrent β γ T ψ a μ) ⬝ᵥ A ν) := by
  ext μ ν
  simp only [Matrix.sub_apply, of_apply, quarkKinetic_apply_of_isHermitian ψ _ μ ν (hγ μ),
    hDψ ν, smul_add, mulVec_add, dotProduct_add, add_re]
  simp only [sum_mulVec, smul_mulVec, Finset.smul_sum, smul_comm I, mulVec_sum, mulVec_smul,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, re_sum, re_ofReal_mul]
  simp only [quarkColorCurrent_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- At a spacetime point `x`, on the Dirac and Yang–Mills equations, the sum of the kinetic
quark tensor and the symmetric gluon tensor equals the canonical QCD tensor plus the ordinary
divergence of the explicit gauge-field superpotential. The colour-current terms cancel.
The fermionic spin-current improvement then symmetrizes the kinetic quark term. -/
theorem quarkKinetic_add_gluonPart_eq_canonical_add_divergence {g : Matrix n n ℝ} (hg : g.IsSymm)
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (hγ : ∀ μ, (β * γ μ).IsHermitian)
    (M : Matrix m m ℂ) (T : ι → Matrix m m ℂ) (ψ : m → ℂ) {dψ Dψ : n → m → ℂ}
    {F : (n → ℝ) → ι → Matrix n n ℝ} {A : (n → ℝ) → n → ι → ℝ} {x : n → ℝ}
    {dF : n → ι → Matrix n n ℝ} {dA : n → n → ι → ℝ}
    (hdF : ∀ ρ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1))
    (hF : ∀ a, (F x a)ᵀ = -F x a) {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ)
    (hcurv : ∀ ν ρ a, F x a ν ρ = dA ν ρ a - dA ρ ν a - (ω ρ *ᵥ A x ν) a)
    {DF : n → ι → Matrix n n ℝ} (hDF : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    (hDψ : ∀ ν, Dψ ν = dψ ν + (∑ a, (A x ν a : ℂ) • T a) *ᵥ ψ)
    (hdirac : diracOpApply g γ Dψ = M *ᵥ ψ)
    (hYM : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = quarkColorCurrent β γ T ψ a) :
    quarkKinetic β γ ψ Dψ + gluonPart g (F x) = canonical g β γ M ψ dψ Dψ (F x) dA +
      of (fun μ ν => tensorDivergence g
        (tensorPartialDeriv (fun y => gluonSuperpotential (F y) (A y) ν) x) μ) := by
  rw [canonical_def, quarkLagrangian_eq_zero_of_diracEq g β γ M ψ Dψ hdirac, zero_smul,
    sub_zero, quarkKinetic_eq_sub_colorCurrent β γ hγ T ψ (A x) hDψ,
    gluonPart_eq_gluonCanonicalPart_add_divergence_add_current hg hdF hdA hF hω hcurv hDF hYM]
  abel

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.GluonPart
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.QuarkPart
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric
import EpsilonEridani.Mathematics.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The canonical QCD energy-momentum tensor and the gauge-field improvement

For the symmetrized Dirac Lagrangian and the Yang–Mills Lagrangian, the canonical Noether
current for translations has a quark term with ordinary partial derivatives and a gluon term
`-F_{μα}^a ∂_ν A^{aα} + g_{μν} F² / 4`. The quark Lagrangian `quarkLagrangian` also contributes
`-g_{μν} L_q`, which vanishes on the Dirac equation (`quarkLagrangian_eq_zero_of_diracEq`).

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

/-- Shifting the ordinary potential derivatives changes the canonical gluon tensor by
the contraction of the curvature with the shift. -/
theorem gluonCanonicalPart_add_right (g : Matrix n n ℝ) (F : ι → Matrix n n ℝ)
    (dA E : n → n → ι → ℝ) :
    gluonCanonicalPart g F (dA + E) = gluonCanonicalPart g F dA + of (fun μ ν =>
      ∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => F a κ μ) ⬝ᵥ E ν ρ)) := by
  ext μ ν
  simp only [gluonCanonicalPart_apply, Pi.add_apply, Matrix.add_apply, of_apply, dotProduct_add,
    mul_add, Finset.sum_add_distrib]
  ring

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

/-- The quark Lagrangian is invariant under a simultaneous rotation of the quark field and
its covariant derivatives preserving the vector and mass bilinears. -/
theorem quarkLagrangian_mulVec (g : Matrix n n ℝ) (β : Matrix m m ℂ)
    (γ : n → Matrix m m ℂ) (M : Matrix m m ℂ)
    {U : Matrix m m ℂ} (hU : ∀ μ, Uᴴ * (β * γ μ) * U = β * γ μ)
    (hM : Uᴴ * (β * M) * U = β * M) (ψ : m → ℂ) (Dψ : n → m → ℂ) :
    quarkLagrangian g β γ M (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) =
      quarkLagrangian g β γ M ψ Dψ := by
  have hbilin (μ ν : n) :
      star (U *ᵥ ψ) ⬝ᵥ β *ᵥ (γ μ *ᵥ (U *ᵥ Dψ ν)) =
        star ψ ⬝ᵥ β *ᵥ (γ μ *ᵥ Dψ ν) := by
    rw [mulVec_mulVec (U *ᵥ Dψ ν) β (γ μ), mulVec_mulVec (Dψ ν) β (γ μ),
      star_mulVec_dotProduct_mulVec_mulVec, hU μ]
  simp only [quarkLagrangian_def, mulVec_sub, dotProduct_sub, sub_re, diracOpApply_def,
    mulVec_smul, mulVec_sum, dotProduct_smul, dotProduct_sum, hbilin]
  rw [mulVec_mulVec (U *ᵥ ψ) β M, mulVec_mulVec ψ β M,
    star_mulVec_dotProduct_mulVec_mulVec, hM]

/-- The canonical translation current of the classical Dirac–Yang–Mills Lagrangian at a point,
with ordinary quark derivatives `dψ`, colour connection `A`, and its ordinary derivatives `dA`.
The quark covariant derivative and field strength are computed using the generators `T` and
the adjoint action `ω` of the connection. The kinetic bilinear uses the ordinary derivatives. -/
def canonical (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (M : Matrix m m ℂ) (T : ι → Matrix m m ℂ) (ψ : m → ℂ) (dψ : n → m → ℂ)
    (A : n → ι → ℝ) (dA : n → n → ι → ℝ) (ω : n → Matrix ι ι ℝ) : Matrix n n ℝ :=
  quarkKinetic β γ ψ dψ + gluonCanonicalPart g (gluonCurvature A dA ω) dA -
    quarkLagrangian g β γ M ψ (quarkCovariantDeriv T ψ dψ A) • g

lemma canonical_def (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (M : Matrix m m ℂ) (T : ι → Matrix m m ℂ) (ψ : m → ℂ) (dψ : n → m → ℂ)
    (A : n → ι → ℝ) (dA : n → n → ι → ℝ) (ω : n → Matrix ι ι ℝ) :
    canonical g β γ M T ψ dψ A dA ω =
      quarkKinetic β γ ψ dψ + gluonCanonicalPart g (gluonCurvature A dA ω) dA -
        quarkLagrangian g β γ M ψ (quarkCovariantDeriv T ψ dψ A) • g := (rfl)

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
  have h (a : ι) := apply_eq_neg_of_transpose_eq_neg (hF a) κ μ
  simp [gluonSuperpotential_apply, dotProduct, h]

omit [Fintype n] [DecidableEq n] in
/-- The line derivative of a component of the gauge-field superpotential, by the product rule. -/
theorem hasLineDerivAt_gluonSuperpotential_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → ι → Matrix n n ℝ} {A : E → n → ι → ℝ} {x v : E}
    {dF : ι → Matrix n n ℝ} {dA : n → ι → ℝ} {ν κ μ : n}
    (hdF : ∀ a, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF a κ μ) x v)
    (hdA : ∀ a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ν a) x v) :
    HasLineDerivAt ℝ (fun y => gluonSuperpotential (F y) (A y) ν κ μ)
      (gluonSuperpotential dF (A x) ν κ μ + gluonSuperpotential (F x) dA ν κ μ) x v := by
  simp only [HasLineDerivAt] at hdF hdA ⊢
  have h := (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    (hdF a).fun_mul (hdA a)).fun_neg
  simp only [gluonSuperpotential_apply, dotProduct]
  rw [← neg_add, ← Finset.sum_add_distrib]
  simpa only [zero_smul, add_zero] using h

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
  simpa only [Matrix.add_apply] using
    hasLineDerivAt_gluonSuperpotential_apply (fun a => hdF a κ μ) hdA

/-- For a symmetric metric and antisymmetric field strengths, the improved gluon tensor is
`gluonCanonicalPart` with the potential derivatives `∂_ν A_ρ` replaced by `F_{νρ}`. -/
theorem gluonPart_eq_gluonCanonicalPart_self (g : Matrix n n ℝ) (hg : g.IsSymm)
    (F : ι → Matrix n n ℝ) (hF : ∀ a, (F a)ᵀ = -F a) :
    gluonPart g F = gluonCanonicalPart g F (fun ν ρ a => F a ν ρ) := by
  ext μ ν
  have h (a : ι) (κ : n) := apply_eq_neg_of_transpose_eq_neg (hF a) κ μ
  have hs (ρ κ : n) := hg.inv.apply ρ κ
  simp only [gluonPart_apply, maxwellTensor_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, gluonCanonicalPart_apply,
    gluonFieldSq_def, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, h, neg_mul, Finset.sum_neg_distrib,
    neg_neg, hs]
  congr 1
  rw [Matrix.sum_sum_mul_dotProduct (fun _ κ a => F a κ μ) (fun ρ _ a => F a ν ρ) g⁻¹]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun κ _ => ?_
  ring

/-- The gauge-field improvement identity. The covariant divergence of the field strength is
`J`, and `ω` is the action of the colour connection in the adjoint representation. The curvature
formula, antisymmetry of the adjoint action on the connection coefficients, and skew-adjointness
of `ω` turn the difference of the improved and canonical Yang–Mills tensors into the ordinary
divergence of `gluonSuperpotential` plus `Σ_a J^a_μ A^a_ν`. -/
theorem gluonPart_eq_gluonCanonicalPart_add_divergence_add_current
    {g : Matrix n n ℝ} (hg : g.IsSymm)
    {F : (n → ℝ) → ι → Matrix n n ℝ} {A : (n → ℝ) → n → ι → ℝ} {x : n → ℝ}
    {dF : n → ι → Matrix n n ℝ} {dA : n → n → ι → ℝ}
    (hdF : ∀ ρ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1))
    {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ)
    (hbracket : ∀ ν ρ, ω ν *ᵥ A x ρ = -(ω ρ *ᵥ A x ν))
    (hcurv : F x = gluonCurvature (A x) dA ω)
    {DF : n → ι → Matrix n n ℝ} (hDF : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    {J : ι → n → ℝ} (hJ : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = J a) :
    gluonPart g (F x) = gluonCanonicalPart g (F x) dA +
      of (fun μ ν => tensorDivergence g
        (tensorPartialDeriv (fun y => gluonSuperpotential (F y) (A y) ν) x) μ) +
      of (fun μ ν => (fun a => J a μ) ⬝ᵥ A x ν) := by
  have hF : ∀ a, (F x a)ᵀ = -F x a := by
    rw [hcurv]
    exact transpose_gluonCurvature (A x) dA ω hbracket
  rw [gluonPart_eq_gluonCanonicalPart_self g hg (F x) hF]
  ext μ ν
  -- Moving the adjoint connection from one slot of the colour contraction to the other
  -- changes its sign. This is the cancellation of the two connection terms in ∂(F A).
  have hcov (ρ κ : n) : (fun a => DF ρ a κ μ) ⬝ᵥ A x ν =
      (fun a => dF ρ a κ μ) ⬝ᵥ A x ν -
        (fun a => F x a κ μ) ⬝ᵥ (ω ρ *ᵥ A x ν) := by
    have hrot : (fun a => DF ρ a κ μ) =
        (fun a => dF ρ a κ μ) + ω ρ *ᵥ (fun a => F x a κ μ) := by
      rw [← gaugeRotate_apply_apply_eq_mulVec]
      funext a
      simp only [hDF, Pi.add_apply, Matrix.add_apply]
    rw [hrot, add_dotProduct, mulVec_dotProduct_eq_neg_of_transpose_eq_neg (hω ρ), sub_eq_add_neg]
  have hcurv' (ρ : n) : (fun a => F x a ν ρ) = dA ν ρ - dA ρ ν - ω ρ *ᵥ A x ν := by
    funext a
    rw [hcurv, gluonCurvature_apply]
    simp only [Pi.sub_apply]
  have hcurrent : (fun a => J a μ) ⬝ᵥ A x ν =
      ∑ ρ, ∑ κ, g⁻¹ ρ κ * ((fun a => DF ρ a κ μ) ⬝ᵥ A x ν) := by
    have hJ' (a : ι) : J a μ = ∑ ρ, ∑ κ, g⁻¹ ρ κ * DF ρ a κ μ := by
      rw [← hJ a, tensorDivergence_apply]
      simp only [Matrix.mul_apply]
    simpa only [dotProduct, hJ', Finset.sum_mul] using
      (Matrix.sum_sum_mul_dotProduct (fun ρ κ a => DF ρ a κ μ) (fun _ _ => A x ν) g⁻¹).symm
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

/-- At a spacetime point `x`, on the Dirac and Yang–Mills equations, the sum of the kinetic
quark tensor and the symmetric gluon tensor equals the canonical QCD tensor plus the ordinary
divergence of the explicit gauge-field superpotential. The colour-current terms cancel.
The fermionic spin-current improvement then symmetrizes the kinetic quark term. -/
theorem quarkKinetic_add_gluonPart_eq_canonical_add_divergence {g : Matrix n n ℝ} (hg : g.IsSymm)
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (hγ : ∀ μ, (β * γ μ).IsHermitian)
    (M : Matrix m m ℂ) (T : ι → Matrix m m ℂ) (ψ : m → ℂ) (dψ : n → m → ℂ)
    {F : (n → ℝ) → ι → Matrix n n ℝ} {A : (n → ℝ) → n → ι → ℝ} {x : n → ℝ}
    {dF : n → ι → Matrix n n ℝ} {dA : n → n → ι → ℝ}
    (hdF : ∀ ρ a κ μ, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF ρ a κ μ) x (Pi.single ρ 1))
    (hdA : ∀ ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1))
    {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ)
    (hbracket : ∀ ν ρ, ω ν *ᵥ A x ρ = -(ω ρ *ᵥ A x ν))
    (hcurv : F x = gluonCurvature (A x) dA ω)
    {DF : n → ι → Matrix n n ℝ} (hDF : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    (hdirac : diracOpApply g γ (quarkCovariantDeriv T ψ dψ (A x)) = M *ᵥ ψ)
    (hYM : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = quarkColorCurrent β γ T ψ a) :
    quarkKinetic β γ ψ (quarkCovariantDeriv T ψ dψ (A x)) + gluonPart g (F x) =
      canonical g β γ M T ψ dψ (A x) dA ω +
      of (fun μ ν => tensorDivergence g
        (tensorPartialDeriv (fun y => gluonSuperpotential (F y) (A y) ν) x) μ) := by
  rw [canonical_def, ← hcurv, quarkLagrangian_eq_zero_of_diracEq g β γ M ψ _ hdirac, zero_smul,
    sub_zero, quarkKinetic_quarkCovariantDeriv β γ hγ T ψ (A x) dψ,
    gluonPart_eq_gluonCanonicalPart_add_divergence_add_current hg hdF hdA hω hbracket hcurv hDF hYM]
  abel

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

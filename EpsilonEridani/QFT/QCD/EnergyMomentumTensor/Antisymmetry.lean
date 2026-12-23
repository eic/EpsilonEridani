/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Belinfante
import EpsilonEridani.Relativity.MinkowskiMatrixExtensions

/-!
# The canonical QCD spin current and the antisymmetric translation current

The spin current of the canonical Dirac–Yang–Mills tensor is the sum of the Dirac spin
current and the gauge-field spin current. With lowered indices it is
`S_{κμν} = S^q_{κμν} - Σ_a (F^a_{κμ} A^a_ν - F^a_{κν} A^a_μ)`.
It is antisymmetric in its last two indices. The Belinfante identity and symmetry of the
improved tensor give `∂^κ S_{κμν} = T_can,{νμ} - T_can,{μν}` on the field equations.

A constant electric field in a single colour direction, with an affine potential, exhibits a
nonzero antisymmetric component even on shell.

## References

* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
* F. J. Belinfante, *Physica* **7** (1940) 449.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex

variable {n m ι : Type*} [Fintype m] [Fintype ι]

/-- The canonical spin current with lowered indices, including the gauge-field contribution.
For each first index `κ`, the matrix is indexed by the two Lorentz-generator indices `μ, ν`. -/
def canonicalSpinCurrent (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) : n → Matrix n n ℝ :=
  fun κ => of fun μ ν => quarkSpinCurrent β γ ψ κ μ ν +
    gluonSuperpotential F A ν κ μ - gluonSuperpotential F A μ κ ν

/-- The Dirac bilinear plus the antisymmetrized gauge-field spin current. -/
@[simp]
lemma canonicalSpinCurrent_apply (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (κ μ ν : n) :
    canonicalSpinCurrent β γ ψ F A κ μ ν = quarkSpinCurrent β γ ψ κ μ ν -
      ((fun a => F a κ μ) ⬝ᵥ A ν) + ((fun a => F a κ ν) ⬝ᵥ A μ) := by
  simp only [canonicalSpinCurrent, of_apply, gluonSuperpotential_apply]
  ring

/-- The spin current is the difference of the two last-index permutations of the
Belinfante superpotential. -/
lemma canonicalSpinCurrent_apply_eq_belinfanteSuperpotential_sub
    (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (κ μ ν : n) :
    canonicalSpinCurrent β γ ψ F A κ μ ν =
      belinfanteSuperpotential β γ ψ F A ν κ μ -
        belinfanteSuperpotential β γ ψ F A μ κ ν := by
  simp only [canonicalSpinCurrent, of_apply, belinfanteSuperpotential_apply,
    quarkSpinCurrent_swap_last (β := β) (γ := γ) ψ κ μ ν]
  ring

/-- The line derivative of the canonical spin current, with the gauge-field product rule and
the Dirac bilinear written as the antisymmetrized Belinfante superpotential derivative. -/
theorem hasLineDerivAt_canonicalSpinCurrent_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ} {ψ : E → m → ℂ}
    {F : E → ι → Matrix n n ℝ} {A : E → n → ι → ℝ} {x v : E}
    {dψ : m → ℂ} {dF : ι → Matrix n n ℝ} {dA : n → ι → ℝ} {κ μ ν : n}
    (hψ : ∀ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ i) x v)
    (hβ : β.IsHermitian) (hβγκ : (β * γ κ).IsHermitian)
    (hβγμ : (β * γ μ).IsHermitian) (hβγν : (β * γ ν).IsHermitian)
    (hdFμ : ∀ a, HasLineDerivAt ℝ (fun y => F y a κ μ) (dF a κ μ) x v)
    (hdFν : ∀ a, HasLineDerivAt ℝ (fun y => F y a κ ν) (dF a κ ν) x v)
    (hdAμ : ∀ a, HasLineDerivAt ℝ (fun y => A y μ a) (dA μ a) x v)
    (hdAν : ∀ a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ν a) x v) :
    HasLineDerivAt ℝ (fun y => canonicalSpinCurrent β γ (ψ y) (F y) (A y) κ μ ν)
      ((gluonSuperpotential dF (A x) ν κ μ + gluonSuperpotential (F x) dA ν κ μ +
        (I * (star (ψ x) ⬝ᵥ (β * (γ κ * (γ μ * γ ν - γ ν * γ μ) +
          (γ μ * γ ν - γ ν * γ μ) * γ κ)) *ᵥ dψ)).re / 4 / 2) -
        (gluonSuperpotential dF (A x) μ κ ν + gluonSuperpotential (F x) dA μ κ ν +
        (I * (star (ψ x) ⬝ᵥ (β * (γ κ * (γ ν * γ μ - γ μ * γ ν) +
          (γ ν * γ μ - γ μ * γ ν) * γ κ)) *ᵥ dψ)).re / 4 / 2)) x v := by
  have h₁ := hasLineDerivAt_belinfanteSuperpotential_apply hψ hβ hβγκ hβγμ hβγν hdFμ hdAν
  have h₂ := hasLineDerivAt_belinfanteSuperpotential_apply hψ hβ hβγκ hβγν hβγμ hdFν hdAμ
  simp only [HasLineDerivAt] at h₁ h₂ ⊢
  simpa only [canonicalSpinCurrent_apply_eq_belinfanteSuperpotential_sub] using h₁.fun_sub h₂

/-- The canonical spin current is antisymmetric in the Lorentz-generator indices. -/
@[simp]
theorem transpose_canonicalSpinCurrent (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (ψ : m → ℂ) (F : ι → Matrix n n ℝ) (A : n → ι → ℝ) (κ : n) :
    (canonicalSpinCurrent β γ ψ F A κ)ᵀ = -canonicalSpinCurrent β γ ψ F A κ := by
  ext μ ν
  simp only [transpose_apply, Matrix.neg_apply,
    canonicalSpinCurrent_apply_eq_belinfanteSuperpotential_sub]
  ring

variable [Fintype n] [DecidableEq n]

/-- On the Dirac and Yang–Mills equations, the divergence of the full canonical spin current
is the antisymmetric difference of the canonical translation current. The two sides use the
same colour connection and all indices are lowered. -/
theorem tensorDivergence_tensorPartialDeriv_canonicalSpinCurrent [DecidableEq m]
    {g : Matrix n n ℝ}
    (hg : g.IsSymm) (hdet : IsUnit g.det) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (hβ : β.IsHermitian) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    (M : Matrix m m ℂ) (hM : (β * M).IsHermitian)
    (hMγ : ∀ μ ν, Commute M (γ μ * γ ν - γ ν * γ μ))
    (T : ι → Matrix m m ℂ) (hTβ : ∀ a, (β * T a)ᴴ = -(β * T a))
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
    (hYM : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = quarkColorCurrent β γ T (ψ x) a)
    (μ ν : n) :
    tensorDivergence g
      (tensorPartialDeriv (fun y => of fun κ σ => canonicalSpinCurrent β γ (ψ y) (F y) (A y)
        κ μ σ) x) ν =
      canonical g β γ M T (ψ x) dψ (A x) dA ω ν μ -
        canonical g β γ M T (ψ x) dψ (A x) dA ω μ ν := by
  have h := total_eq_canonical_add_divergence hg hdet β γ hβ hβγ hcliff M hM hMγ T hTβ hTγ
    hψ hdF hdA hω hbracket hcurv hDF hdirac hYM
  have hμν := congr_fun₂ h μ ν
  have hνμ := congr_fun₂ h ν μ
  simp only [Matrix.add_apply, of_apply] at hμν hνμ
  have hs := (isSymm_total (β := β) (γ := γ) hg (ψ x)
    (quarkCovariantDeriv T (ψ x) dψ (A x)) (F x)).apply μ ν
  -- Identify the divergence with the difference of the two superpotential divergences.
  have hd (ρ κ : n) :
      lineDeriv ℝ (fun y => canonicalSpinCurrent β γ (ψ y) (F y) (A y) κ μ ν) x (Pi.single ρ 1) =
        lineDeriv ℝ (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν κ μ) x
          (Pi.single ρ 1) -
        lineDeriv ℝ (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) μ κ ν) x
          (Pi.single ρ 1) := by
    rw [(hasLineDerivAt_canonicalSpinCurrent_apply (hψ ρ) hβ
      (hβγ κ) (hβγ μ) (hβγ ν) (fun a => hdF ρ a κ μ) (fun a => hdF ρ a κ ν)
      (hdA ρ μ) (hdA ρ ν)).lineDeriv,
      (hasLineDerivAt_belinfanteSuperpotential_apply (hψ ρ) hβ
        (hβγ κ) (hβγ μ) (hβγ ν) (fun a => hdF ρ a κ μ) (hdA ρ ν)).lineDeriv,
      (hasLineDerivAt_belinfanteSuperpotential_apply (hψ ρ) hβ
        (hβγ κ) (hβγ ν) (hβγ μ) (fun a => hdF ρ a κ ν) (hdA ρ μ)).lineDeriv]
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply, of_apply, hd,
    mul_sub, Finset.sum_sub_distrib] at ⊢
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply] at hμν hνμ
  linarith

namespace AffineElectricField

/-- The spacetime profile with only its first spatial component nonzero, equal to `x⁰ + x¹`. -/
private def profile (x : (Fin 1 ⊕ Fin 3) → ℝ) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if ν = Sum.inr 0 then x (Sum.inl 0) + x (Sum.inr 0) else 0

/-- The constant partial derivatives of the affine profile. -/
private def profileDeriv (ρ ν : Fin 1 ⊕ Fin 3) : ℝ := profile (Pi.single ρ 1) ν

/-- An affine gauge potential in the fixed colour direction `c`. -/
private def potential (c : ι → ℝ) (x : (Fin 1 ⊕ Fin 3) → ℝ) (ν : Fin 1 ⊕ Fin 3) : ι → ℝ :=
  profile x ν • c

/-- The constant partial derivatives of the affine gauge potential. -/
private def potentialDeriv (c : ι → ℝ) (ρ ν : Fin 1 ⊕ Fin 3) : ι → ℝ := profileDeriv ρ ν • c

/-- The adjoint action of the connection, with the same spacetime profile as the potential
and generator `Ω`. -/
private def adjointAction (Ω : Matrix ι ι ℝ) (x : (Fin 1 ⊕ Fin 3) → ℝ) (ρ : Fin 1 ⊕ Fin 3) :
    Matrix ι ι ℝ := profile x ρ • Ω

/-- The constant electric field strength in the colour direction `c`. -/
private def curvature (c : ι → ℝ) (a : ι) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  of fun μ ν => (profileDeriv μ ν - profileDeriv ν μ) * c a

omit [Fintype ι] in
/-- The affine potential has the stated constant coordinate derivatives. -/
private theorem hasLineDerivAt_potential_apply (c : ι → ℝ) (x : (Fin 1 ⊕ Fin 3) → ℝ)
    (ρ ν : Fin 1 ⊕ Fin 3) (a : ι) :
    HasLineDerivAt ℝ (fun y => potential c y ν a) (potentialDeriv c ρ ν a) x (Pi.single ρ 1) := by
  by_cases h : ν = Sum.inr 0
  · simp only [potential, potentialDeriv, profileDeriv, profile, h, ite_true, HasLineDerivAt,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ht := ((hasDerivAt_id (0 : ℝ)).mul_const
      ((Pi.single ρ 1 : (Fin 1 ⊕ Fin 3) → ℝ) (Sum.inl 0))).const_add (x (Sum.inl 0))
    have hs := ((hasDerivAt_id (0 : ℝ)).mul_const
      ((Pi.single ρ 1 : (Fin 1 ⊕ Fin 3) → ℝ) (Sum.inr 0))).const_add (x (Sum.inr 0))
    simpa only [one_mul, id_eq] using (ht.fun_add hs).mul_const (c a)
  · simp [potential, potentialDeriv, profileDeriv, profile, h, HasLineDerivAt, hasDerivAt_const]

/-- A generator annihilating the colour direction also annihilates each potential component. -/
private theorem adjointAction_mulVec_potential_eq_zero (c : ι → ℝ) (Ω : Matrix ι ι ℝ)
    (hΩc : Ω *ᵥ c = 0) (x : (Fin 1 ⊕ Fin 3) → ℝ) (ρ ν : Fin 1 ⊕ Fin 3) :
    adjointAction Ω x ρ *ᵥ potential c x ν = 0 := by
  simp [adjointAction, potential, smul_mulVec, mulVec_smul, hΩc]

/-- When the adjoint action of the connection annihilates the colour direction, the curvature
contains only the ordinary derivative terms. -/
private theorem gluonCurvature_potential (c : ι → ℝ) (Ω : Matrix ι ι ℝ) (hΩc : Ω *ᵥ c = 0)
    (x : (Fin 1 ⊕ Fin 3) → ℝ) :
    gluonCurvature (potential c x) (potentialDeriv c) (adjointAction Ω x) = curvature c := by
  ext a μ ν
  simp [curvature, potentialDeriv, gluonCurvature_apply,
    adjointAction_mulVec_potential_eq_zero c Ω hΩc, sub_mul]

omit [Fintype ι] in
/-- Each spacetime component of the curvature is a scalar multiple of the colour direction. -/
private lemma curvature_apply_eq_smul (c : ι → ℝ) (μ ν : Fin 1 ⊕ Fin 3) :
    (fun a => curvature c a μ ν) = (profileDeriv μ ν - profileDeriv ν μ) • c := by
  ext a
  simp [curvature, smul_eq_mul]

/-- The induced infinitesimal gauge rotation vanishes when the generator annihilates `c`. -/
private theorem gaugeRotate_adjointAction_curvature_eq_zero (c : ι → ℝ) (Ω : Matrix ι ι ℝ)
    (hΩc : Ω *ᵥ c = 0) (x : (Fin 1 ⊕ Fin 3) → ℝ) (ρ : Fin 1 ⊕ Fin 3) (a : ι) :
    gaugeRotate (adjointAction Ω x ρ) (curvature c) a = 0 := by
  ext μ ν
  have h : adjointAction Ω x ρ *ᵥ (fun b => curvature c b μ ν) = 0 := by
    rw [curvature_apply_eq_smul]
    simp [adjointAction, smul_mulVec, mulVec_smul, hΩc]
  simpa only [gaugeRotate_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, mulVec, dotProduct, Pi.zero_apply] using congrFun h a

/-- The canonical tensor for the affine potential and zero quark field is its gluon part. -/
private lemma canonical_potential_eq_gluonCanonicalPart (β : Matrix m m ℂ)
    (γ : (Fin 1 ⊕ Fin 3) → Matrix m m ℂ) (M : Matrix m m ℂ) (T : ι → Matrix m m ℂ)
    (c : ι → ℝ) (Ω : Matrix ι ι ℝ) (hΩc : Ω *ᵥ c = 0) (x : (Fin 1 ⊕ Fin 3) → ℝ) :
    canonical minkowskiMatrix β γ M T 0 0 (potential c x) (potentialDeriv c) (adjointAction Ω x) =
      gluonCanonicalPart minkowskiMatrix (curvature c) (potentialDeriv c) := by
  ext μ ν
  simp [canonical_def, quarkKinetic_apply, quarkLagrangian_def, gluonCurvature_potential c Ω hΩc]

/-- Contraction of the affine curvature with the potential derivative in a unit colour direction. -/
private lemma curvature_dotProduct_potentialDeriv (c : ι → ℝ) (hc : c ⬝ᵥ c = 1)
    (ρ κ μ ν : Fin 1 ⊕ Fin 3) :
    (fun a => curvature c a κ μ) ⬝ᵥ potentialDeriv c ν ρ =
      (profileDeriv κ μ - profileDeriv μ κ) * profileDeriv ν ρ := by
  rw [curvature_apply_eq_smul]
  simp [potentialDeriv, smul_dotProduct, dotProduct_smul, hc, mul_comm]

/-- The time-space component of the canonical gluon tensor for the affine field is one. -/
private lemma gluonCanonicalPart_inl_zero_inr_zero_eq_one (c : ι → ℝ) (hc : c ⬝ᵥ c = 1) :
    gluonCanonicalPart minkowskiMatrix (curvature c) (potentialDeriv c)
      (Sum.inl 0) (Sum.inr 0) = 1 := by
  rw [gluonCanonicalPart_apply, minkowskiMatrix.inv_eq_self]
  simp [curvature_dotProduct_potentialDeriv c hc, profileDeriv, profile,
    minkowskiMatrix.as_diagonal]

/-- The space-time component of the canonical gluon tensor for the affine field is zero. -/
private lemma gluonCanonicalPart_inr_zero_inl_zero_eq_zero (c : ι → ℝ) (hc : c ⬝ᵥ c = 1) :
    gluonCanonicalPart minkowskiMatrix (curvature c) (potentialDeriv c)
      (Sum.inr 0) (Sum.inl 0) = 0 := by
  rw [gluonCanonicalPart_apply, minkowskiMatrix.inv_eq_self]
  simp [curvature_dotProduct_potentialDeriv c hc, profileDeriv, profile,
    minkowskiMatrix.as_diagonal, Pi.single_apply, eq_comm]

end AffineElectricField

open AffineElectricField in
/-- The canonical translation current can be nonsymmetric even on shell. For any unit colour
direction `c` and skew-symmetric `Ω` with `Ω *ᵥ c = 0`, there exist a gauge potential
with constant coordinate derivatives, its constant curvature, and an adjoint action of the
connection `ω_ρ = (A_ρ ⬝ᵥ c) • Ω`. The quark field vanishes, both field equations hold,
and the canonical tensor is nonsymmetric at every point. -/
theorem exists_canonical_not_isSymm (β : Matrix m m ℂ)
    (γ : (Fin 1 ⊕ Fin 3) → Matrix m m ℂ) (M : Matrix m m ℂ) (T : ι → Matrix m m ℂ)
    (c : ι → ℝ) (hc : c ⬝ᵥ c = 1) (Ω : Matrix ι ι ℝ) (hΩ : Ωᵀ = -Ω)
    (hΩc : Ω *ᵥ c = 0) :
    ∃ (A : ((Fin 1 ⊕ Fin 3) → ℝ) → (Fin 1 ⊕ Fin 3) → ι → ℝ)
      (dA : (Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ι → ℝ)
      (F : ι → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ)
      (ω : ((Fin 1 ⊕ Fin 3) → ℝ) → (Fin 1 ⊕ Fin 3) → Matrix ι ι ℝ),
      (∀ x ρ ν a, HasLineDerivAt ℝ (fun y => A y ν a) (dA ρ ν a) x (Pi.single ρ 1)) ∧
      (∀ x ρ, ω x ρ = (A x ρ ⬝ᵥ c) • Ω) ∧
      (∀ x ρ, (ω x ρ)ᵀ = -ω x ρ) ∧
      (∀ x ν ρ, ω x ν *ᵥ A x ρ = -(ω x ρ *ᵥ A x ν)) ∧
      (∀ x, gluonCurvature (A x) dA (ω x) = F) ∧
      (∀ x, diracOpApply minkowskiMatrix γ (quarkCovariantDeriv T 0 0 (A x)) = M *ᵥ 0) ∧
      (∀ x a, tensorDivergence minkowskiMatrix (fun ρ =>
        tensorPartialDeriv (fun _ => F a) x ρ + gaugeRotate (ω x ρ) F a) =
          quarkColorCurrent β γ T 0 a) ∧
      (∀ x, ¬ (canonical minkowskiMatrix β γ M T 0 0 (A x) dA (ω x)).IsSymm) := by
  refine ⟨potential c, potentialDeriv c, curvature c, adjointAction Ω,
    hasLineDerivAt_potential_apply c, ?_, ?_, ?_, gluonCurvature_potential c Ω hΩc, ?_, ?_, ?_⟩
  · intro x ρ
    simp [potential, adjointAction, smul_dotProduct, hc]
  · intro x ρ
    simp [adjointAction, transpose_smul, hΩ]
  · intro x ν ρ
    simp only [adjointAction_mulVec_potential_eq_zero c Ω hΩc, neg_zero]
  · intro x
    simp [diracOpApply_def, quarkCovariantDeriv_apply]
  · intro x a
    ext ν
    simp only [tensorPartialDeriv_const, Pi.zero_apply,
      gaugeRotate_adjointAction_curvature_eq_zero c Ω hΩc, add_zero]
    simp [quarkColorCurrent_apply]
  · intro x h
    have he := h.apply (Sum.inl 0) (Sum.inr 0)
    rw [canonical_potential_eq_gluonCanonicalPart β γ M T c Ω hΩc x,
      gluonCanonicalPart_inl_zero_inr_zero_eq_one c hc,
      gluonCanonicalPart_inr_zero_inl_zero_eq_zero c hc] at he
    norm_num at he

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

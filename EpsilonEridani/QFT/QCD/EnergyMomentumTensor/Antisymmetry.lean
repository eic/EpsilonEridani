/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Belinfante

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
      (tensorPartialDeriv (fun y => of fun κ ν => canonicalSpinCurrent β γ (ψ y) (F y) (A y)
        κ μ ν) x) ν =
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
      lineDeriv ℝ (fun y => canonicalSpinCurrent β γ (ψ y) (F y) (A y) κ μ ν)
          x (Pi.single ρ 1) =
        lineDeriv ℝ (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν κ μ)
          x (Pi.single ρ 1) -
        lineDeriv ℝ (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) μ κ ν)
          x (Pi.single ρ 1) := by
    have h₁ := hasLineDerivAt_belinfanteSuperpotential_apply (hψ ρ) hβ (hβγ κ) (hβγ μ)
      (hβγ ν) (fun a => hdF ρ a κ μ) (hdA ρ ν)
    have h₂ := hasLineDerivAt_belinfanteSuperpotential_apply (hψ ρ) hβ (hβγ κ) (hβγ ν)
      (hβγ μ) (fun a => hdF ρ a κ ν) (hdA ρ μ)
    simp only [canonicalSpinCurrent_apply_eq_belinfanteSuperpotential_sub,
      h₁.lineDeriv, h₂.lineDeriv]
    simp only [HasLineDerivAt] at h₁ h₂
    simpa only [lineDeriv] using (h₁.fun_sub h₂).deriv
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply, of_apply, hd,
    mul_sub, Finset.sum_sub_distrib] at ⊢
  simp only [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply] at hμν hνμ
  linarith

/-- The canonical translation current can be nonsymmetric even on shell. Choose a unit
colour direction `c` whose adjoint action is `Ω`. The Lie bracket with itself vanishes, so
`Ω *ᵥ c = 0`. The potential `A₁ = (x⁰ + x¹)c` produces a constant electric field in this
direction. The quark field vanishes, and both field equations hold at every point. -/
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
  -- Construct the affine potential and its constant derivative in the colour direction c.
  let t : Fin 1 ⊕ Fin 3 := Sum.inl 0
  let s : Fin 1 ⊕ Fin 3 := Sum.inr 0
  let u (x : (Fin 1 ⊕ Fin 3) → ℝ) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
    if ν = s then x t + x s else 0
  let du (ρ ν : Fin 1 ⊕ Fin 3) : ℝ :=
    if ν = s then
      (Pi.single ρ 1 : (Fin 1 ⊕ Fin 3) → ℝ) t + (Pi.single ρ 1 : (Fin 1 ⊕ Fin 3) → ℝ) s
    else 0
  let A (x : (Fin 1 ⊕ Fin 3) → ℝ) (ν : Fin 1 ⊕ Fin 3) := u x ν • c
  let dA (ρ ν : Fin 1 ⊕ Fin 3) := du ρ ν • c
  let ω (x : (Fin 1 ⊕ Fin 3) → ℝ) (ρ : Fin 1 ⊕ Fin 3) := u x ρ • Ω
  let F (a : ι) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    of fun ν ρ => (du ν ρ - du ρ ν) * c a
  -- All connection terms vanish on this field because the adjoint action kills c.
  have hωA (x : (Fin 1 ⊕ Fin 3) → ℝ) (ρ ν : Fin 1 ⊕ Fin 3) : ω x ρ *ᵥ A x ν = 0 := by
    simp [ω, A, smul_mulVec, mulVec_smul, hΩc]
  have hF (x : (Fin 1 ⊕ Fin 3) → ℝ) : gluonCurvature (A x) dA (ω x) = F := by
    ext a μ ν
    simp [F, dA, gluonCurvature_apply, hωA, sub_mul]
  have hFcomp (μ ν : Fin 1 ⊕ Fin 3) : (fun a => F a μ ν) = (du μ ν - du ν μ) • c := by
    funext a
    simp [F]
  have hrotate (x : (Fin 1 ⊕ Fin 3) → ℝ) (ρ : Fin 1 ⊕ Fin 3) (a : ι) :
      gaugeRotate (ω x ρ) F a = 0 := by
    ext μ ν
    have h : ω x ρ *ᵥ (fun b => F b μ ν) = 0 := by
      rw [hFcomp]
      simp [ω, smul_mulVec, mulVec_smul, hΩc]
    simpa only [gaugeRotate_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, mulVec, dotProduct, Pi.zero_apply] using congrFun h a
  refine ⟨A, dA, F, ω, ?_, ?_, ?_, ?_, hF, ?_, ?_, ?_⟩
  · intro x ρ ν a
    by_cases h : ν = s
    · simp only [A, dA, u, du, h, ite_true, HasLineDerivAt, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have ht := ((hasDerivAt_id (0 : ℝ)).mul_const
        ((Pi.single ρ 1 : (Fin 1 ⊕ Fin 3) → ℝ) t)).const_add (x t)
      have hs := ((hasDerivAt_id (0 : ℝ)).mul_const
        ((Pi.single ρ 1 : (Fin 1 ⊕ Fin 3) → ℝ) s)).const_add (x s)
      simpa only [one_mul, id_eq] using (ht.fun_add hs).mul_const (c a)
    · simp [A, dA, u, du, h, HasLineDerivAt, hasDerivAt_const]
  · intro x ρ
    simp [A, ω, smul_dotProduct, hc]
  · intro x ρ
    simp [ω, transpose_smul, hΩ]
  · intro x ν ρ
    simp only [hωA, neg_zero]
  · intro x
    simp [diracOpApply_def, quarkCovariantDeriv_apply]
  · intro x a
    ext ν
    simp only [hrotate, add_zero]
    simp [tensorDivergence_apply, Matrix.mul_apply, tensorPartialDeriv_apply, lineDeriv,
      quarkColorCurrent_apply]
  · intro x h
    have hst := h.apply t s
    have hg : (@minkowskiMatrix 3)⁻¹ = minkowskiMatrix := inv_eq_left_inv minkowskiMatrix.sq
    have hdot (ρ κ μ ν : Fin 1 ⊕ Fin 3) :
        (fun a => F a κ μ) ⬝ᵥ dA ν ρ = (du κ μ - du μ κ) * du ν ρ := by
      rw [hFcomp]
      simp [dA, smul_dotProduct, dotProduct_smul, hc, mul_comm]
    -- With this potential the two off-diagonal canonical components are zero and one.
    simp only [canonical_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      quarkKinetic_apply, star_zero, Pi.zero_apply, mulVec_zero, dotProduct_zero, sub_zero,
      mul_zero, Complex.zero_re, zero_div, zero_add, quarkLagrangian_def, zero_dotProduct,
      smul_eq_mul, hF, gluonCanonicalPart_apply, hg, hdot] at hst
    simp [t, s, du, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply,
      minkowskiMatrix.as_diagonal] at hst

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

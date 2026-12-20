/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Belinfante
public import EpsilonEridani.Mathematics.Calculus.Tensor.Superpotential

/-!
# Conservation of the canonical QCD energy-momentum tensor

The divergence of the canonical tensor equals the divergence of the Belinfante tensor on
solutions, since the improvement is a divergence of an antisymmetric superpotential. Thus
the Dirac and Yang–Mills equations, including the differential identities for their
covariant derivatives, imply conservation of the canonical Noether tensor.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex Filter
open scoped Topology

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]

/-- The canonical Noether energy-momentum tensor of QCD is conserved on the Dirac and Yang–Mills
equations. At the point of differentiation, the covariant derivatives obey the differentiated
Dirac equation, the Ricci identity and the Bianchi identity. The first-order equations and
curvature identities hold on a neighbourhood of the point, and the Belinfante superpotential is
twice continuously differentiable there.

The quark covariant derivative uses the same connection as the canonical tensor, and the
curvature is built from its ordinary derivatives and adjoint action. Conservation follows from
the conservation of the total tensor and the vanishing double divergence of the superpotential. -/
theorem tensorDivergence_tensorPartialDeriv_canonical_eq_zero
    {g : Matrix n n ℝ} (hg : g.IsSymm) (hdet : IsUnit g.det)
    {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ}
    (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    {T : ι → Matrix m m ℂ} (hT : ∀ a, (T a)ᴴ = -T a)
    (hTβ : ∀ a, Commute (T a) β) (hTγ : ∀ a μ, Commute (T a) (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {A : (n → ℝ) → n → ι → ℝ}
    {F : (n → ℝ) → ι → Matrix n n ℝ} {x : n → ℝ}
    {s : Set (n → ℝ)} (hs : s ∈ 𝓝 x)
    {dψ : (n → ℝ) → n → m → ℂ} {dA : (n → ℝ) → n → n → ι → ℝ}
    {dF DF : (n → ℝ) → n → ι → Matrix n n ℝ}
    {ω : (n → ℝ) → n → Matrix ι ι ℝ}
    (hψ : ∀ y ∈ s, ∀ ρ i, HasLineDerivAt ℝ (fun z => ψ z i) (dψ y ρ i) y (Pi.single ρ 1))
    (hdA : ∀ y ∈ s, ∀ ρ ν a,
      HasLineDerivAt ℝ (fun z => A z ν a) (dA y ρ ν a) y (Pi.single ρ 1))
    (hdF : ∀ y ∈ s, ∀ ρ a κ μ,
      HasLineDerivAt ℝ (fun z => F z a κ μ) (dF y ρ a κ μ) y (Pi.single ρ 1))
    (hω : ∀ y ∈ s, ∀ ρ, (ω y ρ)ᵀ = -ω y ρ)
    (hbracket : ∀ y ∈ s, ∀ ν ρ, ω y ν *ᵥ A y ρ = -(ω y ρ *ᵥ A y ν))
    (hcurv : ∀ y ∈ s, F y = gluonCurvature (A y) (dA y) (ω y))
    (hDF : ∀ y ∈ s, ∀ ρ, DF y ρ = dF y ρ + gaugeRotate (ω y ρ) (F y))
    (hdirac : ∀ y ∈ s, diracOpApply g γ (quarkCovariantDeriv T (ψ y) (dψ y) (A y)) = M *ᵥ ψ y)
    (hYM : ∀ y ∈ s, ∀ a, tensorDivergence g (fun ρ => DF y ρ a) =
      quarkColorCurrent β γ T (ψ y) a)
    {dDψ DDψ : n → n → m → ℂ}
    (hdDψ : ∀ ρ ν i, HasLineDerivAt ℝ
      (fun y => quarkCovariantDeriv T (ψ y) (dψ y) (A y) ν i) (dDψ ρ ν i) x (Pi.single ρ 1))
    (hDD : ∀ ρ ν, DDψ ρ ν = dDψ ρ ν + (∑ a, (A x ρ a : ℂ) • T a) *ᵥ
      quarkCovariantDeriv T (ψ x) (dψ x) (A x) ν)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) =
      M *ᵥ quarkCovariantDeriv T (ψ x) (dψ x) (A x) ρ)
    (hbianchi : ∀ a ρ μ ν, DF x ρ a μ ν + DF x μ a ν ρ + DF x ν a ρ μ = 0)
    (hRicci : ∀ ρ μ, DDψ ρ μ - DDψ μ ρ = (∑ a, (F x a ρ μ : ℂ) • T a) *ᵥ ψ x)
    (hSmooth : ∀ ν κ μ, ContDiffAt ℝ 2
      (fun y => belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν κ μ) x) :
    tensorDivergence g (tensorPartialDeriv
      (fun y => canonical g β γ M T (ψ y) (dψ y) (A y) (dA y) (ω y)) x) = 0 := by
  let Dψ y := quarkCovariantDeriv T (ψ y) (dψ y) (A y)
  let X y := total g β γ (ψ y) (Dψ y) (F y)
  let B ν y := belinfanteSuperpotential β γ (ψ y) (F y) (A y) ν
  let C ρ : Matrix m m ℂ := ∑ a, (A x ρ a : ℂ) • T a
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hF (y : n → ℝ) (hy : y ∈ s) (a : ι) : (F y a)ᵀ = -F y a := by
    rw [hcurv y hy]
    exact transpose_gluonCurvature (A y) (dA y) (ω y) (hbracket y hy) a
  -- The quark connection is anti-Hermitian and commutes with the Dirac bilinear matrices.
  have hTβ' (a : ι) : (β * T a)ᴴ = -(β * T a) := by
    rw [conjTranspose_mul, hβ.eq, hT, neg_mul, (hTβ a).eq]
  have hC (ρ : n) : (C ρ)ᴴ = -C ρ := by
    simp [C, conjTranspose_sum, conjTranspose_smul, hT, ← Finset.sum_neg_distrib]
  have hCβγ (ρ μ : n) : Commute (C ρ) (β * γ μ) :=
    Commute.sum_left _ _ _ fun a _ => ((hTβ a).mul_right (hTγ a μ)).smul_left _
  have hCA (ρ μ : n) : (C ρ)ᴴ * (β * γ μ) = -(β * γ μ * C ρ) := by
    rw [hC, neg_mul, (hCβγ ρ μ).eq]
  have htotal : tensorDivergence g (tensorPartialDeriv X x) = 0 := by
    -- Extend the curvature by zero to apply total-tensor conservation. Its partial derivatives
    -- and all pointwise data at x agree with those of the original field.
    let F' := s.indicator F
    have hFeq : F' =ᶠ[𝓝 x] F := by
      filter_upwards [hs] with y hy
      exact Set.indicator_of_mem hy F
    have hF' (y : n → ℝ) (a : ι) : (F' y a)ᵀ = -F' y a := by
      by_cases hy : y ∈ s
      · simpa only [F', Set.indicator_of_mem hy] using hF y hy a
      · simp [F', Set.indicator_of_notMem hy]
    have hdF' (ρ : n) (a : ι) (i j : n) :
        HasLineDerivAt ℝ (fun y => F' y a i j) (dF x ρ a i j) x (Pi.single ρ 1) :=
      (hdF x hx ρ a i j).congr_of_eventuallyEq (hFeq.fun_comp fun f => f a i j)
    have hpartial : tensorPartialDeriv X x =
        tensorPartialDeriv (fun y => total g β γ (ψ y) (Dψ y) (F' y)) x := by
      ext ρ μ ν
      simp only [tensorPartialDeriv_apply]
      apply EventuallyEq.lineDeriv_eq
      filter_upwards [hFeq] with y hy
      simp only [X, hy]
    rw [hpartial]
    exact tensorDivergence_tensorPartialDeriv_total_eq_zero hg hdet hβ hββ hβγ hcliff hM hMγ
      hT hTβ hTγ (hψ x hx) hdDψ hCA
      (fun ρ => quarkCovariantDeriv_apply T (ψ x) (dψ x) (A x) ρ)
      hDD (hdirac x hx) hdirac' hF' hdF' (hω x hx)
      (by simpa only [hFeq.eq_of_nhds] using hDF x hx) hbianchi
      (by simpa only [hFeq.eq_of_nhds] using hRicci) (hYM x hx)
  have hB : ∀ᶠ y in 𝓝 x, ∀ ν, (B ν y)ᵀ = -B ν y := by
    filter_upwards [hs] with y hy ν
    apply transpose_belinfanteSuperpotential β γ (ψ y) (F y) (A y) (hF y hy)
    intro κ μ
    rw [hcliff]
    exact (Commute.one_left _).smul_left _
  have hX (ρ μ ν : n) : LineDifferentiableAt ℝ (fun y => X y μ ν) x (Pi.single ρ 1) := by
    have hq := hasLineDerivAt_quarkPart_apply (β := β) (γ := γ) (hψ x hx ρ) (hdDψ ρ) μ ν
    have hg' := hasLineDerivAt_gluonPart_apply g (hdF x hx ρ) μ ν
    have h : HasLineDerivAt ℝ (fun y => X y μ ν)
        (quarkPart β γ (dψ x ρ) (Dψ x) μ ν + quarkPart β γ (ψ x) (dDψ ρ) μ ν +
          gluonPartDeriv g (F x) (dF x ρ) μ ν) x (Pi.single ρ 1) := by
      simpa only [HasLineDerivAt, X, Dψ, total_def, Matrix.add_apply] using hq.fun_add hg'
    exact h.lineDifferentiableAt
  have himp : ∀ᶠ y in 𝓝 x, X y = canonical g β γ M T (ψ y) (dψ y) (A y) (dA y) (ω y) +
      of (fun μ ν => tensorDivergence g (tensorPartialDeriv (B ν) y) μ) := by
    filter_upwards [hs] with y hy
    exact total_eq_canonical_add_divergence hg hdet β γ hβ hβγ hcliff M hM
      (fun μ ν => ((hMγ μ).mul_right (hMγ ν)).sub_right ((hMγ ν).mul_right (hMγ μ)))
      T hTβ' hTγ (hψ y hy) (hdF y hy) (hdA y hy) (hω y hy) (hbracket y hy) (hcurv y hy)
      (hDF y hy) (hdirac y hy) (hYM y hy)
  rw [← tensorDivergence_tensorPartialDeriv_eq_of_add_superpotential_divergence
    g hB hSmooth hX himp]
  exact htotal

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

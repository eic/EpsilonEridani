/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
public import EpsilonEridani.QFT.Factorization.Convolution.Functional

/-!
# Regge factorisation of diffractive parton distributions

Diffractive parton distributions `D_a(β, μ², ξ, t)` depend on the parton's fraction `β` of the
exchanged momentum and the factorisation scale `μ²`, and on the momentum fraction `ξ` lost by the
target and the momentum transfer `t`. They are Regge-factorised when the two pairs of variables
separate, `D_a(β, μ², ξ, t) = f(ξ, t) d_a(β, μ²)`, with one flux `f` for all partons.

This is a hypothesis on the distributions. It is not a consequence of collinear factorisation, and
it is known to fail at large `ξ`, where a second exchange contributes. `IsReggeFactorized` is
therefore a proposition that the results using it take as an argument, and it names the region of
`(ξ, t)` in which the product form is assumed.

* `ReggeFactorizedForm` is the data of a flux and a family of distributions in `(β, μ²)`, and
  `IsReggeFactorized S D F` says that the distributions `D` are the product given by `F` for
  `(ξ, t)` in the region `S`.
* `IsReggeFactorized.div_eq_div`: where the flux does not vanish, ratios of the distributions at
  one `(ξ, t)` do not depend on `(ξ, t)`. For two partons this is the ratio `D_a / D_b`, and for one
  parton at two values of `β` it is the shape in `β`.
* `IsReggeFactorized.sum_convolve_eq`: the collinear convolution with homogeneous coefficient
  functionals that do not depend on `(ξ, t)`, summed over partons, is the flux times a function that
  does not depend on `(ξ, t)`.

## References

* G. Ingelman and P. E. Schlein, *Jet structure in high mass diffractive scattering*, Phys. Lett. B
  **152** (1985) 256.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §5–6.
-/

public section

noncomputable section

open Set
open EpsilonEridani.QFT.Factorization (CoefficientFunctional)
open EpsilonEridani.QFT.Factorization.CoefficientFunctional (convolve convolve_congr_of_eqOn
  convolve_smul_right)

namespace EpsilonEridani.Particles.Parton.Diffractive

variable {Flavor : Type}

/-- The data of a Regge-factorised form: a flux in `(ξ, t)` and a family of distributions in
`(β, μ²)`. Both are functions of real variables without support conditions, and `IsReggeFactorized`
uses only their values at `(ξ, t)` in its region and at `0 < β ≤ 1`, `0 < μ²`. -/
@[ext]
structure ReggeFactorizedForm (Flavor : Type) where
  /-- The flux `f(ξ, t)` of the exchange. -/
  flux : ℝ → ℝ → ℝ
  /-- The distributions `d_a(β, μ²)` of partons in the exchange. -/
  distribution : PDF.Pdf Flavor

/-- **Regge factorisation** in a region `S` of `(ξ, t)`. For `(ξ, t) ∈ S`, `0 < β ≤ 1` and `0 < μ²`
the diffractive distributions `D a β μ² ξ t` are the flux of `F` at `(ξ, t)` times its distribution
of the parton `a` at `(β, μ²)`. The whole diffractive region is `S = Ioc 0 1 ×ˢ Iic 0`. -/
def IsReggeFactorized (S : Set (ℝ × ℝ)) (D : Flavor → ℝ → ℝ → ℝ → ℝ → ℝ)
    (F : ReggeFactorizedForm Flavor) : Prop :=
  ∀ a, ∀ β ∈ Ioc (0 : ℝ) 1, ∀ μ2 : ℝ, 0 < μ2 → ∀ ξ t : ℝ, (ξ, t) ∈ S →
    D a β μ2 ξ t = F.flux ξ t * F.distribution a β μ2

variable {S S' : Set (ℝ × ℝ)} {D : Flavor → ℝ → ℝ → ℝ → ℝ → ℝ} {F : ReggeFactorizedForm Flavor}

theorem isReggeFactorized_iff : IsReggeFactorized S D F ↔
    ∀ a, ∀ β ∈ Ioc (0 : ℝ) 1, ∀ μ2 : ℝ, 0 < μ2 → ∀ ξ t : ℝ, (ξ, t) ∈ S →
      D a β μ2 ξ t = F.flux ξ t * F.distribution a β μ2 :=
  Iff.rfl

namespace IsReggeFactorized

variable {a b : Flavor} {β β' μ2 μ2' ξ ξ' t t' : ℝ}

/-- Regge factorisation in a region implies Regge factorisation in every smaller region. -/
theorem mono (h : IsReggeFactorized S' D F) (hS : S ⊆ S') : IsReggeFactorized S D F :=
  isReggeFactorized_iff.2 fun a β hβ μ2 hμ ξ t hξt =>
    isReggeFactorized_iff.1 h a β hβ μ2 hμ ξ t (hS hξt)

/-- Where the flux does not vanish, a ratio of Regge-factorised distributions at one `(ξ, t)` is the
ratio of the distributions of the exchange. -/
theorem div_eq (h : IsReggeFactorized S D F) (hβ : β ∈ Ioc 0 1) (hβ' : β' ∈ Ioc 0 1) (hμ : 0 < μ2)
    (hμ' : 0 < μ2') (hξt : (ξ, t) ∈ S) (hF : F.flux ξ t ≠ 0) :
    D a β μ2 ξ t / D b β' μ2' ξ t = F.distribution a β μ2 / F.distribution b β' μ2' := by
  rw [isReggeFactorized_iff.1 h a β hβ μ2 hμ ξ t hξt,
    isReggeFactorized_iff.1 h b β' hβ' μ2' hμ' ξ t hξt, mul_div_mul_left _ _ hF]

/-- **Ratios of Regge-factorised distributions do not depend on `(ξ, t)`** in the region, where the
flux does not vanish. With `β = β'` and `μ² = μ²'` this is the ratio of two partons, and with
`a = b` and `μ² = μ²'` it is the shape in `β` at fixed `μ²`. -/
theorem div_eq_div (h : IsReggeFactorized S D F) (hβ : β ∈ Ioc 0 1) (hβ' : β' ∈ Ioc 0 1)
    (hμ : 0 < μ2) (hμ' : 0 < μ2') (hξt : (ξ, t) ∈ S) (hF : F.flux ξ t ≠ 0) (hξt' : (ξ', t') ∈ S)
    (hF' : F.flux ξ' t' ≠ 0) :
    D a β μ2 ξ t / D b β' μ2' ξ t = D a β μ2 ξ' t' / D b β' μ2' ξ' t' :=
  (h.div_eq hβ hβ' hμ hμ' hξt hF).trans (h.div_eq hβ hβ' hμ hμ' hξt' hF').symm

/-- **The collinear convolution of Regge-factorised distributions** with coefficient functionals
`C a` that do not depend on `(ξ, t)` and are homogeneous (`hC`), as regular kernels, plus
distributions and `δ(1 - z)` are, is the flux times the same convolution of the distributions of the
exchange. -/
theorem sum_convolve_eq [Fintype Flavor] (h : IsReggeFactorized S D F)
    {C : Flavor → CoefficientFunctional} (hC : ∀ a (c : ℝ) φ, C a (c • φ) = c * C a φ) (hβ : 0 < β)
    (hμ : 0 < μ2) (hξt : (ξ, t) ∈ S) :
    ∑ a, convolve (C a) (fun z => D a z μ2 ξ t) β =
      F.flux ξ t * ∑ a, convolve (C a) (fun z => F.distribution a z μ2) β := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← convolve_smul_right (hC a _)]
  exact convolve_congr_of_eqOn _
    (fun z hz => isReggeFactorized_iff.1 h a z hz μ2 hμ ξ t hξt) hβ

end IsReggeFactorized

end EpsilonEridani.Particles.Parton.Diffractive

/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Calculus.Tensor.DivergenceIntegral
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Total

/-!
# Quark-gluon momentum exchange

In normalized Minkowski coordinates the covariant four-momentum of each part of the symmetric
energy-momentum tensor is the spatial integral of its time row. The local divergence identities
on the Dirac and Yang–Mills equations give opposite rates of change of the quark and gluon
four-momenta, namely the spatial integral of the colour force density `F^a_{να} J^{a α}` and its
negative. The analytic hypotheses in `TimeSliceRegularity` ensure differentiation through the
spatial integral and vanishing of the integrated spatial divergence. A nonzero integrated force
therefore implies that neither part has a conserved four-momentum, even though their sum has
zero time derivative there. The gluon rate is stated for an arbitrary source current `J`.
The theorem `deriv_integral_quarkPart_eq_neg_deriv_integral_gluonPart` gives the exchange when
the source is the quark colour current, and
`deriv_integral_quarkPart_and_gluonPart_ne_zero_of_integral_gluonForceDensity_ne_zero`
gives nonzero rates when the integrated force is nonzero.

## References

* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Matrix Complex MeasureTheory

variable {d : ℕ} {m ι : Type*} [Fintype m] [Fintype ι]
  {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
  {β : Matrix m m ℂ} {γ : Fin (d + 1) → Matrix m m ℂ} {T : ι → Matrix m m ℂ}
  {ψ : (Fin (d + 1) → ℝ) → m → ℂ}
  {F : (Fin (d + 1) → ℝ) → ι → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
  {t : ℝ} {ν : Fin (d + 1)}

/-- On the Dirac equation, its covariant derivative and the Ricci identity, the rate of change
of a component of the integrated quark four-momentum is the integrated colour force density,
provided the quark tensor satisfies `TimeSliceRegularity` at `t` for the index `ν`.
The equations are imposed at each point of the time slice. The inverse metric has unit time-time
entry and vanishing mixed time-space entries. -/
theorem hasDerivAt_integral_quarkPart [DecidableEq m] (hg : g.IsSymm) (hdet : IsUnit g.det)
    (hg00 : g⁻¹ 0 0 = 1) (hg0i : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    (hβ : β.IsHermitian) (hββ : β * β = 1) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ κ, γ μ * γ κ + γ κ * γ μ = (2 * g μ κ : ℂ) • 1)
    {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
    (hT : ∀ a, (T a)ᴴ = -T a) (hTβ : ∀ a, Commute (T a) β)
    (hTγ : ∀ a μ, Commute (T a) (γ μ))
    {Dψ : (Fin (d + 1) → ℝ) → Fin (d + 1) → m → ℂ}
    {dψ : (Fin d → ℝ) → Fin (d + 1) → m → ℂ}
    {dDψ DDψ : (Fin d → ℝ) → Fin (d + 1) → Fin (d + 1) → m → ℂ}
    {A : (Fin d → ℝ) → Fin (d + 1) → Matrix m m ℂ}
    (hψ : ∀ (y : Fin d → ℝ) ρ j, HasLineDerivAt ℝ (fun x => ψ x j) (dψ y ρ j)
      (Fin.cons t y) (Pi.single ρ 1))
    (hDψ : ∀ (y : Fin d → ℝ) ρ μ j, HasLineDerivAt ℝ (fun x => Dψ x μ j) (dDψ y ρ μ j)
      (Fin.cons t y) (Pi.single ρ 1))
    (hA : ∀ y ρ μ, (A y ρ)ᴴ * (β * γ μ) = -(β * γ μ * A y ρ))
    (hDψx : ∀ y ρ, Dψ (Fin.cons t y) ρ = dψ y ρ + A y ρ *ᵥ ψ (Fin.cons t y))
    (hDD : ∀ y ρ μ, DDψ y ρ μ = dDψ y ρ μ + A y ρ *ᵥ Dψ (Fin.cons t y) μ)
    (hdirac : ∀ y, diracOpApply g γ (Dψ (Fin.cons t y)) = M *ᵥ ψ (Fin.cons t y))
    (hdirac' : ∀ y ρ, diracOpApply g γ (DDψ y ρ) = M *ᵥ Dψ (Fin.cons t y) ρ)
    (hF : ∀ (y : Fin d → ℝ) a, (F (Fin.cons t y) a)ᵀ = -F (Fin.cons t y) a)
    (hcurv : ∀ y ρ μ, DDψ y ρ μ - DDψ y μ ρ =
      (∑ a, (F (Fin.cons t y) a ρ μ : ℂ) • T a) *ᵥ ψ (Fin.cons t y))
    (hReg : TimeSliceRegularity (fun x => quarkPart β γ (ψ x) (Dψ x)) t ν) :
    HasDerivAt (fun r => ∫ y : Fin d → ℝ,
      quarkPart β γ (ψ (Fin.cons r y)) (Dψ (Fin.cons r y)) 0 ν)
      (∫ y : Fin d → ℝ, gluonForceDensity g (F (Fin.cons t y))
        (quarkColorCurrent β γ T (ψ (Fin.cons t y))) ν) t := by
  have hdiv (y : Fin d → ℝ) :=
    tensorDivergence_tensorPartialDeriv_quarkPart_eq_gluonForceDensity hg hdet hβ hββ hβγ hcliff
      hM hMγ hT hTβ hTγ (hψ y) (hDψ y) (hA y) (hDψx y) (hDD y) (hdirac y) (hdirac' y)
      (hF y) (hcurv y)
  have hSpace (i : Fin d) κ (y : Fin d → ℝ) :
      LineDifferentiableAt ℝ (fun x => quarkPart β γ (ψ x) (Dψ x) κ ν)
        (Fin.cons t y) (Pi.single i.succ 1) :=
    (hasLineDerivAt_quarkPart_apply (hψ y i.succ) (hDψ y i.succ) κ ν).lineDifferentiableAt
  simpa only [hdiv] using hasDerivAt_integral_timeComponent hg00 hg0i hReg hSpace

/-- On the Yang–Mills equation with source current `J` and the Bianchi identity, the rate of
change of a component of the integrated gluon four-momentum is minus the integrated colour
force density, provided the gluon tensor satisfies `TimeSliceRegularity` at `t` for the index `ν`.
The inverse metric has unit time-time entry and vanishing mixed time-space
entries, as in `hasDerivAt_integral_quarkPart`. -/
theorem hasDerivAt_integral_gluonPart (hg : g.IsSymm)
    (hg00 : g⁻¹ 0 0 = 1) (hg0i : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
    (hF : ∀ x a, (F x a)ᵀ = -F x a)
    {dF DF : (Fin d → ℝ) → Fin (d + 1) → ι → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {ω : (Fin d → ℝ) → Fin (d + 1) → Matrix ι ι ℝ}
    (hdF : ∀ (y : Fin d → ℝ) ρ a i j, HasLineDerivAt ℝ (fun x => F x a i j)
      (dF y ρ a i j) (Fin.cons t y) (Pi.single ρ 1))
    (hω : ∀ y ρ, (ω y ρ)ᵀ = -ω y ρ)
    (hDF : ∀ y ρ, DF y ρ = dF y ρ + gaugeRotate (ω y ρ) (F (Fin.cons t y)))
    (hbianchi : ∀ y a ρ μ κ, DF y ρ a μ κ + DF y μ a κ ρ + DF y κ a ρ μ = 0)
    {J : (Fin d → ℝ) → ι → Fin (d + 1) → ℝ}
    (hJ : ∀ y a, tensorDivergence g (fun ρ => DF y ρ a) = J y a)
    (hReg : TimeSliceRegularity (fun x => gluonPart g (F x)) t ν) :
    HasDerivAt (fun r => ∫ y : Fin d → ℝ, gluonPart g (F (Fin.cons r y)) 0 ν)
      (-∫ y : Fin d → ℝ, gluonForceDensity g (F (Fin.cons t y)) (J y) ν) t := by
  have hdiv (y : Fin d → ℝ) := tensorDivergence_tensorPartialDeriv_gluonPart hg hF (hdF y)
    (hω y) (hDF y) (hbianchi y) (hJ y)
  have hSpace (i : Fin d) κ (y : Fin d → ℝ) :
      LineDifferentiableAt ℝ (fun x => gluonPart g (F x) κ ν)
        (Fin.cons t y) (Pi.single i.succ 1) :=
    (hasLineDerivAt_gluonPart_apply g (hdF y i.succ) κ ν).lineDifferentiableAt
  simpa only [hdiv, Pi.neg_apply, integral_neg] using
    hasDerivAt_integral_timeComponent hg00 hg0i hReg hSpace

section MomentumExchange

variable [DecidableEq m] (hg : g.IsSymm) (hdet : IsUnit g.det)
  (hg00 : g⁻¹ 0 0 = 1) (hg0i : ∀ i : Fin d, g⁻¹ 0 i.succ = 0)
  (hβ : β.IsHermitian) (hββ : β * β = 1) (hβγ : ∀ μ, (β * γ μ).IsHermitian)
  (hcliff : ∀ μ κ, γ μ * γ κ + γ κ * γ μ = (2 * g μ κ : ℂ) • 1)
  {M : Matrix m m ℂ} (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ))
  (hT : ∀ a, (T a)ᴴ = -T a) (hTβ : ∀ a, Commute (T a) β)
  (hTγ : ∀ a μ, Commute (T a) (γ μ))
  {Dψ : (Fin (d + 1) → ℝ) → Fin (d + 1) → m → ℂ}
  {dψ : (Fin d → ℝ) → Fin (d + 1) → m → ℂ}
  {dDψ DDψ : (Fin d → ℝ) → Fin (d + 1) → Fin (d + 1) → m → ℂ}
  {A : (Fin d → ℝ) → Fin (d + 1) → Matrix m m ℂ}
  (hψ : ∀ (y : Fin d → ℝ) ρ j, HasLineDerivAt ℝ (fun x => ψ x j) (dψ y ρ j)
    (Fin.cons t y) (Pi.single ρ 1))
  (hDψ : ∀ (y : Fin d → ℝ) ρ μ j, HasLineDerivAt ℝ (fun x => Dψ x μ j) (dDψ y ρ μ j)
    (Fin.cons t y) (Pi.single ρ 1))
  (hA : ∀ y ρ μ, (A y ρ)ᴴ * (β * γ μ) = -(β * γ μ * A y ρ))
  (hDψx : ∀ y ρ, Dψ (Fin.cons t y) ρ = dψ y ρ + A y ρ *ᵥ ψ (Fin.cons t y))
  (hDD : ∀ y ρ μ, DDψ y ρ μ = dDψ y ρ μ + A y ρ *ᵥ Dψ (Fin.cons t y) μ)
  (hdirac : ∀ y, diracOpApply g γ (Dψ (Fin.cons t y)) = M *ᵥ ψ (Fin.cons t y))
  (hdirac' : ∀ y ρ, diracOpApply g γ (DDψ y ρ) = M *ᵥ Dψ (Fin.cons t y) ρ)
  (hF : ∀ x a, (F x a)ᵀ = -F x a)
  (hcurv : ∀ y ρ μ, DDψ y ρ μ - DDψ y μ ρ =
    (∑ a, (F (Fin.cons t y) a ρ μ : ℂ) • T a) *ᵥ ψ (Fin.cons t y))
  (hRegQ : TimeSliceRegularity (fun x => quarkPart β γ (ψ x) (Dψ x)) t ν)
  {dF DF : (Fin d → ℝ) → Fin (d + 1) → ι → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
  {ω : (Fin d → ℝ) → Fin (d + 1) → Matrix ι ι ℝ}
  (hdF : ∀ (y : Fin d → ℝ) ρ a i j, HasLineDerivAt ℝ (fun x => F x a i j)
    (dF y ρ a i j) (Fin.cons t y) (Pi.single ρ 1))
  (hω : ∀ y ρ, (ω y ρ)ᵀ = -ω y ρ)
  (hDF : ∀ y ρ, DF y ρ = dF y ρ + gaugeRotate (ω y ρ) (F (Fin.cons t y)))
  (hbianchi : ∀ y a ρ μ κ, DF y ρ a μ κ + DF y μ a κ ρ + DF y κ a ρ μ = 0)
  (hYM : ∀ y a, tensorDivergence g (fun ρ => DF y ρ a) =
    quarkColorCurrent β γ T (ψ (Fin.cons t y)) a)
  (hRegG : TimeSliceRegularity (fun x => gluonPart g (F x)) t ν)

include hg hdet hg00 hg0i hβ hββ hβγ hcliff hM hMγ hT hTβ hTγ hψ hDψ hA hDψx hDD
  hdirac hdirac' hF hcurv hRegQ hdF hω hDF hbianchi hYM hRegG

/-- On the coupled Dirac and Yang–Mills equations with quark colour current as source, the
quark and gluon four-momentum components have opposite time derivatives at `t`, provided both
tensors satisfy `TimeSliceRegularity` at `t` for the index `ν`. -/
theorem deriv_integral_quarkPart_eq_neg_deriv_integral_gluonPart :
    deriv (fun r => ∫ y : Fin d → ℝ, quarkPart β γ (ψ (Fin.cons r y)) (Dψ (Fin.cons r y)) 0 ν) t =
      -deriv (fun r => ∫ y : Fin d → ℝ, gluonPart g (F (Fin.cons r y)) 0 ν) t := by
  rw [(hasDerivAt_integral_quarkPart hg hdet hg00 hg0i hβ hββ hβγ hcliff hM hMγ hT hTβ hTγ
    hψ hDψ hA hDψx hDD hdirac hdirac' (fun y => hF (Fin.cons t y)) hcurv hRegQ).deriv,
    (hasDerivAt_integral_gluonPart hg hg00 hg0i hF hdF hω hDF hbianchi hYM hRegG).deriv,
    neg_neg]

/-- If the integrated colour force in component `ν` is nonzero, both the quark and gluon
four-momentum components have nonzero time derivative at `t` on the coupled field equations,
provided both tensors satisfy `TimeSliceRegularity` at `t` for the index `ν`. -/
theorem deriv_integral_quarkPart_and_gluonPart_ne_zero_of_integral_gluonForceDensity_ne_zero
    (hforce : (∫ y : Fin d → ℝ, gluonForceDensity g (F (Fin.cons t y))
      (quarkColorCurrent β γ T (ψ (Fin.cons t y))) ν) ≠ 0) :
    deriv (fun r => ∫ y : Fin d → ℝ, quarkPart β γ (ψ (Fin.cons r y)) (Dψ (Fin.cons r y)) 0 ν) t ≠
      0 ∧ deriv (fun r => ∫ y : Fin d → ℝ, gluonPart g (F (Fin.cons r y)) 0 ν) t ≠ 0 := by
  have hq := (hasDerivAt_integral_quarkPart hg hdet hg00 hg0i hβ hββ hβγ hcliff hM hMγ hT hTβ
    hTγ hψ hDψ hA hDψx hDD hdirac hdirac' (fun y => hF (Fin.cons t y)) hcurv hRegQ).deriv
  rw [← hq] at hforce
  refine ⟨hforce, ?_⟩
  rw [deriv_integral_quarkPart_eq_neg_deriv_integral_gluonPart hg hdet hg00 hg0i hβ hββ hβγ
    hcliff hM hMγ hT hTβ hTγ hψ hDψ hA hDψx hDD hdirac hdirac' hF hcurv hRegQ hdF hω hDF
    hbianchi hYM hRegG, neg_ne_zero] at hforce
  exact hforce

end MomentumExchange

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

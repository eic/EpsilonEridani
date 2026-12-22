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
therefore implies that neither part has a conserved four-momentum, even though their sum is
conserved. The gluon rate is stated for an arbitrary source current `J`; taking `J y` to be
the quark colour current at `Fin.cons t y` gives the quark-gluon exchange.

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
of a component of the integrated quark four-momentum is the integrated colour force density.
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
force density. The inverse metric has unit time-time entry and vanishing mixed time-space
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

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor

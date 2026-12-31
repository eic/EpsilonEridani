/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Positivity

/-!
# Neutral-current structure functions in the quark-parton model

In the quark-parton model a neutral vector/axial-vector current is absorbed elastically by a
quark or an antiquark of flavour `i`, and the three structure functions of a target with parton
densities `f` are charge- and coupling-weighted sums over the densities,

* `F₁ = (1/2) Σᵢ eᵢ² (qᵢ + qbarᵢ)` (`f1LO`),
* `F₂ = x Σᵢ eᵢ² (qᵢ + qbarᵢ)` (the existing `DIS.f2LO`, applied to `PDF.quarkAddAntiquark f`),
* `x F₃ = x Σᵢ 2 vᵢ aᵢ (qᵢ - qbarᵢ)` (`xf3NCLO`),

where `eᵢ` is the coupling of the parity-even structure functions and `vᵢ`, `aᵢ` are the vector
and axial couplings of the quark to the exchanged current. All three are parameters. For photon
exchange `eᵢ` is the electric charge and `x F₃ = 0`; for pure `Z` exchange the parity-even coupling
`eᵢ²` is `vᵢ² + aᵢ²`. Quarks and antiquarks enter `F₁` and `F₂` with the same sign and `x F₃`
with opposite signs, because the vector–axial interference changes sign under charge
conjugation.

The leading-order consequences proved here are the following.

* *Callan–Gross.* `F₂ = 2 x F₁` identically (`f2LO_eq_two_mul_mul_f1LO`), so the parton-model
  pair satisfies `Tensors.Longitudinal.IsCallanGross` at every `x` and `Q²`
  (`isCallanGross_f1LO_f2LO`) and `F₁ ≥ 0` for non-negative densities (`f1LO_nonneg`).
* *Charge conjugation.* `x F₃` changes sign under charge conjugation of the target
  (`xf3NCLO_chargeConj`), and vanishes for a charge-conjugation invariant target
  (`xf3NCLO_eq_zero_of_chargeConj_eq`). It also changes sign with the axial couplings
  (`xf3NCLO_neg_axial`).
* *Positivity.* For `0 ≤ x`, non-negative densities and couplings with `|2 vᵢ aᵢ| ≤ eᵢ²` for every
  flavour, `|x F₃| ≤ F₂` (`abs_xf3NCLO_le_f2LO`) and hence `|F₃| ≤ 2 F₁` at `x > 0`
  (`abs_xf3NCLO_div_le_two_mul_f1LO`). The coupling hypothesis is a property of the electroweak
  couplings, not a general truth: it holds for pure `Z` exchange, where `|2 v a| ≤ v² + a²`. With
  it, the massless parton-model triple `(F₁, F₂, F₃)` is that of a positive-semidefinite forward
  helicity matrix (`exists_isHelicityMatrixOf_f1LO_f2LO_xf3NCLO`).
* *Quark/antiquark separation.* For a single flavour, `F₂ / e² + x F₃ / (2 v a) = 2 x q` and
  `F₂ / e² - x F₃ / (2 v a) = 2 x qbar` (`two_mul_mul_quark_eq`, `two_mul_mul_antiquark_eq`).
  The pair `(F₂, x F₃)` at a point determines the quark and the antiquark densities there
  exactly when `x`, `e` and `v a` are all non-zero (`forall_quark_eq_and_antiquark_eq_iff`): the
  non-degeneracy hypotheses on the couplings cannot be dropped.

The densities here are evaluated pointwise: the parton-model delta function `δ(z - x)` of the
elastic channel has been integrated out, as in `DIS.f2LO` and the charged-current structure
functions of `DIS.ChargedCurrent`.

## Main definitions

* `f1LO`: the leading-order `F₁ = (1/2) Σᵢ eᵢ² qᵢ`, with `qᵢ` the quark plus antiquark density.
* `xf3NCLO`: the leading-order neutral-current `x F₃ = x Σᵢ 2 vᵢ aᵢ (qᵢ - qbarᵢ)`.

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004),
  ch. 5.
* S. Navas et al. (Particle Data Group), *Review of Particle Physics*, Phys. Rev. D 110 (2024)
  030001, review *Structure functions*.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS

open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf chargeConj chargeConj_apply quarkAddAntiquark
  quarkAddAntiquark_apply quarkAddAntiquark_chargeConj quarkSubAntiquark quarkSubAntiquark_apply)
open Tensors.Longitudinal (IsCallanGross isCallanGross_iff)
open Inclusive (IsHelicityMatrixOf)

variable {Flavor : Type} [Fintype Flavor]

/-!
## `F₁` and the Callan–Gross relation
-/

/-- The leading-order structure function `F₁ = (1/2) Σᵢ eᵢ² qᵢ`, as a flavour sum over
charge-weighted parton densities. As for `DIS.f2LO`, `q i x Q2` is understood to be the *sum* of
the quark and antiquark densities of flavour `i`, for instance `PDF.quarkAddAntiquark f`. -/
def f1LO (charge : Flavor → ℝ) (q : Flavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) : ℝ :=
  (∑ i, charge i ^ 2 * q i x Q2) / 2

/-- The defining formula of `F₁`, `(1/2) Σᵢ eᵢ² qᵢ`. -/
theorem f1LO_def (charge : Flavor → ℝ) (q : Flavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f1LO charge q x Q2 = (∑ i, charge i ^ 2 * q i x Q2) / 2 :=
  (rfl)

/-- **The parton-model `F₂` is `2 x F₁`.** -/
theorem f2LO_eq_two_mul_mul_f1LO (charge : Flavor → ℝ) (q : Flavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f2LO charge q x Q2 = 2 * x * f1LO charge q x Q2 := by
  rw [f2LO_def, f1LO_def]
  ring

/-- **The Callan–Gross relation in the parton model.** The leading-order pair `(F₁, F₂)` has
vanishing longitudinal structure function `F_L = F₂ - 2 x F₁`, at every `x` and every `Q²`. -/
theorem isCallanGross_f1LO_f2LO (charge : Flavor → ℝ) (q : Flavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    IsCallanGross x (f1LO charge q x Q2) (f2LO charge q x Q2) :=
  (isCallanGross_iff _ _ _).mpr (f2LO_eq_two_mul_mul_f1LO charge q x Q2)

/-- `F₁` is non-negative wherever the parton densities are. Unlike `DIS.f2LO_nonneg` no sign
condition on `x` is needed. -/
theorem f1LO_nonneg (charge : Flavor → ℝ) {q : Flavor → ℝ → ℝ → ℝ} {x Q2 : ℝ}
    (hq : ∀ i, 0 ≤ q i x Q2) : 0 ≤ f1LO charge q x Q2 := by
  rw [f1LO_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hq i)) zero_le_two

/-!
## The parity-odd structure function
-/

/-- The leading-order neutral-current structure function `x F₃ = x Σᵢ 2 vᵢ aᵢ (qᵢ - qbarᵢ)` of a
target with parton densities `f`, where `vᵢ` and `aᵢ` are the vector and axial couplings of the
quark of flavour `i` to the exchanged current. -/
def xf3NCLO (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  x * ∑ i, 2 * v i * a i * (f (quark i) x Q2 - f (antiquark i) x Q2)

/-- The defining formula of `x F₃`, `x Σᵢ 2 vᵢ aᵢ (qᵢ - qbarᵢ)`. -/
theorem xf3NCLO_def (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    xf3NCLO v a f x Q2 = x * ∑ i, 2 * v i * a i * (f (quark i) x Q2 - f (antiquark i) x Q2) :=
  (rfl)

/-- `x F₃` is `2 x` times the sum of quark–antiquark density differences weighted by the
products of the vector and axial couplings. -/
theorem xf3NCLO_eq_two_mul_mul_sum (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    xf3NCLO v a f x Q2 = 2 * x * ∑ i, v i * a i * quarkSubAntiquark f i x Q2 := by
  rw [xf3NCLO_def, mul_comm (2 : ℝ) x, mul_assoc x 2, Finset.mul_sum _ _ (2 : ℝ)]
  simp only [quarkSubAntiquark_apply, mul_assoc]

/-- **`x F₃` changes sign under charge conjugation of the target.** -/
@[simp]
theorem xf3NCLO_chargeConj (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    xf3NCLO v a (chargeConj f) x Q2 = -xf3NCLO v a f x Q2 := by
  simp only [xf3NCLO_def, chargeConj_apply, Species.conj_quark, Species.conj_antiquark,
    ← mul_neg, ← Finset.sum_neg_distrib, neg_sub]

/-- `x F₃` changes sign with the axial couplings. -/
@[simp]
theorem xf3NCLO_neg_axial (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    xf3NCLO v (fun i => -a i) f x Q2 = -xf3NCLO v a f x Q2 := by
  simp only [xf3NCLO_def, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- The sign of `x F₃` is pulled out of the quotient that defines `F₃`. -/
@[simp]
theorem neg_xf3NCLO_div (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    -xf3NCLO v a f x Q2 / x = -(xf3NCLO v a f x Q2 / x) :=
  neg_div _ _

/-- Multiplying `F₃ = xF₃ / x` by `x` recovers `x F₃`, including at `x = 0`, where `x F₃`
vanishes. -/
@[simp]
theorem mul_xf3NCLO_div_cancel (v a : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    x * (xf3NCLO v a f x Q2 / x) = xf3NCLO v a f x Q2 :=
  mul_div_cancel_of_imp' fun hx => by simp [xf3NCLO_def, hx]

/-- A target invariant under charge conjugation, with equal quark and antiquark densities, has
vanishing `x F₃`. -/
theorem xf3NCLO_eq_zero_of_chargeConj_eq (v a : Flavor → ℝ) {f : Pdf (Species Flavor)}
    (h : chargeConj f = f) (x Q2 : ℝ) : xf3NCLO v a f x Q2 = 0 := by
  have := xf3NCLO_chargeConj v a f x Q2
  rw [h] at this
  linarith

/-!
## Positivity
-/

variable {charge v a : Flavor → ℝ} {f : Pdf (Species Flavor)} {x Q2 : ℝ}

/-- **`|x F₃| ≤ F₂` in the parton model**, for `0 ≤ x`, non-negative quark and antiquark densities
and couplings with `|2 vᵢ aᵢ| ≤ eᵢ²` for every flavour: flavour by flavour,
`|2 v a (q - qbar)| ≤ e² (q + qbar)`. -/
theorem abs_xf3NCLO_le_f2LO (hx : 0 ≤ x) (hq : ∀ i, 0 ≤ f (quark i) x Q2)
    (hqbar : ∀ i, 0 ≤ f (antiquark i) x Q2) (hc : ∀ i, |2 * v i * a i| ≤ charge i ^ 2) :
    |xf3NCLO v a f x Q2| ≤ f2LO charge (quarkAddAntiquark f) x Q2 := by
  rw [xf3NCLO_def, f2LO_def, abs_mul, abs_of_nonneg hx]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i _ => ?_) hx
  rw [quarkAddAntiquark_apply, abs_mul]
  have hd : |f (quark i) x Q2 - f (antiquark i) x Q2| ≤ f (quark i) x Q2 + f (antiquark i) x Q2 :=
    abs_le.mpr ⟨by linarith [hq i, hqbar i], by linarith [hq i, hqbar i]⟩
  exact mul_le_mul (hc i) hd (abs_nonneg _) (sq_nonneg _)

/-- **`|F₃| ≤ 2 F₁` in the parton model**, at `0 < x`, under the hypotheses of
`abs_xf3NCLO_le_f2LO`. This is the parton-model form of the bound that positivity of the
helicity matrix imposes in general (`Inclusive.IsHelicityMatrixOf.abs_F3_le_two_mul_F1`). -/
theorem abs_xf3NCLO_div_le_two_mul_f1LO (hx : 0 < x) (hq : ∀ i, 0 ≤ f (quark i) x Q2)
    (hqbar : ∀ i, 0 ≤ f (antiquark i) x Q2) (hc : ∀ i, |2 * v i * a i| ≤ charge i ^ 2) :
    |xf3NCLO v a f x Q2 / x| ≤ 2 * f1LO charge (quarkAddAntiquark f) x Q2 := by
  rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]
  calc |xf3NCLO v a f x Q2| ≤ f2LO charge (quarkAddAntiquark f) x Q2 :=
        abs_xf3NCLO_le_f2LO hx.le hq hqbar hc
    _ = 2 * f1LO charge (quarkAddAntiquark f) x Q2 * x := by
        rw [f2LO_eq_two_mul_mul_f1LO]
        ring

/-- **The massless parton-model structure functions come from a positive-semidefinite helicity
matrix.** At zero target mass and `0 < x`, for non-negative densities and couplings with
`|2 vᵢ aᵢ| ≤ eᵢ²`, the triple `(F₁, F₂, F₃)` of the parton model is that of some forward helicity
matrix: the general positivity bounds of `Inclusive.exists_isHelicityMatrixOf_iff` are met. -/
theorem exists_isHelicityMatrixOf_f1LO_f2LO_xf3NCLO (hx : 0 < x)
    (hq : ∀ i, 0 ≤ f (quark i) x Q2) (hqbar : ∀ i, 0 ≤ f (antiquark i) x Q2)
    (hc : ∀ i, |2 * v i * a i| ≤ charge i ^ 2) :
    ∃ H, IsHelicityMatrixOf H 0 x Q2 (f1LO charge (quarkAddAntiquark f) x Q2)
      (f2LO charge (quarkAddAntiquark f) x Q2) (xf3NCLO v a f x Q2 / x) := by
  rw [Inclusive.exists_isHelicityMatrixOf_iff hx, Tensors.Longitudinal.FLExact_zero_mass]
  exact ⟨by simpa using abs_xf3NCLO_div_le_two_mul_f1LO hx hq hqbar hc,
    (Eq.symm (isCallanGross_f1LO_f2LO charge _ x Q2)).le⟩

/-!
## Quark/antiquark separation for a single flavour

With a single active flavour, `F₂` measures `e² (q + qbar)` and `x F₃` measures
`2 v a (q - qbar)`, so the two together determine `q` and `qbar` whenever `x`, `e` and `v a` are
non-zero.
-/

section Single

variable [Subsingleton Flavor]

/-- **`F₂` and `x F₃` give the quark density** of a single flavour:
`2 x q = F₂ / e² + x F₃ / (2 v a)`. -/
theorem two_mul_mul_quark_eq (i : Flavor) (he : charge i ≠ 0) (hva : v i * a i ≠ 0) :
    2 * x * f (quark i) x Q2 = f2LO charge (quarkAddAntiquark f) x Q2 / charge i ^ 2 +
      xf3NCLO v a f x Q2 / (2 * v i * a i) := by
  rw [f2LO_def, xf3NCLO_def, Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i,
    quarkAddAntiquark_apply]
  have hv : v i ≠ 0 := left_ne_zero_of_mul hva
  have ha : a i ≠ 0 := right_ne_zero_of_mul hva
  field_simp
  ring

/-- **`F₂` and `x F₃` give the antiquark density** of a single flavour:
`2 x qbar = F₂ / e² - x F₃ / (2 v a)`. -/
theorem two_mul_mul_antiquark_eq (i : Flavor) (he : charge i ≠ 0) (hva : v i * a i ≠ 0) :
    2 * x * f (antiquark i) x Q2 = f2LO charge (quarkAddAntiquark f) x Q2 / charge i ^ 2 -
      xf3NCLO v a f x Q2 / (2 * v i * a i) := by
  rw [f2LO_def, xf3NCLO_def, Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i,
    quarkAddAntiquark_apply]
  have hv : v i ≠ 0 := left_ne_zero_of_mul hva
  have ha : a i ≠ 0 := right_ne_zero_of_mul hva
  field_simp
  ring

/-- **`F₂` and `x F₃` separate quarks from antiquarks exactly in the non-degenerate case.** For a
single flavour `i`, any two targets with the same `F₂` and `x F₃` at `(x, Q²)` have the same quark
and the same antiquark density there if and only if `x`, the parity-even coupling `eᵢ` and the
product `vᵢ aᵢ` of the vector and axial couplings are all non-zero. -/
theorem forall_quark_eq_and_antiquark_eq_iff (i : Flavor) :
    (∀ f f' : Pdf (Species Flavor),
      f2LO charge (quarkAddAntiquark f) x Q2 = f2LO charge (quarkAddAntiquark f') x Q2 →
      xf3NCLO v a f x Q2 = xf3NCLO v a f' x Q2 →
      f (quark i) x Q2 = f' (quark i) x Q2 ∧ f (antiquark i) x Q2 = f' (antiquark i) x Q2) ↔
      x ≠ 0 ∧ charge i ≠ 0 ∧ v i * a i ≠ 0 := by
  constructor
  · intro h
    -- Each degenerate case is refuted by a pair of targets with the same `F₂` and `x F₃` but
    -- different quark densities: a flat sea against the empty target when `x = 0` or `e = 0`,
    -- and a pure quark target against its charge conjugate when `v a = 0`.
    have hsum : ∀ (g : Flavor → ℝ), ∑ j, g j = g i := fun g => Fintype.sum_subsingleton g i
    refine ⟨fun hx => ?_, fun he => ?_, fun hva => ?_⟩
    · have := (h (fun _ _ _ => 1) 0 (by simp [f2LO_def, hx]) (by simp [xf3NCLO_def, hx])).1
      simp at this
    · have := (h (fun _ _ _ => 1) 0 (by simp [f2LO_def, hsum, he]) (by simp [xf3NCLO_def])).1
      simp at this
    · let g : Pdf (Species Flavor) := fun s _ _ => match s with
        | .quark _ => 1
        | _ => 0
      have := (h g (chargeConj g) (by rw [quarkAddAntiquark_chargeConj])
        (by simp [g, xf3NCLO_def, hsum, mul_assoc, hva])).1
      simp [g, chargeConj_apply] at this
  · rintro ⟨hx, he, hva⟩ f f' h2 h3
    have hq := two_mul_mul_quark_eq (f := f) (x := x) (Q2 := Q2) i he hva
    have hq' := two_mul_mul_quark_eq (f := f') (x := x) (Q2 := Q2) i he hva
    have hqbar := two_mul_mul_antiquark_eq (f := f) (x := x) (Q2 := Q2) i he hva
    have hqbar' := two_mul_mul_antiquark_eq (f := f') (x := x) (Q2 := Q2) i he hva
    have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    rw [h2, h3, ← hq'] at hq
    rw [h2, h3, ← hqbar'] at hqbar
    exact ⟨mul_left_cancel₀ h2x hq, mul_left_cancel₀ h2x hqbar⟩

end Single

end DIS
end Scattering
end QFT
end EpsilonEridani

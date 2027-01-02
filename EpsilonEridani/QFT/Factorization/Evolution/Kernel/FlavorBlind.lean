/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.NormalForm
public import EpsilonEridani.Particles.Parton.SingletDecomposition

/-!
# The flavour-blind matrix of kernels in normal form

The leading-order splitting kernels of QCD, and more generally any four kernels in normal form,
arrange in the flavour-blind matrix `flavorBlindMatrix` of
`EpsilonEridani.Particles.Parton.Species`. This file records how the projections of the normal
form pass through that arrangement, so that entrywise statements about the flavour-blind matrix
of kernels can be reduced to the four channels: the regular parts, the plus coefficients and the
delta coefficients of the entries are the flavour-blind matrices of the four regular parts, plus
coefficients and delta coefficients, the Mellin transform of the regular part of an entry converges
wherever those of the two kernels in its row do, and the pairings of the entries with test functions
depend only on the values of the test function on `(0, 1]`, are homogeneous, and are subtractive
where the defining integrals converge.

## Main results

* `flavorBlindMatrix_regular`, `flavorBlindMatrix_plusCoeff`, `flavorBlindMatrix_deltaCoeff`: the
  regular parts, plus coefficients and delta coefficients of the entries of the flavour-blind
  matrix of four kernels are the flavour-blind matrix of those of the four kernels.
* `mellinDisConvergent_flavorBlindMatrix_regular`: the Mellin transform of the regular part of an
  entry in the row `s` of the flavour-blind matrix of four kernels converges at every index at which
  those of the two kernels in that row converge.
* `dependsOn_flavorBlindMatrix_pairing`, `flavorBlindMatrix_pairing_apply_smul`,
  `flavorBlindMatrix_pairing_apply_sub`: the entries of the flavour-blind matrix of any four
  kernels in normal form depend only on the test function on `(0, 1]`, are homogeneous, and are
  subtractive where the defining integrals converge.
* `convolve_flavorBlindMatrix_pairing_dotProduct`, `commutesWithIntegral_flavorBlindMatrix_pairing`:
  the convolution with such an entry commutes with linear combinations and convergent integrals of
  densities.
* `one_sub_mul_convolve_flavorBlindMatrix_pairing_sub`: the momentum balance of such an entry.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set Matrix Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable {Flavor : Type} [DecidableEq Flavor]

/-- Every entry in the row `s` of the flavour-blind matrix of four kernels in normal form has a
regular part with a convergent Mellin transform where those of the two kernels in that row
converge: `Pqq` and `Pqg` for a quark or antiquark, `Pgq` and `Pgg` for the gluon. -/
theorem mellinDisConvergent_flavorBlindMatrix_regular {Pqq Pqg Pgq Pgg : KernelForm} {N : ℂ}
    (s : Species Flavor) (hqq : s ≠ gluon → Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : s ≠ gluon → Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : s = gluon → Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : s = gluon → Convolution.MellinDisConvergent Pgg.regular N) (t : Species Flavor) :
    Convolution.MellinDisConvergent (flavorBlindMatrix Pqq Pqg Pgq Pgg s t).regular N := by
  rcases eq_or_ne s gluon with rfl | hs
  · cases t with
    | quark i => simpa only [flavorBlindMatrix_gluon_quark] using hgq rfl
    | antiquark i => simpa only [flavorBlindMatrix_gluon_antiquark] using hgq rfl
    | gluon => simpa only [flavorBlindMatrix_gluon_gluon] using hgg rfl
  · rw [flavorBlindMatrix_apply_of_ne_gluon _ _ _ _ Pqq Pqq hs t]
    exact flavorBlindMatrix_induction
      (p := fun P : KernelForm => Convolution.MellinDisConvergent P.regular N)
      (by simpa only [KernelForm.zero_regular, Pi.zero_def] using
        Convolution.mellinDisConvergent_zero N)
      (hqq hs) (hqg hs) (hqq hs) (hqq hs) s t

/-- The regular parts of the entries of the flavour-blind matrix of four kernels in normal form
are the flavour-blind matrix of the four regular parts. -/
@[simp]
theorem flavorBlindMatrix_regular (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    (flavorBlindMatrix Pqq Pqg Pgq Pgg s t).regular =
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t := by
  rw [← map_flavorBlindMatrix (f := KernelForm.regular) _ _ _ _ KernelForm.zero_regular,
    map_apply]

/-- The plus coefficients of the flavour-blind matrix of four kernels in normal form are the
flavour-blind matrix of the four plus coefficients. -/
@[simp]
theorem flavorBlindMatrix_plusCoeff (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    (flavorBlindMatrix Pqq Pqg Pgq Pgg s t).plusCoeff =
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t := by
  rw [← map_flavorBlindMatrix (f := KernelForm.plusCoeff) _ _ _ _ KernelForm.zero_plusCoeff,
    map_apply]

/-- The delta coefficients of the entries of the flavour-blind matrix of four kernels in normal
form are the flavour-blind matrix of the four delta coefficients. -/
@[simp]
theorem flavorBlindMatrix_deltaCoeff (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    (flavorBlindMatrix Pqq Pqg Pgq Pgg s t).deltaCoeff =
      flavorBlindMatrix Pqq.deltaCoeff Pqg.deltaCoeff Pgq.deltaCoeff Pgg.deltaCoeff s t := by
  rw [← map_flavorBlindMatrix (f := KernelForm.deltaCoeff) _ _ _ _ KernelForm.zero_deltaCoeff,
    map_apply]

/-- Every entry of the flavour-blind matrix of four kernels in normal form depends only on the
values of the test function on `(0, 1]`. -/
theorem dependsOn_flavorBlindMatrix_pairing (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    DependsOn (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t)
      (Ioc 0 1) := by
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero, map_apply]
  exact KernelForm.dependsOn_pairing _

/-- Every entry of the flavour-blind matrix of four kernels in normal form is homogeneous on
arbitrary test functions. -/
@[simp]
theorem flavorBlindMatrix_pairing_apply_smul (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor)
    (a : ℝ) (φ : ℝ → ℝ) :
    flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t (a • φ) =
      a * flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t φ := by
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero, map_apply]
  exact KernelForm.pairing_apply_smul _ a φ

/-- An entry of the flavour-blind matrix of four kernels in normal form is subtractive on test
functions against which the regular part of that entry is integrable, provided that the entry has
no plus part or the integrands of both test functions against `[1 / (1 - z)]₊` converge. Nothing is
required of the kernels in the other channels. -/
theorem flavorBlindMatrix_pairing_apply_sub {Pqq Pqg Pgq Pgg : KernelForm} (s t : Species Flavor)
    {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z * φ z) volume 0 1)
    (hψ : IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z * ψ z) volume 0 1)
    (hplus : flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t (φ - ψ) =
      flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t φ -
        flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t ψ := by
  rw [← flavorBlindMatrix_regular] at hφ hψ
  rw [← flavorBlindMatrix_plusCoeff] at hplus
  rw [← map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero, map_apply]
  exact KernelForm.pairing_apply_sub _ hφ hψ hplus

/-- Every entry of the flavour-blind matrix of four kernels in normal form is a kernel in normal
form, whose regular part and plus coefficient are the same entries of the matrices of these. -/
theorem exists_pairing_eq_flavorBlindMatrix (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    ∃ P : KernelForm,
      P.regular = flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t ∧
      P.plusCoeff = flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t ∧
      P.pairing = flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t :=
  flavorBlindMatrix_induction₃ (p := fun (r : ℝ → ℝ) (a : ℝ) (C : CoefficientFunctional) =>
      ∃ P : KernelForm, P.regular = r ∧ P.plusCoeff = a ∧ P.pairing = C)
    ⟨⟨0, 0, 0⟩, rfl, rfl, funext fun φ => by simp [KernelForm.pairing_def]⟩ ⟨Pqq, rfl, rfl, rfl⟩
    ⟨Pqg, rfl, rfl, rfl⟩ ⟨Pgq, rfl, rfl, rfl⟩ ⟨Pgg, rfl, rfl, rfl⟩ s t

/-- `KernelForm.convolve_pairing_dotProduct` for an entry of a flavour-blind matrix of kernels. -/
theorem convolve_flavorBlindMatrix_pairing_dotProduct {Pqq Pqg Pgq Pgg : KernelForm}
    (s t : Species Flavor) {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ → ℝ) {x : ℝ} (hx : x ≤ 1)
    (hreg : ∀ r, w r ≠ 0 → x < 1 → IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z *
        mellinTestFunction (f r) x z) volume 0 1)
    (hplus : ∀ r, w r ≠ 0 → x < 1 →
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (mellinTestFunction (f r) x z - f r x)) volume 0 1) :
    CoefficientFunctional.convolve
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t)
        (fun y => w ⬝ᵥ fun r => f r y) x =
      w ⬝ᵥ fun r => CoefficientFunctional.convolve
        (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) (f r) x := by
  obtain ⟨P, hr, ha, hC⟩ := exists_pairing_eq_flavorBlindMatrix Pqq Pqg Pgq Pgg s t
  exact hC ▸ P.convolve_pairing_dotProduct w f hx (hr ▸ hreg) (ha ▸ hplus)

/-- `KernelForm.commutesWithIntegral_pairing` for an entry of a flavour-blind matrix of kernels. -/
theorem commutesWithIntegral_flavorBlindMatrix_pairing {Pqq Pqg Pgq Pgg : KernelForm}
    (s t : Species Flavor) {κ : Type*} [MeasurableSpace κ] {ν : Measure κ} [SFinite ν]
    {g : κ → ℝ → ℝ} {x : ℝ} (hx : x ≤ 1) (h1 : Integrable (fun a => g a x) ν)
    (hreg : x < 1 → Integrable (fun p : κ × ℝ =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t p.2 *
        mellinTestFunction (g p.1) x p.2) (ν.prod (volume.restrict (Ioc 0 1))))
    (hplus : x < 1 →
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      Integrable (fun p : κ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction (g p.1) x p.2 - g p.1 x))
        (ν.prod (volume.restrict (Ioc 0 1)))) :
    CoefficientFunctional.CommutesWithIntegral
      (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) ν
      fun a => mellinTestFunction (g a) x := by
  obtain ⟨P, hr, ha, hC⟩ := exists_pairing_eq_flavorBlindMatrix Pqq Pqg Pgq Pgg s t
  exact hC ▸ P.commutesWithIntegral_pairing hx h1 (hr ▸ hreg) (ha ▸ hplus)

/-- `KernelForm.one_sub_mul_convolve_pairing_sub`, the momentum balance, for an entry of a
flavour-blind matrix of kernels. -/
theorem one_sub_mul_convolve_flavorBlindMatrix_pairing_sub {Pqq Pqg Pgq Pgg : KernelForm}
    (s t : Species Flavor) {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : IntervalIntegrable (mellinTestFunction f x) volume 0 1)
    (hreg : IntervalIntegrable (fun z =>
      flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z *
        mellinTestFunction f x z) volume 0 1)
    (hplus : x < 1 →
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (mellinTestFunction f x z - f x)) volume 0 1) :
    (1 - x) * CoefficientFunctional.convolve
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t) f x -
        CoefficientFunctional.convolve
          (flavorBlindMatrix Pqq.pairing Pqg.pairing Pgq.pairing Pgg.pairing s t)
          (fun y => (1 - y) * f y) x =
      ∫ z in (0 : ℝ)..1, (flavorBlindMatrix Pqq.regular Pqg.regular Pgq.regular Pgg.regular s t z +
        flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t *
          (1 - z)⁻¹) * mellinTestFunction (fun y => (y - x) * f y) x z := by
  obtain ⟨P, hr, ha, hC⟩ := exists_pairing_eq_flavorBlindMatrix Pqq Pqg Pgq Pgg s t
  exact hC ▸ hr ▸ ha ▸ P.one_sub_mul_convolve_pairing_sub hx hf (hr ▸ hreg) (ha ▸ hplus)

end EpsilonEridani.QFT.Factorization.Evolution

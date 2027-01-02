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
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set Matrix Particles.Parton Particles.Parton.Species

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

end EpsilonEridani.QFT.Factorization.Evolution

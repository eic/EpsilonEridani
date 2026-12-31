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
of kernels can be reduced to the four channels: the Mellin transform of the regular part of an
entry converges wherever those of the four kernels do, and the plus coefficients of the entries
are the flavour-blind matrix of the four plus coefficients.

## Main results

* `mellinDisConvergent_flavorBlindMatrix_regular`: the Mellin transform of the regular part of an
  entry of the flavour-blind matrix of four kernels converges at every index at which those of
  the four kernels converge.
* `flavorBlindMatrix_plusCoeff`: the plus coefficients of the flavour-blind matrix of four kernels
  are the flavour-blind matrix of their plus coefficients.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open Matrix Particles.Parton Particles.Parton.Species

variable {Flavor : Type} [DecidableEq Flavor]

/-- Every entry of the flavour-blind matrix of four kernels in normal form has a regular part with a
convergent Mellin transform where those of the four kernels converge. -/
theorem mellinDisConvergent_flavorBlindMatrix_regular {Pqq Pqg Pgq Pgg : KernelForm} {N : ℂ}
    (hqq : Convolution.MellinDisConvergent Pqq.regular N)
    (hqg : Convolution.MellinDisConvergent Pqg.regular N)
    (hgq : Convolution.MellinDisConvergent Pgq.regular N)
    (hgg : Convolution.MellinDisConvergent Pgg.regular N) (s t : Species Flavor) :
    Convolution.MellinDisConvergent (flavorBlindMatrix Pqq Pqg Pgq Pgg s t).regular N :=
  flavorBlindMatrix_induction
    (p := fun P : KernelForm => Convolution.MellinDisConvergent P.regular N)
    (by simpa only [KernelForm.zero_regular, Pi.zero_def] using
      Convolution.mellinDisConvergent_zero N)
    hqq hqg hgq hgg s t

/-- The plus coefficients of the flavour-blind matrix of four kernels in normal form are the
flavour-blind matrix of the four plus coefficients. -/
@[simp]
theorem flavorBlindMatrix_plusCoeff (Pqq Pqg Pgq Pgg : KernelForm) (s t : Species Flavor) :
    (flavorBlindMatrix Pqq Pqg Pgq Pgg s t).plusCoeff =
      flavorBlindMatrix Pqq.plusCoeff Pqg.plusCoeff Pgq.plusCoeff Pgg.plusCoeff s t := by
  rw [← map_flavorBlindMatrix (f := KernelForm.plusCoeff) _ _ _ _ KernelForm.zero_plusCoeff,
    map_apply]

end EpsilonEridani.QFT.Factorization.Evolution

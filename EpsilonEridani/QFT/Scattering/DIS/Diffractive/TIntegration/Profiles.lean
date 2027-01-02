/-
Copyright (c) 2027 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.TIntegration.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Square-integrable exponential momentum-transfer profiles

Normalised exponentials define elements of `L²` on the integration range. On a range of positive
length, different slopes give different `L²` elements. These profiles give explicit nonzero
differences for studying the kernel of momentum-transfer integration.
-/

public section

namespace EpsilonEridani
namespace QFT.Scattering.DIS.Diffractive

open MeasureTheory Set

variable {tLo tHi : ℝ}

/-- A normalised exponential profile is square-integrable on the integration range. -/
theorem memLp_normalizedExpProfile (tLo tHi B : ℝ) :
    MemLp (normalizedExpProfile tLo tHi B) 2 (volume.restrict (Icc tLo tHi)) :=
  (continuous_normalizedExpProfile tLo tHi B).continuousOn.memLp_restrict_Icc 2

/-- For distinct slopes, the difference of the `L²` classes on a range of positive length
is nonzero. -/
theorem normalizedExpProfile_toLp_sub_ne_zero {B₁ B₂ : ℝ} (h : tLo < tHi) (hB : B₁ ≠ B₂) :
    (memLp_normalizedExpProfile tLo tHi B₁).toLp _ -
      (memLp_normalizedExpProfile tLo tHi B₂).toLp _ ≠ 0 := by
  rw [← MemLp.toLp_sub]
  intro hz
  have hsub := (memLp_normalizedExpProfile tLo tHi B₁).sub (memLp_normalizedExpProfile tLo tHi B₂)
  apply not_ae_eq_zero_normalizedExpProfile_sub h hB
  exact (MemLp.toLp_eq_toLp_iff hsub MemLp.zero).mp (by simpa only [MemLp.toLp_zero] using hz)

end QFT.Scattering.DIS.Diffractive
end EpsilonEridani

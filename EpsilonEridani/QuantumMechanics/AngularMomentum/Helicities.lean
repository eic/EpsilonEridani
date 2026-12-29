/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Finset.Card
import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule

/-!
# The helicities of a massive particle

A massive particle of spin `s` has the helicities `-s, -s + 1, …, s`. They are stored doubled, so
that half-integral values are integers: `helicities twoS` is the finite set of the integers `m`
with `|m| ≤ twoS` and the parity of `twoS`, for the doubled spin `twoS = 2 s`. This is the symmetric
block `TauCeti.DiscreteSeries.doubledBlock` of length `2 s + 1`.

## Main definitions

* `helicities twoS`: the doubled helicities of a particle of doubled spin `twoS`.

## Main results

* `helicities_eq_image`: the doubled helicities listed as `2 (s - k)` for `k = 0, …, 2s`.
* `card_helicities`: a particle of spin `s` has `2s + 1` helicities.
-/

public section

open Finset

namespace EpsilonEridani.QuantumMechanics

/-- The doubled helicities of a massive particle of doubled spin `twoS`: the integers from `-twoS`
to `twoS` in steps of two. -/
def helicities (twoS : ℕ) : Finset ℤ :=
  TauCeti.DiscreteSeries.doubledBlock (twoS + 1)

@[simp] theorem mem_helicities {twoS : ℕ} {m : ℤ} :
    m ∈ helicities twoS ↔ |m| ≤ twoS ∧ Even (twoS + m) := by
  rw [helicities, TauCeti.DiscreteSeries.mem_doubledBlock, Int.even_iff, Int.even_iff]
  omega

/-- The doubled helicities are `2 (s - k)` for `k = 0, …, 2s`. -/
theorem helicities_eq_image (twoS : ℕ) :
    helicities twoS = (range (twoS + 1)).image fun k : ℕ => (twoS : ℤ) - 2 * k := by
  simp [helicities, TauCeti.DiscreteSeries.doubledBlock_def]

/-- A massive particle of spin `s` has `2s + 1` helicities. -/
@[simp] theorem card_helicities (twoS : ℕ) : #(helicities twoS) = twoS + 1 :=
  TauCeti.DiscreteSeries.card_doubledBlock (twoS + 1)

end EpsilonEridani.QuantumMechanics

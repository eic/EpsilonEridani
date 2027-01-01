/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Line derivatives of weighted sums of quadratic forms
-/

public section

open Finset

namespace EpsilonEridani

variable {ι 𝕜 M : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [AddCommGroup M] [Module 𝕜 M] {Q : QuadraticForm 𝕜 M}

/-- Varying the momentum in each component by `c e • v` pairs the corresponding weighted
momentum sum with `v` via the polar form. -/
theorem hasLineDerivAt_sum_mul_smul (x c : ι → 𝕜) (q : ι → M) (v : M) :
    HasLineDerivAt 𝕜 (fun k : ι → M => ∑ e : ι, x e * Q (k e))
      (Q.polarBilin (∑ e, (c e * x e : 𝕜) • q e) v) q
      (fun e => c e • v) := by
  have hquad : (fun k : ι → M => ∑ e : ι, x e * Q (k e)) =
      (QuadraticMap.pi fun e : ι => x e • Q) := by
    funext k
    simp only [QuadraticMap.pi_apply, smul_apply, smul_eq_mul]
  have hpolar : QuadraticMap.polar (QuadraticMap.pi fun e : ι => x e • Q) q
        (fun e => c e • v) =
        Q.polarBilin (∑ e, (c e * x e : 𝕜) • q e) v := by
    rw [QuadraticMap.Ring.polar_pi]
    simp only [FunLike.coe_smul, QuadraticMap.polar_smul]
    simp only [← QuadraticMap.polarBilin_apply_apply,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    exact sum_congr rfl fun e _ => by ring
  rw [hquad, ← hpolar]
  exact QuadraticMap.hasLineDerivAt _ _ _

end EpsilonEridani

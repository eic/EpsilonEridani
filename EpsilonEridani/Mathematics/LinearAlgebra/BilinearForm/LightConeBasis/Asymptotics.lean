/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Asymptotics in a light-cone basis

For a reflexive bilinear form `B` (`B.IsRefl`), the self-pairing `B k k` has order `Θ(g)`
if its longitudinal and transverse terms, divided by `g`, converge along the same filter
to limits whose sum is nonzero.
-/

public section

open Asymptotics Filter Topology LinearMap.BilinForm

namespace EpsilonEridani.LinearMap.BilinForm.LightConeBasis

/-- For a reflexive bilinear form (`B.IsRefl`), the self-pairing is `Θ(g)` along `l` if the
longitudinal and transverse terms divided by `g` converge along `l` to limits with nonzero sum.
With `open EpsilonEridani`, use `L.isTheta_bilinForm_self_of_tendsto hB`. -/
theorem isTheta_bilinForm_self_of_tendsto {𝕜 V α : Type*} [NormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    {B : LinearMap.BilinForm 𝕜 V} (L : LightConeBasis B) (hB : B.IsRefl)
    {l : Filter α} {k : α → V} {g : α → 𝕜} {a b : 𝕜}
    (hlong : Tendsto (fun i ↦ (2 * L.plus (k i) * L.minus (k i)) / g i) l (𝓝 a))
    (htrans : Tendsto (fun i ↦ B (L.transverseProj (k i)) (L.transverseProj (k i)) / g i) l (𝓝 b))
    (hne : a + b ≠ 0) : (fun i ↦ B (k i) (k i)) =Θ[l] g := by
  refine (isTheta_of_div_tendsto_nhds_ne_zero ?_ hne).symm
  simpa only [← add_div, ← L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB] using hlong.add htrans

end EpsilonEridani.LinearMap.BilinForm.LightConeBasis

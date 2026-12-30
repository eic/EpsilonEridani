/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Normed.Operator.Asymptotics
import EpsilonEridani.Mathematics.Analysis.Asymptotics.ProdExtensions

/-!
# Asymptotics of complex-valued functions

The asymptotic order of a complex-valued function agrees with that of the pair of its real and
imaginary parts. If one part already has a given order, only an upper bound on the other part is
needed to determine the order of the function.
-/

public section

open Asymptotics

namespace EpsilonEridani

/-- A complex-valued function has the same asymptotic order as its real and imaginary parts
paired together. -/
theorem isTheta_complex_re_im {α : Type*} (l : Filter α) (f : α → ℂ) :
    f =Θ[l] fun a ↦ ((f a).re, (f a).im) := by
  have h : f =Θ[l] fun a ↦ Complex.equivRealProdCLM (f a) :=
    ⟨Complex.equivRealProdCLM.isBigO_comp_rev f l, Complex.equivRealProdCLM.isBigO_comp f l⟩
  simpa only [Complex.equivRealProdCLM_apply] using h

/-- If the real part is `Θ(g)`, the complex-valued function is `Θ(g)` exactly when its
imaginary part is `O(g)`. -/
theorem isTheta_complex_iff_of_isTheta_re {α E : Type*} [Norm E] {l : Filter α} {f : α → ℂ}
    {g : α → E} (hre : (fun a ↦ (f a).re) =Θ[l] g) :
    f =Θ[l] g ↔ (fun a ↦ (f a).im) =O[l] g := by
  rw [(isTheta_complex_re_im l f).isTheta_congr_left]
  exact ⟨fun h ↦ (isBigO_prod_left_iff.mp h.isBigO).2,
    fun him ↦ ⟨isBigO_prod_left_iff.mpr ⟨hre.isBigO, him⟩, hre.symm.isBigO.prod_rightl _⟩⟩

/-- If the imaginary part is `Θ(g)`, the complex-valued function is `Θ(g)` exactly when its
real part is `O(g)`. -/
theorem isTheta_complex_iff_of_isTheta_im {α E : Type*} [Norm E] {l : Filter α} {f : α → ℂ}
    {g : α → E} (him : (fun a ↦ (f a).im) =Θ[l] g) :
    f =Θ[l] g ↔ (fun a ↦ (f a).re) =O[l] g := by
  rw [(isTheta_complex_re_im l f).isTheta_congr_left]
  exact ⟨fun h ↦ (isBigO_prod_left_iff.mp h.isBigO).1,
    fun hre ↦ ⟨isBigO_prod_left_iff.mpr ⟨hre, him.isBigO⟩, him.symm.isBigO.prod_rightr _⟩⟩

end EpsilonEridani

/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink
public import EpsilonEridani.Relativity.Fermions.Dirac.LightConeProjectors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The light-cone constraint on a quark field

For a fixed flavour of mass `m`, the Dirac equation implies
`2 i D⁺ ψ₋ = (i /D_T + m) γ⁺ ψ₊`. Here `ψ₊` and `ψ₋` are the twist-one and twist-two
projections of the quark field. Eliminating the latter is the first step in reducing
twist-three bilinears by the equations of motion.

The inverse of `D⁺` needs a boundary prescription. We integrate along `x + t n₋`, transporting
each colour vector back to `x` by the straight gauge link in the representation `ρ`.
`SatisfiesDiracEquationAt.hasDerivAt_badComponent` identifies the derivative of the transported
bad component. `badComponent_eq_add_integral` reconstructs it from the good field and its
initial value. The latter is the integration constant (the longitudinal zero mode in light-cone
gauge). No decay at infinity or exclusion of zero modes is implicit.

We work with classical fields. Transport is given by `TMD.GaugeLink`, with differentiability
required of the transported field. The derivative in direction `v` is taken at `s = 0` after
transport from `x + s v` to `x`. Thus the transverse derivative includes the gauge field even
in light-cone gauge. With `W = P exp(-i g ∫ A)` the convention is `D = ∂ - i g A`.

## References

* J. B. Kogut and D. E. Soper, *Quantum electrodynamics in the infinite-momentum frame*,
  Phys. Rev. D1 (1970) 2901.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open Fermion Fermion.Dirac LinearMap.BilinForm MeasureTheory
open Lorentz.Vector (minkowskiProduct basis)

/-- A Dirac spinor with colour space `C`, presented by its colour-valued spin components.
Testing against `ℓ : Dirac*` extracts a colour vector, so a spin endomorphism `A` acts by
precomposition of the test with `A`. This is the linear-map model of `Dirac ⊗ C`. -/
abbrev QuarkSpinor (C : Type*) [AddCommGroup C] [Module ℂ C] :=
  Module.Dual ℂ Dirac →ₗ[ℂ] C

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

namespace QuarkSpinor

variable {C : Type*} [AddCommGroup C] [Module ℂ C]

/-- The good (twist-one) component of a quark spinor in the light-cone basis `L`. -/
def good : Module.End ℂ (QuarkSpinor C) :=
  LinearMap.lcomp ℂ C L.goodProjector.dualMap

/-- The bad (twist-two) component of a quark spinor in the light-cone basis `L`. -/
def bad : Module.End ℂ (QuarkSpinor C) :=
  LinearMap.lcomp ℂ C L.badProjector.dualMap

variable (ψ : QuarkSpinor C)

@[simp]
theorem good_apply (ℓ : Module.Dual ℂ Dirac) : good L ψ ℓ = ψ (ℓ ∘ₗ L.goodProjector) := (rfl)

@[simp]
theorem bad_apply (ℓ : Module.Dual ℂ Dirac) : bad L ψ ℓ = ψ (ℓ ∘ₗ L.badProjector) := (rfl)

/-- The two light-cone components recover the full quark spinor. -/
@[simp]
theorem good_add_bad : good L ψ + bad L ψ = ψ := by
  refine LinearMap.ext fun ℓ => ?_
  rw [LinearMap.add_apply, good_apply, bad_apply, ← map_add, ← LinearMap.comp_add,
    L.goodProjector_add_badProjector, Module.End.one_eq_id, LinearMap.comp_id]

@[simp]
theorem good_good : good L (good L ψ) = good L ψ := by
  refine LinearMap.ext fun ℓ => ?_
  rw [good_apply, good_apply, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    L.goodProjector_mul_self, good_apply]

@[simp]
theorem bad_bad : bad L (bad L ψ) = bad L ψ := by
  refine LinearMap.ext fun ℓ => ?_
  rw [bad_apply, bad_apply, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    L.badProjector_mul_self, bad_apply]

@[simp]
theorem good_bad : good L (bad L ψ) = 0 := by
  refine LinearMap.ext fun ℓ => ?_
  rw [good_apply, bad_apply, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    L.goodProjector_mul_badProjector_eq_zero,
    LinearMap.comp_zero, map_zero, LinearMap.zero_apply]

@[simp]
theorem bad_good : bad L (good L ψ) = 0 := by
  refine LinearMap.ext fun ℓ => ?_
  rw [bad_apply, good_apply, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    L.badProjector_mul_goodProjector_eq_zero,
    LinearMap.comp_zero, map_zero, LinearMap.zero_apply]

end QuarkSpinor

open QuarkSpinor

variable {G C : Type*} [Group G] [NormedAddCommGroup C] [NormedSpace ℂ C]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* (C →L[ℂ] C)) (m : ℝ)
  (ψ : Lorentz.Vector → QuarkSpinor C)

/-- The classical quark Dirac equation `i /D ψ = m ψ` at `x`. The real-linear differential
`D` is specified by differentiating straight-link transports. The slash contracts the
derivative and Clifford multiplication with the Cartesian inverse metric. -/
def SatisfiesDiracEquationAt (x : Lorentz.Vector) : Prop :=
  ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
    (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v) ℓ)) (D v ℓ) 0) ∧
    ∀ ℓ : Module.Dual ℂ Dirac,
      Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
        D (minkowskiMatrix μ μ • basis μ) (ℓ ∘ₗ gammaMatrix (basis μ))) = (m : ℂ) • ψ x ℓ

theorem satisfiesDiracEquationAt_iff {x : Lorentz.Vector} :
    SatisfiesDiracEquationAt W ρ m ψ x ↔
    ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
      (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v) ℓ)) (D v ℓ) 0) ∧
      ∀ ℓ : Module.Dual ℂ Dirac,
        Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
          D (minkowskiMatrix μ μ • basis μ) (ℓ ∘ₗ gammaMatrix (basis μ))) =
          (m : ℂ) • ψ x ℓ := Iff.rfl

/-- The Cartesian slash contraction splits as `γ⁻ D⁺ + γ⁺ D⁻ + /D_T` in any light-cone
basis. Projecting both slots of the inverse metric gives its transverse part. -/
theorem satisfiesDiracEquationAt_iff_lightCone {x : Lorentz.Vector} :
    SatisfiesDiracEquationAt W ρ m ψ x ↔
    ∃ D : Lorentz.Vector →ₗ[ℝ] QuarkSpinor C,
      (∀ v ℓ, HasDerivAt (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v) ℓ)) (D v ℓ) 0) ∧
      ∀ ℓ : Module.Dual ℂ Dirac,
        Complex.I • (D L.nMinus (ℓ ∘ₗ gammaMatrix L.nPlus) +
          D L.nPlus (ℓ ∘ₗ gammaMatrix L.nMinus) +
          ∑ μ : Fin 1 ⊕ Fin 3, D (L.transverseProj (minkowskiMatrix μ μ • basis μ))
            (ℓ ∘ₗ gammaMatrix (L.transverseProj (basis μ)))) = (m : ℂ) • ψ x ℓ := by
  rw [satisfiesDiracEquationAt_iff]
  refine exists_congr fun D => and_congr_right fun _ => forall_congr' fun ℓ => ?_
  -- Pair the two real-linear slots (derivative and Clifford multiplication) against ℓ.
  let test : Lorentz.Vector →ₗ[ℝ] Module.Dual ℂ Dirac :=
    (LinearMap.compRight ℝ ℓ).comp gammaMatrix
  let F : Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] C :=
    (LinearMap.lcomp ℝ C test).comp ((LinearMap.restrictScalarsₗ ℝ ℂ _ _ ℝ).comp D)
  -- Projecting the second slot subtracts the two longitudinal terms.
  have split (B : Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] C) :
      ∑ μ : Fin 1 ⊕ Fin 3, minkowskiMatrix μ μ • B (basis μ) (L.transverseProj (basis μ)) =
        (∑ μ : Fin 1 ⊕ Fin 3, minkowskiMatrix μ μ • B (basis μ) (basis μ)) -
          B L.nMinus L.nPlus - B L.nPlus L.nMinus := by
    have contract (v w : Lorentz.Vector) :
        ∑ μ : Fin 1 ⊕ Fin 3, minkowskiMatrix μ μ • (minkowskiProduct v (basis μ) •
          B (basis μ) w) = B v w := by
      simpa only [Lorentz.Vector.minkowskiProduct_basis_right, smul_smul, ← mul_assoc,
        minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul, map_sum, map_smul,
        LinearMap.flip_apply, Lorentz.Vector.basis_repr_apply] using
        congrArg (B.flip w) (basis.sum_repr v)
    simp only [L.transverseProj_apply, map_sub, map_smul, smul_sub, Finset.sum_sub_distrib,
      ← L.minkowskiProduct_nMinus_eq_plus, ← L.minkowskiProduct_nPlus_eq_minus, contract]
  -- Projecting the other slot adds no correction since the projection kills both null rays.
  have h := split (F.flip.comp L.transverseProj)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, L.transverseProj_nMinus_eq_zero,
    L.transverseProj_nPlus_eq_zero, map_zero, LinearMap.zero_apply, sub_zero, split F] at h
  have he (v w : Lorentz.Vector) : F v w = D v (ℓ ∘ₗ gammaMatrix w) := by
    simp only [F, test, LinearMap.comp_apply, LinearMap.lcomp_apply,
      LinearMap.restrictScalarsₗ_apply, LinearMap.restrictScalars_apply, LinearMap.compRight_apply]
  simp only [← he, map_smul, LinearMap.smul_apply, h, ← sub_add_eq_sub_sub, add_sub_cancel]

/-- The source `(2i)⁻¹ (i /D_T + m) γ⁺ ψ` for the twist-two quark component, tested
against `ℓ`. Only the twist-one projection of `ψ` contributes. The transverse derivatives
are meaningful when the transported components are differentiable, as required in
`SatisfiesDiracEquationAt`. -/
def badComponentSource (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) : C :=
  (2 * Complex.I)⁻¹ •
    (Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
      let v := L.transverseProj (minkowskiMatrix μ μ • basis μ)
      deriv (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v)
        (ℓ ∘ₗ (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus)))) 0) +
      (m : ℂ) • ψ x (ℓ ∘ₗ gammaMatrix L.nMinus))

theorem badComponentSource_apply (x : Lorentz.Vector) (ℓ : Module.Dual ℂ Dirac) :
    badComponentSource L W ρ m ψ x ℓ =
      (2 * Complex.I)⁻¹ •
        (Complex.I • (∑ μ : Fin 1 ⊕ Fin 3,
          let v := L.transverseProj (minkowskiMatrix μ μ • basis μ)
          deriv (fun s : ℝ => ρ (W x (x + s • v)) (ψ (x + s • v)
            (ℓ ∘ₗ (gammaMatrix (L.transverseProj (basis μ)) * gammaMatrix L.nMinus)))) 0) +
          (m : ℂ) • ψ x (ℓ ∘ₗ gammaMatrix L.nMinus)) := (rfl)

/-- The source factors through the good projection, including in its derivative term. -/
@[simp]
theorem badComponentSource_good :
    badComponentSource L W ρ m (fun y => good L (ψ y)) =
      badComponentSource L W ρ m ψ := by
  funext x ℓ
  simp only [badComponentSource_apply, good_apply, LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp, mul_assoc, L.gammaMatrix_nMinus_mul_goodProjector]

variable {L W ρ m ψ}

/-- The local constraint `D⁺ ψ₋ = (2i)⁻¹ (i /D_T + m) γ⁺ ψ₊`, with the link based at
the point where the derivative is taken. -/
theorem SatisfiesDiracEquationAt.hasDerivAt_badComponent_zero {x : Lorentz.Vector}
    (h : SatisfiesDiracEquationAt W ρ m ψ x) (ℓ : Module.Dual ℂ Dirac) :
    HasDerivAt (fun s : ℝ => ρ (W x (x + s • L.nMinus))
      (bad L (ψ (x + s • L.nMinus)) ℓ)) (badComponentSource L W ρ m ψ x ℓ) 0 := by
  obtain ⟨D, hD, hEq⟩ := (satisfiesDiracEquationAt_iff_lightCone L W ρ m ψ).mp h
  -- Apply γ⁺ to the full equation. It kills the D⁻ term and anticommutes through /D_T.
  have ht (v : Lorentz.Vector) :
      (ℓ ∘ₗ gammaMatrix L.nMinus) ∘ₗ gammaMatrix (L.transverseProj v) =
        -(ℓ ∘ₗ (gammaMatrix (L.transverseProj v) * gammaMatrix L.nMinus)) := by
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      L.gammaMatrix_nMinus_mul_gammaMatrix_eq_neg_mul_of_plus_eq_zero
        (L.plus_transverseProj_eq_zero v), LinearMap.comp_neg]
  have hp : (ℓ ∘ₗ gammaMatrix L.nMinus) ∘ₗ gammaMatrix L.nPlus =
      (ℓ ∘ₗ L.badProjector) + (ℓ ∘ₗ L.badProjector) := by
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      L.gammaMatrix_nMinus_mul_gammaMatrix_nPlus_eq_two_smul_badProjector, two_smul ℂ,
      LinearMap.comp_add]
  have hm : (ℓ ∘ₗ gammaMatrix L.nMinus) ∘ₗ gammaMatrix L.nMinus = 0 := by
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, L.gammaMatrix_nMinus_mul_self_eq_zero,
      LinearMap.comp_zero]
  have he := hEq (ℓ ∘ₗ gammaMatrix L.nMinus)
  simp only [hp, hm, ht, map_add, map_zero, add_zero, map_neg,
    Finset.sum_neg_distrib] at he
  suffices hs : badComponentSource L W ρ m ψ x ℓ = D L.nMinus (ℓ ∘ₗ L.badProjector) by
    simp only [hs, bad_apply]
    exact hD _ _
  simp only [badComponentSource_apply, (hD _ _).deriv, ← he]
  rw [inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  module

/-- After parallel transport to a common base point, the covariant constraint is an
ordinary derivative in the light-cone parameter. -/
theorem SatisfiesDiracEquationAt.hasDerivAt_badComponent {x : Lorentz.Vector} {t : ℝ}
    (h : SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus)) (ℓ : Module.Dual ℂ Dirac) :
    HasDerivAt (fun s : ℝ => ρ (W x (x + s • L.nMinus))
      (bad L (ψ (x + s • L.nMinus)) ℓ))
      (ρ (W x (x + t • L.nMinus)) (badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ)) t := by
  -- Move the local derivative from zero to t, then compose the two collinear links.
  have hd := h.hasDerivAt_badComponent_zero (L := L) ℓ
  rw [← sub_self t] at hd
  have ht := ((ρ (W x (x + t • L.nMinus))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hd.comp_sub_const t t)
  have he (s : ℝ) : x + t • L.nMinus + (s - t) • L.nMinus = x + s • L.nMinus := by
    module
  have hρ (g k : G) (z : C) : ρ g (ρ k z) = ρ (g * k) z := by
    rw [map_mul, mul_apply_eq_comp]
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', he,
    hρ, W.apply_add_smul_add_smul, mul_inv_cancel_left] at ht
  exact ht

/-- Equal sources on the null segment and equal initial bad components determine equal
bad components at the endpoint. No integrability assumption is needed. -/
theorem badComponent_eq_of_badComponentSource_eq {χ : Lorentz.Vector → QuarkSpinor C}
    {x : Lorentz.Vector} {b : ℝ}
    (hψ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (hχ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m χ (x + t • L.nMinus))
    (hs : ∀ t ∈ Set.uIcc 0 b, badComponentSource L W ρ m ψ (x + t • L.nMinus) =
      badComponentSource L W ρ m χ (x + t • L.nMinus))
    (hb : bad L (ψ x) = bad L (χ x)) :
    bad L (ψ (x + b • L.nMinus)) = bad L (χ (x + b • L.nMinus)) := by
  refine LinearMap.ext fun ℓ => ?_
  have hd (t) (ht : t ∈ Set.uIcc 0 b) := by
    have h := ((hψ t ht).hasDerivAt_badComponent ℓ).sub ((hχ t ht).hasDerivAt_badComponent ℓ)
    rw [hs t ht, sub_self] at h
    exact h
  have bound := (convex_uIcc (𝕜 := ℝ) 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => norm_zero.le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have h₀ := LinearMap.congr_fun hb ℓ
  apply (ContinuousLinearMap.isHomeomorph_of_isUnit
    ((Group.isUnit (W x (x + b • L.nMinus))).map ρ)).injective
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at bound
  simpa only [Pi.sub_apply, zero_smul, add_zero, h₀, sub_self, sub_eq_zero] using bound

/-- Agreement of the good fields gives uniqueness of the bad component from its initial value. -/
theorem badComponent_eq_of_goodComponent_eq {χ : Lorentz.Vector → QuarkSpinor C}
    {x : Lorentz.Vector} {b : ℝ}
    (hψ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (hχ : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m χ (x + t • L.nMinus))
    (hg : (fun y => good L (ψ y)) = fun y => good L (χ y))
    (hb : bad L (ψ x) = bad L (χ x)) :
    bad L (ψ (x + b • L.nMinus)) = bad L (χ (x + b • L.nMinus)) := by
  apply badComponent_eq_of_badComponentSource_eq hψ hχ _ hb
  intro t _
  simpa only [badComponentSource_good] using
    congrFun (congrArg (badComponentSource L W ρ m) hg) (x + t • L.nMinus)

variable [CompleteSpace C]

/-- **Elimination of the twist-two quark component.** The straight-link inverse of `D⁺`
reconstructs the bad field at the end of the segment, transported to the base point, from
the initial bad component and the source of the good field. Both signs of `b` are allowed. -/
theorem badComponent_eq_add_integral {x : Lorentz.Vector} {b : ℝ}
    (h : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (ℓ : Module.Dual ℂ Dirac)
    (hi : IntervalIntegrable (fun t => ρ (W x (x + t • L.nMinus))
      (badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ)) volume 0 b) :
    ρ (W x (x + b • L.nMinus)) (bad L (ψ (x + b • L.nMinus)) ℓ) =
      bad L (ψ x) ℓ + ∫ t in (0 : ℝ)..b, ρ (W x (x + t • L.nMinus))
        (badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ) := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (h t ht).hasDerivAt_badComponent ℓ) hi
  rw [ht, zero_smul, add_zero, W.apply_self, map_one, one_apply_eq_self,
    add_sub_cancel]

/-- In light-cone gauge the longitudinal transport drops out of the inverse derivative.
The transverse links in the source remain. -/
theorem badComponent_eq_add_integral_of_isAxialGauge {x : Lorentz.Vector} {b : ℝ}
    (hW : W.IsAxialGauge L.nMinus)
    (h : ∀ t ∈ Set.uIcc 0 b, SatisfiesDiracEquationAt W ρ m ψ (x + t • L.nMinus))
    (ℓ : Module.Dual ℂ Dirac)
    (hi : IntervalIntegrable (fun t => badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ)
      volume 0 b) :
    bad L (ψ (x + b • L.nMinus)) ℓ =
      bad L (ψ x) ℓ + ∫ t in (0 : ℝ)..b,
        badComponentSource L W ρ m ψ (x + t • L.nMinus) ℓ := by
  rw [TMD.GaugeLink.isAxialGauge_iff] at hW
  simpa only [hW x, map_one, one_apply_eq_self] using
    badComponent_eq_add_integral h ℓ (by
      simpa only [hW x, map_one, one_apply_eq_self] using hi)

end EpsilonEridani.Particles.Parton.HigherTwist

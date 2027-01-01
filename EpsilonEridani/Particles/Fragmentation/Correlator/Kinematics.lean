/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Correlator.Basic
public import EpsilonEridani.Relativity.TransverseFrame

/-!
# Fragmentation kinematics

The light-cone direction and hadron momentum determine the transverse plane of a
fragmentation correlator.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Fragmentation.FragCorrelator

open Lorentz.Vector
open scoped InnerProductSpace

local notation "Transverse" => EuclideanSpace ℝ (Fin 2)

/-- Choose orthonormal coordinates on the physical transverse plane using the normalized
light-cone direction and the hadron momentum. -/
def transverseFrame {Hadron Flavor : Type*} (K : FragCorrelator Hadron Flavor) :
    TransverseFrame K.lightConeDirection K.momentum := by
  refine TransverseFrame.ofNull _ _ K.lightConeDirection_null ?_
  rw [minkowskiProduct_symm, K.lightConeDirection_normalized]
  exact one_ne_zero

open LightFront in
-- At rest, a hadron with squared mass 2 has the ordinary two Cartesian transverse directions.
example : ∃ (L : FragCorrelator Unit Unit)
    (e : TransverseFrame L.lightConeDirection L.momentum),
    L.momentum = ofLightFront 1 1 0 ∧ L.lightConeDirection = ofLightFront 0 1 0 ∧
      ∀ b : Transverse, (e.toLinearEquiv b : Lorentz.Vector) = ofLightFront 0 0 b := by
  have htime (a b : ℝ) : (ofLightFront a b 0).timeComponent = (a + b) / √2 :=
    ofLightFront_inl a b 0 0
  let L : FragCorrelator Unit Unit :=
    { hadron := (), flavor := (), scaleSq := 1
      momentum := ofLightFront 1 1 0
      lightConeDirection := ofLightFront 0 1 0
      linkPath := .stapleFuture
      momentum_future := causallyFollows_zero_iff.mpr
        ⟨by norm_num [minkowskiProduct_ofLightFront_self], by
          rw [htime]
          positivity⟩
      lightConeDirection_future := causallyFollows_zero_iff.mpr
        ⟨by norm_num only [minkowskiProduct_ofLightFront_self, norm_zero], by
          rw [htime]
          positivity⟩
      lightConeDirection_null := by
        norm_num only [minkowskiProduct_ofLightFront_self, norm_zero]
      lightConeDirection_normalized := by
        norm_num only [minkowskiProduct_ofLightFront_left, plusComponent_ofLightFront,
          minusComponent_ofLightFront, transversePart_ofLightFront, inner_zero_left] }
  refine ⟨L, TransverseFrame.ofLightFront one_ne_zero 1, rfl, rfl, ?_⟩
  intro b
  simpa only [TransverseFrame.toLinearEquiv_ofLightFront] using
    lightFrontTransverseEquiv_apply (a := 1) one_ne_zero 1 b

end EpsilonEridani.Particles.Fragmentation.FragCorrelator

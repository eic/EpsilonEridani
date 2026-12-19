/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Generalized
public import EpsilonEridani.Relativity.Causality.BasicExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Velocity.BasicExtensions

/-!
# Extensions of the generalised boosts

* A time-like vector `P` of positive energy is brought to rest by a restricted Lorentz
  transformation (`LorentzGroup.exists_mem_restricted_spatialPart_smul_eq_zero`), namely the
  generalised boost `generalizedBoost u 0` taking its velocity `u = P / √(P²)` to rest, which maps
  `u` to the rest velocity `0` (Physlib's `generalizedBoost_apply_fst`), whose spatial part
  vanishes (`Lorentz.Velocity.zero_spatialPart`). This is how an elastic transition is brought to
  its Breit frame.
* A spacelike vector can be brought to an equal-time frame by a restricted Lorentz
  transformation (`EpsilonEridani.exists_mem_restricted_timeComponent_smul_eq_zero_iff`).
  The only other vector admitting such a frame is the zero vector.
-/

public section

namespace LorentzGroup

open Lorentz Lorentz.Vector

/-- A time-like vector `P` of positive energy is brought to rest by a restricted Lorentz
transformation `Λ`: `Λ P` has no spatial part. -/
lemma exists_mem_restricted_spatialPart_smul_eq_zero {d : ℕ} {P : Vector d}
    (hPP : 0 < ⟪P, P⟫ₘ) (hP0 : 0 < P.timeComponent) :
    ∃ Λ ∈ restricted d, (Λ • P).spatialPart = 0 := by
  -- `Λ` is the generalised boost taking the velocity `u = P / m`, `m = √(P²)`, to rest
  set m := √⟪P, P⟫ₘ with hm
  have hm0 : 0 < m := Real.sqrt_pos.mpr hPP
  have hu : m⁻¹ • P ∈ Velocity d := by
    refine Velocity.mem_iff.mpr ⟨?_, ?_⟩
    · rw [minkowskiProduct_smul_self, inv_pow, hm, Real.sq_sqrt hPP.le, inv_mul_cancel₀ hPP.ne']
    · simp only [apply_smul]
      exact mul_pos (inv_pos.mpr hm0) hP0
  obtain ⟨u, hu1⟩ : ∃ u : Velocity d, u.1 = m⁻¹ • P := ⟨⟨m⁻¹ • P, hu⟩, rfl⟩
  have hP : P = m • u.1 := by
    rw [hu1, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul]
  refine ⟨generalizedBoost u 0, generalizedBoost_mem_restricted u 0, ?_⟩
  rw [hP, smul_comm (generalizedBoost u 0) m u.1, spatialPart_smul, generalizedBoost_apply_fst,
    Velocity.zero_spatialPart, _root_.smul_zero]

end LorentzGroup

namespace EpsilonEridani

open Lorentz Lorentz.Vector LorentzGroup

/-- A Lorentz vector can be brought to an equal-time frame by a proper orthochronous Lorentz
transformation exactly when it is zero or spacelike. -/
theorem exists_mem_restricted_timeComponent_smul_eq_zero_iff {d : ℕ} {v : Vector d} :
    (∃ Λ ∈ restricted d, (Λ • v).timeComponent = 0) ↔
      v = 0 ∨ causalCharacter v = .spaceLike := by
  constructor
  · rintro ⟨Λ, -, hΛ⟩
    by_cases hv : v = 0
    · exact Or.inl hv
    · exact Or.inr (by
        rw [← causalCharacter_invariant v Λ]
        exact causalCharacter_eq_spaceLike_of_timeComponent_eq_zero hΛ
          ((smul_ne_zero_iff_ne Λ).2 hv))
  · rintro (rfl | hv)
    · exact ⟨1, (restricted d).one_mem, by simp⟩
    -- Choose a future-timelike vector orthogonal to `v` and bring it to rest.
    let u := ofTimeAndSpatial (‖v.spatialPart‖ ^ 2) (v.timeComponent • v.spatialPart)
    have hvs : v.timeComponent ^ 2 < ‖v.spatialPart‖ ^ 2 := by
      have h := (spaceLike_iff_norm_sq_neg v).1 hv
      rw [minkowskiProduct_self_eq_sq_sub] at h
      linarith
    have hsp : 0 < ‖v.spatialPart‖ ^ 2 := (sq_nonneg v.timeComponent).trans_lt hvs
    have hu0 : 0 < u.timeComponent := by
      simpa only [u, timeComponent_ofTimeAndSpatial_eq] using hsp
    have hu : 0 < ⟪u, u⟫ₘ := by
      rw [minkowskiProduct_self_eq_sq_sub]
      simp only [u, timeComponent_ofTimeAndSpatial_eq, spatialPart_ofTimeAndSpatial_eq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [mul_pos hsp (sub_pos.mpr hvs)]
    have huv : ⟪u, v⟫ₘ = 0 := by
      rw [minkowskiProduct_eq_timeComponent_spatialPart]
      simp only [u, timeComponent_ofTimeAndSpatial_eq, spatialPart_ofTimeAndSpatial_eq,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    obtain ⟨Λ, hΛ, hrest⟩ := exists_mem_restricted_spatialPart_smul_eq_zero hu hu0
    refine ⟨Λ, hΛ, ?_⟩
    have hsquare := minkowskiProduct_invariant u u Λ
    rw [minkowskiProduct_self_eq_sq_sub, hrest, norm_zero] at hsquare
    have htime : (Λ • u).timeComponent ≠ 0 := by
      intro h
      simp [h] at hsquare
      linarith
    have horth := minkowskiProduct_invariant u v Λ
    rw [huv, minkowskiProduct_eq_timeComponent_spatialPart, hrest, inner_zero_left,
      sub_zero] at horth
    exact (mul_eq_zero.mp horth).resolve_left htime

end EpsilonEridani

/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Domain
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront

/-!
# Inclusive DIS kinematic domain with a massive target

With massless leptons and fixed `S = 2 P·k > 0`, the elastic threshold gives `0 < x ≤ 1`.
The outgoing lepton mass shell restricts the hard scale further, to
`Q² / x + M² Q² / S ≤ S`. At equality the outgoing lepton has zero transverse momentum
and travels opposite to the incoming lepton. The bound is attained, and every positive
hard scale below it is attainable for each allowed `x`.

The conventions for the invariants are those of Mo and Tsai, *Radiative corrections to elastic
and inelastic ep and μp scattering*, Rev. Mod. Phys. **41** (1969) 205, §II. The realization
uses `LightFront.ofLightFront` with the transverse norm fixed by the outgoing mass shell.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics

open Lorentz Lorentz.Vector EpsilonEridani.LightFront
open Set

/-- The domain of `(x, Q²)` for inclusive scattering of a massless lepton from a target of
mass `M`, at lepton-target invariant `S = 2 P·k`. -/
def massiveTargetKinematicDomain (S M : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 ∧ z.2 / z.1 + M ^ 2 * z.2 / S ≤ S}

@[simp]
lemma mem_massiveTargetKinematicDomain {S M : ℝ} {z : ℝ × ℝ} :
    z ∈ massiveTargetKinematicDomain S M ↔
      0 < z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 ∧ z.2 / z.1 + M ^ 2 * z.2 / S ≤ S := (Iff.rfl)

/-- At fixed positive beam invariant and allowed Bjorken fraction, the hard scale runs up to
and includes `x S² / (S + x M²)`. -/
theorem mem_massiveTargetKinematicDomain_iff_Q2_mem_Ioc {S M x Q2 : ℝ} (hS : 0 < S)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    (x, Q2) ∈ massiveTargetKinematicDomain S M ↔
      Q2 ∈ Ioc 0 (x * S ^ 2 / (S + x * M ^ 2)) := by
  have hx₀ : 0 < x := hx.1
  have hden : 0 < S + x * M ^ 2 := by positivity
  have hclear : (S - (Q2 / x + M ^ 2 * Q2 / S)) * (x * S) =
      x * S ^ 2 - Q2 * (S + x * M ^ 2) := by
    field_simp
  simp only [mem_massiveTargetKinematicDomain, mem_Ioc, hx.1, hx.2, true_and]
  refine and_congr_right fun _ => ?_
  calc
    _ ↔ 0 ≤ (S - (Q2 / x + M ^ 2 * Q2 / S)) * (x * S) := by
      rw [mul_nonneg_iff_of_pos_right (mul_pos hx₀ hS), sub_nonneg]
    _ ↔ _ := by rw [hclear, sub_nonneg, le_div_iff₀ hden]

/-- At fixed positive `S` a nonzero target mass tightens the inclusive bound on `Q²`. -/
theorem massiveTargetKinematicDomain_ssubset_kinematicDomain {S M : ℝ} (hS : 0 < S)
    (hM : M ≠ 0) : massiveTargetKinematicDomain S M ⊂ kinematicDomain S := by
  refine ssubset_of_subset_of_ne ?_ ?_
  · intro z hz
    obtain ⟨hx, hx₁, hQ, hbound⟩ := mem_massiveTargetKinematicDomain.mp hz
    have hmass : 0 ≤ M ^ 2 * z.2 / S := by positivity
    refine mem_kinematicDomain.mpr ⟨hx, hx₁, hQ, ?_⟩
    simpa [mul_comm] using (div_le_iff₀ hx).mp (show z.2 / z.1 ≤ S by linarith)
  · intro heq
    have hed : (1, S) ∈ kinematicDomain S := by simp [hS]
    rw [← heq, mem_massiveTargetKinematicDomain] at hed
    have hmass : 0 < M ^ 2 * S / S := by positivity
    simp only [div_one] at hed
    linarith [hed.2.2.2]

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

private theorem massiveTarget_lightFront_invariants {a b M : ℝ} (ha : a ≠ 0)
    {K : DisKinematics (Vector 3)} (hp : K.p = ofLightFront a (M ^ 2 / (2 * a)) 0)
    (hk : K.k = ofLightFront 0 b 0) (hn : minkowskiProduct K.kPrime K.kPrime = 0) :
    K.M2 η = M ^ 2 ∧ K.Q2 η = 2 * b * K.kPrime.plusComponent ∧
      2 * η K.p K.q =
        2 * a * b - 2 * a * K.kPrime.minusComponent - M ^ 2 / a * K.kPrime.plusComponent := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DisKinematics.M2_def, ContinuousLinearMap.toBilinForm_apply, hp]
    simpa using minkowskiProduct_ofLightFront_onShell_self ha (M ^ 2) 0
  · rw [DisKinematics.Q2_def, K.q_eq_sub, Bilin.apply_sub_self η
      (⟨fun _ _ => minkowskiProduct_symm _ _⟩)]
    simp [ContinuousLinearMap.toBilinForm_apply, hk, hn]
    ring
  · rw [K.q_eq_sub, map_sub, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, hp, hk]
    simp
    ring

/-- At fixed collinear incoming momenta with positive light-front components `P⁺ = a` and
`k⁻ = b`, domain membership is equivalent to realization by a future-directed massless
outgoing lepton, with spacelike transfer and inclusive hadronic mass at or above threshold.
The incoming target has mass squared `M²` and `S = 2 a b`. -/
theorem mem_massiveTargetKinematicDomain_iff_exists {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℝ × ℝ} :
    z ∈ massiveTargetKinematicDomain (2 * a * b) M ↔
      ∃ K : DisKinematics (Vector 3),
        K.p = ofLightFront a (M ^ 2 / (2 * a)) 0 ∧ K.k = ofLightFront 0 b 0 ∧
        minkowskiProduct K.kPrime K.kPrime = 0 ∧ 0 < K.kPrime.timeComponent ∧
        M ^ 2 ≤ K.W2 η ∧ 0 < K.Q2 η ∧ (K.xBj η, K.Q2 η) = z := by
  have hη : LinearMap.BilinForm.IsSymm η := ⟨fun _ _ => minkowskiProduct_symm _ _⟩
  have h2b : 0 < 2 * b := by positivity
  have hS : 0 < 2 * a * b := by positivity
  constructor
  · intro hz
    obtain ⟨hx, hx₁, hQ, hbound⟩ := mem_massiveTargetKinematicDomain.mp hz
    -- The invariants fix the two longitudinal components of the final lepton.
    let c := z.2 / (2 * b)
    let d := (2 * a * b - z.2 / z.1 - M ^ 2 * z.2 / (2 * a * b)) / (2 * a)
    have hc : 0 < c := div_pos hQ h2b
    have hd : 0 ≤ d := div_nonneg (by linarith) (by positivity)
    let t := EuclideanSpace.single (0 : Fin 2) (√(2 * c * d))
    let p := ofLightFront a (M ^ 2 / (2 * a)) 0
    let k := ofLightFront 0 b 0
    let k' := ofLightFront c d t
    let K : DisKinematics (Vector 3) := ⟨p, p + (k - k'), k, k', k - k', rfl⟩
    have ht : ‖t‖ ^ 2 = 2 * c * d := by
      simp [t, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : 0 ≤ 2 * c * d)]
    have hn : minkowskiProduct k' k' = 0 := by
      simp [k', ht]
    have htime : 0 < k'.timeComponent := by
      simp only [timeComponent, k', ofLightFront_inl]
      positivity
    obtain ⟨hmass, hvirtuality, htransfer⟩ :=
      massiveTarget_lightFront_invariants ha.ne' (K := K) (M := M) rfl rfl hn
    have hq : K.Q2 η = z.2 := by
      rw [hvirtuality]
      simp only [K, k', plusComponent_ofLightFront, c]
      exact mul_div_cancel₀ _ h2b.ne'
    have hpq : 2 * η K.p K.q = z.2 / z.1 := by
      simp only [K, k', plusComponent_ofLightFront, minusComponent_ofLightFront] at htransfer
      rw [htransfer]
      dsimp [c, d]
      field_simp [ha.ne', hb.ne', hx.ne']
      ring
    have hthreshold : K.M2 η ≤ K.W2 η := by
      refine (K.M2_le_W2_iff_Q2_le_two_mul_pq η hη).2 ?_
      rw [hq, hpq, le_div_iff₀ hx]
      nlinarith
    refine ⟨K, rfl, rfl, hn, htime, hmass ▸ hthreshold, hq.symm ▸ hQ, ?_⟩
    apply Prod.ext _ hq
    rw [K.xBj_def, hq, hpq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hQ.ne']
  · rintro ⟨K, hp, hk, hn, -, hW, hQ, rfl⟩
    -- A null lepton with positive plus component has nonnegative minus component.
    obtain ⟨hmass, hq, htransfer⟩ := massiveTarget_lightFront_invariants ha.ne' hp hk hn
    have hW' : K.M2 η ≤ K.W2 η := hmass.symm ▸ hW
    have hpq := K.pq_pos_of_M2_le_W2 η hη hQ hW'
    have hx := K.xBj_pos η hQ hpq
    have hx₁ := (K.M2_le_W2_iff_xBj_le_one η hη hpq).mp hW'
    have hc : 0 < K.kPrime.plusComponent :=
      pos_of_mul_pos_right (hq ▸ hQ) h2b.le
    have hd : 0 ≤ K.kPrime.minusComponent := by
      rw [minkowskiProduct_self_eq_lightFront] at hn
      nlinarith [sq_nonneg ‖K.kPrime.transversePart‖]
    have hdivide : K.Q2 η / K.xBj η = 2 * η K.p K.q := by
      rw [K.xBj_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hQ.ne']
    have hmassTerm : M ^ 2 * K.Q2 η / (2 * a * b) =
        M ^ 2 / a * K.kPrime.plusComponent := by
      rw [hq]
      field_simp [ha.ne', hb.ne']
    apply mem_massiveTargetKinematicDomain.mpr
    refine ⟨hx, hx₁, hQ, ?_⟩
    rw [hdivide, hmassTerm, htransfer]
    nlinarith [mul_nonneg ha.le hd]

end EpsilonEridani.QFT.Scattering.DIS.Kinematics

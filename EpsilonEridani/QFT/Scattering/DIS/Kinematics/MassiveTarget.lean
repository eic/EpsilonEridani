/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Domain
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Inclusive DIS kinematic domain with a massive target

With massless leptons and fixed `S = 2 P·k > 0`, the elastic threshold gives `0 < x ≤ 1`.
The outgoing lepton mass shell restricts the hard scale to `Q² / x + M² Q² / S ≤ S` in any frame.
In the collinear beam frame, every positive hard scale up to the bound is attainable for each
allowed `x`. At equality the outgoing lepton has zero transverse momentum and travels opposite
to the incoming lepton.

The conventions for the invariants are those of Mo and Tsai, *Radiative corrections to elastic
and inelastic ep and μp scattering*, Rev. Mod. Phys. **41** (1969) 205, §II. The realization
uses `LightFront.ofLightFront` with the transverse norm fixed by the outgoing mass shell.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics

open Lorentz Lorentz.Vector EpsilonEridani.LightFront
open Set

/-- The domain of `(x, Q²)` for inclusive scattering of a massless lepton from a target of
mass `M`, at positive lepton-target invariant `S = 2 P·k`. -/
def massiveTargetKinematicDomain (S M : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < S ∧ 0 < z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 ∧ z.2 / z.1 + M ^ 2 * z.2 / S ≤ S}

@[simp]
lemma mem_massiveTargetKinematicDomain {S M : ℝ} {z : ℝ × ℝ} :
    z ∈ massiveTargetKinematicDomain S M ↔
      0 < S ∧ 0 < z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 ∧ z.2 / z.1 + M ^ 2 * z.2 / S ≤ S := (Iff.rfl)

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
  simp only [mem_massiveTargetKinematicDomain, mem_Ioc, hS, hx.1, hx.2, true_and]
  refine and_congr_right fun _ => ?_
  calc
    _ ↔ 0 ≤ (S - (Q2 / x + M ^ 2 * Q2 / S)) * (x * S) := by
      rw [mul_nonneg_iff_of_pos_right (mul_pos hx₀ hS), sub_nonneg]
    _ ↔ _ := by rw [hclear, sub_nonneg, le_div_iff₀ hden]

/-- The massive-target domain is nonempty exactly when the beam invariant is positive. -/
theorem massiveTargetKinematicDomain_nonempty_iff {S M : ℝ} :
    (massiveTargetKinematicDomain S M).Nonempty ↔ 0 < S := by
  refine ⟨fun ⟨z, hz⟩ => (mem_massiveTargetKinematicDomain.mp hz).1, fun hS => ?_⟩
  have hx : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨(1, 1 * S ^ 2 / (S + 1 * M ^ 2)), ?_⟩
  exact (mem_massiveTargetKinematicDomain_iff_Q2_mem_Ioc hS hx).2 ⟨by positivity, le_rfl⟩

/-- The finite-mass bound implies the inclusive bound for any target mass. -/
theorem massiveTargetKinematicDomain_subset_kinematicDomain {S M : ℝ} :
    massiveTargetKinematicDomain S M ⊆ kinematicDomain S := by
  intro z hz
  obtain ⟨hS, hx, hx₁, hQ, hbound⟩ := mem_massiveTargetKinematicDomain.mp hz
  have hmass : 0 ≤ M ^ 2 * z.2 / S := by positivity
  refine mem_kinematicDomain.mpr ⟨hx, hx₁, hQ, ?_⟩
  simpa [mul_comm] using (div_le_iff₀ hx).mp (show z.2 / z.1 ≤ S by linarith)

/-- At zero target mass, the finite-mass domain reduces to the inclusive domain. -/
@[simp] theorem massiveTargetKinematicDomain_zero (S : ℝ) :
    massiveTargetKinematicDomain S 0 = kinematicDomain S := by
  refine Subset.antisymm massiveTargetKinematicDomain_subset_kinematicDomain ?_
  intro z hz
  obtain ⟨hx, hx₁, hQ, hbound⟩ := mem_kinematicDomain.mp hz
  have hS : 0 < S := kinematicDomain_nonempty_iff.mp ⟨z, hz⟩
  refine mem_massiveTargetKinematicDomain.mpr ⟨hS, hx, hx₁, hQ, ?_⟩
  simp only [zero_pow two_ne_zero, zero_mul, zero_div, add_zero, div_le_iff₀ hx, mul_comm S]
  exact hbound

/-- At fixed positive `S` a nonzero target mass tightens the inclusive bound on `Q²`. -/
theorem massiveTargetKinematicDomain_ssubset_kinematicDomain {S M : ℝ} (hS : 0 < S)
    (hM : M ≠ 0) : massiveTargetKinematicDomain S M ⊂ kinematicDomain S := by
  refine ssubset_of_subset_of_ne massiveTargetKinematicDomain_subset_kinematicDomain ?_
  intro heq
  have hed : (1, S) ∈ kinematicDomain S := by simp [hS]
  rw [← heq, mem_massiveTargetKinematicDomain] at hed
  have hmass : 0 < M ^ 2 * S / S := by positivity
  simp only [div_one] at hed
  linarith [hed.2.2.2.2]

namespace DisKinematics

private lemma massiveTarget_bound_iff {V : Type} [AddCommGroup V] [Module ℝ V]
    (g : Bilin V) (K : DisKinematics V) {M : ℝ} (hQ : 0 < K.Q2 g)
    (hpk : 0 < g K.p K.k) (hpq : 0 < g K.p K.q) :
    K.Q2 g / K.xBj g + M ^ 2 * K.Q2 g / (2 * g K.p K.k) ≤ 2 * g K.p K.k ↔
      K.yInel g * (1 + K.xBj g * M ^ 2 / (2 * g K.p K.k)) ≤ 1 := by
  have hS : 0 < 2 * g K.p K.k := by positivity
  rw [← div_le_one hS]
  have hnormalize :
      (K.Q2 g / K.xBj g + M ^ 2 * K.Q2 g / (2 * g K.p K.k)) / (2 * g K.p K.k) =
        K.yInel g * (1 + K.xBj g * M ^ 2 / (2 * g K.p K.k)) := by
    rw [K.Q2_div_xBj g hQ.ne', K.yInel_def, K.xBj_def]
    field_simp
  rw [hnormalize]

/-- At positive beam invariant and hard scale, membership is equivalent to the elastic
threshold and the finite-mass inelasticity bound. -/
theorem invariants_mem_massiveTargetKinematicDomain_iff {V : Type} [AddCommGroup V] [Module ℝ V]
    (g : Bilin V) (hg : g.IsSymm) (K : DisKinematics V) {M : ℝ}
    (hQ : 0 < K.Q2 g) (hpk : 0 < g K.p K.k) :
    (K.xBj g, K.Q2 g) ∈ massiveTargetKinematicDomain (2 * g K.p K.k) M ↔
      K.M2 g ≤ K.W2 g ∧ K.yInel g * (1 + K.xBj g * M ^ 2 / (2 * g K.p K.k)) ≤ 1 := by
  constructor
  · rintro ⟨-, hx, hx₁, -, hbound⟩
    have hpq := (K.xBj_pos_iff g hQ).mp hx
    exact ⟨(K.M2_le_W2_iff_xBj_le_one g hg hpq).mpr hx₁,
      (massiveTarget_bound_iff g K hQ hpk hpq).mp hbound⟩
  · rintro ⟨hW, hy⟩
    have hpq := K.pq_pos_of_M2_le_W2 g hg hQ hW
    exact ⟨by positivity, K.xBj_pos g hQ hpq, (K.M2_le_W2_iff_xBj_le_one g hg hpq).mp hW, hQ,
      (massiveTarget_bound_iff g K hQ hpk hpq).mpr hy⟩

local notation "η" => ContinuousLinearMap.toBilinForm minkowskiProduct

/-- For massless leptons, a spacelike transfer and a hadronic mass at or above the elastic
threshold put the invariants in the massive-target domain in any Lorentz frame. -/
theorem invariants_mem_massiveTargetKinematicDomain {d : ℕ} (K : DisKinematics (Vector d)) {M : ℝ}
    (hp : η K.p K.p = M ^ 2) (hk : η K.k K.k = 0) (hk' : η K.kPrime K.kPrime = 0)
    (hpk : 0 < η K.p K.k) (hQ : 0 < K.Q2 η) (hW : M ^ 2 ≤ K.W2 η) :
    (K.xBj η, K.Q2 η) ∈ massiveTargetKinematicDomain (2 * η K.p K.k) M := by
  have hg := isSymm_toBilinForm_minkowskiProduct (d := d)
  have hthreshold : K.M2 η ≤ K.W2 η := by
    rwa [K.M2_def, hp]
  have hQeq : K.Q2 η = 2 * η K.k K.kPrime := by
    rw [K.Q2_def, K.q_eq_sub, Bilin.apply_sub_self η hg, hk, hk']
    ring
  have hkk' : 0 < η K.k K.kPrime := by linarith
  -- Subtract a multiple of the target so the resulting vector is orthogonal to the null beam.
  let w := (η K.p K.k) • K.kPrime - (η K.k K.kPrime) • K.p
  have hw : η K.k w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, hg.eq K.k K.p]
    ring
  have hk₀ : K.k ≠ 0 := by
    intro heq
    simp [heq] at hpk
  have hsq : η w w ≤ 0 :=
    minkowskiProduct_self_nonpos_of_causal_of_orthogonal w hk.ge hk₀ hw
  dsimp only [w] at hsq
  rw [Bilin.apply_sub_self η hg] at hsq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hk', hp, hg.eq K.kPrime K.p] at hsq
  have hprod : η K.k K.kPrime * M ^ 2 ≤ 2 * η K.p K.k * η K.p K.kPrime := by
    apply (mul_le_mul_iff_right₀ hkk').mp
    linear_combination hsq
  have hpq : η K.p K.q = η K.p K.k - η K.p K.kPrime := by rw [K.q_eq_sub, map_sub]
  have hS : 0 < 2 * η K.p K.k := by positivity
  refine (K.invariants_mem_massiveTargetKinematicDomain_iff η hg hQ hpk).mpr
    ⟨hthreshold, (massiveTarget_bound_iff η K hQ hpk
      (K.pq_pos_of_M2_le_W2 η hg hQ hthreshold)).mp ?_⟩
  rw [K.Q2_div_xBj η hQ.ne', add_comm, ← le_sub_iff_add_le, div_le_iff₀ hS, hQeq, hpq]
  linear_combination 2 * hprod

end DisKinematics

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
      isSymm_toBilinForm_minkowskiProduct]
    simp [ContinuousLinearMap.toBilinForm_apply, hk, hn]
    ring
  · rw [K.q_eq_sub, map_sub, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.toBilinForm_apply, hp, hk]
    simp
    ring

private theorem exists_of_mem_massiveTargetKinematicDomain {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℝ × ℝ} (hz : z ∈ massiveTargetKinematicDomain (2 * a * b) M) :
    ∃ K : DisKinematics (Vector 3),
      K.p = ofLightFront a (M ^ 2 / (2 * a)) 0 ∧ K.k = ofLightFront 0 b 0 ∧
      minkowskiProduct K.kPrime K.kPrime = 0 ∧ 0 < K.kPrime.timeComponent ∧
      M ^ 2 ≤ K.W2 η ∧ 0 < K.Q2 η ∧ (K.xBj η, K.Q2 η) = z := by
  have h2b : 0 < 2 * b := by positivity
  obtain ⟨-, hx, hx₁, hQ, hbound⟩ := mem_massiveTargetKinematicDomain.mp hz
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
    refine (K.M2_le_W2_iff_Q2_le_two_mul_pq η isSymm_toBilinForm_minkowskiProduct).2 ?_
    rw [hq, hpq, le_div_iff₀ hx]
    nlinarith
  refine ⟨K, rfl, rfl, hn, htime, hmass ▸ hthreshold, hq.symm ▸ hQ, ?_⟩
  apply Prod.ext _ hq
  rw [K.xBj_def, hq, hpq, div_div_cancel₀ hQ.ne']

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
  refine ⟨exists_of_mem_massiveTargetKinematicDomain ha hb, ?_⟩
  rintro ⟨K, hp, hk, hn, -, hW, hQ, rfl⟩
  have hp₂ : η K.p K.p = M ^ 2 := by
    rw [ContinuousLinearMap.toBilinForm_apply, hp]
    simpa using minkowskiProduct_ofLightFront_onShell_self ha.ne' (M ^ 2) 0
  have hpk : η K.p K.k = a * b := by
    rw [ContinuousLinearMap.toBilinForm_apply, hp, hk]
    simp
  have hk₂ : η K.k K.k = 0 := by
    rw [ContinuousLinearMap.toBilinForm_apply, hk]
    simp
  have hpk₀ : 0 < η K.p K.k := hpk.symm ▸ mul_pos ha hb
  have hS : 2 * η K.p K.k = 2 * a * b := by rw [hpk, mul_assoc]
  rw [← hS]
  exact K.invariants_mem_massiveTargetKinematicDomain hp₂ hk₂ hn hpk₀ hQ hW

end EpsilonEridani.QFT.Scattering.DIS.Kinematics

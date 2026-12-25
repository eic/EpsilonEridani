/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TailSupport.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.IsotropicPairings

/-!
# The electron-method tail region

At a fixed electron-method reconstruction, write `a = p·(k - k')` and
`Q²_e = -(k - k')²`. A photon with target contraction `u = p·ℓ` leaves the true energy
transfer `a - u`. It changes the virtuality by `2 (k - k')·ℓ`. In the target rest frame
the angular range of this second contraction is the full range from parallel to antiparallel
spatial momenta. The hadronic mass threshold clips this range at `Q² ≤ 2 (a - u)`.

The resulting inequalities characterize the support for arbitrary photon directions, with the
incoming and scattered lepton on the same mass shell. The underlying momentum-transfer identities
are those used for the electron-method tail in Mo and Tsai, *Radiative corrections to elastic and
inelastic ep and μp scattering*, Rev. Mod. Phys. **41** (1969) 205.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics

open RadiativeEvent

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private theorem apply_transfer_sq_div_sub_eq (g : Bilin V) (k p kPrime : V) :
    g p (k - kPrime) ^ 2 / g p p - g (k - kPrime) (k - kPrime) =
      g p (k - kPrime) ^ 2 / g p p + (electronMethod g k p kPrime).Q2 := by
  rw [electronMethod_Q2, sub_eq_add_neg]

/-- Every point of the electron-method tail has a photon contraction `u` within the energy
cutoff and the measured target-frame transfer. Its true invariants satisfy the hadronic mass
threshold and the angular bound for that contraction, for either emission line. -/
theorem exists_photon_contraction_of_mem_tailSupport_electronMethod
    {g : Bilin V} (hg : g.IsSymm) {k p kPrime : V}
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    {l : EmissionLine} {ω : ℝ} {t : TrueInvariants}
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
      (electronMethod g k p kPrime)) :
    let a := g p (k - kPrime)
    let Qe := (electronMethod g k p kPrime).Q2
    ∃ u ∈ Set.Icc 0 ω, u ≤ a ∧ t.Q2 ≤ 2 * (a - u) ∧
        ((t.Q2 - Qe) / 2 - a * u / g p p) ^ 2 ≤ (a ^ 2 / g p p + Qe) * (u ^ 2 / g p p) ∧
        t.x = t.Q2 / (2 * (a - u)) ∧
        t.y = (a - u) / (g p k - if l = .initialState then u else 0) := by
  dsimp only
  obtain ⟨e, he, hr, rfl⟩ := mem_tailSupport_iff.1 ht
  have hν := apply_pX_sub_p_nonneg_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨hek, hep, -, -, hll, hu0, huω, -, hW⟩ := mem_tailEvents_iff.1 he
  have ha : g p (e.k - e.kPrime) = g p (k - kPrime) := by
    have hy := congrArg ReconstructedInvariants.y hr
    have hpk_event : g e.p e.k ≠ 0 := by simpa only [hek, hep] using hpk.ne'
    calc
      _ = (electronMethod g e.k e.p e.kPrime).y * g p k := by
        simpa only [hek, hep] using
          (electronMethod_y_mul_apply g e.k e.p e.kPrime hpk_event).symm
      _ = _ := by rw [hy, electronMethod_y_mul_apply g k p kPrime hpk.ne']
  have htransfer : g e.p (e.pX - e.p) = g p (k - kPrime) - g p e.photon := by
    rw [e.pX_sub_p_eq_k_sub_kPrime_sub_photon, map_sub (g e.p), hep, ha]
  have hQe := congrArg ReconstructedInvariants.Q2 hr
  have hdot : g (e.k - e.kPrime) e.photon =
      ((e.trueInvariants g l).Q2 - (electronMethod g k p kPrime).Q2) / 2 := by
    rw [e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l hll, hQe]
    ring
  have hangle := sub_apply_mul_div_sq_le_of_isotropic hg hp hneg (q := e.k - e.kPrime) hll
  refine ⟨g p e.photon, ⟨hu0, huω⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hep, htransfer] at hν
    exact sub_nonneg.mp hν
  · rw [e.apply_pX_self g hg l, htransfer, hep] at hW
    linarith
  · have hD : g p (e.k - e.kPrime) ^ 2 / g p p - g (e.k - e.kPrime) (e.k - e.kPrime) =
        g p (k - kPrime) ^ 2 / g p p + (electronMethod g k p kPrime).Q2 := by
      have hQe' : (electronMethod g e.k p e.kPrime).Q2 =
          (electronMethod g k p kPrime).Q2 := by simpa only [hep] using hQe
      rw [apply_transfer_sq_div_sub_eq, ha, hQe']
    rw [hD] at hangle
    simpa only [ha, hdot] using hangle
  · rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, htransfer]
  · rw [trueInvariants_y_eq_apply_k_sub_kPrime_sub_div, hep, ha, hek]

/-- At the reconstruction of a measured on-shell lepton of positive target-frame energy and
spacelike transfer, the electron-method tail support consists exactly of the points obtained by
choosing a photon contraction `u` in `[0, ω]`, with `u ≤ a = p·(k - k')`. Writing
`c = (Q² - Q²_e)/2`, the angular restriction is
`(c - a u / p²)² ≤ (a² / p² + Q²_e) (u² / p²)`. The hadronic mass restriction is
`Q² ≤ 2 (a - u)`, and `x` and `y` are formed from that remaining transfer. The angular
and hadronic restrictions on `(x, Q²)` apply to either emitting line. -/
theorem mem_tailSupport_electronMethod_iff [FiniteDimensional ℝ V]
    {g : Bilin V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : 2 < Module.finrank ℝ V) {k p kPrime : V}
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hQ : 0 < (electronMethod g k p kPrime).Q2)
    {l : EmissionLine} {ω : ℝ} {t : TrueInvariants} :
    let a := g p (k - kPrime)
    let Qe := (electronMethod g k p kPrime).Q2
    t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime) ↔
      ∃ u ∈ Set.Icc 0 ω, u ≤ a ∧ t.Q2 ≤ 2 * (a - u) ∧
        ((t.Q2 - Qe) / 2 - a * u / g p p) ^ 2 ≤ (a ^ 2 / g p p + Qe) * (u ^ 2 / g p p) ∧
        t.x = t.Q2 / (2 * (a - u)) ∧
        t.y = (a - u) / (g p k - if l = .initialState then u else 0) := by
  refine ⟨exists_photon_contraction_of_mem_tailSupport_electronMethod hg hp hneg, ?_⟩
  rintro ⟨u, hu, hua, hW, hangle, hx, hy⟩
  have hqe : 0 < g p (k - kPrime) ^ 2 / g p p - g (k - kPrime) (k - kPrime) := by
    rw [apply_transfer_sq_div_sub_eq]
    exact add_pos_of_nonneg_of_pos (by positivity) hQ
  rw [← apply_transfer_sq_div_sub_eq] at hangle
  obtain ⟨photon, hll, hpl, hql⟩ :=
    (exists_isotropic_with_pairings_iff hg hnd hdim hp hneg hqe).2 hangle
  have hQ2 : (electronMethod g k p kPrime).Q2 + 2 * g (k - kPrime) photon = t.Q2 := by
    rw [hql]
    ring
  obtain ⟨e, he, hekp, -, -, -, ht⟩ := exists_mem_tailEvents_of_photon hg l hk' hpk' hp hll
    (by simpa only [hpl] using hu) (by rwa [hpl]) (by rwa [hQ2, hpl])
  obtain ⟨hek, hep, -⟩ := mem_tailEvents_iff.1 he
  refine mem_tailSupport_iff.2 ⟨e, he, by rw [hek, hep, hekp], ht.trans ?_⟩
  rw [hQ2, hpl]
  ext
  · exact hx.symm
  · rfl
  · exact hy.symm

/-- For `x > 0` and `Q² > 0`, the electron-method tail reaches `(x, Q²)` exactly when
`x ≤ 1` and the unique required photon energy and angular contraction are allowed.
The required photon contraction is `u = a - Q²/(2x)`. The test is independent of which
lepton line radiates. -/
theorem exists_mem_tailSupport_electronMethod_x_Q2_iff [FiniteDimensional ℝ V]
    {g : Bilin V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (hdim : 2 < Module.finrank ℝ V) {k p kPrime : V}
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hQe : 0 < (electronMethod g k p kPrime).Q2)
    {l : EmissionLine} {ω x Q2 : ℝ} (hx : 0 < x) (hQ : 0 < Q2) :
    let a := g p (k - kPrime)
    let Qe := (electronMethod g k p kPrime).Q2
    let u := a - Q2 / (2 * x)
    (∃ t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime), t.x = x ∧ t.Q2 = Q2) ↔
      x ≤ 1 ∧ u ∈ Set.Icc 0 ω ∧
        ((Q2 - Qe) / 2 - a * u / g p p) ^ 2 ≤ (a ^ 2 / g p p + Qe) * (u ^ 2 / g p p) := by
  dsimp only
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩
    obtain ⟨u, hu, -, hW, hangle, htx, -⟩ :=
      exists_photon_contraction_of_mem_tailSupport_electronMethod hg hp hneg ht
    have hν : 0 < 2 * (g p (k - kPrime) - u) := hQ.trans_le hW
    have hu_eq : g p (k - kPrime) - t.Q2 / (2 * t.x) = u := by
      have heq := (eq_div_iff hν.ne').1 htx
      have hquot : t.Q2 / (2 * t.x) = g p (k - kPrime) - u :=
        (div_eq_iff (by positivity)).2 (by linear_combination -heq)
      rw [hquot]
      ring
    refine ⟨?_, hu_eq.symm ▸ hu, hu_eq.symm ▸ hangle⟩
    rw [htx, div_le_one hν]
    exact hW
  · rintro ⟨hx1, hu, hangle⟩
    let a := g p (k - kPrime)
    let ν := Q2 / (2 * x)
    let u := a - ν
    have hν : 0 < ν := div_pos hQ (by positivity)
    have hQu : Q2 = 2 * ν * x := by
      dsimp only [ν]
      field_simp [hx.ne']
    have huv : g p (k - kPrime) - u = ν := sub_sub_cancel a ν
    have h2ν : 0 < 2 * ν := by positivity
    let t : TrueInvariants := ⟨x, Q2, ν / (g p k - if l = .initialState then u else 0)⟩
    refine ⟨t, (mem_tailSupport_electronMethod_iff hg hnd hdim hp hneg hk' hpk' hQe).2
      ⟨u, hu, sub_le_self _ hν.le, ?_, hangle, ?_, ?_⟩, rfl, rfl⟩
    · simp only [t, huv]
      exact hQu.trans_le (mul_le_of_le_one_right h2ν.le hx1)
    · simp only [t, huv]
      exact (eq_div_iff h2ν.ne').2 (by rw [hQu]; ring)
    · simp only [t, huv]

end EpsilonEridani.QFT.Scattering.DIS.Kinematics

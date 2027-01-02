/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TailSupport.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.IsotropicPairings
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection

/-!
# The electron-method tail region

At a fixed electron-method reconstruction, write `a = p·(k - k')` and
`Q²_e = -(k - k')²`. A photon with target contraction `u = p·ℓ` leaves the true transfer
with target contraction `a - u` and target-rest-frame energy `(a - u) / √(p²)`. It changes
the virtuality by `2 (k - k')·ℓ`.

For a symmetric form with image of rank at least three, a timelike target, and a negative
semidefinite target orthogonal complement, the angular endpoints correspond to parallel and
antiparallel spatial projections modulo the radical of the restricted form, when both projections
have positive squared length in the negative of the form. The pairing interval collapses to one
value when either squared length vanishes, including at the zero-photon endpoint. The hadronic mass
threshold clips this range at `Q² ≤ 2 (a - u)`. The characterization also requires
`0 ≤ u ≤ ω`, `u ≤ a`, `x = Q² / (2 (a - u))` and `y = (a - u) / (p·k_eff)`, where
`k_eff = k - ℓ` for initial-state emission and `k_eff = k` for final-state emission. When `a = u`,
Lean's division convention gives `x = 0`. The criterion assumes the incoming and scattered
leptons are on the same mass shell and the scattered lepton has positive target contraction.
The momentum-transfer identities are those used for the electron-method tail in Mo and Tsai,
*Radiative corrections to elastic and inelastic ep and μp scattering*,
Rev. Mod. Phys. **41** (1969) 205.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Kinematics

open RadiativeEvent

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- If the form is symmetric and negative semidefinite on the orthogonal complement of the
timelike target, every point of the electron-method tail has a photon contraction satisfying
`0 ≤ p·ℓ ≤ ω` and `p·ℓ ≤ y_e (p·k)`, where `y_e` is the reconstructed inelasticity.
Dividing the contractions by `√(p²)` gives the
target-rest-frame energies. The true invariants satisfy the hadronic mass threshold and the
angular bound for that contraction, for either emission line. -/
theorem exists_mem_Icc_of_mem_tailSupport_electronMethod
    {g : Bilin V} (hg : g.IsSymm) {k p : V}
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    {l : EmissionLine} {ω : ℝ} {r : ReconstructedInvariants} {t : TrueInvariants}
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω r) :
    let a := r.y * g p k
    let Qe := r.Q2
    ∃ u ∈ Set.Icc 0 ω, u ≤ a ∧ t.Q2 ≤ 2 * (a - u) ∧
        ((t.Q2 - Qe) / 2 - a * u / g p p) ^ 2 ≤ (a ^ 2 / g p p + Qe) * (u ^ 2 / g p p) ∧
        t.x = t.Q2 / (2 * (a - u)) ∧
        t.y = (a - u) / (g p k - if l = .initialState then u else 0) := by
  dsimp only
  obtain ⟨e, he, hr, rfl⟩ := mem_tailSupport_iff.1 ht
  have hu_le := apply_photon_le_apply_k_sub_apply_kPrime_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨hek, hep, -⟩ := mem_tailEvents_iff.1 he
  have he' : e ∈ tailEvents g e.k e.p ω := by simpa only [hek, hep] using he
  obtain ⟨-, -, hll, hu, -, hW⟩ := (mem_tailEvents_self_iff hg l).1 he'
  have ha : g p (e.k - e.kPrime) = r.y * g p k := by
    have hy := congrArg ReconstructedInvariants.y hr
    have hpk_event : g e.p e.k ≠ 0 := by simpa only [hek, hep] using hpk.ne'
    calc
      _ = (electronMethod g e.k e.p e.kPrime).y * g p k := by
        simpa only [hek, hep] using
          (electronMethod_y_mul_apply g e.k e.p e.kPrime hpk_event).symm
      _ = _ := by rw [hy]
  have htransfer : g e.p (e.pX - e.p) = r.y * g p k - g p e.photon := by
    rw [e.pX_sub_p_eq_k_sub_kPrime_sub_photon, map_sub (g e.p), hep, ha]
  have hQe := congrArg ReconstructedInvariants.Q2 hr
  have hdot : g (e.k - e.kPrime) e.photon =
      ((e.trueInvariants g l).Q2 - r.Q2) / 2 := by
    rw [e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l hll, hQe]
    ring
  have hangle :=
    g.orthogonalProjectionCompl_pairing_sq_le (q := e.k - e.kPrime) (ℓ := e.photon) hg hp.ne' hneg
  rw [hll, sub_zero] at hangle
  refine ⟨g p e.photon, by simpa only [hep] using hu, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← ha, map_sub, hek]
  · rwa [← htransfer]
  · rw [ha, hdot] at hangle
    simpa only [← hQe, electronMethod_Q2, sub_eq_add_neg] using hangle
  · rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, htransfer]
  · rw [trueInvariants_y_eq_apply_k_sub_kPrime_sub_div, hep, ha, hek]

/-- Let the form be symmetric with image of rank at least three, a
timelike target and negative semidefinite target orthogonal complement. At the reconstruction of
a scattered lepton on the common mass shell with positive target contraction, the
electron-method tail support consists exactly of the points obtained by
choosing a photon contraction `u` in `[0, ω]`, with `u ≤ a = p·(k - k')`. Writing
`c = (Q² - Q²_e)/2`, the angular restriction is
`(c - a u / p²)² ≤ (a² / p² + Q²_e) (u² / p²)`. The hadronic mass restriction is
`Q² ≤ 2 (a - u)`, and `x` and `y` are formed from that remaining transfer. When `a = u`,
Lean's division convention gives `x = 0`. The angular and hadronic restrictions on `(x, Q²)`
apply to either emitting line. -/
@[simp↓]
theorem mem_tailSupport_electronMethod_iff
    {g : Bilin V} (hg : g.IsSymm)
    (hrank : 2 < Module.rank ℝ (LinearMap.range g)) {k p kPrime : V}
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    {l : EmissionLine} {ω : ℝ} {t : TrueInvariants} :
    let a := g p (k - kPrime)
    let Qe := (electronMethod g k p kPrime).Q2
    t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime) ↔
      ∃ u ∈ Set.Icc 0 ω, u ≤ a ∧ t.Q2 ≤ 2 * (a - u) ∧
        ((t.Q2 - Qe) / 2 - a * u / g p p) ^ 2 ≤ (a ^ 2 / g p p + Qe) * (u ^ 2 / g p p) ∧
        t.x = t.Q2 / (2 * (a - u)) ∧
        t.y = (a - u) / (g p k - if l = .initialState then u else 0) := by
  refine ⟨?_, ?_⟩
  · intro ht
    obtain ⟨e, he, -⟩ := mem_tailSupport_iff.1 ht
    have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
    simpa only [electronMethod_y_mul_apply g k p kPrime hpk.ne'] using
      exists_mem_Icc_of_mem_tailSupport_electronMethod hg hp hneg ht
  rintro ⟨u, hu, hua, hW, hangle, hx, hy⟩
  obtain ⟨photon, hll, hpl, hql⟩ :=
    (g.exists_apply_self_eq_zero_with_pairings_iff (q := k - kPrime)
      Real.isSquare_iff.mpr hg hrank hp hneg
      (c := (t.Q2 - (electronMethod g k p kPrime).Q2) / 2)).2
      (by simpa only [electronMethod_Q2, sub_eq_add_neg] using hangle)
  have hQ2 : (electronMethod g k p kPrime).Q2 + 2 * g (k - kPrime) photon = t.Q2 := by
    rw [hql]
    ring
  let e := ofPhoton k p kPrime photon
  have he : e ∈ tailEvents g k p ω :=
    (ofPhoton_mem_tailEvents_iff hg hll).2 ⟨hk', hpk', by simpa only [hpl] using hu,
      by rw [hpl]; exact add_pos_of_pos_of_nonneg hp (sub_nonneg.mpr hua),
      by rwa [hQ2, hpl]⟩
  refine mem_tailSupport_iff.2 ⟨e, he, ?_, (trueInvariants_ofPhoton hg l hll).trans ?_⟩
  · simp only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime]
  · rw [hQ2, hpl]
    ext
    · exact hx.symm
    · rfl
    · exact hy.symm

/-- Let the form be symmetric with image of rank at least three, a
timelike target and negative semidefinite target orthogonal complement. For a scattered lepton on
the common mass shell with positive target contraction, and for `x > 0` and `Q² > 0`, the
electron-method tail reaches `(x, Q²)` exactly when
`x ≤ 1` and the required photon contraction satisfies the cutoff and angular bounds.
That contraction is `u = p·ℓ = a - Q²/(2x)`. The test is independent of which
lepton line radiates. -/
@[simp↓]
theorem exists_mem_tailSupport_electronMethod_x_Q2_iff
    {g : Bilin V} (hg : g.IsSymm)
    (hrank : 2 < Module.rank ℝ (LinearMap.range g)) {k p kPrime : V}
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
    (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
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
      (mem_tailSupport_electronMethod_iff hg hrank hp hneg hk' hpk').1 ht
    have hν : 0 < 2 * (g p (k - kPrime) - u) := hQ.trans_le hW
    have hquot : t.Q2 / t.x = 2 * (g p (k - kPrime) - u) := by
      rw [htx, div_div_cancel₀ hQ.ne']
    have hu_eq : g p (k - kPrime) - t.Q2 / (2 * t.x) = u := by
      rw [mul_comm 2 t.x, ← div_div, hquot, mul_div_cancel_left₀ _ two_ne_zero, sub_sub_cancel]
    refine ⟨?_, hu_eq.symm ▸ hu, hu_eq.symm ▸ hangle⟩
    rw [htx, div_le_one hν]
    exact hW
  · rintro ⟨hx1, hu, hangle⟩
    let a := g p (k - kPrime)
    let ν := Q2 / (2 * x)
    let u := a - ν
    have hν : 0 < ν := div_pos hQ (by positivity)
    have hν_eq : 2 * ν = Q2 / x := by
      calc
        2 * ν = 2 * (Q2 / x / 2) := by rw [div_div, mul_comm x 2]
        _ = Q2 / x := mul_div_cancel₀ _ two_ne_zero
    have huv : g p (k - kPrime) - u = ν := sub_sub_cancel a ν
    have h2ν : 0 < 2 * ν := by positivity
    let t : TrueInvariants := ⟨x, Q2, ν / (g p k - if l = .initialState then u else 0)⟩
    refine ⟨t, (mem_tailSupport_electronMethod_iff hg hrank hp hneg hk' hpk').2
      ⟨u, hu, sub_le_self _ hν.le, ?_, hangle, ?_, ?_⟩, rfl, rfl⟩
    · simp only [t, huv]
      calc
        Q2 = 2 * ν * x := by rw [hν_eq, div_mul_cancel₀ _ hx.ne']
        _ ≤ 2 * ν := mul_le_of_le_one_right h2ν.le hx1
    · simp only [t, huv, hν_eq, div_div_cancel₀ hQ.ne']
    · simp only [t, huv]

end EpsilonEridani.QFT.Scattering.DIS.Kinematics

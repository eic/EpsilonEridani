/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.JapaneseBracket
public import Physlib.SpaceAndTime.Space.Module

/-!
# Soft hadron vertices

The soft hadron hypothesis bounds the norm of the amputated hadron-parton vertex as a function of
the parton virtuality and its transverse momentum vector. The fall-off is measured
relative to a positive hadronic scale. It is an explicit hypothesis on the vertex in hadronic
factorisation statements.

At each fixed virtuality, the squared norm of a measurable vertex with this fall-off is integrable
over the two-dimensional transverse plane for every positive natural fall-off power. The bound
also controls its second transverse moment for powers at least two, as needed when a hard part
is expanded to quadratic order in transverse momentum. Both thresholds are sharp for the cutoff
profile itself.
Convergence uses the rescaled Japanese bracket integral
`EpsilonEridani.integrable_rpow_neg_norm_sq_add_iff`.

## Reference

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace EpsilonEridani.QFT.Factorization

/-- Dimensionless cutoff factor for parton virtuality `k2` and transverse momentum magnitude
`kT` at hadronic scale `Λ`. -/
def hadronVertexCutoff (Λ k2 kT : ℝ) : ℝ :=
  Λ ^ 2 / (Λ ^ 2 + |k2| + kT ^ 2)

/-- The cutoff factor in terms of the virtuality and transverse momentum. -/
theorem hadronVertexCutoff_def (Λ k2 kT : ℝ) :
    hadronVertexCutoff Λ k2 kT = Λ ^ 2 / (Λ ^ 2 + |k2| + kT ^ 2) :=
  (rfl)

/-- At positive hadronic scale the cutoff is strictly positive. -/
theorem hadronVertexCutoff_pos {Λ : ℝ} (hΛ : 0 < Λ) (k2 kT : ℝ) :
    0 < hadronVertexCutoff Λ k2 kT := by
  rw [hadronVertexCutoff_def]
  positivity

/-- The cutoff factor never exceeds one at positive hadronic scale. -/
theorem hadronVertexCutoff_le_one {Λ : ℝ} (hΛ : 0 < Λ) (k2 kT : ℝ) :
    hadronVertexCutoff Λ k2 kT ≤ 1 := by
  rw [hadronVertexCutoff_def, div_le_one (by positivity)]
  linarith [abs_nonneg k2, sq_nonneg kT]

/-- The cutoff is normalised to one at zero virtuality and transverse momentum. -/
@[simp]
theorem hadronVertexCutoff_zero_zero {Λ : ℝ} (hΛ : 0 < Λ) :
    hadronVertexCutoff Λ 0 0 = 1 := by
  simp [hadronVertexCutoff_def, hΛ.ne']

/-- The soft hadron hypothesis: at a positive hadronic scale the magnitude of the amputated
vertex is bounded by a constant times the cutoff to power `N`, for all parton virtualities
and transverse momenta. This is a premise on the hadron's coupling to its partons. -/
def SoftHadronVertex {E : Type*} [Norm E] (V : ℝ → Space 2 → E) (Λ : ℝ) (N : ℕ) : Prop :=
  0 < Λ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ (k2 : ℝ) (kT : Space 2),
    ‖V k2 kT‖ ≤ c * hadronVertexCutoff Λ k2 ‖kT‖ ^ N

/-- Characterisation of the vertex hypothesis by a single uniform bound. -/
theorem softHadronVertex_iff {E : Type*} [Norm E] {V : ℝ → Space 2 → E} {Λ : ℝ} {N : ℕ} :
    SoftHadronVertex V Λ N ↔
      0 < Λ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ (k2 : ℝ) (kT : Space 2),
        ‖V k2 kT‖ ≤ c * hadronVertexCutoff Λ k2 ‖kT‖ ^ N :=
  Iff.rfl

variable {E : Type*} {V : ℝ → Space 2 → E} {Λ : ℝ} {M N : ℕ}

/-- The soft vertex hypothesis requires a positive hadronic scale. -/
theorem SoftHadronVertex.scale_pos [Norm E] (h : SoftHadronVertex V Λ N) : 0 < Λ :=
  (softHadronVertex_iff.mp h).1

/-- Stronger fall-off implies the hypothesis with any smaller natural power. -/
theorem SoftHadronVertex.mono [Norm E] (h : SoftHadronVertex V Λ N) (hMN : M ≤ N) :
    SoftHadronVertex V Λ M := by
  obtain ⟨hΛ, c, hc, hV⟩ := softHadronVertex_iff.mp h
  refine softHadronVertex_iff.mpr ⟨hΛ, c, hc, fun k2 kT => (hV k2 kT).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (hadronVertexCutoff_pos hΛ k2 ‖kT‖).le
      (hadronVertexCutoff_le_one hΛ k2 ‖kT‖) hMN) hc

/-- Increasing the hadronic scale preserves the soft vertex bound with the same constant. -/
theorem SoftHadronVertex.scale_mono [Norm E] (h : SoftHadronVertex V Λ N) {Λ' : ℝ}
    (hscale : Λ ≤ Λ') : SoftHadronVertex V Λ' N := by
  obtain ⟨hΛ, c, hc, hV⟩ := softHadronVertex_iff.mp h
  have hΛ' := hΛ.trans_le hscale
  refine softHadronVertex_iff.mpr ⟨hΛ', c, hc, fun k2 kT => (hV k2 kT).trans ?_⟩
  have hcutoff : hadronVertexCutoff Λ k2 ‖kT‖ ≤ hadronVertexCutoff Λ' k2 ‖kT‖ := by
    rw [hadronVertexCutoff_def, hadronVertexCutoff_def, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hsq := pow_le_pow_left₀ hΛ.le hscale 2
    have hnonneg : 0 ≤ |k2| + ‖kT‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsq hnonneg]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hadronVertexCutoff_pos hΛ k2 ‖kT‖).le hcutoff N) hc

/-- The cutoff raised to the specified power is a vertex satisfying the hypothesis, with
constant one. In particular at zero virtuality and transverse momentum this vertex is one. -/
theorem softHadronVertex_cutoff_pow (hΛ : 0 < Λ) (N : ℕ) :
    SoftHadronVertex (fun k2 kT => hadronVertexCutoff Λ k2 ‖kT‖ ^ N) Λ N := by
  refine softHadronVertex_iff.mpr ⟨hΛ, 1, zero_le_one, fun k2 kT => ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (hadronVertexCutoff_pos hΛ k2 ‖kT‖).le N), one_mul]

/-- At fixed transverse momentum the cutoff tends to zero as the virtuality tends to
positive infinity. -/
theorem tendsto_hadronVertexCutoff_atTop (Λ kT : ℝ) :
    Tendsto (fun k2 => hadronVertexCutoff Λ k2 kT) atTop (𝓝 0) := by
  simp only [hadronVertexCutoff_def]
  exact (tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop)).const_div_atTop _

/-- A vertex independent of virtuality which satisfies a positive fall-off power vanishes
at every transverse momentum. -/
theorem SoftHadronVertex.eq_zero_of_const_virtuality [NormedAddGroup E] {v : Space 2 → E}
    (h : SoftHadronVertex (fun _ kT => v kT) Λ N) (hN : 0 < N) : v = 0 := by
  obtain ⟨_, c, _, hV⟩ := softHadronVertex_iff.mp h
  funext kT
  have ht := ((tendsto_hadronVertexCutoff_atTop Λ ‖kT‖).pow N).const_mul c
  rw [zero_pow hN.ne', mul_zero] at ht
  have hle : ‖v kT‖ ≤ 0 := ge_of_tendsto' ht fun k2 => hV k2 kT
  exact norm_le_zero_iff.mp hle

/-- The nonzero constant vertex violates the soft hadron hypothesis at every positive
fall-off power. -/
theorem not_softHadronVertex_const [NormedAddGroup E] {a : E} (ha : a ≠ 0) (hN : 0 < N) :
    ¬ SoftHadronVertex (fun _ _ => a) Λ N := by
  intro h
  exact ha (congrFun (h.eq_zero_of_const_virtuality hN) 0)

/-! ## Transverse integrability -/

/-- The cutoff raised to power `n` is integrable over the transverse plane exactly when
`n > 1`. Here `k2` is held fixed and the two-dimensional momentum is integrated with
Lebesgue measure. -/
theorem integrable_hadronVertexCutoff_pow_iff (hΛ : 0 < Λ) (k2 : ℝ) (n : ℕ) :
    Integrable (fun k : Space 2 => hadronVertexCutoff Λ k2 ‖k‖ ^ n) ↔ 1 < n := by
  have hM : 0 < Λ ^ 2 + |k2| := by positivity
  have heq : (fun k : Space 2 => hadronVertexCutoff Λ k2 ‖k‖ ^ n) =
      fun k => (Λ ^ 2) ^ n * (‖k‖ ^ 2 + (Λ ^ 2 + |k2|)) ^ (-(n : ℝ)) := by
    funext k
    rw [hadronVertexCutoff_def, div_pow, Real.rpow_neg (by positivity), Real.rpow_natCast,
      div_eq_mul_inv]
    ac_rfl
  rw [heq, integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)),
    integrable_rpow_neg_norm_sq_add_iff volume hM, Space.finrank_eq_dim]
  norm_num

/-- The squared cutoff vertex is integrable on the transverse plane exactly when its natural
fall-off power is positive. Thus one is the least natural power guaranteeing a finite
transverse integral of the squared vertex. -/
theorem integrable_hadronVertexCutoff_pow_sq_iff (hΛ : 0 < Λ) (k2 : ℝ) (N : ℕ) :
    Integrable (fun k : Space 2 => (hadronVertexCutoff Λ k2 ‖k‖ ^ N) ^ 2) ↔ 0 < N := by
  simp_rw [← pow_mul]
  rw [integrable_hadronVertexCutoff_pow_iff hΛ]
  omega

/-- At fixed virtuality, the squared norm of a measurable soft vertex is integrable in transverse
momentum whenever its fall-off power is positive. -/
theorem SoftHadronVertex.integrable_sq [SeminormedAddCommGroup E]
    (h : SoftHadronVertex V Λ N) (hN : 0 < N)
    (k2 : ℝ) (hV : AEStronglyMeasurable (V k2) volume) :
    Integrable (fun k : Space 2 => ‖V k2 k‖ ^ 2) := by
  obtain ⟨hΛ, c, hc, hbound⟩ := softHadronVertex_iff.mp h
  refine (((integrable_hadronVertexCutoff_pow_sq_iff hΛ k2 N).mpr hN).const_mul
    (c ^ 2)).mono_nonneg (hV.norm.pow 2) (.of_forall fun _ => sq_nonneg _) (.of_forall fun k => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound k2 k) 2

/-- Once a cutoff power is integrable, its second transverse moment is finite exactly when
the power exceeds two. Multiplication by the squared transverse momentum lowers the decay
power by one. -/
private theorem integrable_norm_sq_mul_hadronVertexCutoff_pow_iff_of_one_lt (hΛ : 0 < Λ) (k2 : ℝ)
    {n : ℕ} (hn : 1 < n) :
    Integrable (fun k : Space 2 => ‖k‖ ^ 2 * hadronVertexCutoff Λ k2 ‖k‖ ^ n) ↔ 2 < n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have heq (k : Space 2) :
      ‖k‖ ^ 2 * hadronVertexCutoff Λ k2 ‖k‖ ^ (m + 1) +
        (Λ ^ 2 + |k2|) * hadronVertexCutoff Λ k2 ‖k‖ ^ (m + 1) =
      Λ ^ 2 * hadronVertexCutoff Λ k2 ‖k‖ ^ m := by
    have hmul :
        (Λ ^ 2 + |k2| + ‖k‖ ^ 2) * hadronVertexCutoff Λ k2 ‖k‖ = Λ ^ 2 := by
      rw [hadronVertexCutoff_def]
      field_simp
    calc
      _ = ((Λ ^ 2 + |k2| + ‖k‖ ^ 2) * hadronVertexCutoff Λ k2 ‖k‖) *
          hadronVertexCutoff Λ k2 ‖k‖ ^ m := by rw [pow_succ]; ring
      _ = _ := by rw [hmul]
  have hb := ((integrable_hadronVertexCutoff_pow_iff hΛ k2 (m + 1)).mpr hn).const_mul
    (Λ ^ 2 + |k2|)
  have hi :
      Integrable (fun k : Space 2 => Λ ^ 2 * hadronVertexCutoff Λ k2 ‖k‖ ^ m) ↔
        1 < m := by
    rw [integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)),
      integrable_hadronVertexCutoff_pow_iff hΛ]
  constructor
  · intro hw
    have hs := (hw.add hb).congr (.of_forall heq)
    have := hi.mp hs
    omega
  · intro hm
    have hs := hi.mpr (by omega)
    exact (hs.sub hb).congr (.of_forall fun k => by
      simpa only [Pi.sub_apply, Nat.succ_eq_add_one] using (eq_sub_of_add_eq (heq k)).symm)

/-- The second transverse moment of a cutoff power is integrable exactly when the power
exceeds two. -/
theorem integrable_norm_sq_mul_hadronVertexCutoff_pow_iff (hΛ : 0 < Λ) (k2 : ℝ) (n : ℕ) :
    Integrable (fun k : Space 2 => ‖k‖ ^ 2 * hadronVertexCutoff Λ k2 ‖k‖ ^ n) ↔ 2 < n := by
  by_cases hn : 1 < n
  · exact integrable_norm_sq_mul_hadronVertexCutoff_pow_iff_of_one_lt hΛ k2 hn
  · have hn' : n ≤ 2 := by omega
    refine iff_of_false ?_ (by omega)
    intro h
    -- The weight of power two is dominated by that of every smaller power.
    have hm : Measurable (fun k : Space 2 =>
        ‖k‖ ^ 2 * hadronVertexCutoff Λ k2 ‖k‖ ^ 2) := by
      simp only [hadronVertexCutoff_def]
      fun_prop
    have hi := h.mono_nonneg hm.aestronglyMeasurable (.of_forall fun _ => by positivity)
      (.of_forall fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (hadronVertexCutoff_pos hΛ k2 ‖k‖).le
          (hadronVertexCutoff_le_one hΛ k2 ‖k‖) hn') (sq_nonneg ‖k‖))
    exact (by omega : ¬ 2 < 2)
      ((integrable_norm_sq_mul_hadronVertexCutoff_pow_iff_of_one_lt hΛ k2
        (by omega : 1 < 2)).mp hi)

/-- The squared cutoff vertex has a finite second transverse moment exactly for fall-off
powers at least two. The first power suffices for the transverse integral and leaves its
second moment divergent. -/
theorem integrable_norm_sq_mul_hadronVertexCutoff_pow_sq_iff (hΛ : 0 < Λ) (k2 : ℝ)
    (N : ℕ) :
    Integrable (fun k : Space 2 => ‖k‖ ^ 2 * (hadronVertexCutoff Λ k2 ‖k‖ ^ N) ^ 2) ↔
      2 ≤ N := by
  simp_rw [← pow_mul]
  rw [integrable_norm_sq_mul_hadronVertexCutoff_pow_iff hΛ k2]
  omega

/-- A measurable soft vertex of fall-off power at least two has a finite second transverse
moment of its squared norm, at every fixed virtuality. -/
theorem SoftHadronVertex.integrable_norm_sq_mul_sq [SeminormedAddCommGroup E]
    (h : SoftHadronVertex V Λ N)
    (hN : 2 ≤ N) (k2 : ℝ)
    (hV : AEStronglyMeasurable (V k2) volume) :
    Integrable (fun k : Space 2 => ‖k‖ ^ 2 * ‖V k2 k‖ ^ 2) := by
  obtain ⟨hΛ, c, hc, hbound⟩ := softHadronVertex_iff.mp h
  refine (((integrable_norm_sq_mul_hadronVertexCutoff_pow_sq_iff hΛ k2 N).mpr hN).const_mul
    (c ^ 2)).mono_nonneg
      ((continuous_norm.pow 2).aestronglyMeasurable.mul (hV.norm.pow 2))
      (.of_forall fun _ => by positivity) (.of_forall fun k => ?_)
  rw [mul_left_comm (c ^ 2), ← mul_pow c]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound k2 k) 2)
    (sq_nonneg _)

end EpsilonEridani.QFT.Factorization

/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.JapaneseBracket
public import Physlib.SpaceAndTime.Space.Module
import EpsilonEridani.Mathematics.SpecialFunctions.Log.PowerBound

/-!
# Soft hadron vertices

The soft hadron hypothesis bounds the norm of the amputated hadron-parton vertex as a function of
the parton virtuality and its transverse momentum vector. The fall-off is measured
relative to a positive hadronic scale. It is an explicit hypothesis on the vertex in hadronic
factorisation statements.

At each fixed virtuality, the squared norm of a measurable vertex with this fall-off is integrable
over the two-dimensional transverse plane for every positive natural fall-off power. The bound
also controls its second transverse moment for powers at least two, as needed when a hard part
is expanded to quadratic order in transverse momentum. Over virtuality and transverse momentum
together the squared norm is integrable for powers at least two, and it then has a finite second
moment in the scale `√(|k²| + kT²)` of the off-shell parton, with any power of its logarithm. The
three integrability thresholds are sharp for the cutoff profile itself.

## Reference

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace EpsilonEridani.QFT.Factorization

/-- Dimensionless cutoff factor for parton virtuality `k2` and transverse momentum magnitude
`kT` at hadronic scale `Λ`. -/
def hadronVertexCutoff (Λ k2 kT : ℝ) : ℝ :=
  Λ ^ 2 / (Λ ^ 2 + |k2| + kT ^ 2)

/-- The cutoff factor in terms of the virtuality and transverse momentum. -/
theorem hadronVertexCutoff_def (Λ k2 kT : ℝ) :
    hadronVertexCutoff Λ k2 kT = Λ ^ 2 / (Λ ^ 2 + |k2| + kT ^ 2) :=
  (rfl)

/-- The cutoff factor is jointly measurable in the virtuality and transverse momentum. -/
@[fun_prop]
theorem measurable_hadronVertexCutoff (Λ : ℝ) :
    Measurable fun p : ℝ × ℝ => hadronVertexCutoff Λ p.1 p.2 := by
  simp only [hadronVertexCutoff_def]
  fun_prop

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

/-- A vertex whose norm is bounded by a constant multiple of the norm of a soft vertex is soft, with
the same scale and fall-off power. In particular this holds for a component or a value of a soft
vertex. -/
theorem SoftHadronVertex.of_norm_le_mul [SeminormedAddGroup E] {F : Type*} [Norm F]
    {W : ℝ → Space 2 → F} {C : ℝ} (h : SoftHadronVertex V Λ N)
    (hW : ∀ k2 kT, ‖W k2 kT‖ ≤ C * ‖V k2 kT‖) : SoftHadronVertex W Λ N := by
  obtain ⟨hΛ, c, hc, hV⟩ := softHadronVertex_iff.mp h
  refine softHadronVertex_iff.mpr ⟨hΛ, |C| * c, by positivity, fun k2 kT => (hW k2 kT).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) (hV k2 kT) (norm_nonneg _) (abs_nonneg C)

/-- The value at a fixed point `x` of a soft vertex valued in bounded continuous functions is a soft
vertex. -/
theorem SoftHadronVertex.eval_const {X 𝓥 : Type*} [TopologicalSpace X] [SeminormedAddCommGroup 𝓥]
    {V : ℝ → Space 2 → X →ᵇ 𝓥} (h : SoftHadronVertex V Λ N) (x : X) :
    SoftHadronVertex (fun k2 kT => V k2 kT x) Λ N :=
  h.of_norm_le_mul (C := 1) fun k2 kT => by
    simpa only [one_mul] using BoundedContinuousFunction.norm_coe_le_norm (V k2 kT) x

/-- The squared norm of a soft vertex is bounded by a constant multiple of the squared cutoff
vertex. -/
theorem SoftHadronVertex.exists_norm_sq_le [SeminormedAddGroup E] (h : SoftHadronVertex V Λ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k2 : ℝ) (kT : Space 2),
      ‖V k2 kT‖ ^ 2 ≤ C * (hadronVertexCutoff Λ k2 ‖kT‖ ^ N) ^ 2 := by
  obtain ⟨_, c, _, hV⟩ := softHadronVertex_iff.mp h
  refine ⟨c ^ 2, sq_nonneg c, fun k2 kT => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hV k2 kT) 2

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

/-! ## The scale of an off-shell parton -/

/-- The scale `√(|k²| + kT²)` of a parton of virtuality `k2` and transverse momentum magnitude `kT`:
the size of the deviation of its momentum from that of a massless collinear parton. -/
def offShellScale (k2 kT : ℝ) : ℝ :=
  √(|k2| + kT ^ 2)

/-- Defining equation of `offShellScale`. -/
theorem offShellScale_def (k2 kT : ℝ) : offShellScale k2 kT = √(|k2| + kT ^ 2) :=
  (rfl)

/-- The scale of an off-shell parton is jointly continuous in the virtuality and transverse
momentum. -/
@[fun_prop]
theorem continuous_offShellScale : Continuous fun p : ℝ × ℝ => offShellScale p.1 p.2 := by
  simp only [offShellScale_def]
  fun_prop

/-- The scale of an off-shell parton is jointly measurable in the virtuality and transverse
momentum. -/
@[fun_prop]
theorem measurable_offShellScale : Measurable fun p : ℝ × ℝ => offShellScale p.1 p.2 :=
  continuous_offShellScale.measurable

/-- The scale of an off-shell parton is nonnegative. -/
theorem offShellScale_nonneg (k2 kT : ℝ) : 0 ≤ offShellScale k2 kT :=
  Real.sqrt_nonneg _

/-- The square of the scale of an off-shell parton. -/
@[simp]
theorem offShellScale_sq (k2 kT : ℝ) : offShellScale k2 kT ^ 2 = |k2| + kT ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The scale of a parton vanishes exactly for an on-shell collinear parton. -/
@[simp]
theorem offShellScale_eq_zero_iff {k2 kT : ℝ} : offShellScale k2 kT = 0 ↔ k2 = 0 ∧ kT = 0 := by
  rw [← sq_eq_zero_iff, offShellScale_sq, add_eq_zero_iff_of_nonneg (abs_nonneg _) (sq_nonneg _),
    abs_eq_zero, sq_eq_zero_iff]

/-- The cutoff factor is `1 / (1 + μ² / Λ²)` with `μ` the scale of the off-shell parton. -/
theorem inv_hadronVertexCutoff (hΛ : Λ ≠ 0) (k2 kT : ℝ) :
    (hadronVertexCutoff Λ k2 kT)⁻¹ = 1 + (offShellScale k2 kT / Λ) ^ 2 := by
  rw [hadronVertexCutoff_def, div_pow, offShellScale_sq, inv_div]
  field_simp
  ring

/-! ## Transverse integrability -/

/-- A real power of the cutoff factor as a constant times a power of `kT ^ 2 + M`, the tadpole
weight of squared mass `M = Λ ^ 2 + |k2|`. -/
theorem hadronVertexCutoff_rpow_eq (Λ k2 kT ν : ℝ) :
    hadronVertexCutoff Λ k2 kT ^ ν =
      (Λ ^ 2) ^ ν * (kT ^ 2 + (Λ ^ 2 + |k2|)) ^ (-ν) := by
  rw [hadronVertexCutoff_def, Real.div_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity), div_eq_mul_inv, add_comm (kT ^ 2)]

/-- The cutoff raised to the real power `ν` is integrable over the transverse plane exactly when
`ν > 1`. Here `k2` is held fixed and the two-dimensional momentum is integrated with
Lebesgue measure. -/
theorem integrable_hadronVertexCutoff_rpow_iff (hΛ : 0 < Λ) (k2 ν : ℝ) :
    Integrable (fun k : Space 2 => hadronVertexCutoff Λ k2 ‖k‖ ^ ν) ↔ 1 < ν := by
  have hc : (Λ ^ 2) ^ ν ≠ 0 := by positivity
  simp only [hadronVertexCutoff_rpow_eq]
  rw [integrable_const_mul_iff (IsUnit.mk0 _ hc),
    integrable_rpow_neg_norm_sq_add_iff volume (by positivity), Space.finrank_eq_dim]
  norm_num

/-- The cutoff raised to the natural power `n` is integrable over the transverse plane at fixed
virtuality exactly when `n > 1`. -/
theorem integrable_hadronVertexCutoff_pow_iff (hΛ : 0 < Λ) (k2 : ℝ) (n : ℕ) :
    Integrable (fun k : Space 2 => hadronVertexCutoff Λ k2 ‖k‖ ^ n) ↔ 1 < n := by
  simpa only [Real.rpow_natCast, Nat.one_lt_cast] using
    integrable_hadronVertexCutoff_rpow_iff hΛ k2 (n : ℝ)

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
  obtain ⟨C, _, hbound⟩ := h.exists_norm_sq_le
  exact (((integrable_hadronVertexCutoff_pow_sq_iff h.scale_pos k2 N).mpr hN).const_mul
    C).mono_nonneg (hV.norm.pow 2) (.of_forall fun _ => sq_nonneg _) (.of_forall (hbound k2))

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
  obtain ⟨C, _, hbound⟩ := h.exists_norm_sq_le
  refine (((integrable_norm_sq_mul_hadronVertexCutoff_pow_sq_iff h.scale_pos k2 N).mpr hN).const_mul
    C).mono_nonneg ((continuous_norm.pow 2).aestronglyMeasurable.mul (hV.norm.pow 2))
      (.of_forall fun _ => by positivity) (.of_forall fun k => ?_)
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hbound k2 k) (sq_nonneg _)

/-! ## Integrability over virtuality and transverse momentum -/

/-- The cutoff raised to the real power `ν` is integrable over virtuality and transverse momentum
together exactly when `ν > 2`. The integral over the virtuality raises the threshold `ν > 1` of
the transverse integral at fixed virtuality by one. -/
theorem integrable_prod_hadronVertexCutoff_rpow_iff (hΛ : 0 < Λ) (ν : ℝ) :
    Integrable (fun p : ℝ × Space 2 => hadronVertexCutoff Λ p.1 ‖p.2‖ ^ ν) ↔ 2 < ν := by
  have hd : (Module.finrank ℝ (Space 2) : ℝ) / 2 = 1 := by simp [Space.finrank_eq_dim]
  -- The transverse integral at fixed virtuality is a constant times `(Λ ^ 2 + |k2|) ^ (1 - ν)`.
  have hint (x : ℝ) : ∫ k : Space 2, ‖hadronVertexCutoff Λ x ‖k‖ ^ ν‖ =
      (Λ ^ 2) ^ ν * (∫ k : Space 2, (‖k‖ ^ 2 + 1) ^ (-ν)) * (Λ ^ 2 + |x|) ^ (-(ν - 1)) := by
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (hadronVertexCutoff_pos hΛ _ _).le ν),
      hadronVertexCutoff_rpow_eq]
    rw [integral_const_mul, integral_rpow_neg_norm_sq_add_eq_mul volume ν (by positivity), hd,
      neg_sub]
    ring
  have hvirt {r : ℝ} : Integrable (fun x : ℝ => (Λ ^ 2 + |x|) ^ (-r)) ↔ 1 < r := by
    simpa only [Real.norm_eq_abs, Module.finrank_self, Nat.cast_one] using
      integrable_rpow_neg_const_add_norm_iff (V := ℝ) volume (M := Λ ^ 2) (r := r) (by positivity)
  rw [Measure.volume_eq_prod, integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [integrable_hadronVertexCutoff_rpow_iff hΛ, hint, Filter.eventually_const]
  constructor
  · rintro ⟨hν, h⟩
    have hI : (Λ ^ 2) ^ ν * (∫ k : Space 2, (‖k‖ ^ 2 + 1) ^ (-ν)) ≠ 0 := by
      rw [integral_rpow_neg_norm_sq_add one_pos (by rwa [hd]), hd]
      have h1 := Real.Gamma_pos_of_pos (sub_pos.mpr hν)
      have h2 := Real.Gamma_pos_of_pos (one_pos.trans hν)
      positivity
    rw [integrable_const_mul_iff (IsUnit.mk0 _ hI), hvirt] at h
    linarith
  · exact fun hν => ⟨by linarith, (hvirt.mpr (by linarith)).const_mul _⟩

/-- **The least fall-off power.** The squared cutoff vertex is integrable over virtuality and
transverse momentum together exactly when its natural fall-off power is at least two. At power one
the transverse integral converges at each virtuality and the integral over the virtuality diverges
logarithmically. -/
theorem integrable_prod_hadronVertexCutoff_pow_sq_iff (hΛ : 0 < Λ) (N : ℕ) :
    Integrable (fun k : ℝ × Space 2 => (hadronVertexCutoff Λ k.1 ‖k.2‖ ^ N) ^ 2) ↔ 2 ≤ N := by
  have h := integrable_prod_hadronVertexCutoff_rpow_iff hΛ ((N * 2 : ℕ) : ℝ)
  simp only [Real.rpow_natCast, pow_mul] at h
  rw [h, ← Nat.cast_ofNat, Nat.cast_lt]
  omega

/-- The squared cutoff vertex of fall-off power `N` has logarithmic moments of every order
`0 < p < 4 (N - 1)` in the scale of the off-shell parton, over virtuality and transverse momentum
together. For `N = 2` this includes the second moment. -/
theorem integrable_offShellScale_rpow_mul_one_add_abs_log_pow_mul_hadronVertexCutoff_pow_sq
    {p : ℝ} (hΛ : 0 < Λ) (hp : 0 < p) (hpN : p < 4 * ((N : ℝ) - 1)) (m : ℕ) :
    Integrable (fun k : ℝ × Space 2 => (offShellScale k.1 ‖k.2‖ / Λ) ^ p *
      (1 + |Real.log (offShellScale k.1 ‖k.2‖ / Λ)|) ^ m *
        (hadronVertexCutoff Λ k.1 ‖k.2‖ ^ N) ^ 2) := by
  set ε : ℝ := (2 * N - 2 - p / 2) / 2 with hε
  obtain ⟨B, hB, hbound⟩ :=
    exists_rpow_mul_one_add_abs_log_pow_le hp (show 0 < ε by rw [hε]; linarith) m
  refine (((integrable_prod_hadronVertexCutoff_rpow_iff hΛ (2 * N - (p / 2 + ε))).mpr
    (by rw [hε]; linarith)).const_mul B).mono' ?_ (.of_forall fun k => ?_)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  have hc := hadronVertexCutoff_pos hΛ k.1 ‖k.2‖
  have hu : 0 ≤ offShellScale k.1 ‖k.2‖ / Λ := div_nonneg (offShellScale_nonneg _ _) hΛ.le
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (hbound _ hu) (by positivity)).trans_eq ?_
  rw [← inv_hadronVertexCutoff hΛ.ne', Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, mul_assoc,
    ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hc]
  congr 2
  push_cast
  ring

/-- **Weighted integrability.** If the squared cutoff vertex is integrable over virtuality and
transverse momentum with a weight `g`, then so is the squared norm of every jointly measurable soft
vertex with the same fall-off power. -/
theorem SoftHadronVertex.integrable_mul_sq [SeminormedAddCommGroup E] (h : SoftHadronVertex V Λ N)
    {g : ℝ × Space 2 → ℝ}
    (hg : Integrable fun k => g k * (hadronVertexCutoff Λ k.1 ‖k.2‖ ^ N) ^ 2)
    (hV : AEStronglyMeasurable (fun k : ℝ × Space 2 => V k.1 k.2)) :
    Integrable (fun k : ℝ × Space 2 => g k * ‖V k.1 k.2‖ ^ 2) := by
  obtain ⟨C, _, hbound⟩ := h.exists_norm_sq_le
  have hc (k : ℝ × Space 2) : (hadronVertexCutoff Λ k.1 ‖k.2‖ ^ N) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero N (hadronVertexCutoff_pos h.scale_pos _ _).ne')
  -- The cutoff does not vanish, so the weight is measurable.
  have hgm : AEStronglyMeasurable g := by
    have hm : Measurable fun k : ℝ × Space 2 => ((hadronVertexCutoff Λ k.1 ‖k.2‖ ^ N) ^ 2)⁻¹ := by
      fun_prop
    exact (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr
      (.of_forall fun k => mul_inv_cancel_right₀ (hc k) (g k))
  refine (hg.norm.const_mul C).mono' (hgm.mul (hV.norm.pow 2)) (.of_forall fun k => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbound k.1 k.2) (norm_nonneg _)

/-- The squared norm of a jointly measurable soft vertex has the logarithmic moments of
`integrable_offShellScale_rpow_mul_one_add_abs_log_pow_mul_hadronVertexCutoff_pow_sq` in the
scale of the off-shell parton. -/
theorem SoftHadronVertex.integrable_offShellScale_rpow_mul_one_add_abs_log_pow_mul_sq
    [SeminormedAddCommGroup E] {p : ℝ} (h : SoftHadronVertex V Λ N) (hp : 0 < p)
    (hpN : p < 4 * ((N : ℝ) - 1)) (m : ℕ)
    (hV : AEStronglyMeasurable (fun k : ℝ × Space 2 => V k.1 k.2)) :
    Integrable (fun k : ℝ × Space 2 => (offShellScale k.1 ‖k.2‖ / Λ) ^ p *
      (1 + |Real.log (offShellScale k.1 ‖k.2‖ / Λ)|) ^ m * ‖V k.1 k.2‖ ^ 2) :=
  h.integrable_mul_sq
    (integrable_offShellScale_rpow_mul_one_add_abs_log_pow_mul_hadronVertexCutoff_pow_sq
      h.scale_pos hp hpN m) hV

/-- The squared norm of a jointly measurable soft vertex of fall-off power at least two is
integrable over virtuality and transverse momentum together. -/
theorem SoftHadronVertex.integrable_prod_sq [SeminormedAddCommGroup E]
    (h : SoftHadronVertex V Λ N) (hN : 2 ≤ N)
    (hV : AEStronglyMeasurable (fun k : ℝ × Space 2 => V k.1 k.2)) :
    Integrable (fun k : ℝ × Space 2 => ‖V k.1 k.2‖ ^ 2) := by
  have hcut := (integrable_prod_hadronVertexCutoff_pow_sq_iff h.scale_pos N).mpr hN
  simpa only [one_mul] using h.integrable_mul_sq (g := fun _ => 1) (by simpa only [one_mul]) hV

/-- The squared norm of a jointly measurable soft vertex of fall-off power at least two has a finite
second moment in the scale of the off-shell parton. -/
theorem SoftHadronVertex.integrable_offShellScale_sq_mul_sq [SeminormedAddCommGroup E]
    (h : SoftHadronVertex V Λ N) (hN : 2 ≤ N)
    (hV : AEStronglyMeasurable (fun k : ℝ × Space 2 => V k.1 k.2)) :
    Integrable (fun k : ℝ × Space 2 => offShellScale k.1 ‖k.2‖ ^ 2 * ‖V k.1 k.2‖ ^ 2) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ((h.integrable_offShellScale_rpow_mul_one_add_abs_log_pow_mul_sq two_pos (by linarith) 0
    hV).const_mul (Λ ^ 2)).congr (.of_forall fun k => ?_)
  simp only [pow_zero, mul_one, Real.rpow_two, div_pow]
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 h.scale_pos.ne')]

end EpsilonEridani.QFT.Factorization

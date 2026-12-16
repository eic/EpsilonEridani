/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Kinematics
public import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# The gravitational form factors of a spin-zero target

The matrix element of the part `a` (quark or gluon) of the symmetric energy-momentum tensor
between states of a spin-zero target is written with three gravitational form factors,

  `⟨p'| T_a^{μν} |p⟩ = 2 P^μ P^ν · A_a(Q²) + (Δ^μ Δ^ν - g^{μν} Δ²) / 2 · C_a(Q²)
                      + 2 M² g^{μν} · Cbar_a(Q²)`,

with `P = (p + p') / 2`, `Δ = p' - p`, `Δ² = t = -Q²`. This file states the decomposition, shows
that it determines the form factors, and proves the two statements that do not depend on what
the operator is: the total tensor is conserved exactly when the `Cbar` terms of the parts cancel,
and it has the forward matrix element `2 p^μ p^ν` exactly when the `A` form factors of the parts
sum to one and their `Cbar` form factors to zero.

A rank-two tensor is a bilinear form on `Lorentz.Vector d`, the tensor `X^{μν}` being read as
`(v, w) ↦ X^{μν} v_μ w_ν`, with the indices of `v` and `w` lowered by the Minkowski metric; so
`P^μ P^ν` is `(v, w) ↦ ⟪P, v⟫ₘ ⟪P, w⟫ₘ` and `g^{μν}` is `(v, w) ↦ ⟪v, w⟫ₘ`.

## One transition

* `SpinZero.formFactorTensor K A C Cbar` is the right-hand side of the decomposition at the elastic
  transition `K` with coefficients `A`, `C`, `Cbar`. It is symmetric
  (`SpinZero.isSymm_formFactorTensor`) and additive in the coefficients
  (`SpinZero.sum_formFactorTensor`).
* Contracted with `Δ` it leaves only the `Cbar` term, `2 M² Cbar Δ^ν`
  (`SpinZero.formFactorTensor_apply_delta_left`), because `P · Δ = 0` and the `C` structure is
  transverse to `Δ`. Off the forward direction the tensor is therefore conserved exactly when
  `Cbar = 0` (`SpinZero.forall_formFactorTensor_apply_delta_left_eq_zero_iff`).
* The coefficients are determined by the tensor
  (`SpinZero.formFactorTensor_eq_formFactorTensor_iff`): `A` and `Cbar` always, and `C` exactly
  when `Q² ≠ 0`. In the forward direction `Δ = 0` and the `C` structure vanishes
  (`SpinZero.formFactorTensor_eq_of_Q2_eq_zero`). The statement holds at every transition that
  has a *spectator*, a space-like vector Minkowski-orthogonal to `P` and `Δ`
  (`SpinZero.formFactorTensor_eq_formFactorTensor_iff_of_spectator`). Every transition has one as
  soon as there are two spatial dimensions (`ElasticKinematics.exists_spectator`), and a forward
  transition as soon as there is one (`ElasticKinematics.exists_spectator_of_p_eq_pPrime`). With
  one spatial dimension and `Q² ≠ 0` the vectors `P` and `Δ` span the space, so the metric is a
  combination of `P^μ P^ν` and `Δ^μ Δ^ν` and the three structures are linearly dependent; that
  failure is not proved here.

## The form factors as functions of `Q²`

* `SpinZero.FormFactors ι` records `gff_A`, `gff_C`, `gff_Cbar`, each a function of a part label
  `a : ι` and of `Q² ≥ 0`. The non-conserved term `gff_Cbar` is a field for every part.
* `SpinZero.HasFormFactors Θ F` says that the family `Θ a K` of matrix elements of the part `a`
  over the elastic transitions `K` of the target is the decomposition above with the values of
  `F` at `Q² = K.Q2`. As for the electromagnetic form factor of
  `EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero`, that the coefficients
  depend on the transition only through `Q²`, and that the three structures exhaust what
  covariance, hermiticity and time reversal allow, are assumed by this predicate and not proved
  here.
* Uniqueness: two form-factor data of one family have the same `gff_A` and `gff_Cbar`
  (`SpinZero.HasFormFactors.gff_A_eq`, `SpinZero.HasFormFactors.gff_Cbar_eq`) and the same
  `gff_C` at every `Q² ≠ 0` (`SpinZero.HasFormFactors.gff_C_eq_of_ne_zero`). The value of `gff_C`
  at `Q² = 0`, which is the `D`-term up to a factor four, is not seen by any matrix element and is
  fixed by continuity (`SpinZero.HasFormFactors.eq_of_continuous`).
* Conservation: the sum over a set of parts is conserved at every transition exactly when the
  `gff_Cbar` of those parts sum to zero at every `Q² ≠ 0`
  (`SpinZero.HasFormFactors.forall_sum_apply_delta_left_eq_zero_iff`). For a single part this
  says that a conserved part has only the two form factors `gff_A`, `gff_C`; for all parts it is
  the cancellation `Σ_a Cbar_a = 0` that the conserved total tensor requires.
* Normalisation: with states normalised as `⟨p'|p⟩ = 2 E (2π)³ δ³(p' - p)`, the four-momentum
  operator `∫ d³x T^{0ν}` acting on a one-particle state gives `⟨p| T^{μν}(0) |p⟩ = 2 p^μ p^ν`.
  The sum over a set of parts has this forward matrix element exactly when
  `Σ_a gff_A a 0 = 1` and `Σ_a gff_Cbar a 0 = 0`
  (`SpinZero.HasFormFactors.forall_sum_apply_eq_of_p_eq_pPrime_iff`), the momentum sum rule.

## References

* M. V. Polyakov and P. Schweitzer, *Forces inside hadrons: pressure, surface tension, mechanical
  radius, and all that*, Int. J. Mod. Phys. A **33** (2018) 1830025 (arXiv:1805.06596), §2.
* C. Lorcé, H. Moutarde and A. P. Trawiński, *Revisiting the mechanical properties of the
  nucleon*, Eur. Phys. J. C **79** (2019) 89 (arXiv:1810.09837), for the non-conserved term
  `Cbar` of a part.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Hadron
namespace GravitationalFormFactors

open Lorentz Lorentz.Vector LinearMap.BilinForm
open LinearMap (BilinForm)
open scoped NNReal

variable {T : Target} {d : ℕ}

namespace SpinZero

open ElasticKinematics Particles.OnShellPair

/-! ### The decomposition at one transition -/

section Transition

variable (K : ElasticKinematics T d)

/-- The right-hand side of the spin-zero decomposition at the elastic transition `K`,

  `2 A P^μ P^ν + C (Δ^μ Δ^ν - g^{μν} Δ²) / 2 + 2 M² Cbar g^{μν}`,

as the bilinear form `(v, w) ↦ X^{μν} v_μ w_ν` on Lorentz vectors (`formFactorTensor_apply`). -/
def formFactorTensor (A C Cbar : ℝ) : BilinForm ℝ (Vector d) :=
  (2 * A) • linMulLin ((minkowskiProduct (d := d)).toBilinForm K.avgMomentum)
      ((minkowskiProduct (d := d)).toBilinForm K.avgMomentum) +
    (C / 2) • (linMulLin ((minkowskiProduct (d := d)).toBilinForm K.delta)
      ((minkowskiProduct (d := d)).toBilinForm K.delta) -
        K.tMom • (minkowskiProduct (d := d)).toBilinForm) +
    (2 * T.mass ^ 2 * Cbar) • (minkowskiProduct (d := d)).toBilinForm

/-- The spin-zero decomposition evaluated on two vectors. -/
lemma formFactorTensor_apply (A C Cbar : ℝ) (v w : Vector d) :
    formFactorTensor K A C Cbar v w =
      2 * A * (⟪K.avgMomentum, v⟫ₘ * ⟪K.avgMomentum, w⟫ₘ) +
        C / 2 * (⟪K.delta, v⟫ₘ * ⟪K.delta, w⟫ₘ - K.tMom * ⟪v, w⟫ₘ) +
        2 * T.mass ^ 2 * Cbar * ⟪v, w⟫ₘ := by
  simp only [formFactorTensor, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    linMulLin_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]

/-- The spin-zero decomposition is a symmetric tensor. -/
theorem isSymm_formFactorTensor (A C Cbar : ℝ) : (formFactorTensor K A C Cbar).IsSymm :=
  ⟨fun v w => by
    simp only [formFactorTensor_apply, minkowskiProduct_symm v w]
    ring⟩

/-- The spin-zero decomposition is additive in its coefficients: a sum of decompositions over a
set of parts is the decomposition with the summed coefficients. -/
@[simp]
theorem sum_formFactorTensor {ι : Type*} (s : Finset ι) (A C Cbar : ι → ℝ) :
    ∑ a ∈ s, formFactorTensor K (A a) (C a) (Cbar a) =
      formFactorTensor K (∑ a ∈ s, A a) (∑ a ∈ s, C a) (∑ a ∈ s, Cbar a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v w
    simp [formFactorTensor_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    ext v w
    simp only [LinearMap.add_apply, formFactorTensor_apply]
    ring

/-- Contracted with the transfer `Δ`, the decomposition leaves only the non-conserved term:
`Δ_μ X^{μν} = 2 M² Cbar Δ^ν`. -/
@[simp]
theorem formFactorTensor_apply_delta_left (A C Cbar : ℝ) (w : Vector d) :
    formFactorTensor K A C Cbar K.delta w = 2 * T.mass ^ 2 * Cbar * ⟪K.delta, w⟫ₘ := by
  rw [formFactorTensor_apply, minkowskiProduct_avgMomentum_delta_eq_zero,
    minkowskiProduct_delta_self_eq]
  ring

/-- Contracted with the transfer `Δ` in the second slot, the decomposition leaves only the
non-conserved term: `X^{μν} Δ_ν = 2 M² Cbar Δ^μ`. -/
@[simp]
theorem formFactorTensor_apply_delta_right (A C Cbar : ℝ) (v : Vector d) :
    formFactorTensor K A C Cbar v K.delta = 2 * T.mass ^ 2 * Cbar * ⟪K.delta, v⟫ₘ := by
  rw [(isSymm_formFactorTensor K A C Cbar).eq v K.delta, formFactorTensor_apply_delta_left]

/-- Off the forward direction the decomposition is conserved, `Δ_μ X^{μν} = 0`, exactly when its
non-conserved coefficient vanishes. -/
theorem forall_formFactorTensor_apply_delta_left_eq_zero_iff (hK : K.p ≠ K.pPrime)
    (A C Cbar : ℝ) : (∀ w, formFactorTensor K A C Cbar K.delta w = 0) ↔ Cbar = 0 := by
  refine ⟨fun h => ?_, fun h w => by rw [formFactorTensor_apply_delta_left, h]; ring⟩
  have ht : K.tMom ≠ 0 := fun ht => hK (K.tMom_eq_zero_iff.mp ht)
  have h' := h K.delta
  rw [formFactorTensor_apply_delta_left, minkowskiProduct_delta_self_eq] at h'
  have hM : 2 * T.mass ^ 2 ≠ 0 := by positivity [T.mass_pos]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_right ht)).resolve_left hM

/-- The decomposition evaluated twice on a spectator `e`, orthogonal to `P` and `Δ`: only the
metric terms contribute, `X(e, e) = (C Q² / 2 + 2 M² Cbar) ⟪e, e⟫ₘ`. -/
theorem formFactorTensor_apply_self_of_spectator (A C Cbar : ℝ) {e : Vector d}
    (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0) :
    formFactorTensor K A C Cbar e e = (C * K.Q2 / 2 + 2 * T.mass ^ 2 * Cbar) * ⟪e, e⟫ₘ := by
  rw [formFactorTensor_apply, hPe, hΔe, tMom_eq_neg_Q2]
  ring

/-- The decomposition evaluated twice on the average momentum, with `P² = M² + Q² / 4`. -/
theorem formFactorTensor_apply_avgMomentum_self (A C Cbar : ℝ) :
    formFactorTensor K A C Cbar K.avgMomentum K.avgMomentum =
      (T.mass ^ 2 + K.Q2 / 4) *
        (2 * A * (T.mass ^ 2 + K.Q2 / 4) + (C * K.Q2 / 2 + 2 * T.mass ^ 2 * Cbar)) := by
  rw [formFactorTensor_apply, minkowskiProduct_delta_avgMomentum_eq_zero,
    minkowskiProduct_avgMomentum_self_eq_add_Q2, tMom_eq_neg_Q2]
  ring

/-- In the forward direction the `C` structure vanishes, so the decomposition does not depend on
`C`. -/
theorem formFactorTensor_eq_of_Q2_eq_zero (hK : K.Q2 = 0) (A C C' Cbar : ℝ) :
    formFactorTensor K A C Cbar = formFactorTensor K A C' Cbar := by
  have hΔ : K.delta = 0 := by rw [delta_def, (K.Q2_eq_zero_iff.mp hK), sub_self]
  ext v w
  simp [formFactorTensor_apply, hΔ, tMom_eq_neg_Q2, hK]

/-- **Uniqueness of the coefficients, given a spectator.** If the transition has a non-null
vector `e` orthogonal to `P` and `Δ`, two decompositions agree exactly when their `A` and `Cbar`
agree and, off the forward direction, their `C` agree. -/
theorem formFactorTensor_eq_formFactorTensor_iff_of_spectator {e : Vector d}
    (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0) (he : ⟪e, e⟫ₘ ≠ 0)
    {A C Cbar A' C' Cbar' : ℝ} :
    formFactorTensor K A C Cbar = formFactorTensor K A' C' Cbar' ↔
      A = A' ∧ Cbar = Cbar' ∧ (K.Q2 ≠ 0 → C = C') := by
  constructor
  · intro h
    have hM : T.mass ^ 2 ≠ 0 := pow_ne_zero 2 T.mass_ne_zero
    -- the metric coefficient `C Q² / 2 + 2 M² Cbar` is read off on the spectator
    have hX : C * K.Q2 / 2 + 2 * T.mass ^ 2 * Cbar = C' * K.Q2 / 2 + 2 * T.mass ^ 2 * Cbar' := by
      have he' := congrArg (fun X : BilinForm ℝ (Vector d) => X e e) h
      simp only [formFactorTensor_apply_self_of_spectator K _ _ _ hPe hΔe] at he'
      exact mul_right_cancel₀ he he'
    -- `A` is then read off on the average momentum, whose square `M² + Q² / 4` is positive
    have hPP : (0 : ℝ) < T.mass ^ 2 + K.Q2 / 4 := by positivity [T.mass_pos]
    have hA : A = A' := by
      have hP := congrArg (fun X : BilinForm ℝ (Vector d) => X K.avgMomentum K.avgMomentum) h
      simp only [formFactorTensor_apply_avgMomentum_self, hX] at hP
      have hP' := mul_left_cancel₀ hPP.ne' hP
      have : (A - A') * (2 * (T.mass ^ 2 + K.Q2 / 4)) = 0 := by linear_combination hP'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by positivity))
    by_cases hQ : K.Q2 = 0
    · -- forward: the metric coefficient is `2 M² Cbar`
      refine ⟨hA, ?_, fun h => absurd hQ h⟩
      simp only [hQ, NNReal.coe_zero, mul_zero, zero_div, zero_add] at hX
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hM) hX
    · -- off forward: `Cbar` is read off on `Δ`, where `Δ² = -Q² ≠ 0`
      have hΔ := congrArg (fun X : BilinForm ℝ (Vector d) => X K.delta K.delta) h
      simp only [formFactorTensor_apply_delta_left, minkowskiProduct_delta_self_eq,
        tMom_eq_neg_Q2] at hΔ
      have hQ' : (K.Q2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hQ
      have hCbar : Cbar = Cbar' :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hM) (mul_right_cancel₀ (neg_ne_zero.mpr hQ') hΔ)
      refine ⟨hA, hCbar, fun _ => ?_⟩
      rw [hCbar] at hX
      have : (C - C') * K.Q2 = 0 := by linear_combination 2 * hX
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hQ')
  · rintro ⟨rfl, rfl, hC⟩
    by_cases hQ : K.Q2 = 0
    · exact formFactorTensor_eq_of_Q2_eq_zero K hQ _ _ _ _
    · rw [hC hQ]

/-- **Uniqueness of the coefficients.** With at least two spatial dimensions, two spin-zero
decompositions at one transition agree exactly when their `A` and `Cbar` agree and, off the
forward direction, their `C` agree. Off the forward direction the three tensor structures are
therefore linearly independent. -/
theorem formFactorTensor_eq_formFactorTensor_iff (hd : 2 ≤ d) {A C Cbar A' C' Cbar' : ℝ} :
    formFactorTensor K A C Cbar = formFactorTensor K A' C' Cbar' ↔
      A = A' ∧ Cbar = Cbar' ∧ (K.Q2 ≠ 0 → C = C') := by
  obtain ⟨e, hPe, hΔe, he⟩ := K.exists_spectator hd
  exact formFactorTensor_eq_formFactorTensor_iff_of_spectator K hPe hΔe he.ne

/-- In the forward direction `p = p'` the decomposition is `2 A p^μ p^ν + 2 M² Cbar g^{μν}`. -/
theorem formFactorTensor_apply_of_p_eq_pPrime (h : K.p = K.pPrime) (A C Cbar : ℝ)
    (v w : Vector d) :
    formFactorTensor K A C Cbar v w =
      2 * A * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ) + 2 * T.mass ^ 2 * Cbar * ⟪v, w⟫ₘ := by
  have hP : K.avgMomentum = K.p := by
    rw [avgMomentum_def, ← h, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hΔ : K.delta = 0 := by rw [delta_def, h, sub_self]
  simp [formFactorTensor_apply, hP, hΔ, tMom_def]

end Transition

/-! ### The form factors as functions of `Q²` -/

/-- The gravitational form factors of a spin-zero target, one triple for each part `a : ι` of the
energy-momentum tensor, each a function of `Q² ≥ 0`: `gff_A a`, `gff_C a` and the non-conserved
term `gff_Cbar a`. -/
@[ext]
structure FormFactors (ι : Type*) where
  /-- The momentum form factor `A_a(Q²)`. -/
  gff_A : ι → ℝ≥0 → ℝ
  /-- The stress form factor `C_a(Q²)`; the `D`-term of the part is `4 C_a(0)`. -/
  gff_C : ι → ℝ≥0 → ℝ
  /-- The non-conserved form factor `Cbar_a(Q²)`, which cancels in the conserved total. -/
  gff_Cbar : ι → ℝ≥0 → ℝ

variable {ι : Type*}

/-- A family `Θ a K` of matrix elements `⟨p'| T_a^{μν} |p⟩` of the parts `a : ι` of the
energy-momentum tensor between states of the target, indexed by the elastic transitions `K`, has
the gravitational form factors `F` if at every transition it is the spin-zero decomposition with
coefficients the values of `F` at `Q² = K.Q2`.

That the coefficients depend on the transition only through `Q²`, and that the three structures
exhaust the symmetric tensors allowed by covariance, hermiticity and time reversal, are part of
this assumption and are not derived here. -/
def HasFormFactors (Θ : ι → ElasticKinematics T d → BilinForm ℝ (Vector d))
    (F : FormFactors ι) : Prop :=
  ∀ a K, Θ a K = formFactorTensor K (F.gff_A a K.Q2) (F.gff_C a K.Q2) (F.gff_Cbar a K.Q2)

/-- `HasFormFactors Θ F` unfolds to the decomposition at every part and transition. -/
theorem hasFormFactors_iff (Θ : ι → ElasticKinematics T d → BilinForm ℝ (Vector d))
    (F : FormFactors ι) :
    HasFormFactors Θ F ↔ ∀ a K,
      Θ a K = formFactorTensor K (F.gff_A a K.Q2) (F.gff_C a K.Q2) (F.gff_Cbar a K.Q2) :=
  Iff.rfl

/-- Every triple of functions of `Q²` is the set of form factors of the family it defines. -/
theorem hasFormFactors_formFactorTensor (F : FormFactors ι) :
    HasFormFactors (fun a (K : ElasticKinematics T d) =>
      formFactorTensor K (F.gff_A a K.Q2) (F.gff_C a K.Q2) (F.gff_Cbar a K.Q2)) F :=
  fun _ _ => rfl

namespace HasFormFactors

variable {Θ : ι → ElasticKinematics T d → BilinForm ℝ (Vector d)} {F F' : FormFactors ι}

/-- The sum of the matrix elements over a set of parts is the decomposition with the summed form
factors. -/
theorem sum_eq (hF : HasFormFactors Θ F) (s : Finset ι) (K : ElasticKinematics T d) :
    ∑ a ∈ s, Θ a K = formFactorTensor K (∑ a ∈ s, F.gff_A a K.Q2) (∑ a ∈ s, F.gff_C a K.Q2)
      (∑ a ∈ s, F.gff_Cbar a K.Q2) := by
  simp only [hF _ K, sum_formFactorTensor]

/-- The coefficients at one transition, read off with the uniqueness theorem. -/
private theorem eq_of_hasFormFactors (hd : 2 ≤ d) (hF : HasFormFactors Θ F)
    (hF' : HasFormFactors Θ F') (a : ι) (K : ElasticKinematics T d) :
    F.gff_A a K.Q2 = F'.gff_A a K.Q2 ∧ F.gff_Cbar a K.Q2 = F'.gff_Cbar a K.Q2 ∧
      (K.Q2 ≠ 0 → F.gff_C a K.Q2 = F'.gff_C a K.Q2) :=
  (formFactorTensor_eq_formFactorTensor_iff K hd).mp ((hF a K).symm.trans (hF' a K))

/-- **Uniqueness of `gff_A`.** With at least two spatial dimensions, the momentum form factors of
a family are determined by it at every `Q² ≥ 0`. -/
theorem gff_A_eq (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') :
    F.gff_A = F'.gff_A := by
  funext a q
  obtain ⟨K, rfl⟩ := Set.range_eq_univ.mp (ElasticKinematics.range_Q2 (T := T) (by omega : 1 ≤ d)) q
  exact (eq_of_hasFormFactors hd hF hF' a K).1

/-- **Uniqueness of `gff_Cbar`.** With at least two spatial dimensions, the non-conserved form
factors of a family are determined by it at every `Q² ≥ 0`. -/
theorem gff_Cbar_eq (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') :
    F.gff_Cbar = F'.gff_Cbar := by
  funext a q
  obtain ⟨K, rfl⟩ := Set.range_eq_univ.mp (ElasticKinematics.range_Q2 (T := T) (by omega : 1 ≤ d)) q
  exact (eq_of_hasFormFactors hd hF hF' a K).2.1

/-- **Uniqueness of `gff_C` off the forward direction.** With at least two spatial dimensions, the
stress form factors of a family are determined by it at every `Q² ≠ 0`. -/
theorem gff_C_eq_of_ne_zero (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F')
    (a : ι) {q : ℝ≥0} (hq : q ≠ 0) : F.gff_C a q = F'.gff_C a q := by
  obtain ⟨K, rfl⟩ := Set.range_eq_univ.mp (ElasticKinematics.range_Q2 (T := T) (by omega : 1 ≤ d)) q
  exact (eq_of_hasFormFactors hd hF hF' a K).2.2 hq

/-- **Uniqueness of the form factors.** With at least two spatial dimensions, two sets of form
factors of one family whose stress form factors `gff_C` are continuous in `Q²` are equal. The
continuity fixes `gff_C a 0`, the `D`-term up to a factor four, which no matrix element sees
(`formFactorTensor_eq_of_Q2_eq_zero`). -/
theorem eq_of_continuous (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F')
    (hC : ∀ a, Continuous (F.gff_C a)) (hC' : ∀ a, Continuous (F'.gff_C a)) : F = F' := by
  refine FormFactors.ext (gff_A_eq hd hF hF') (funext fun a => ?_) (gff_Cbar_eq hd hF hF')
  exact (hC a).ext_on (dense_compl_singleton 0) (hC' a)
    fun q hq => gff_C_eq_of_ne_zero hd hF hF' a hq

/-- **Conservation and the non-conserved form factors.** With at least one spatial dimension, the
sum of the matrix elements over a set of parts is conserved at every transition,
`Δ_μ Σ_a ⟨p'| T_a^{μν} |p⟩ = 0`, exactly when the non-conserved form factors of those parts sum
to zero at every `Q² ≠ 0`. -/
theorem forall_sum_apply_delta_left_eq_zero_iff (hd : 1 ≤ d) (hF : HasFormFactors Θ F)
    (s : Finset ι) :
    (∀ (K : ElasticKinematics T d) w, (∑ a ∈ s, Θ a K) K.delta w = 0) ↔
      ∀ q : ℝ≥0, q ≠ 0 → ∑ a ∈ s, F.gff_Cbar a q = 0 := by
  simp only [hF.sum_eq s]
  refine ⟨fun h q hq => ?_, fun h K w => ?_⟩
  · obtain ⟨K, rfl⟩ := Set.range_eq_univ.mp (ElasticKinematics.range_Q2 (T := T) hd) q
    exact (forall_formFactorTensor_apply_delta_left_eq_zero_iff K
      (fun hK => hq (K.Q2_eq_zero_iff.mpr hK)) _ _ _).mp (h K)
  · rw [formFactorTensor_apply_delta_left]
    by_cases hK : K.Q2 = 0
    · simp [delta_def, K.Q2_eq_zero_iff.mp hK]
    · rw [h _ hK, mul_zero, zero_mul]

/-- **The momentum sum rule.** With at least one spatial dimension, the sum of the matrix elements
over a set of parts has the forward matrix element `⟨p| T^{μν} |p⟩ = 2 p^μ p^ν` of the
energy-momentum tensor between covariantly normalised states exactly when the momentum form
factors of those parts sum to one at `Q² = 0` and their non-conserved form factors to zero. -/
theorem forall_sum_apply_eq_of_p_eq_pPrime_iff (hd : 1 ≤ d) (hF : HasFormFactors Θ F)
    (s : Finset ι) :
    (∀ K : ElasticKinematics T d, K.p = K.pPrime →
        ∀ v w, (∑ a ∈ s, Θ a K) v w = 2 * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ)) ↔
      ∑ a ∈ s, F.gff_A a 0 = 1 ∧ ∑ a ∈ s, F.gff_Cbar a 0 = 0 := by
  -- at a forward transition both sides are spin-zero decompositions, `2 p^μ p^ν` with `A = 1`
  have key : ∀ K : ElasticKinematics T d, K.p = K.pPrime →
      ((∀ v w, (∑ a ∈ s, Θ a K) v w = 2 * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ)) ↔
        ∑ a ∈ s, F.gff_A a 0 = 1 ∧ ∑ a ∈ s, F.gff_Cbar a 0 = 0) := by
    intro K hK
    have hQ : K.Q2 = 0 := K.Q2_eq_zero_iff.mpr hK
    have hnorm : ∀ v w, 2 * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ) = formFactorTensor K 1 0 0 v w := by
      intro v w
      rw [formFactorTensor_apply_of_p_eq_pPrime K hK]
      ring
    obtain ⟨e, hPe, hΔe, he⟩ := K.exists_spectator_of_p_eq_pPrime hd hK
    simp only [hnorm, ← LinearMap.ext_iff₂, hF.sum_eq s, hQ,
      formFactorTensor_eq_formFactorTensor_iff_of_spectator K hPe hΔe he.ne, ne_eq,
      not_true_eq_false, IsEmpty.forall_iff, and_true]
  refine ⟨fun h => ?_, fun h K hK => (key K hK).mpr h⟩
  -- a forward transition: both momenta equal to the incoming momentum of any transition
  let K₀ : ElasticKinematics T d := Classical.arbitrary _
  let K : ElasticKinematics T d :=
    { p := K₀.p
      pPrime := K₀.p
      minkowskiProduct_p_self := K₀.minkowskiProduct_p_self
      minkowskiProduct_pPrime_self := K₀.minkowskiProduct_p_self
      timeComponent_p_pos := K₀.timeComponent_p_pos
      timeComponent_pPrime_pos := K₀.timeComponent_p_pos }
  exact (key K rfl).mp (h K rfl)

end HasFormFactors

end SpinZero

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani

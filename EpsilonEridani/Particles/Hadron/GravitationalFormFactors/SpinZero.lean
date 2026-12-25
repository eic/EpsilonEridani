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
the operator is: the total tensor is conserved exactly when the `Cbar` terms of the parts cancel
at every `Q²`, and it has the forward matrix element `2 p^μ p^ν` exactly when the `A` form
factors of the parts sum to one and their `Cbar` form factors to zero.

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

* `SpinZero.FormFactors ι` records `gffA`, `gffC`, `gffCbar`, each a function of a part label
  `a : ι` and of `Q² ≥ 0`. The non-conserved term `gffCbar` is a field for every part.
* `SpinZero.HasFormFactors Θ F` says that the target is spin-zero, `T.twiceSpin = 0`, that the
  family `Θ a K` of matrix elements of the part `a` over the elastic transitions `K` of the
  target is the decomposition above with the values of `F` at `Q² = K.Q2`, and that the stress
  and non-conserved form factors `gffC`, `gffCbar` of every part are continuous in `Q²`. As for
  the electromagnetic form factor of
  `EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero`, that the coefficients
  depend on the transition only through `Q²` is assumed; unlike there, where the single structure
  is proved, that the three structures exhaust what covariance, hermiticity and time reversal
  allow is also assumed here and not proved, and so is the continuity. The matrix elements fix
  `gffA` and `gffCbar` at every `Q²` and `gffC` at every `Q² ≠ 0`; with at least two spatial
  dimensions the continuity of `gffC` is what makes the form factors of a family unique, while
  the continuity of `gffCbar` is what the conservation criterion below needs at `Q² = 0`.
  `gffA` is not assumed continuous. The parts are recovered by
  `SpinZero.HasFormFactors.twiceSpin_eq_zero`, `SpinZero.HasFormFactors.apply_eq`,
  `SpinZero.HasFormFactors.continuous_gffC` and `continuous_gffCbar`, and a
  predicate is built from them by `SpinZero.hasFormFactors_formFactorTensor`.
* Uniqueness: with at least two spatial dimensions, two form-factor data of one family have the
  same `gffA` and `gffCbar`
  (`SpinZero.HasFormFactors.gffA_eq`, `SpinZero.HasFormFactors.gffCbar_eq`) and the same
  `gffC` at every `Q² ≠ 0` (`SpinZero.HasFormFactors.gffC_eq_of_ne_zero`). The value of `gffC`
  at `Q² = 0`, the `D`-term, is not seen by any matrix element; the continuity of `gffC` that
  `HasFormFactors` assumes fixes it, so a family has at most one set of form factors
  (`SpinZero.HasFormFactors.unique`). With the structure `(Δ^μ Δ^ν - g^{μν} Δ²) / 2` the `D`-term
  of the part is `gffC a 0` itself, not `4 * gffC a 0`. For the same `D` this `gffC` is four
  times the spin-half form factor `C` of the structure `C (Δ^μ Δ^ν - g^{μν} Δ²) / M` between
  Dirac spinors, whose `D`-term is `4 C(0)`, so that spin-half formula is not to be applied to
  the spin-zero `gffC`. The relation to the spin-half structures is not proved
  here.
* Conservation: the sum over a set of parts is conserved at every transition exactly when the
  `gffCbar` of those parts sum to zero at every `Q²`
  (`SpinZero.HasFormFactors.forall_sum_apply_delta_left_eq_zero_iff`). The matrix elements force
  the cancellation at every `Q² ≠ 0`; at `Q² = 0` the contraction with `Δ` is vacuous, and the
  cancellation there follows from the continuity of `gffCbar`. For a single part this
  says that a conserved part has only the two form factors `gffA`, `gffC`; for all parts it is
  the cancellation `Σ_a Cbar_a = 0` that the conserved total tensor requires.
* Normalisation: with states normalised as `⟨p'|p⟩ = 2 E (2π)³ δ³(p' - p)`, the four-momentum
  operator `∫ d³x T^{0ν}` acting on a one-particle state gives `⟨p| T^{μν}(0) |p⟩ = 2 p^μ p^ν`.
  The sum over a set of parts has this forward matrix element exactly when
  `Σ_a gffA a 0 = 1` and `Σ_a gffCbar a 0 = 0`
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
  have hΔ : K.delta = 0 := K.delta_eq_zero_iff.mpr (K.Q2_eq_zero_iff.mp hK)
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
  have hP : K.avgMomentum = K.p := K.avgMomentum_eq_p_of_p_eq_pPrime h
  have hΔ : K.delta = 0 := K.delta_eq_zero_iff.mpr h
  simp [formFactorTensor_apply, hP, hΔ, tMom_def]

end Transition

/-! ### The form factors as functions of `Q²` -/

/-- The gravitational form factors of a spin-zero target, one triple for each part `a : ι` of the
energy-momentum tensor, each a function of `Q² ≥ 0`: `gffA a`, `gffC a` and the non-conserved
term `gffCbar a`. -/
@[ext]
structure FormFactors (ι : Type*) where
  /-- The momentum form factor `A_a(Q²)`. -/
  gffA : ι → ℝ≥0 → ℝ
  /-- The stress form factor `C_a(Q²)`. With the structure `(Δ^μ Δ^ν - g^{μν} Δ²) / 2` the
  `D`-term of the part is `C_a(0)` itself, not `4 C_a(0)`: for the same `D` this `gffC` is four
  times the spin-half form factor `C` of the structure `C (Δ^μ Δ^ν - g^{μν} Δ²) / M` between
  Dirac spinors, whose `D`-term is `4 C(0)`, so that spin-half formula is not to be applied
  here. The relation to the spin-half structures is not proved here. -/
  gffC : ι → ℝ≥0 → ℝ
  /-- The non-conserved form factor `Cbar_a(Q²)`; the sum over parts is conserved exactly when
  these cancel at every `Q²` (`HasFormFactors.forall_sum_apply_delta_left_eq_zero_iff`). -/
  gffCbar : ι → ℝ≥0 → ℝ

variable {ι : Type*}

/-- A family `Θ a K` of matrix elements `⟨p'| T_a^{μν} |p⟩` of the parts `a : ι` of the
energy-momentum tensor between states of the target, indexed by the elastic transitions `K`, has
the gravitational form factors `F` if the target is spin-zero, `T.twiceSpin = 0`, at every
transition the family is the spin-zero decomposition with coefficients the values of `F` at
`Q² = K.Q2`, and the stress and non-conserved form factors of every part are continuous
functions of `Q²`.

That the coefficients depend on the transition only through `Q²`, that the three structures
exhaust the symmetric tensors allowed by covariance, hermiticity and time reversal, and the
continuity, are part of this assumption and are not derived here. The matrix elements fix
`gffA` and `gffCbar` at every `Q²` and `gffC` at every `Q² ≠ 0`. With at least two spatial
dimensions, the continuity of `gffC` is what makes the form factors unique: it fixes `gffC a 0`,
the `D`-term, which no matrix element sees. The continuity of `gffCbar` is assumed only so that
conservation forces `Σ_a gffCbar a 0 = 0`
(`HasFormFactors.forall_sum_apply_delta_left_eq_zero_iff`), where the contraction with `Δ` is
vacuous. `gffA` is not assumed continuous. -/
def HasFormFactors (Θ : ι → ElasticKinematics T d → BilinForm ℝ (Vector d))
    (F : FormFactors ι) : Prop :=
  T.twiceSpin = 0 ∧
    (∀ a K, Θ a K = formFactorTensor K (F.gffA a K.Q2) (F.gffC a K.Q2) (F.gffCbar a K.Q2)) ∧
    ∀ a, Continuous (F.gffC a) ∧ Continuous (F.gffCbar a)

/-- `HasFormFactors Θ F` unfolds to the spin of the target being zero, the decomposition at every
part and transition, and the continuity of the stress and non-conserved form factors. -/
theorem hasFormFactors_iff (Θ : ι → ElasticKinematics T d → BilinForm ℝ (Vector d))
    (F : FormFactors ι) :
    HasFormFactors Θ F ↔ T.twiceSpin = 0 ∧ (∀ a K,
      Θ a K = formFactorTensor K (F.gffA a K.Q2) (F.gffC a K.Q2) (F.gffCbar a K.Q2)) ∧
      ∀ a, Continuous (F.gffC a) ∧ Continuous (F.gffCbar a) :=
  Iff.rfl

/-- For a spin-zero target, every triple of functions of `Q²` whose stress and non-conserved
form factors are continuous in each part is the set of form factors of the family it defines. -/
theorem hasFormFactors_formFactorTensor (hT : T.twiceSpin = 0) (F : FormFactors ι)
    (h : ∀ a, Continuous (F.gffC a) ∧ Continuous (F.gffCbar a)) :
    HasFormFactors (fun a (K : ElasticKinematics T d) =>
      formFactorTensor K (F.gffA a K.Q2) (F.gffC a K.Q2) (F.gffCbar a K.Q2)) F :=
  ⟨hT, fun _ _ => rfl, h⟩

namespace HasFormFactors

variable {Θ : ι → ElasticKinematics T d → BilinForm ℝ (Vector d)} {F F' : FormFactors ι}

/-- A target with spin-zero gravitational form factors has spin zero. -/
theorem twiceSpin_eq_zero (hF : HasFormFactors Θ F) : T.twiceSpin = 0 :=
  hF.1

/-- The matrix element of a part at a transition is the decomposition with the values of the form
factors at its `Q²`. -/
theorem apply_eq (hF : HasFormFactors Θ F) (a : ι) (K : ElasticKinematics T d) :
    Θ a K = formFactorTensor K (F.gffA a K.Q2) (F.gffC a K.Q2) (F.gffCbar a K.Q2) :=
  hF.2.1 a K

/-- The stress form factor of every part is continuous in `Q²`. -/
theorem continuous_gffC (hF : HasFormFactors Θ F) (a : ι) : Continuous (F.gffC a) :=
  (hF.2.2 a).1

/-- The non-conserved form factor of every part is continuous in `Q²`. -/
theorem continuous_gffCbar (hF : HasFormFactors Θ F) (a : ι) : Continuous (F.gffCbar a) :=
  (hF.2.2 a).2

/-- The sum of the matrix elements over a set of parts is the decomposition with the summed form
factors. -/
theorem sum_eq (hF : HasFormFactors Θ F) (s : Finset ι) (K : ElasticKinematics T d) :
    ∑ a ∈ s, Θ a K = formFactorTensor K (∑ a ∈ s, F.gffA a K.Q2) (∑ a ∈ s, F.gffC a K.Q2)
      (∑ a ∈ s, F.gffCbar a K.Q2) := by
  simp only [hF.apply_eq _ K, sum_formFactorTensor]

/-- The coefficients at one transition, read off with the uniqueness theorem. -/
private theorem eq_of_hasFormFactors (hd : 2 ≤ d) (hF : HasFormFactors Θ F)
    (hF' : HasFormFactors Θ F') (a : ι) (K : ElasticKinematics T d) :
    F.gffA a K.Q2 = F'.gffA a K.Q2 ∧ F.gffCbar a K.Q2 = F'.gffCbar a K.Q2 ∧
      (K.Q2 ≠ 0 → F.gffC a K.Q2 = F'.gffC a K.Q2) :=
  (formFactorTensor_eq_formFactorTensor_iff K hd).mp
    ((hF.apply_eq a K).symm.trans (hF'.apply_eq a K))

/-- **Uniqueness of `gffA`.** With at least two spatial dimensions, the momentum form factors of
a family are determined by it at every `Q² ≥ 0`. -/
theorem gffA_eq (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') :
    F.gffA = F'.gffA := by
  funext a q
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by omega : 1 ≤ d) q
  exact (eq_of_hasFormFactors hd hF hF' a K).1

/-- **Uniqueness of `gffCbar`.** With at least two spatial dimensions, the non-conserved form
factors of a family are determined by it at every `Q² ≥ 0`. -/
theorem gffCbar_eq (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') :
    F.gffCbar = F'.gffCbar := by
  funext a q
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by omega : 1 ≤ d) q
  exact (eq_of_hasFormFactors hd hF hF' a K).2.1

/-- **Uniqueness of `gffC` off the forward direction.** With at least two spatial dimensions, the
stress form factors of a family are determined by it at every `Q² ≠ 0`. -/
theorem gffC_eq_of_ne_zero (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F')
    (a : ι) {q : ℝ≥0} (hq : q ≠ 0) : F.gffC a q = F'.gffC a q := by
  obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) (by omega : 1 ≤ d) q
  exact (eq_of_hasFormFactors hd hF hF' a K).2.2 hq

/-- **Uniqueness of the form factors.** With at least two spatial dimensions, a family has at
most one set of gravitational form factors: the momentum and non-conserved form factors are
determined by the matrix elements at every `Q²`, and the stress form factor at `Q² = 0` — the
`D`-term, which no matrix element sees (`formFactorTensor_eq_of_Q2_eq_zero`) — by the
continuity of `gffC` that `HasFormFactors` assumes. -/
theorem unique (hd : 2 ≤ d) (hF : HasFormFactors Θ F) (hF' : HasFormFactors Θ F') : F = F' := by
  refine FormFactors.ext (gffA_eq hd hF hF') (funext fun a => ?_) (gffCbar_eq hd hF hF')
  exact (hF.continuous_gffC a).ext_on (dense_compl_singleton 0) (hF'.continuous_gffC a)
    fun q hq => gffC_eq_of_ne_zero hd hF hF' a hq

/-- **Conservation and the non-conserved form factors.** With at least one spatial dimension, the
sum of the matrix elements over a set of parts is conserved at every transition,
`Δ_μ Σ_a ⟨p'| T_a^{μν} |p⟩ = 0`, exactly when the non-conserved form factors of those parts sum
to zero at every `Q²`. The matrix elements force the cancellation at every `Q² ≠ 0`; at
`Q² = 0`, where the contraction with `Δ` is vacuous, it follows from the continuity of
`gffCbar` that `HasFormFactors` assumes. -/
theorem forall_sum_apply_delta_left_eq_zero_iff (hd : 1 ≤ d) (hF : HasFormFactors Θ F)
    (s : Finset ι) :
    (∀ (K : ElasticKinematics T d) w, (∑ a ∈ s, Θ a K) K.delta w = 0) ↔
      ∀ q : ℝ≥0, ∑ a ∈ s, F.gffCbar a q = 0 := by
  simp only [hF.sum_eq s]
  refine ⟨fun h => ?_, fun h K w => ?_⟩
  · -- the cancellation off the forward direction, read off on a transition with that `Q²`
    have hne : ∀ q : ℝ≥0, q ≠ 0 → ∑ a ∈ s, F.gffCbar a q = 0 := fun q hq => by
      obtain ⟨K, rfl⟩ := ElasticKinematics.Q2_surjective (T := T) hd q
      exact (forall_formFactorTensor_apply_delta_left_eq_zero_iff K
        (fun hK => hq (K.Q2_eq_zero_iff.mpr hK)) _ _ _).mp (h K)
    -- extends to `Q² = 0` by continuity, `{0}ᶜ` being dense
    have hcont : Continuous fun q => ∑ a ∈ s, F.gffCbar a q :=
      continuous_finsetSum s fun a _ => hF.continuous_gffCbar a
    exact congrFun (hcont.ext_on (dense_compl_singleton 0) continuous_const hne)
  · rw [formFactorTensor_apply_delta_left, h, mul_zero, zero_mul]

/-- **The momentum sum rule.** With at least one spatial dimension, the sum of the matrix elements
over a set of parts has the forward matrix element `⟨p| T^{μν} |p⟩ = 2 p^μ p^ν` of the
energy-momentum tensor between covariantly normalised states exactly when the momentum form
factors of those parts sum to one at `Q² = 0` and their non-conserved form factors to zero. -/
theorem forall_sum_apply_eq_of_p_eq_pPrime_iff (hd : 1 ≤ d) (hF : HasFormFactors Θ F)
    (s : Finset ι) :
    (∀ K : ElasticKinematics T d, K.p = K.pPrime →
        ∀ v w, (∑ a ∈ s, Θ a K) v w = 2 * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ)) ↔
      ∑ a ∈ s, F.gffA a 0 = 1 ∧ ∑ a ∈ s, F.gffCbar a 0 = 0 := by
  -- at a forward transition both sides are spin-zero decompositions, `2 p^μ p^ν` with `A = 1`
  have key : ∀ K : ElasticKinematics T d, K.p = K.pPrime →
      ((∀ v w, (∑ a ∈ s, Θ a K) v w = 2 * (⟪K.p, v⟫ₘ * ⟪K.p, w⟫ₘ)) ↔
        ∑ a ∈ s, F.gffA a 0 = 1 ∧ ∑ a ∈ s, F.gffCbar a 0 = 0) := by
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
  -- a forward transition exists: `Q² = 0` is attained, and there `p = p'`
  obtain ⟨K, hK⟩ := ElasticKinematics.Q2_surjective (T := T) hd 0
  have hpp : K.p = K.pPrime := K.Q2_eq_zero_iff.mp hK
  exact (key K hpp).mp (h K hpp)

end HasFormFactors

end SpinZero

end GravitationalFormFactors
end Hadron
end Particles
end EpsilonEridani

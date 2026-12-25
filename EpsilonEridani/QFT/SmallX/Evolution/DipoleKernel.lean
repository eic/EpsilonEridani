/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The leading-order dipole kernel and the real-virtual cancellation

In Mueller's dipole picture, leading-order BFKL evolution of the colour dipole amplitude
`N x y` acts by

```
(K N) x y = (αbar / (2 π)) ∫ d²z ‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y - N x y).
```

A parent dipole `(x, y)` emits a soft gluon at the transverse position `z` and splits into the
two dipoles `(x, z)` and `(z, y)`. The *dipole kernel* `‖x - y‖² / (‖x - z‖² ‖z - y‖²)`
(`SmallX.dipoleKernel`), times `αbar / (2 π)`, is the emission rate per unit rapidity and per
unit transverse area; it is not normalisable. The *BFKL bracket*
`N x z + N z y - N x y` (`SmallX.bfklBracket`) is the scattering of the two daughter dipoles
(the real terms) minus that of the parent (the virtual term). The operator itself is
`SmallX.bfklOperator`.

The kernel is non-negative and behaves like `‖x - z‖⁻²` as `z → x` and like `‖z - y‖⁻²` as
`z → y`. Neither singularity is integrable in the transverse plane. The integral defining `K N`
therefore converges only through the *real-virtual cancellation*: for a colour-transparent
amplitude, `N x x = 0`, that is Hölder continuous of exponent `α > 0` with constant `C`, the
bracket is bounded by `2 C ‖x - z‖ ^ α` and by `2 C ‖y - z‖ ^ α`. It vanishes at both
singular points and makes the integrand `O(‖x - z‖ ^ (α - 2))` there, which is integrable in two
dimensions. At large `z` the kernel decays like `‖z‖⁻⁴`, which is integrable against a bounded
amplitude. When the parent dipole scatters, `N x y ≠ 0`, neither the real nor the virtual
terms are integrable on their own, so the cancellation is not an artefact of the estimate.

The operator vanishes on the diagonal, preserves the endpoint symmetry `N x y = N y x`, and has
the positive-minimum property: at a zero of a non-negative amplitude, `K N` is non-negative.
This last property is the generator-level form of positivity preservation.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole form of the BFKL equation, and
Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for the kernel,
its singularities and their cancellation.

## Main definitions

- `SmallX.dipoleKernel`: the leading-order dipole kernel `‖x - y‖² / (‖x - z‖² ‖z - y‖²)`.
- `SmallX.bfklBracket`: the real-virtual combination `N x z + N z y - N x y`.
- `SmallX.bfklOperator`: the leading-order BFKL operator at fixed coupling `αbar`.

## Main results

- `SmallX.dipoleKernel_nonneg`, `SmallX.dipoleKernel_comm`: the kernel is non-negative and
  symmetric in the parent endpoints.
- `SmallX.dipoleKernel_le_div`, `SmallX.div_le_dipoleKernel`: away from the antiquark, the
  kernel is comparable to `‖x - z‖⁻²`.
- `SmallX.abs_bfklBracket_le_left`, `SmallX.abs_bfklBracket_le_right`: the bracket of a
  colour-transparent `α`-Hölder amplitude is `O(‖x - z‖ ^ α)` and `O(‖y - z‖ ^ α)`.
- `SmallX.integrableOn_dipoleKernel_mul_ball`: the kernel times a function vanishing at the quark
  at a Hölder rate is integrable near the quark.
- `SmallX.integrableOn_dipoleKernel_compl_ball`: the kernel is integrable away from its two
  singular points.
- `SmallX.integrable_dipoleKernel_mul_bfklBracket`: **the real-virtual cancellation**. For a
  bounded, colour-transparent amplitude that is Hölder of positive exponent, the BFKL integrand
  is integrable over the whole transverse plane.
- `SmallX.not_integrable_dipoleKernel_mul_const` and
  `SmallX.not_integrable_dipoleKernel_mul_add`: the virtual term and the real terms are
  separately not integrable whenever the parent dipole scatters, `N x y ≠ 0`.
- `SmallX.bfklOperator_add`, `SmallX.bfklOperator_smul`: linearity of the operator.
- `SmallX.bfklOperator_self`, `SmallX.bfklOperator_comm`: the operator vanishes on the diagonal
  and preserves endpoint symmetry.
- `SmallX.bfklOperator_nonneg_of_apply_eq_zero`: the positive-minimum property.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Metric Set
open scoped NNReal

/-! ### The dipole kernel -/

/-- The **leading-order dipole kernel** `‖x - y‖² / (‖x - z‖² ‖z - y‖²)`. Times `αbar / (2 π)`,
it is the rate per unit rapidity and per unit transverse area at which a dipole with quark at `x`
and antiquark at `y` emits a soft gluon at the transverse position `z`, splitting into the dipoles
`(x, z)` and `(z, y)`. At the singular points `z = x` and `z = y` the division by zero makes it
`0`. -/
def dipoleKernel (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - y‖ ^ 2 / (‖x - z‖ ^ 2 * ‖z - y‖ ^ 2)

lemma dipoleKernel_def (x y z : EuclideanSpace ℝ (Fin 2)) :
    dipoleKernel x y z = ‖x - y‖ ^ 2 / (‖x - z‖ ^ 2 * ‖z - y‖ ^ 2) := (rfl)

/-- The dipole kernel is non-negative. -/
theorem dipoleKernel_nonneg (x y z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ dipoleKernel x y z := by
  rw [dipoleKernel_def]
  positivity

/-- The dipole kernel is symmetric under exchange of the quark and the antiquark. -/
theorem dipoleKernel_comm (x y z : EuclideanSpace ℝ (Fin 2)) :
    dipoleKernel y x z = dipoleKernel x y z := by
  rw [dipoleKernel_def, dipoleKernel_def, norm_sub_rev y x, norm_sub_rev y z, norm_sub_rev z x,
    mul_comm]

/-- A dipole of zero size does not emit. -/
@[simp]
theorem dipoleKernel_self (x z : EuclideanSpace ℝ (Fin 2)) : dipoleKernel x x z = 0 := by
  simp [dipoleKernel_def]

/-- The dipole kernel is measurable in the emission point. -/
@[fun_prop]
theorem measurable_dipoleKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable (dipoleKernel x y) := by
  unfold dipoleKernel
  fun_prop

/-- Away from the antiquark, the dipole kernel is bounded by the inverse square distance to the
quark: if `δ ≤ ‖z - y‖` with `δ > 0`, then `K x y z ≤ ‖x - y‖² / (δ² ‖x - z‖²)`. -/
theorem dipoleKernel_le_div {x y z : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ ‖z - y‖) : dipoleKernel x y z ≤ ‖x - y‖ ^ 2 / (δ ^ 2 * ‖x - z‖ ^ 2) := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [dipoleKernel_def]
  have hxz' : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [dipoleKernel_def, mul_comm (δ ^ 2)]
  gcongr

/-- Near the antiquark, the dipole kernel is bounded below by the inverse square distance to the
quark: if `0 < ‖z - y‖ ≤ D`, then `‖x - y‖² / (D² ‖x - z‖²) ≤ K x y z`. -/
theorem div_le_dipoleKernel {x y z : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hzy : 0 < ‖z - y‖)
    (h : ‖z - y‖ ≤ D) : ‖x - y‖ ^ 2 / (D ^ 2 * ‖x - z‖ ^ 2) ≤ dipoleKernel x y z := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [dipoleKernel_def]
  have hxz' : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [dipoleKernel_def, mul_comm (D ^ 2)]
  gcongr

/-! ### The BFKL bracket -/

/-- The **BFKL bracket** `N x z + N z y - N x y`: the scattering amplitudes of the two daughter
dipoles `(x, z)` and `(z, y)` produced by a gluon emitted at `z` (the real terms), minus that of
the parent dipole `(x, y)` (the virtual term). -/
def bfklBracket (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  N x z + N z y - N x y

variable {N M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}

lemma bfklBracket_def (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : bfklBracket N x y z = N x z + N z y - N x y := (rfl)

@[simp]
theorem bfklBracket_add (N M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    bfklBracket (N + M) x y z = bfklBracket N x y z + bfklBracket M x y z := by
  simp only [bfklBracket_def, Pi.add_apply]
  ring

@[simp]
theorem bfklBracket_smul (c : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : bfklBracket (c • N) x y z = c * bfklBracket N x y z := by
  simp only [bfklBracket_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- For a symmetric amplitude the bracket is symmetric under exchange of the parent endpoints. -/
theorem bfklBracket_comm (hN : ∀ x y, N x y = N y x) (x y z : EuclideanSpace ℝ (Fin 2)) :
    bfklBracket N y x z = bfklBracket N x y z := by
  rw [bfklBracket_def, bfklBracket_def, hN y z, hN z x, hN y x]
  ring

/-- **The real-virtual cancellation at the quark.** For a colour-transparent amplitude that is
Hölder continuous of exponent `α` with constant `C`, the bracket vanishes at `z = x` at the rate
`|N x z + N z y - N x y| ≤ 2 C ‖x - z‖ ^ α`. -/
theorem abs_bfklBracket_le_left {C α : ℝ≥0} (hN : HolderWith C α (Function.uncurry N))
    (hdiag : ∀ x, N x x = 0) (x y z : EuclideanSpace ℝ (Fin 2)) :
    |bfklBracket N x y z| ≤ 2 * C * ‖x - z‖ ^ (α : ℝ) := by
  have h₁ := hN.dist_le (x, z) (x, x)
  have h₂ := hN.dist_le (z, y) (x, y)
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hdiag, Real.dist_eq, sub_zero,
    Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_sub_rev] at h₁
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, Prod.dist_eq,
    dist_self, max_eq_left dist_nonneg, dist_eq_norm, norm_sub_rev] at h₂
  rw [bfklBracket_def]
  calc |N x z + N z y - N x y| ≤ |N x z| + |N z y - N x y| := by
        rw [add_sub_assoc]; exact abs_add_le _ _
    _ ≤ 2 * C * ‖x - z‖ ^ (α : ℝ) := by linarith

/-- **The real-virtual cancellation at the antiquark.** For a colour-transparent amplitude that is
Hölder continuous of exponent `α` with constant `C`, the bracket vanishes at `z = y` at the rate
`|N x z + N z y - N x y| ≤ 2 C ‖y - z‖ ^ α`. -/
theorem abs_bfklBracket_le_right {C α : ℝ≥0} (hN : HolderWith C α (Function.uncurry N))
    (hdiag : ∀ x, N x x = 0) (x y z : EuclideanSpace ℝ (Fin 2)) :
    |bfklBracket N x y z| ≤ 2 * C * ‖y - z‖ ^ (α : ℝ) := by
  have h₁ := hN.dist_le (z, y) (y, y)
  have h₂ := hN.dist_le (x, z) (x, y)
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hdiag, Real.dist_eq, sub_zero,
    Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, norm_sub_rev] at h₁
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, Prod.dist_eq,
    dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_sub_rev] at h₂
  rw [bfklBracket_def]
  calc |N x z + N z y - N x y| ≤ |N z y| + |N x z - N x y| := by
        rw [add_comm (N x z), add_sub_assoc]; exact abs_add_le _ _
    _ ≤ 2 * C * ‖y - z‖ ^ (α : ℝ) := by linarith

/-! ### Integrability of the BFKL integrand -/

/-- **Integrability near the quark.** The dipole kernel times a function vanishing at the quark
at the Hölder rate `|g z| ≤ K ‖x - z‖ ^ α`, `α > 0`, is integrable on every ball about the quark
that stays away from the antiquark: there the product is
`O(‖x - z‖ ^ (α - 2))`, which is integrable in two dimensions. -/
theorem integrableOn_dipoleKernel_mul_ball {x y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : δ < ‖x - y‖) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : AEStronglyMeasurable g)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hb : ∀ z, |g z| ≤ K * ‖x - z‖ ^ α) :
    IntegrableOn (fun z ↦ dipoleKernel x y z * g z) (ball x δ) := by
  set c := ‖x - y‖ ^ 2 / (‖x - y‖ - δ) ^ 2
  have hint : IntegrableOn (fun z ↦ c * K * ‖x - z‖ ^ (α - 2)) (ball x δ) :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (by simp; linarith) x).const_mul _
  refine hint.mono' ((measurable_dipoleKernel x y).aestronglyMeasurable.mul hg).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rcases eq_or_ne x z with rfl | hxz
  · simp only [dipoleKernel_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, div_zero]
    positivity
  have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [mem_ball, dist_eq_norm] at hz
  -- Away from the antiquark: `‖z - y‖ ≥ ‖x - y‖ - ‖z - x‖ ≥ ‖x - y‖ - δ > 0`.
  have hzy : ‖x - y‖ - δ ≤ ‖z - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev x z] at this
    linarith
  have hker := dipoleKernel_le_div (x := x) (sub_pos.2 hδ) hzy
  rw [div_mul_eq_div_div] at hker
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dipoleKernel_nonneg x y z)]
  calc dipoleKernel x y z * |g z| ≤ c / ‖x - z‖ ^ 2 * (K * ‖x - z‖ ^ α) :=
        mul_le_mul hker (hb z) (abs_nonneg _) (by positivity)
    _ = c * K * ‖x - z‖ ^ (α - 2) := by
        rw [Real.rpow_sub ht, Real.rpow_two]
        ring

/-- **Integrability away from the singular points.** Outside balls of any positive radius about
the quark and the antiquark, the dipole kernel is integrable: it decays like `‖z‖⁻⁴` at large
`z`. -/
theorem integrableOn_dipoleKernel_compl_ball (x y : EuclideanSpace ℝ (Fin 2)) {δ : ℝ}
    (hδ : 0 < δ) : IntegrableOn (dipoleKernel x y) (ball x δ ∪ ball y δ)ᶜ := by
  set c := ‖x - y‖ / δ + 1
  have hc : 0 < c := by positivity
  have hpow : IntegrableOn (fun z ↦ ‖x - z‖ ^ (-4 : ℝ)) (closedBall x (δ / 2))ᶜ := by
    have h0 : IntegrableOn (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ (-4 : ℝ))
        (closedBall 0 (δ / 2))ᶜ :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hδ)).2 (by simp; norm_num)
    have hpre : (fun w ↦ x + w) ⁻¹' (closedBall x (δ / 2))ᶜ = (closedBall 0 (δ / 2))ᶜ := by
      ext w; simp [mem_closedBall, dist_eq_norm]
    rw [← (measurePreserving_add_left volume x).integrableOn_comp_preimage
      (measurableEmbedding_addLeft x), hpre]
    simpa [Function.comp_def] using h0
  have hsub : (ball x δ ∪ ball y δ)ᶜ ⊆ (closedBall x (δ / 2))ᶜ :=
    compl_subset_compl.2 (subset_union_of_subset_left
      (closedBall_subset_ball (half_lt_self hδ)) _)
  refine ((hpow.mono_set hsub).const_mul (‖x - y‖ ^ 2 * c ^ 2)).mono'
    (measurable_dipoleKernel x y).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.union measurableSet_ball).compl] with z hz
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hz
  obtain ⟨hzx, hzy⟩ := hz
  rw [norm_sub_rev] at hzx
  have ht : 0 < ‖x - z‖ := hδ.trans_le hzx
  -- `‖x - z‖ ≤ ‖x - y‖ + ‖z - y‖ ≤ (‖x - y‖ / δ + 1) ‖z - y‖`, since `δ ≤ ‖z - y‖`.
  have h3 : ‖x - z‖ / c ≤ ‖z - y‖ := by
    rw [div_le_iff₀ hc]
    have h₁ := norm_sub_le_norm_sub_add_norm_sub x y z
    rw [norm_sub_rev y z] at h₁
    have h₂ : ‖x - y‖ / δ * δ ≤ ‖x - y‖ / δ * ‖z - y‖ := by gcongr
    rw [div_mul_cancel₀ _ hδ.ne'] at h₂
    linarith
  have hker := dipoleKernel_le_div (x := x) (by positivity) h3
  have hker' : ‖x - y‖ ^ 2 / ((‖x - z‖ / c) ^ 2 * ‖x - z‖ ^ 2) =
      ‖x - y‖ ^ 2 * c ^ 2 * ‖x - z‖ ^ (-4 : ℝ) := by
    rw [Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [hker'] at hker
  rwa [Real.norm_of_nonneg (dipoleKernel_nonneg x y z)]

/-- **The real-virtual cancellation.** For a bounded, colour-transparent amplitude that is Hölder
continuous of positive exponent, the leading-order BFKL integrand
`‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y - N x y)` is integrable over the transverse plane.
The singularities of the kernel at `z = x` and `z = y` are cancelled by the vanishing of the
bracket there, and the `‖z‖⁻⁴` decay of the kernel controls large `z`. -/
theorem integrable_dipoleKernel_mul_bfklBracket {C α : ℝ≥0} {B : ℝ} (hα : 0 < α)
    (hN : HolderWith C α (Function.uncurry N)) (hdiag : ∀ x, N x x = 0)
    (hB : ∀ x y, |N x y| ≤ B) (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z ↦ dipoleKernel x y z * bfklBracket N x y z) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set δ := ‖x - y‖ / 2
  have hcont := hN.continuous hα
  have hbr : Continuous (bfklBracket N x y) := by
    have h₁ : Continuous (N x) := hcont.comp (Continuous.prodMk_right x)
    have h₂ : Continuous fun z ↦ N z y := hcont.comp (Continuous.prodMk_left y)
    exact (h₁.add h₂).sub continuous_const
  have hbr3 (z : EuclideanSpace ℝ (Fin 2)) : ‖bfklBracket N x y z‖ ≤ 3 * B := by
    rw [Real.norm_eq_abs, bfklBracket_def]
    have := hB x z; have := hB z y; have := hB x y
    rw [abs_le] at *
    constructor <;> linarith
  -- Split the plane into the balls of radius `δ` about the two endpoints and their complement.
  rw [← integrableOn_univ, ← union_compl_self (ball x δ ∪ ball y δ)]
  refine (IntegrableOn.union ?_ ?_).union ?_
  · exact integrableOn_dipoleKernel_mul_ball (half_lt_self hr) hbr.aestronglyMeasurable
      (by positivity) (NNReal.coe_pos.2 hα) (abs_bfklBracket_le_left hN hdiag x y)
  · -- Near the antiquark, by the symmetry of the kernel.
    have h := integrableOn_dipoleKernel_mul_ball (x := y) (y := x) (δ := δ)
      (by rw [norm_sub_rev]; exact half_lt_self hr) hbr.aestronglyMeasurable
      (by positivity) (NNReal.coe_pos.2 hα) (abs_bfklBracket_le_right hN hdiag x y)
    exact h.congr_fun (fun z _ ↦ by rw [dipoleKernel_comm]) measurableSet_ball
  · exact (integrableOn_dipoleKernel_compl_ball x y (half_pos hr)).mul_bdd
      hbr.aestronglyMeasurable.restrict (ae_of_all _ hbr3)

/-! ### The separate divergences -/

/-- The singularity of the dipole kernel at the quark is not integrable against any function
that is continuous and non-zero there. -/
theorem not_integrable_dipoleKernel_mul_of_continuousAt {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousAt g x) (hgx : g x ≠ 0) :
    ¬Integrable (fun z ↦ dipoleKernel x y z * g z) := by
  intro hint
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hgx' : 0 < |g x| := abs_pos.2 hgx
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousAt_iff.1 hg (|g x| / 2) (half_pos hgx')
  set ρ := min ε (‖x - y‖ / 2) with hρ_def
  have hρ : 0 < ρ := lt_min hε (half_pos hr)
  -- On `ball x ρ`, `‖x - z‖⁻² ≤ (9 / (2 |g x|)) ‖K x y z g z‖`, which would make `‖x - z‖⁻²`
  -- integrable near `x`.
  have hpow : IntegrableOn (fun z ↦ ‖x - z‖ ^ (-2 : ℝ)) (ball x ρ) := by
    refine ((hint.integrableOn (s := ball x ρ)).norm.const_mul (9 / (2 * |g x|))).mono'
      (by fun_prop : Measurable fun z ↦ ‖x - z‖ ^ (-2 : ℝ)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne x z with rfl | hxz
    · simp only [sub_self, norm_zero]
      rw [Real.zero_rpow (by norm_num)]
      positivity
    have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
    rw [mem_ball] at hz
    have hzx : ‖x - z‖ < ‖x - y‖ / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hz.trans_le (min_le_right _ _)
    have hgz : |g x| / 2 ≤ |g z| := by
      have := hεg (hz.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (g x) (g z)
      rw [abs_sub_comm] at this
      linarith
    -- Near the quark, `0 < ‖z - y‖ ≤ 3 ‖x - y‖ / 2`.
    have hzy : ‖z - y‖ ≤ 3 * ‖x - y‖ / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub z x y
      rw [norm_sub_rev z x] at this
      linarith
    have hzy' : 0 < ‖z - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x z y
      linarith
    have hker := div_le_dipoleKernel (x := x) hzy' hzy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dipoleKernel_nonneg x y z),
      Real.rpow_neg ht.le, Real.rpow_two]
    calc (‖x - z‖ ^ 2)⁻¹ = 9 / (2 * |g x|) *
          (‖x - y‖ ^ 2 / ((3 * ‖x - y‖ / 2) ^ 2 * ‖x - z‖ ^ 2) * (|g x| / 2)) := by
          field_simp
          ring
      _ ≤ 9 / (2 * |g x|) * (dipoleKernel x y z * |g z|) := by
          gcongr
          exact dipoleKernel_nonneg x y z
  have := (TauCeti.integrableOn_norm_rpow_ball_iff hρ).1
    ((TauCeti.integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball x).1 hpow)
  simp at this

/-- **The virtual term diverges.** If the parent dipole scatters, `N x y ≠ 0`, then the virtual
term `‖x - y‖² / (‖x - z‖² ‖z - y‖²) N x y` is not integrable over the transverse plane. -/
theorem not_integrable_dipoleKernel_mul_const {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hN : N x y ≠ 0) : ¬Integrable (fun z ↦ dipoleKernel x y z * N x y) :=
  not_integrable_dipoleKernel_mul_of_continuousAt hxy continuousAt_const hN

/-- **The real terms diverge.** For a colour-transparent amplitude continuous in each endpoint
at the quark, if the parent dipole scatters, `N x y ≠ 0`, then the real-emission term
`‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y)` is not integrable over the transverse plane:
as `z → x` the daughter amplitudes tend to `N x x + N x y = N x y`. -/
theorem not_integrable_dipoleKernel_mul_add {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (h₁ : ContinuousAt (N x) x) (h₂ : ContinuousAt (fun z ↦ N z y) x) (hdiag : N x x = 0)
    (hN : N x y ≠ 0) : ¬Integrable (fun z ↦ dipoleKernel x y z * (N x z + N z y)) :=
  not_integrable_dipoleKernel_mul_of_continuousAt hxy (h₁.add h₂) (by simpa [hdiag] using hN)

/-! ### The leading-order BFKL operator -/

/-- The **leading-order BFKL operator** at fixed coupling `αbar = α_s N_c / π`:
`(K N) x y = (αbar / (2 π)) ∫ d²z ‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y - N x y)`.
The integral is a Bochner integral, and is meaningful when the integrand is integrable, which
`SmallX.integrable_dipoleKernel_mul_bfklBracket` guarantees for bounded, colour-transparent,
Hölder continuous amplitudes. -/
def bfklOperator (αbar : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  αbar / (2 * Real.pi) * ∫ z, dipoleKernel x y z * bfklBracket N x y z

lemma bfklOperator_def (αbar : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    bfklOperator αbar N x y =
      αbar / (2 * Real.pi) * ∫ z, dipoleKernel x y z * bfklBracket N x y z := (rfl)

/-- The BFKL operator is additive on amplitudes whose BFKL integrands are integrable. -/
theorem bfklOperator_add (αbar : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hN : Integrable fun z ↦ dipoleKernel x y z * bfklBracket N x y z)
    (hM : Integrable fun z ↦ dipoleKernel x y z * bfklBracket M x y z) :
    bfklOperator αbar (N + M) x y = bfklOperator αbar N x y + bfklOperator αbar M x y := by
  simp only [bfklOperator_def, bfklBracket_add, mul_add, integral_add hN hM]

/-- The BFKL operator is homogeneous. -/
@[simp]
theorem bfklOperator_smul (αbar c : ℝ)
    (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    bfklOperator αbar (c • N) x y = c * bfklOperator αbar N x y := by
  simp only [bfklOperator_def, bfklBracket_smul, mul_left_comm _ c, integral_const_mul]

/-- The BFKL operator vanishes on the diagonal: a dipole of zero size does not evolve, so
evolution preserves colour transparency. -/
@[simp]
theorem bfklOperator_self (αbar : ℝ)
    (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : bfklOperator αbar N x x = 0 := by
  simp [bfklOperator_def]

/-- The BFKL operator preserves the symmetry of an amplitude under exchange of the endpoints. -/
theorem bfklOperator_comm (αbar : ℝ) (hN : ∀ x y, N x y = N y x)
    (x y : EuclideanSpace ℝ (Fin 2)) : bfklOperator αbar N y x = bfklOperator αbar N x y := by
  simp only [bfklOperator_def, dipoleKernel_comm y x, bfklBracket_comm hN y x]

/-- **The positive-minimum property.** At a zero of a non-negative amplitude, the BFKL operator
at non-negative coupling is non-negative: there the virtual term vanishes and only the
non-negative real terms remain. -/
theorem bfklOperator_nonneg_of_apply_eq_zero {αbar : ℝ} (hαbar : 0 ≤ αbar) (hN : 0 ≤ N)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : N x y = 0) : 0 ≤ bfklOperator αbar N x y := by
  rw [bfklOperator_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun z ↦ ?_)
  rw [bfklBracket_def, hxy, sub_zero]
  exact mul_nonneg (dipoleKernel_nonneg x y z) (add_nonneg (hN x z) (hN z y))

end SmallX
end QFT
end EpsilonEridani

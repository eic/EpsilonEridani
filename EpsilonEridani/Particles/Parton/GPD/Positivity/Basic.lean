/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Basic
public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Positivity bounds on generalized parton distributions

For a physical hadron, in the quark region `0 ≤ ξ < x ≤ 1`, a generalized parton distribution is
an overlap of the light-cone wave functions of the incoming and the outgoing hadron. The struck
quark carries the light-cone momentum fraction `x_in = (x + ξ) / (1 + ξ)` of the incoming hadron,
whose plus momentum is `(1 + ξ) P⁺`, and the returning quark the fraction
`x_out = (x - ξ) / (1 - ξ)` of the outgoing hadron, whose plus momentum is `(1 - ξ) P⁺`
(`GPD.momentumFractionIn` and `GPD.momentumFractionOut`, defined in
`EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic`). The helicity non-flip overlap is the
combination

  `√(1 - ξ²) H(x, ξ, t) - ξ² / √(1 - ξ²) E(x, ξ, t)`,

and the two diagonal overlaps are the forward quark densities `q(x_in)` and `q(x_out)`. These three
numbers form the Gram matrix of two wave functions,

  `nonFlipPositivityMatrix = !![q(x_in), √(1 - ξ²) H - ξ² / √(1 - ξ²) E;
                          √(1 - ξ²) H - ξ² / √(1 - ξ²) E, q(x_out)]`,

and a Gram matrix is positive semidefinite. It is the helicity non-flip `2 × 2` principal minor of
the matrix of helicity amplitudes; the minors involving helicity flip and the polarized GPD
H-tilde are not treated here. That overlap representation is the physical origin of the bound;
it is not formalised here. Positive semidefiniteness of `nonFlipPositivityMatrix` is the hypothesis
of the bounds `abs_sub_le_nonFlipPositivityBound` and
`abs_H_zero_skewness_le_of_posSemidef_nonFlipPositivityMatrix`, which are its principal minors;
the degeneration statement `tendsto_nonFlipPositivityBound_nhdsGT` concerns `nonFlipPositivityBound`
alone. The hypothesis concerns a physically defined, non-negative quark density: like the forward
bounds of `EpsilonEridani.Particles.Parton.PDF.Positivity`, it is not preserved verbatim by a
minimal-subtraction redefinition of the densities
(`EpsilonEridani.Particles.Parton.PDF.MsbarPositivity`).
No bound is claimed in the region `|x| < ξ`, where the distribution is an amplitude for emitting a
quark–antiquark pair and has no density interpretation.

## Main definitions

* `GPD.helicityNonFlip`: the combination `√(1 - ξ²) H - ξ² / √(1 - ξ²) E`.
* `GPD.nonFlipPositivityMatrix`: the `2 × 2` matrix above, for a model, a forward density and a
  scale.
* `GPD.nonFlipPositivityBound`: the geometric mean `√(q(x_in) q(x_out) / (1 - ξ²))`.

## Main results

* `posSemidef_nonFlipPositivityMatrix_iff`: the matrix is positive semidefinite exactly when both
  forward densities are non-negative and the square of the non-flip combination is at most their
  product.
* `abs_sub_le_nonFlipPositivityBound`: the bound
  `|H - ξ² / (1 - ξ²) E| ≤ √(q(x_in) q(x_out) / (1 - ξ²))`.
* `abs_H_zero_skewness_le_of_posSemidef_nonFlipPositivityMatrix`: at zero skewness,
  `|H(x, 0, t)| ≤ q(x)`.
* `tendsto_nonFlipPositivityBound_nhdsGT`: the bound degenerates as `x → ξ⁺`. There `x_out → 0⁺`,
  and if the forward density diverges at small momentum fraction and stays bounded below by a
  positive constant at `x_in`, the bound tends to `+∞`, so it carries no information near the
  boundary of the quark region.

The relation to positive definiteness of the zero-skewness profile in the transverse momentum
transfer, and a model satisfying the bound but not positive definite, are in
`EpsilonEridani.Particles.Parton.GPD.Positivity.ImpactParameter`.

## References

* B. Pire, J. Soffer and O. Teryaev, *Positivity constraints for off-forward parton
  distributions*, Eur. Phys. J. C **8** (1999) 103 (arXiv:hep-ph/9804284).
* M. Diehl, T. Feldmann, R. Jakob and P. Kroll, *The overlap representation of skewed quark and
  gluon distributions*, Nucl. Phys. B **596** (2001) 33 (arXiv:hep-ph/0009255).
* P. V. Pobylitsa, *Disentangling positivity constraints for generalized parton distributions*,
  Phys. Rev. D **65** (2002) 114015 (arXiv:hep-ph/0201030).
* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41
  (arXiv:hep-ph/0307382), the discussion of positivity constraints, for the bound in the form with
  `E`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace EpsilonEridani.Particles.Parton.GPD

variable {Flavor : Type}

/-! ### The positivity matrix -/

/-- The helicity non-flip combination `√(1 - ξ²) H(x, ξ, t) - ξ² / √(1 - ξ²) E(x, ξ, t)` of
flavour `i`. For a physical hadron, in the overlap representation, this is the overlap of the
incoming and outgoing light-cone wave functions in the quark region. -/
def helicityNonFlip (M : Model Flavor) (i : Flavor) (x ξ t : ℝ) : ℝ :=
  √(1 - ξ ^ 2) * M.H i x ξ t - ξ ^ 2 / √(1 - ξ ^ 2) * M.E i x ξ t

lemma helicityNonFlip_def (M : Model Flavor) (i : Flavor) (x ξ t : ℝ) :
    helicityNonFlip M i x ξ t =
      √(1 - ξ ^ 2) * M.H i x ξ t - ξ ^ 2 / √(1 - ξ ^ 2) * M.E i x ξ t := (rfl)

/-- At zero skewness the non-flip combination is `H`: `E` drops out. -/
@[simp]
lemma helicityNonFlip_zero_skewness (M : Model Flavor) (i : Flavor) (x t : ℝ) :
    helicityNonFlip M i x 0 t = M.H i x 0 t := by
  simp [helicityNonFlip_def]

/-- The non-flip combination is `√(1 - ξ²) (H - ξ² / (1 - ξ²) E)`. For `|ξ| ≥ 1` both sides
vanish, since then `√(1 - ξ²) = 0`. -/
lemma helicityNonFlip_eq_sqrt_mul (M : Model Flavor) (i : Flavor) (x ξ t : ℝ) :
    helicityNonFlip M i x ξ t =
      √(1 - ξ ^ 2) * (M.H i x ξ t - ξ ^ 2 / (1 - ξ ^ 2) * M.E i x ξ t) := by
  rcases le_or_gt (1 - ξ ^ 2) 0 with hneg | hpos
  · simp [helicityNonFlip_def, Real.sqrt_eq_zero'.2 hneg]
  have hs : 0 < √(1 - ξ ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(1 - ξ ^ 2) ^ 2 = 1 - ξ ^ 2 := Real.sq_sqrt hpos.le
  have hdiv : ξ ^ 2 / √(1 - ξ ^ 2) = √(1 - ξ ^ 2) * (ξ ^ 2 / (1 - ξ ^ 2)) := by
    rw [mul_div_assoc', div_eq_div_iff hs.ne' hpos.ne']
    linear_combination -(ξ ^ 2) * hsq
  rw [helicityNonFlip_def, hdiv]
  ring

/-- The helicity non-flip positivity matrix of flavour `i` at `(x, ξ, t)` for a model `M` and a
forward density `f` at scale `Q2`: the forward densities at the incoming and outgoing momentum
fractions on the diagonal and the helicity non-flip combination off the diagonal. For a physical
hadron, in the
overlap representation, this is the Gram matrix of the incoming and outgoing light-cone wave
functions in the quark region `0 ≤ ξ < x ≤ 1`. Its positive semidefiniteness is a hypothesis of
the bounds below, not a property of the definition. -/
def nonFlipPositivityMatrix (M : Model Flavor) (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor)
    (x ξ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f i (momentumFractionIn x ξ) Q2, helicityNonFlip M i x ξ t;
    helicityNonFlip M i x ξ t, f i (momentumFractionOut x ξ) Q2]

lemma nonFlipPositivityMatrix_def (M : Model Flavor) (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor)
    (x ξ t : ℝ) :
    nonFlipPositivityMatrix M f Q2 i x ξ t =
      !![f i (momentumFractionIn x ξ) Q2, helicityNonFlip M i x ξ t;
        helicityNonFlip M i x ξ t, f i (momentumFractionOut x ξ) Q2] := (rfl)

/-- The positivity matrix is positive semidefinite exactly when both forward densities are
non-negative and the square of the non-flip combination is at most their product: its principal
minors. -/
theorem posSemidef_nonFlipPositivityMatrix_iff {M : Model Flavor} {f : PDF.Pdf Flavor} {Q2 : ℝ}
    {i : Flavor} {x ξ t : ℝ} :
    (nonFlipPositivityMatrix M f Q2 i x ξ t).PosSemidef ↔
      0 ≤ f i (momentumFractionIn x ξ) Q2 ∧ 0 ≤ f i (momentumFractionOut x ξ) Q2 ∧
        helicityNonFlip M i x ξ t ^ 2 ≤
          f i (momentumFractionIn x ξ) Q2 * f i (momentumFractionOut x ξ) Q2 := by
  simpa [nonFlipPositivityMatrix_def] using Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ)
    (f i (momentumFractionIn x ξ) Q2) (helicityNonFlip M i x ξ t)
    (f i (momentumFractionOut x ξ) Q2)

/-! ### The bound and its degeneration -/

/-- The positivity bound `√(q(x_in) q(x_out) / (1 - ξ²))` of flavour `i` at `(x, ξ)`: the
geometric mean of the forward density `f` at scale `Q2` at the incoming and outgoing momentum
fractions, divided by `√(1 - ξ²)`. -/
def nonFlipPositivityBound (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor) (x ξ : ℝ) : ℝ :=
  √(f i (momentumFractionIn x ξ) Q2 * f i (momentumFractionOut x ξ) Q2 / (1 - ξ ^ 2))

lemma nonFlipPositivityBound_def (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor) (x ξ : ℝ) :
    nonFlipPositivityBound f Q2 i x ξ =
      √(f i (momentumFractionIn x ξ) Q2 * f i (momentumFractionOut x ξ) Q2 / (1 - ξ ^ 2)) :=
  (rfl)

lemma nonFlipPositivityBound_nonneg (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor) (x ξ : ℝ) :
    0 ≤ nonFlipPositivityBound f Q2 i x ξ :=
  Real.sqrt_nonneg _

/-- At zero skewness both momentum fractions are `x`, and the bound is `|q(x)|`. -/
@[simp]
lemma nonFlipPositivityBound_zero_skewness (f : PDF.Pdf Flavor) (Q2 : ℝ) (i : Flavor) (x : ℝ) :
    nonFlipPositivityBound f Q2 i x 0 = |f i x Q2| := by
  simp [nonFlipPositivityBound_def, Real.sqrt_mul_self_eq_abs]

/-- **The positivity bound.** If the positivity matrix is positive semidefinite then
`|H - ξ² / (1 - ξ²) E| ≤ √(q(x_in) q(x_out) / (1 - ξ²))`. -/
theorem abs_sub_le_nonFlipPositivityBound {M : Model Flavor} {f : PDF.Pdf Flavor} {Q2 : ℝ}
    {i : Flavor} {x ξ t : ℝ} (hP : (nonFlipPositivityMatrix M f Q2 i x ξ t).PosSemidef)
    (hξ : |ξ| < 1) :
    |M.H i x ξ t - ξ ^ 2 / (1 - ξ ^ 2) * M.E i x ξ t| ≤ nonFlipPositivityBound f Q2 i x ξ := by
  obtain ⟨-, -, hle⟩ := posSemidef_nonFlipPositivityMatrix_iff.1 hP
  have hpos : 0 < 1 - ξ ^ 2 := sub_pos.2 (sq_lt_one_iff_abs_lt_one ξ |>.2 hξ)
  rw [helicityNonFlip_eq_sqrt_mul M i x ξ t, mul_pow, Real.sq_sqrt hpos.le] at hle
  rw [nonFlipPositivityBound_def]
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ hpos]
  linarith

/-- **The zero-skewness bound.** If the positivity matrix at zero skewness is positive
semidefinite then `|H(x, 0, t)| ≤ q(x)`. -/
theorem abs_H_zero_skewness_le_of_posSemidef_nonFlipPositivityMatrix {M : Model Flavor}
    {f : PDF.Pdf Flavor} {Q2 : ℝ} {i : Flavor} {x t : ℝ}
    (hP : (nonFlipPositivityMatrix M f Q2 i x 0 t).PosSemidef) :
    |M.H i x 0 t| ≤ f i x Q2 := by
  have h := abs_sub_le_nonFlipPositivityBound hP (by norm_num)
  have hf : 0 ≤ f i x Q2 := by simpa using (posSemidef_nonFlipPositivityMatrix_iff.1 hP).1
  simpa [abs_of_nonneg hf] using h

/-- **The bound degenerates at the boundary of the quark region.** For `|ξ| < 1`, as `x`
decreases to `ξ` (in the quark region `0 ≤ ξ`, from within that region), the outgoing momentum
fraction tends to `0`. If the forward density diverges there and stays bounded below by `c > 0` at
the incoming momentum fraction, the positivity bound tends to `+∞`. -/
theorem tendsto_nonFlipPositivityBound_nhdsGT {f : PDF.Pdf Flavor} {Q2 : ℝ} {i : Flavor}
    {ξ c : ℝ} (hξ : |ξ| < 1) (hc : 0 < c) (hf : Tendsto (fun y => f i y Q2) (𝓝[>] 0) atTop)
    (hin : ∀ᶠ x in 𝓝[>] ξ, c ≤ f i (momentumFractionIn x ξ) Q2) :
    Tendsto (fun x => nonFlipPositivityBound f Q2 i x ξ) (𝓝[>] ξ) atTop := by
  have hpos : 0 < 1 - ξ ^ 2 := sub_pos.2 (sq_lt_one_iff_abs_lt_one ξ |>.2 hξ)
  have hout : Tendsto (fun x => f i (momentumFractionOut x ξ) Q2) (𝓝[>] ξ) atTop :=
    hf.comp (tendsto_momentumFractionOut_nhdsGT (abs_lt.1 hξ).2)
  have hlow : Tendsto (fun x => c / (1 - ξ ^ 2) * f i (momentumFractionOut x ξ) Q2) (𝓝[>] ξ)
      atTop := hout.const_mul_atTop (div_pos hc hpos)
  have hprod : Tendsto (fun x => f i (momentumFractionIn x ξ) Q2 *
      f i (momentumFractionOut x ξ) Q2 / (1 - ξ ^ 2)) (𝓝[>] ξ) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hin, hout.eventually_ge_atTop 0] with x hx hx0
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    exact mul_le_mul_of_nonneg_right hx hx0
  exact Real.tendsto_sqrt_atTop.comp hprod

end EpsilonEridani.Particles.Parton.GPD

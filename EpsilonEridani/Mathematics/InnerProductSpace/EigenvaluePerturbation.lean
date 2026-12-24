/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.Normed.Operator.BauerFike

/-!
# First-order perturbation of a simple eigenvalue

Let `H` be a symmetric operator on an inner product space with a unit eigenvector `ψ`,
`H ψ = λ ψ`, and suppose that `λ` is isolated by a gap `δ`: on the orthogonal complement of `ψ`
the operator `H - λ` is bounded below by `δ`. Let `V` be a symmetric perturbation of size at most
`ε`, `‖V x‖ ≤ ε ‖x‖`. First-order (Rayleigh–Schrödinger) perturbation theory says that the
eigenvalue of `H + V` near `λ` is `λ + ⟪V ψ, ψ⟫` up to a remainder of second order in `V`. This
file proves that statement with an explicit remainder.

* **A priori bound.** If `μ` is an eigenvalue of `H + V` with `|μ - λ| + ε < δ`, then
  `|μ - λ - ⟪V ψ, ψ⟫| ≤ ‖V ψ - ⟪V ψ, ψ⟫ ψ‖² / (δ - |μ - λ| - ε)`
  (`LinearMap.IsSymmetric.abs_sub_sub_re_inner_apply_self_le`). The numerator is the squared norm
  of the part of `V ψ` orthogonal to `ψ`, i.e. the variance `‖V ψ‖² - ⟪V ψ, ψ⟫²` of `V` in the
  state `ψ`; it is at most `ε²`, and it vanishes when `ψ` is also an eigenvector of `V`. The
  bound needs no finiteness hypothesis.
* **Existence.** On a finite-dimensional space, suppose that `λ` is simple and isolated by `δ` in
  spectral terms: every eigenvalue of `H` carried by an eigenvector orthogonal to `ψ` lies at
  distance at least `δ` from `λ` (TauCeti's `Module.End.PointSpectrumIn`). If `2 ε < δ`, then
  `H + V` has an eigenvalue `μ` with `|μ - λ| ≤ ε` and
  `|μ - λ - ⟪V ψ, ψ⟫| ≤ ‖V ψ - ⟪V ψ, ψ⟫ ψ‖² / (δ - 2 ε)`
  (`LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le`); in
  particular the shift is exact when `ψ` is also an eigenvector of `V`, and the remainder is at
  most `ε² / (δ - 2 ε)`
  (`LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le_sq_div`). The
  spectral gap gives the norm gap of the a priori bound by
  `LinearMap.IsSymmetric.mul_norm_le_norm_apply_sub_smul_of_pointSpectrumIn`, the eigenvalue is
  located by the residual bound (`exists_hasEigenvalue_norm_sub_mul_norm_le`, the Bauer–Fike
  theorem `ContinuousLinearMap.exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul` for an
  orthonormal eigenbasis, whose condition number is `1`), and the a priori bound then sharpens
  its location to second order.

The proof of the a priori bound is the Brillouin–Wigner argument. Write an eigenvector of `H + V`
as `φ = a ψ + w` with `w ⟂ ψ`. Pairing the eigenvalue equation with `ψ` gives
`(μ - λ) a = ⟪ψ, V φ⟫` (`LinearMap.IsSymmetric.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul`),
hence `(μ - λ - ⟪V ψ, ψ⟫) a = ⟪V ψ - ⟪V ψ, ψ⟫ ψ, w⟫`; projecting it orthogonally to `ψ` and using
the gap gives `(δ - |μ - λ| - ε) ‖w‖ ≤ |a| ‖V ψ - ⟪V ψ, ψ⟫ ψ‖`. The two together give the bound.

## Main results

* `LinearMap.IsSymmetric.abs_sub_sub_re_inner_apply_self_le`: the a priori second-order bound.
* `LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le`: existence of
  the perturbed eigenvalue, within `ε` of `λ` and within `‖V ψ - ⟪V ψ, ψ⟫ ψ‖² / (δ - 2 ε)` of
  `λ + ⟪V ψ, ψ⟫`.
* `LinearMap.IsSymmetric.exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le_sq_div`: the
  same, with the remainder bounded by `ε² / (δ - 2 ε)`.
* `LinearMap.IsSymmetric.exists_hasEigenvalue_norm_sub_mul_norm_le`: the residual bound for a
  symmetric operator on a finite-dimensional space.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, 2nd edition, Springer (1976), Chapter II
  (perturbation series for the eigenvalues of a finite-dimensional operator).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), Section XII.1 (Rayleigh–Schrödinger perturbation theory).
* A. Messiah, *Quantum Mechanics*, vol. II, North-Holland (1962), Chapter XVI (stationary
  perturbation theory and the Brillouin–Wigner form of the eigenvalue equation).
-/

public section

open RCLike Module.End
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The part of `V x` orthogonal to a unit vector `ψ` is at most `ε ‖x‖` when `‖V x‖ ≤ ε ‖x‖`:
removing the `ψ`-component does not increase norms. -/
private lemma norm_apply_sub_inner_smul_le {V : E →ₗ[𝕜] E} {ψ : E} {ε : ℝ} (hψ : ‖ψ‖ = 1)
    (hVε : ∀ x, ‖V x‖ ≤ ε * ‖x‖) (x : E) : ‖V x - ⟪ψ, V x⟫_𝕜 • ψ‖ ≤ ε * ‖x‖ := by
  refine le_trans ?_ (hVε x)
  simpa [hψ] using TauCeti.norm_sub_div_norm_sq_smul_self_le (𝕜 := 𝕜) (V x) ψ

/-- The component along a unit vector `ψ` of the eigenvalue equation of `H + V`, given its
pairing with `ψ`, `⟪ψ, V φ⟫ = (mu - lam) a` where `a = ⟪ψ, φ⟫`: with `w = φ - a ψ`,
`(mu - lam - ⟪V ψ, ψ⟫) a = ⟪V ψ - ⟪V ψ, ψ⟫ ψ, w⟫`. -/
private lemma sub_sub_inner_mul_inner_eq_inner {V : E →ₗ[𝕜] E} (hV : V.IsSymmetric)
    {ψ φ : E} {lam mu : ℝ} (hψ : ‖ψ‖ = 1)
    (hpair : ⟪ψ, V φ⟫_𝕜 = ((mu : 𝕜) - lam) * ⟪ψ, φ⟫_𝕜) :
    ((mu : 𝕜) - lam - ⟪V ψ, ψ⟫_𝕜) * ⟪ψ, φ⟫_𝕜 =
      ⟪V ψ - ⟪V ψ, ψ⟫_𝕜 • ψ, φ - ⟪ψ, φ⟫_𝕜 • ψ⟫_𝕜 := by
  set v₀ : 𝕜 := ⟪V ψ, ψ⟫_𝕜
  set a : 𝕜 := ⟪ψ, φ⟫_𝕜 with ha_def
  set w : E := φ - a • ψ with hw_def
  have hψV : ⟪ψ, V ψ⟫_𝕜 = v₀ := (hV ψ ψ).symm
  have hw : ⟪ψ, w⟫_𝕜 = 0 := by simp [hw_def, inner_sub_right, inner_smul_right, ha_def, hψ]
  have hVφ : V φ = a • V ψ + V w := by
    rw [show φ = a • ψ + w by simp [hw_def], map_add, map_smul]
  have h1 : ⟪ψ, V φ⟫_𝕜 = a * v₀ + ⟪V ψ, w⟫_𝕜 := by
    rw [hVφ, inner_add_right, inner_smul_right, hψV, ← hV ψ w]
  have h2 : ⟪V ψ - v₀ • ψ, w⟫_𝕜 = ⟪V ψ, w⟫_𝕜 := by
    simp [inner_sub_left, inner_smul_left, hw]
  rw [h2]
  linear_combination hpair.symm.trans h1

/-- The component orthogonal to a unit eigenvector `ψ` of `H` (eigenvalue `lam`, isolated by the
gap `δ`) of the eigenvalue equation `(H + V) φ = mu φ`, where `‖V x‖ ≤ ε ‖x‖`, given its pairing
with `ψ`, `⟪ψ, V φ⟫ = (mu - lam) a` where `a = ⟪ψ, φ⟫`: with `w = φ - a ψ`,
`(δ - |mu - lam| - ε) ‖w‖ ≤ ‖a‖ ‖V ψ - ⟪V ψ, ψ⟫ ψ‖`. -/
private lemma mul_norm_sub_inner_smul_le {H V : E →ₗ[𝕜] E} (hV : V.IsSymmetric) {ψ φ : E}
    {lam mu δ ε : ℝ} (hψ : ‖ψ‖ = 1) (hHψ : H ψ = (lam : 𝕜) • ψ)
    (hgap : ∀ w, ⟪ψ, w⟫_𝕜 = 0 → δ * ‖w‖ ≤ ‖H w - (lam : 𝕜) • w‖)
    (hVε : ∀ x, ‖V x‖ ≤ ε * ‖x‖) (hHVφ : (H + V) φ = (mu : 𝕜) • φ)
    (hpair : ⟪ψ, V φ⟫_𝕜 = ((mu : 𝕜) - lam) * ⟪ψ, φ⟫_𝕜) :
    (δ - |mu - lam| - ε) * ‖φ - ⟪ψ, φ⟫_𝕜 • ψ‖ ≤ ‖⟪ψ, φ⟫_𝕜‖ * ‖V ψ - ⟪V ψ, ψ⟫_𝕜 • ψ‖ := by
  set v₀ : 𝕜 := ⟪V ψ, ψ⟫_𝕜
  set r : E := V ψ - v₀ • ψ with hr_def
  set a : 𝕜 := ⟪ψ, φ⟫_𝕜 with ha_def
  set w : E := φ - a • ψ with hw_def
  have hψV : ⟪ψ, V ψ⟫_𝕜 = v₀ := (hV ψ ψ).symm
  have hφw : φ = a • ψ + w := by simp [hw_def]
  have hw : ⟪ψ, w⟫_𝕜 = 0 := by simp [hw_def, inner_sub_right, inner_smul_right, ha_def, hψ]
  have hVφ : V φ = a • V ψ + V w := by rw [hφw, map_add, map_smul]
  -- Equation orthogonal to `ψ`: `H w - lam w = (mu - lam) w - (V φ - ⟪ψ, V φ⟫ ψ)`.
  have horth : H w - (lam : 𝕜) • w =
      ((mu : 𝕜) - lam) • w - (V φ - ⟪ψ, V φ⟫_𝕜 • ψ) := by
    have hHφ : H φ = (mu : 𝕜) • φ - V φ := by
      rw [← hHVφ, LinearMap.add_apply, add_sub_cancel_right]
    have hHw : H w = H φ - (a * lam) • ψ := by
      rw [hw_def, map_sub, map_smul, hHψ, smul_smul]
    rw [hHw, hHφ, hpair, hφw]
    module
  -- Projecting out `ψ` does not increase norms.
  have hproj : ‖V φ - ⟪ψ, V φ⟫_𝕜 • ψ‖ ≤ ‖a‖ * ‖r‖ + ε * ‖w‖ := by
    have hsplit : V φ - ⟪ψ, V φ⟫_𝕜 • ψ = a • r + (V w - ⟪ψ, V w⟫_𝕜 • ψ) := by
      rw [hVφ, inner_add_right, inner_smul_right, hψV, hr_def]
      module
    rw [hsplit]
    calc ‖a • r + (V w - ⟪ψ, V w⟫_𝕜 • ψ)‖
        ≤ ‖a • r‖ + ‖V w - ⟪ψ, V w⟫_𝕜 • ψ‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖r‖ + ε * ‖w‖ := by
          rw [norm_smul]
          gcongr
          exact norm_apply_sub_inner_smul_le hψ hVε w
  -- The gap bounds the orthogonal component `w`.
  have h := (hgap w hw).trans_eq (congrArg norm horth)
  have h' : ‖((mu : 𝕜) - lam) • w - (V φ - ⟪ψ, V φ⟫_𝕜 • ψ)‖ ≤
      |mu - lam| * ‖w‖ + (‖a‖ * ‖r‖ + ε * ‖w‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hproj)
    rw [norm_smul, ← ofReal_sub, norm_ofReal]
  nlinarith

/-- **First-order perturbation of a simple eigenvalue, a priori form.** Let `ψ` be a unit
eigenvector of a symmetric operator `H` with eigenvalue `lam`, isolated by the gap `δ` in the sense
that `δ ‖w‖ ≤ ‖H w - lam w‖` for every `w` orthogonal to `ψ`, and let `V` be a symmetric
operator with `‖V x‖ ≤ ε ‖x‖`. Then every eigenvalue `mu` of `H + V` with `|mu - lam| + ε < δ`
satisfies
`|mu - lam - ⟪V ψ, ψ⟫| ≤ ‖V ψ - ⟪V ψ, ψ⟫ ψ‖² / (δ - |mu - lam| - ε)`:
the first-order shift is the expectation value `⟪V ψ, ψ⟫`, with a remainder of second order in
`V`. -/
theorem abs_sub_sub_re_inner_apply_self_le {H V : E →ₗ[𝕜] E} (hH : H.IsSymmetric)
    (hV : V.IsSymmetric) {ψ φ : E} {lam mu δ ε : ℝ} (hψ : ‖ψ‖ = 1)
    (hHψ : H ψ = (lam : 𝕜) • ψ)
    (hgap : ∀ w, ⟪ψ, w⟫_𝕜 = 0 → δ * ‖w‖ ≤ ‖H w - (lam : 𝕜) • w‖)
    (hVε : ∀ x, ‖V x‖ ≤ ε * ‖x‖) (hφ : φ ≠ 0) (hHVφ : (H + V) φ = (mu : 𝕜) • φ)
    (hmu : |mu - lam| + ε < δ) :
    |mu - lam - re ⟪V ψ, ψ⟫_𝕜| ≤
      ‖V ψ - ⟪V ψ, ψ⟫_𝕜 • ψ‖ ^ 2 / (δ - |mu - lam| - ε) := by
  -- Write `φ = a ψ + w` with `w ⟂ ψ`, and `r = V ψ - v₀ ψ` for the part of `V ψ` orthogonal
  -- to `ψ`. The component of the eigenvalue equation along `ψ` gives `hkey`, the component
  -- orthogonal to `ψ` together with the gap gives `hwle`, and the two combine at the end.
  set v₀ : 𝕜 := ⟪V ψ, ψ⟫_𝕜
  set r : E := V ψ - v₀ • ψ
  set a : 𝕜 := ⟪ψ, φ⟫_𝕜
  set w : E := φ - a • ψ with hw_def
  have hφw : φ = a • ψ + w := by simp [hw_def]
  have hpos : 0 < δ - |mu - lam| - ε := by linarith
  -- Pairing the eigenvalue equation with `ψ`: `⟪ψ, V φ⟫ = (mu - lam) a`.
  have hpair : ⟪ψ, V φ⟫_𝕜 = ((mu : 𝕜) - lam) * a := by
    simpa using hH.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul hHψ hHVφ
  have hkey : ((mu : 𝕜) - lam - v₀) * a = ⟪r, w⟫_𝕜 :=
    sub_sub_inner_mul_inner_eq_inner hV hψ hpair
  have hwle : (δ - |mu - lam| - ε) * ‖w‖ ≤ ‖a‖ * ‖r‖ :=
    mul_norm_sub_inner_smul_le hV hψ hHψ hgap hVε hHVφ hpair
  have ha : a ≠ 0 := by
    rintro ha0
    have hw0 : w = 0 := by
      have : (δ - |mu - lam| - ε) * ‖w‖ ≤ 0 := by simpa [ha0] using hwle
      exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this hpos) (norm_nonneg _))
    exact hφ (by rw [hφw, ha0, hw0, zero_smul, add_zero])
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  -- Combine: `|mu - lam - v₀| ‖a‖ = ‖⟪r, w⟫‖ ≤ ‖r‖ ‖w‖ ≤ ‖r‖² ‖a‖ / (δ - |mu - lam| - ε)`.
  have hre : ((re v₀ : ℝ) : 𝕜) = v₀ := hV.coe_re_inner_apply_self ψ
  have habs : |mu - lam - re v₀| * ‖a‖ ≤ ‖r‖ * ‖w‖ := by
    have : |mu - lam - re v₀| = ‖(mu : 𝕜) - lam - v₀‖ := by
      rw [← norm_ofReal (K := 𝕜), ofReal_sub, ofReal_sub, hre]
    rw [this, ← norm_mul, hkey]
    exact norm_inner_le_norm r w
  rw [le_div_iff₀ hpos]
  refine le_of_mul_le_mul_right ?_ hapos
  calc |mu - lam - re v₀| * (δ - |mu - lam| - ε) * ‖a‖
      = (|mu - lam - re v₀| * ‖a‖) * (δ - |mu - lam| - ε) := by ring
    _ ≤ (‖r‖ * ‖w‖) * (δ - |mu - lam| - ε) := by gcongr
    _ = ‖r‖ * ((δ - |mu - lam| - ε) * ‖w‖) := by ring
    _ ≤ ‖r‖ * (‖a‖ * ‖r‖) := by gcongr
    _ = ‖r‖ ^ 2 * ‖a‖ := by ring

variable [FiniteDimensional 𝕜 E]

/-- **Residual bound.** For a symmetric operator `T` on a finite-dimensional space, a nonzero
vector `u` and a scalar `mu`, some (real) eigenvalue `nu` of `T` satisfies
`‖nu - mu‖ ‖u‖ ≤ ‖T u - mu u‖`: a small residual places `mu` near the spectrum. This is the
Bauer–Fike theorem for an orthonormal eigenbasis, whose condition number is `1`. -/
theorem exists_hasEigenvalue_norm_sub_mul_norm_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {u : E} (hu : u ≠ 0) (mu : 𝕜) :
    ∃ nu : ℝ, HasEigenvalue T (nu : 𝕜) ∧ ‖(nu : 𝕜) - mu‖ * ‖u‖ ≤ ‖T u - mu • u‖ := by
  have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  set n := Module.finrank 𝕜 E
  have hn : Module.finrank 𝕜 E = n := rfl
  have : Nonempty (Fin n) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := hT.eigenvectorBasis hn
  set e : EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] E := b.repr.symm.toContinuousLinearEquiv
  have he : ∀ i, (LinearMap.toContinuousLinearMap T) (e (PiLp.single 2 i 1)) =
      (hT.eigenvalues hn i : 𝕜) • e (PiLp.single 2 i 1) := fun i ↦ by
    rw [LinearMap.coe_toContinuousLinearMap', LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      b.repr_symm_single]
    exact hT.apply_eigenvectorBasis hn i
  obtain ⟨i, hi⟩ := ContinuousLinearMap.exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul
    (LinearMap.toContinuousLinearMap T) e he mu u
  refine ⟨hT.eigenvalues hn i, hT.hasEigenvalue_eigenvalues hn i, hi.trans ?_⟩
  -- `e` and its inverse are isometries, so the condition number is at most `1`.
  have h1 : ‖(e : EuclideanSpace 𝕜 (Fin n) →L[𝕜] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [e]
  have h2 : ‖(e.symm : E →L[𝕜] EuclideanSpace 𝕜 (Fin n))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [e]
  calc ‖(e : EuclideanSpace 𝕜 (Fin n) →L[𝕜] E)‖ *
        ‖(e.symm : E →L[𝕜] EuclideanSpace 𝕜 (Fin n))‖ * ‖T u - mu • u‖
      ≤ 1 * 1 * ‖T u - mu • u‖ := by gcongr
    _ = ‖T u - mu • u‖ := by ring

/-- **First-order perturbation of a simple eigenvalue, with existence.** Let `ψ` be a unit
eigenvector of a symmetric operator `H` on a finite-dimensional space, with eigenvalue `lam`
simple and isolated by the gap `δ`: every eigenvalue of `H` carried by an eigenvector orthogonal
to `ψ` lies at distance at least `δ` from `lam`. Let `V` be a symmetric operator with
`‖V x‖ ≤ ε ‖x‖`, where `2 ε < δ`. Then `H + V` has an eigenvalue `mu` with `|mu - lam| ≤ ε`
and `|mu - lam - ⟪V ψ, ψ⟫| ≤ ‖V ψ - ⟪V ψ, ψ⟫ ψ‖² / (δ - 2 ε)`. The numerator is the variance of
`V` in the state `ψ`, so the shift is exactly `⟪V ψ, ψ⟫` when `ψ` is also an eigenvector of
`V`. -/
theorem exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le {H V : E →ₗ[𝕜] E}
    (hH : H.IsSymmetric) (hV : V.IsSymmetric) {ψ : E} {lam δ ε : ℝ} (hψ : ‖ψ‖ = 1)
    (hHψ : H ψ = (lam : 𝕜) • ψ)
    (hgap : PointSpectrumIn H (𝕜 ∙ ψ)ᗮ (Metric.ball lam δ)ᶜ)
    (hVε : ∀ x, ‖V x‖ ≤ ε * ‖x‖) (hε : 2 * ε < δ) :
    ∃ mu : ℝ, HasEigenvalue (H + V) (mu : 𝕜) ∧ |mu - lam| ≤ ε ∧
      |mu - lam - re ⟪V ψ, ψ⟫_𝕜| ≤ ‖V ψ - ⟪V ψ, ψ⟫_𝕜 • ψ‖ ^ 2 / (δ - 2 * ε) := by
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hψ
  -- The spectral gap bounds `H - lam` below on the invariant subspace orthogonal to `ψ`.
  have hinv : (𝕜 ∙ ψ)ᗮ ∈ invtSubmodule H := hH.orthogonalComplement_mem_invtSubmodule <|
    (Submodule.span_singleton_le_iff_mem _ _).2 <| by
      rw [Submodule.mem_comap, hHψ]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ψ)
  have hgap' : ∀ w, ⟪ψ, w⟫_𝕜 = 0 → δ * ‖w‖ ≤ ‖H w - (lam : 𝕜) • w‖ := fun w hw ↦
    hH.mul_norm_le_norm_apply_sub_smul_of_pointSpectrumIn hinv hgap
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw)
  -- The residual bound locates an eigenvalue of `H + V` within `‖V ψ‖ ≤ ε` of `lam`.
  obtain ⟨mu, hmu, hres⟩ :=
    (hH.add hV).exists_hasEigenvalue_norm_sub_mul_norm_le hψ0 (lam : 𝕜)
  have hres' : (H + V) ψ - (lam : 𝕜) • ψ = V ψ := by
    rw [LinearMap.add_apply, hHψ, add_sub_cancel_left]
  rw [hres', hψ, mul_one, ← ofReal_sub, norm_ofReal] at hres
  have hd : |mu - lam| ≤ ε := hres.trans (by simpa [hψ] using hVε ψ)
  -- The a priori bound sharpens the location to second order.
  obtain ⟨φ, hφ⟩ := hmu.exists_hasEigenvector
  refine ⟨mu, hmu, hd, ?_⟩
  have hbound := hH.abs_sub_sub_re_inner_apply_self_le hV hψ hHψ hgap' hVε hφ.2
    hφ.apply_eq_smul (by linarith)
  exact hbound.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))

/-- **First-order perturbation of a simple eigenvalue, with an `ε²` remainder.** Under the
hypotheses of `exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le`, `H + V` has an
eigenvalue `mu` with `|mu - lam - ⟪V ψ, ψ⟫| ≤ ε² / (δ - 2 ε)`. -/
theorem exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le_sq_div {H V : E →ₗ[𝕜] E}
    (hH : H.IsSymmetric) (hV : V.IsSymmetric) {ψ : E} {lam δ ε : ℝ} (hψ : ‖ψ‖ = 1)
    (hHψ : H ψ = (lam : 𝕜) • ψ)
    (hgap : PointSpectrumIn H (𝕜 ∙ ψ)ᗮ (Metric.ball lam δ)ᶜ)
    (hVε : ∀ x, ‖V x‖ ≤ ε * ‖x‖) (hε : 2 * ε < δ) :
    ∃ mu : ℝ, HasEigenvalue (H + V) (mu : 𝕜) ∧
      |mu - lam - re ⟪V ψ, ψ⟫_𝕜| ≤ ε ^ 2 / (δ - 2 * ε) := by
  obtain ⟨mu, hmu, -, hbound⟩ :=
    hH.exists_hasEigenvalue_abs_sub_sub_re_inner_apply_self_le hV hψ hHψ hgap hVε hε
  refine ⟨mu, hmu, hbound.trans (div_le_div_of_nonneg_right ?_ (by linarith))⟩
  -- The variance numerator is at most `ε²`.
  have hr : ‖V ψ - ⟪V ψ, ψ⟫_𝕜 • ψ‖ ≤ ε := by
    simpa [← hV ψ ψ, hψ] using norm_apply_sub_inner_smul_le hψ hVε ψ
  exact pow_le_pow_left₀ (norm_nonneg _) hr 2

end LinearMap.IsSymmetric

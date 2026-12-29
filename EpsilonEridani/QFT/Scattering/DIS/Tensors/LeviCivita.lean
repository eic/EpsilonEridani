/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Decomposition
public import EpsilonEridani.Relativity.Tensors.RealTensor.Metrics.LeviCivita
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm
import TauCeti.LinearAlgebra.Alternating.Contraction

/-!
# The Levi-Civita structure of the hadronic tensor

The third coefficient in the unpolarised hadronic tensor multiplies the alternating form
`A(v, w) = ε(v, w, p, q)`. Its determination requires `A ≠ 0`. In four dimensions this is
equivalent to a nonzero volume form and independence of the two momenta
(`aOfAlt_ne_zero_iff`). In lower dimensions the contraction vanishes.

For non-null momentum transfer, independence means precisely that the transverse momentum
`pTransverse g K` is nonzero. Hence the kinematic hypotheses of the three-coefficient
decomposition already suffice for any choice of volume form. Covariance here is under the
proper stabiliser, since a reflection reverses the volume form.

On Lorentz vectors we give the components in terms of `realLorentzTensor.leviCivita4Int`.
The sign follows `minkowskiVolumeForm` and the convention of Peskin and Schroeder,
*An Introduction to Quantum Field Theory* (1995), Notations and Conventions.
With signature `(+,−,−,−)`, raising all four indices takes `ε₀₁₂₃ = −1` to `ε⁰¹²³ = +1`.
The integer symbol has value `+1` on `(0, 1, 2, 3)`.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

open Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {K : DisKinematics V} {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ}

/-- In dimension at most three there is no parity-odd structure obtained by contraction
with a four-form. In particular the three-dimensional witness only tests the even sector. -/
theorem aOfAlt_eq_zero_of_finrank_lt [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V < 4)
    (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) : aOfAlt ε K = 0 := by
  ext v w
  rw [aOfAlt_apply]
  exact ε.map_linearDependent _ fun h => hdim.not_ge (by simpa using h.fintype_card_le_finrank)

/-- In four dimensions the parity-odd structure is nonzero exactly when the volume form
is nonzero and the target momentum and momentum transfer are linearly independent. -/
theorem aOfAlt_ne_zero_iff (hdim : Module.finrank ℝ V = 4) :
    aOfAlt ε K ≠ 0 ↔ ε ≠ 0 ∧ LinearIndependent ℝ ![K.p, K.q] := by
  constructor
  · intro h
    refine ⟨fun hε => h ?_, ?_⟩
    · ext v w
      simp [aOfAlt_apply, hε]
    · by_contra hpq
      apply h
      ext v w
      rw [aOfAlt_apply, ← AlternatingMap.curryLeft_apply_apply,
        ← AlternatingMap.curryLeft_apply_apply]
      exact ((ε.curryLeft v).curryLeft w).map_linearDependent _ hpq
  · rintro ⟨hε, hpq⟩ h
    obtain ⟨hq, hp⟩ : K.q ≠ 0 ∧ K.p ∉ Submodule.span ℝ {K.q} := by
      simpa [linearIndependent_fin2, Submodule.mem_span_singleton] using hpq
    have hqε : ε.curryLeft K.q ≠ 0 :=
      fun hz => hε (ε.eq_zero_of_curryLeft_eq_zero hdim hq hz)
    -- After contracting with q, the three-form has top degree on the quotient by its span.
    have := Module.finite_of_finrank_eq_succ hdim
    have hrank := (Submodule.span ℝ {K.q}).finrank_quotient_add_finrank
    rw [finrank_span_singleton hq, hdim] at hrank
    have hcon := Submodule.curryLeft_mem_conormalForms
      (W := ⊥) (α := ε) (by simp [Submodule.conormalForms_bot]) K.q
    rw [bot_sup_eq] at hcon
    apply Submodule.curryLeft_ne_zero_of_notMem (by omega) hcon hqε hp
    ext u
    have hrev : Matrix.vecCons K.q (Matrix.vecCons K.p u) =
        ![u 1, u 0, K.p, K.q] ∘ Fin.revPerm := by
      ext i
      fin_cases i <;> rfl
    simp [AlternatingMap.curryLeft_apply_apply, hrev, ε.map_perm, ← aOfAlt_apply, h]

/-- For non-null transfer, the Levi-Civita structure of a volume form vanishes exactly
when the target momentum has zero projection transverse to the transfer. -/
theorem aOfAlt_eq_zero_iff_pTransverse_eq_zero {g : Bilin V}
    (hdim : Module.finrank ℝ V = 4) (hε : ε ≠ 0) (hQ2 : g K.q K.q ≠ 0) :
    aOfAlt ε K = 0 ↔ pTransverse g K = 0 := by
  have hq : K.q ≠ 0 := fun h => hQ2 (by simp [h])
  rw [pTransverse_def, ← LinearMap.mem_ker, g.ker_orthogonalProjectionCompl hQ2,
    Submodule.mem_span_singleton]
  contrapose!
  simp [aOfAlt_ne_zero_iff hdim, hε, linearIndependent_fin2, hq]

/-- The Levi-Civita structure of a volume form does not vanish on the two spectator directions of a
`SpectatorPlane`, for `p_T` and `q` non-null. The form `g` need not be symmetric. -/
theorem aOfAlt_apply_e₁_e₂_ne_zero {g : Bilin V} (hε : ε ≠ 0) (hP : SpectatorPlane g K)
    (hQ2 : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    aOfAlt ε K hP.e₁ hP.e₂ ≠ 0 := by
  intro h
  -- `p_T` lies in the span of `p` and `q`, so this is the only component on the frame.
  have h0 : aOfAlt ε K = 0 :=
    hP.eq_of_isAlt_of_apply_eq (isAlt_aOfAlt ε K) LinearMap.BilinForm.isAlt_zero (by simp) (by simp)
      (by simp [pTransverse_eq_sub_smul]) (by simp [pTransverse_eq_sub_smul]) (by simpa using h)
  rw [aOfAlt_eq_zero_iff_pTransverse_eq_zero (hP.finrank_eq_four hQ2 hTT) hε hQ2] at h0
  exact hTT (by simp [h0])

/-- Every conserved, properly covariant tensor in an adapted frame has a unique
three-coefficient decomposition using the contraction of any nonzero four-form.
The non-null longitudinal direction ensures that the third coefficient is uniquely determined. -/
theorem existsUnique_eq_fromF1F2_add_smul_aOfAlt {g W : Bilin V}
    (hε : ε ≠ 0) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hP : SpectatorPlane g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hcov : IsProperLorentzCovariant g K W) (hleft : ∀ v, W K.q v = 0)
    (hright : ∀ v, W v K.q = 0) :
    ∃! F : ℝ × ℝ × ℝ, W = fromF1F2 g K F.1 F.2.1 + F.2.2 • aOfAlt ε K := by
  -- The adapted frame makes `V` four-dimensional; any basis indexed by `Fin 4` then
  -- supports the parity-odd structure.
  have hdim := hP.finrank_eq_four hQ2 hTT
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ hdim
  let b := Module.finBasisOfFinrankEq ℝ V hdim
  refine existsUnique_eq_fromF1F2_add_smul hSymm hQ2 hP hsign hTT
    (parityOddAssumptions_aOfAlt g ε b K) ?_ hcov hleft hright
  rw [Ne, aOfAlt_eq_zero_iff_pTransverse_eq_zero hdim hε hQ2]
  exact fun h => hTT (by simp [h])

open Lorentz realLorentzTensor
open Lorentz.Vector (basisFin4 basisFin4_repr_apply)

/-- The covariant components of the parity-odd structure in the standard Lorentz basis.
The minus sign converts the integer symbol to the convention of `minkowskiVolumeForm`. -/
theorem aOfAlt_minkowskiVolumeForm_apply_basisFin4 (K : DisKinematics (Vector 3))
    (μ ν : Fin 4) :
    aOfAlt minkowskiVolumeForm K (basisFin4 μ) (basisFin4 ν) =
      -∑ ρ, ∑ σ, K.p (finSumFinEquiv.symm ρ) * K.q (finSumFinEquiv.symm σ) *
        (leviCivita4Int μ ν ρ σ : ℝ) := by
  have hcomp (ρ σ : Fin 4) :
      minkowskiVolumeForm ![basisFin4 μ, basisFin4 ν, basisFin4 ρ, basisFin4 σ] =
        -(leviCivita4Int μ ν ρ σ : ℝ) := by
    have hvec : ![basisFin4 μ, basisFin4 ν, basisFin4 ρ, basisFin4 σ] =
        fun i => basisFin4 (![μ, ν, ρ, σ] i) := by
      ext1 i
      fin_cases i <;> simp
    rw [hvec, minkowskiVolumeForm_basisFin4_comp_eq_neg_leviCivitaSymbol]
    simp [leviCivitaSymbol, leviCivita4Int]
  let B := ((minkowskiVolumeForm.curryLeft (basisFin4 μ)).curryLeft (basisFin4 ν)).bilinMap ![]
  have hB (p q : Vector 3) : B p q =
      minkowskiVolumeForm ![basisFin4 μ, basisFin4 ν, p, q] := by
    simp only [B, AlternatingMap.bilinMap_apply, AlternatingMap.curryLeft_apply_apply]
  rw [aOfAlt_apply, ← hB, ← LinearMap.sum_repr_mul_repr_mul basisFin4 basisFin4,
    Finsupp.sum_fintype]
  · simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finsupp.sum_fintype]
    · simp [hB, hcomp, mul_assoc]
    · simp
  · simp

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

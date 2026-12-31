/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.DataStructures.Matrix.GaussianKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.HeineCantor
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Admissible dipole amplitudes and the unitarity bound

The forward scattering amplitude `N x y` of a colour dipole with its quark at transverse
position `x` and its antiquark at `y`, at a fixed rapidity, is the target average of
`1 - S U x y`, where `S U x y = (1 / N_c) Re Tr(U(x) U(y)†)` is the dipole operator of a
light-cone Wilson-line configuration `U` with values in `U(N_c)`. Its dipole S-matrix is
`S = 1 - N`, available as the matrix `SmallX.dipoleSMatrix N`. This file records two conditions
that every such average satisfies, together with a non-negativity condition on the S-matrix
carried as a hypothesis: the first two conditions give the lower half `0 ≤ N x y` of the
unitarity bound, and the non-negativity hypothesis is its upper half `N x y ≤ 1`.

An amplitude `N` is *admissible* (`SmallX.IsAdmissible`) when

* it is colour transparent, `N x x = 0`: a dipole of zero size does not scatter;
* its S-matrix `1 - N` is a positive-semidefinite kernel on the transverse plane;
* its S-matrix is non-negative, `N x y ≤ 1`.

The first two conditions hold configuration by configuration and are preserved by averaging, so
they hold for every target ensemble: `S U x x = 1` by unitarity, and `S U` is the Gram kernel of
the vectors `U(x)` for the real inner product `(A, B) ↦ (1 / N_c) Re Tr(A B†)`. The dipole
operator `S U` and its configuration-level properties — colour transparency, endpoint
symmetry, and the configuration-level bound `1 - S U x y ∈ [0, 2]` — are formalized in
`EpsilonEridani.QFT.SmallX.Dipole.Operator`; the positive semidefiniteness of the Gram kernel
`S U`, and with it the passage from a target ensemble to an admissible amplitude, is not proved
in this file. The third does
not hold configuration by configuration: for `N_c = 1` the dipole
operator is `cos (θ x - θ y)` for a phase `θ`, which takes negative values. In the
McLerran-Venugopalan model the averaged S-matrix is an exponential and hence positive; in general
non-negativity is carried as part of admissibility.

Positive semidefiniteness is the source of the lower half of the unitarity bound: the principal
`2 × 2` minors of the S-matrix kernel give `|1 - N x y| ≤ 1` once the diagonal is `1`, so
`N x y ∈ [0, 2]` for every amplitude obeying the first two conditions, and `N x y ∈ [0, 1]` for
an admissible one. The bound holds pointwise in the two endpoints, hence at every fixed impact
parameter; it says nothing about the growth of the total cross section, so no Froissart-type
bound follows from it.

The Kolmogorov construction of `TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov` also
identifies the dipole amplitude with half the squared distance between the canonical feature
vectors of its S-matrix at colour-transparent endpoints.

Two admissible amplitudes are exhibited:

* the black disc `SmallX.blackDisc`, `N x y = 1` for `x ≠ y`, whose S-matrix is the identity
  kernel;
* the Golec-Biernat-Wüsthoff amplitude `SmallX.golecBiernatWusthoff` at saturation scale `Q_s`,
  `N x y = 1 - exp (-‖x - y‖² Q_s² / 4)`, whose S-matrix is a Gaussian kernel
  (K. Golec-Biernat and M. Wüsthoff, *Phys. Rev.* **D59** (1998) 014017).

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for the
dipole amplitude and its unitarity bound.

## Main definitions

- `SmallX.dipoleSMatrix`: the dipole S-matrix `1 - N` of a dipole amplitude `N`, as a matrix.
- `SmallX.IsAdmissible`: admissibility of a dipole amplitude at fixed rapidity.
- `SmallX.blackDisc`: the black disc amplitude.
- `SmallX.golecBiernatWusthoff`: the Golec-Biernat-Wüsthoff amplitude at a saturation scale.
- `SmallX.golecBiernatWusthoffProfile`: the corresponding profile as a function of squared size.

## Main results

- `SmallX.mem_Icc_zero_two_of_posSemidef_dipoleSMatrix`: colour transparency and a
  positive-semidefinite S-matrix give `N x y ∈ [0, 2]`, for a kernel on an arbitrary index type.
- `SmallX.apply_comm_of_isHermitian_dipoleSMatrix`: a Hermitian S-matrix `1 - N` forces the
  kernel `N` to be symmetric, for a kernel on an arbitrary index type.
- `SmallX.norm_kolmogorovFeature_sub_sq_dipoleSMatrix`: twice the amplitude is the squared
  distance between the canonical Kolmogorov features of its S-matrix at transparent endpoints.
- `SmallX.apply_le_two_mul_add_of_posSemidef_dipoleSMatrix`: the quasi-triangle inequality
  `N x y ≤ 2 (N x z + N z y)`, for a kernel `N` on an arbitrary index type with a
  positive-semidefinite S-matrix that is transparent at `x`, `y` and `z`.
- `SmallX.IsAdmissible.apply_comm`: an admissible amplitude is symmetric in its endpoints.
- `SmallX.IsAdmissible.mem_Icc`: the unitarity bound `N x y ∈ [0, 1]`, whose lower half is
  derived and whose upper half is the `le_one` field of admissibility, with
  `SmallX.IsAdmissible.norm_le_one` its consequence `‖N x y‖ ≤ 1`.
- `SmallX.convex_setOfPred_isAdmissible` and `SmallX.isClosed_setOfPred_isAdmissible`: the
  admissible amplitudes form a convex set, closed for pointwise convergence.
- `SmallX.dipoleSMatrix_blackDisc_eq_one` and `SmallX.dipoleSMatrix_golecBiernatWusthoff`: the
  S-matrix of the black disc is the identity kernel, and that of the Golec-Biernat-Wüsthoff
  amplitude is a Gaussian kernel.
- `SmallX.isAdmissible_blackDisc`, `SmallX.isAdmissible_golecBiernatWusthoff` and
  `SmallX.isAdmissible_zero`: the black disc, the Golec-Biernat-Wüsthoff amplitude and the zero
  amplitude are admissible.
- `SmallX.tendsto_golecBiernatWusthoffProfile_atTop`: at a non-zero saturation scale the
  Golec-Biernat-Wüsthoff profile tends to one for large squared sizes.
- `SmallX.uniformContinuous_uncurry_one_sub_comp_norm_sub`: an amplitude whose S-matrix is a
  continuous function of the dipole size that vanishes at infinity is uniformly continuous in the
  pair of endpoints.
- `SmallX.uniformContinuous_uncurry_golecBiernatWusthoff`: the Golec-Biernat-Wüsthoff amplitude
  is uniformly continuous in the pair of endpoints.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Matrix
open scoped ComplexOrder

/-- The dipole S-matrix of a dipole amplitude `N`: the matrix with entries `1 - N x y`, the
averaged counterpart of the configuration-level dipole operator `SmallX.dipoleS`. The kernel
may live on an arbitrary index type. -/
def dipoleSMatrix {α : Type*} (N : α → α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun x y => 1 - N x y

/-- The entries of the dipole S-matrix. -/
@[simp] lemma dipoleSMatrix_apply {α : Type*} (N : α → α → ℝ) (x y : α) :
    dipoleSMatrix N x y = 1 - N x y := (rfl)

/-- Colour transparency at the two endpoints `x` and `y` and a positive-semidefinite
S-matrix `1 - N` give `N x y ∈ [0, 2]`: the S-matrix is `1` on the diagonal at `x` and `y`,
so the entry between them has modulus at most one. The kernel may live on an arbitrary index
type; no structure of the transverse plane enters. -/
theorem mem_Icc_zero_two_of_posSemidef_dipoleSMatrix {α : Type*} {N : α → α → ℝ}
    (hS : (dipoleSMatrix N).PosSemidef) {x y : α} (hx : N x x = 0)
    (hy : N y y = 0) : N x y ∈ Set.Icc (0 : ℝ) 2 := by
  have h := hS.norm_le_one_of_apply_self_eq_one (a := x) (b := y) (by simp [hx])
    (by simp [hy])
  rw [dipoleSMatrix_apply, Real.norm_eq_abs, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- A Hermitian S-matrix `1 - N` forces the kernel `N` to be symmetric: over `ℝ` a Hermitian
matrix is symmetric. The kernel may live on an arbitrary index type; no structure of the
transverse plane enters. -/
theorem apply_comm_of_isHermitian_dipoleSMatrix {α : Type*} {N : α → α → ℝ}
    (hS : (dipoleSMatrix N).IsHermitian) (x y : α) : N x y = N y x := by
  have h := hS.apply x y
  simp only [dipoleSMatrix_apply, star_trivial] at h
  linarith

/-- A dipole amplitude with positive-semidefinite S-matrix and colour transparency at two
endpoints is half the squared distance between their canonical Kolmogorov feature vectors. -/
@[simp high]
theorem norm_kolmogorovFeature_sub_sq_dipoleSMatrix {α : Type*} (N : α → α → ℝ)
    (hS : (dipoleSMatrix N).PosSemidef) {x y : α} (hx : N x x = 0) (hy : N y y = 0) :
    ‖hS.kolmogorovFeature x - hS.kolmogorovFeature y‖ ^ 2 = 2 * N x y := by
  rw [hS.norm_kolmogorovFeature_sub_sq]
  simp [dipoleSMatrix_apply, hx, hy]
  ring

/-- **A quasi-triangle inequality for dipole amplitudes.** Colour transparency at the three
positions and a positive-semidefinite S-matrix give `N x y ≤ 2 (N x z + N z y)`, because `N x y` is
half the squared distance between the Kolmogorov feature vectors of `x` and `y`
(`SmallX.norm_kolmogorovFeature_sub_sq_dipoleSMatrix`). If the dipole `(x, y)` scatters, then for
every position `z` with `N z z = 0` at least one of the dipoles `(x, z)` and `(z, y)` does. The
kernel may live on an arbitrary index type. -/
theorem apply_le_two_mul_add_of_posSemidef_dipoleSMatrix {α : Type*} {N : α → α → ℝ}
    (hS : (dipoleSMatrix N).PosSemidef) {x y z : α} (hx : N x x = 0) (hy : N y y = 0)
    (hz : N z z = 0) : N x y ≤ 2 * (N x z + N z y) := by
  have h := TauCeti.norm_sub_sq_le_two_mul (hS.kolmogorovFeature x) (hS.kolmogorovFeature y)
    (hS.kolmogorovFeature z)
  have hxy := norm_kolmogorovFeature_sub_sq_dipoleSMatrix N hS hx hy
  have hxz := norm_kolmogorovFeature_sub_sq_dipoleSMatrix N hS hx hz
  have hzy := norm_kolmogorovFeature_sub_sq_dipoleSMatrix N hS hz hy
  rw [norm_sub_rev (hS.kolmogorovFeature y), hxy, hxz, hzy] at h
  linarith

/-- A dipole amplitude `N x y` at fixed rapidity, for a quark at `x` and an antiquark at `y`, is
*admissible* when it is colour transparent, its S-matrix `1 - N` is a positive-semidefinite
kernel on the transverse plane, and its S-matrix is non-negative. -/
structure IsAdmissible (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  /-- Colour transparency: a dipole of zero size does not scatter. -/
  apply_self (x : EuclideanSpace ℝ (Fin 2)) : N x x = 0
  /-- The dipole S-matrix `1 - N` is a positive-semidefinite kernel. -/
  posSemidef_dipoleSMatrix : (dipoleSMatrix N).PosSemidef
  /-- The dipole S-matrix `1 - N` is non-negative. -/
  le_one (x y : EuclideanSpace ℝ (Fin 2)) : N x y ≤ 1

end SmallX
end QFT
end EpsilonEridani

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Matrix
open scoped ComplexOrder

variable {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}

namespace IsAdmissible

/-- An admissible amplitude is symmetric under exchange of the quark and antiquark positions.
This needs only that the S-matrix is Hermitian, which its positive semidefiniteness provides;
the other admissibility conditions do not enter (`apply_comm_of_isHermitian_dipoleSMatrix`). -/
theorem apply_comm (hN : IsAdmissible N) (x y : EuclideanSpace ℝ (Fin 2)) : N x y = N y x :=
  apply_comm_of_isHermitian_dipoleSMatrix hN.posSemidef_dipoleSMatrix.isHermitian x y

/-- An admissible amplitude is non-negative. -/
theorem nonneg (hN : IsAdmissible N) (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ N x y :=
  (mem_Icc_zero_two_of_posSemidef_dipoleSMatrix hN.posSemidef_dipoleSMatrix (hN.apply_self x)
    (hN.apply_self y)).1

/-- **Unitarity bound**: an admissible amplitude lies in the unit interval, `0 ≤ N x y ≤ 1`.
The lower half is derived, from colour transparency and the positive semidefiniteness of the
S-matrix (`IsAdmissible.nonneg`); the upper half is the `IsAdmissible.le_one` hypothesis of
admissibility, since positive semidefiniteness alone gives only `N x y ≤ 2`
(`mem_Icc_zero_two_of_posSemidef_dipoleSMatrix`). -/
theorem mem_Icc (hN : IsAdmissible N) (x y : EuclideanSpace ℝ (Fin 2)) :
    N x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hN.nonneg x y, hN.le_one x y⟩

/-- An admissible amplitude has absolute value at most one, by the unitarity bound
`IsAdmissible.mem_Icc`. -/
theorem norm_le_one (hN : IsAdmissible N) (x y : EuclideanSpace ℝ (Fin 2)) : ‖N x y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hN.nonneg x y], hN.le_one x y⟩

end IsAdmissible

/-- The admissible amplitudes form a convex set: a mixture `a N + b M` of two admissible
amplitudes, with `a, b ≥ 0` and `a + b = 1`, has S-matrix `a (1 - N) + b (1 - M)`, a non-negative
combination of positive-semidefinite kernels. Physically, a statistical mixture of two targets
is a target. -/
theorem convex_setOfPred_isAdmissible : Convex ℝ {N | IsAdmissible N} := by
  intro N hN M hM a b ha hb hab
  refine ⟨fun x => by simp [hN.apply_self x, hM.apply_self x], ?_, fun x y => ?_⟩
  · have h : dipoleSMatrix (a • N + b • M) = a • dipoleSMatrix N + b • dipoleSMatrix M := by
      ext x y
      simp only [dipoleSMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -hab
    rw [h]
    exact (hN.posSemidef_dipoleSMatrix.smul ha).add (hM.posSemidef_dipoleSMatrix.smul hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hN.le_one x y) ha,
      mul_le_mul_of_nonneg_left (hM.le_one x y) hb]

/-- The admissible amplitudes form a closed set for the topology of pointwise convergence:
colour transparency, positive semidefiniteness of the S-matrix and the bound `N x y ≤ 1` are each
preserved by pointwise limits. -/
theorem isClosed_setOfPred_isAdmissible : IsClosed {N | IsAdmissible N} := by
  have h : {N | IsAdmissible N} = (⋂ x, {N | N x x = 0}) ∩
      (dipoleSMatrix ⁻¹' {S | S.PosSemidef}) ∩ ⋂ x, ⋂ y, {N | N x y ≤ 1} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hN => ⟨⟨hN.apply_self, hN.posSemidef_dipoleSMatrix⟩, hN.le_one⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
  have hS : Continuous (dipoleSMatrix (α := EuclideanSpace ℝ (Fin 2))) :=
    continuous_pi fun x => continuous_pi fun y => by
      simp only [dipoleSMatrix_apply]
      fun_prop
  rw [h]
  exact ((isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_setOfPred_posSemidef.preimage hS)).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le (by fun_prop) continuous_const)

/-- The **black disc** dipole amplitude: the dipole scatters maximally, `N x y = 1`, for every
nonzero dipole size, and is colour transparent. Its S-matrix is the identity kernel.

It is `noncomputable` because it branches on equality of transverse positions, which is not
decidable computably. -/
def blackDisc (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := if x = y then 0 else 1

/-- The black disc is colour transparent: a dipole of zero size does not scatter. -/
@[simp] lemma blackDisc_self (x : EuclideanSpace ℝ (Fin 2)) : blackDisc x x = 0 := by
  simp [blackDisc]

/-- The black disc scatters maximally for every nonzero dipole size. -/
@[simp] lemma blackDisc_of_ne {x y : EuclideanSpace ℝ (Fin 2)} (h : x ≠ y) :
    blackDisc x y = 1 := by
  simp [blackDisc, h]

/-- The dipole S-matrix `1 - N` of the black disc is the identity kernel. -/
@[simp] lemma dipoleSMatrix_blackDisc_eq_one : dipoleSMatrix blackDisc = 1 := by
  ext x y
  by_cases h : x = y <;> simp [h, Matrix.one_apply]

/-- The **black disc** is admissible: its S-matrix is the identity kernel. -/
theorem isAdmissible_blackDisc : IsAdmissible blackDisc := by
  refine ⟨fun x => blackDisc_self x, ?_, fun x y => ?_⟩
  · rw [dipoleSMatrix_blackDisc_eq_one]
    exact PosSemidef.one
  · by_cases h : x = y <;> simp [h]

/-- The Golec-Biernat-Wüsthoff profile at saturation scale `Qs` and squared dipole size `s`. -/
def golecBiernatWusthoffProfile (Qs s : ℝ) : ℝ :=
  1 - Real.exp (-(Qs ^ 2 / 4 * s))

/-- The exponential formula for the Golec-Biernat-Wüsthoff squared-size profile. -/
lemma golecBiernatWusthoffProfile_def (Qs s : ℝ) :
    golecBiernatWusthoffProfile Qs s = 1 - Real.exp (-(Qs ^ 2 / 4 * s)) := (rfl)

/-- The Golec-Biernat-Wüsthoff profile vanishes at zero dipole size. -/
@[simp] lemma golecBiernatWusthoffProfile_apply_zero (Qs : ℝ) :
    golecBiernatWusthoffProfile Qs 0 = 0 := by
  simp [golecBiernatWusthoffProfile_def]

/-- The Golec-Biernat-Wüsthoff profile vanishes at zero saturation scale. -/
@[simp] lemma golecBiernatWusthoffProfile_zero (s : ℝ) :
    golecBiernatWusthoffProfile 0 s = 0 := by
  simp [golecBiernatWusthoffProfile_def]

/-- The profile's S-matrix is exponential in squared dipole size. -/
@[simp] lemma one_sub_golecBiernatWusthoffProfile (Qs s : ℝ) :
    1 - golecBiernatWusthoffProfile Qs s = Real.exp (-(Qs ^ 2 / 4 * s)) := by
  rw [golecBiernatWusthoffProfile_def, sub_sub_cancel]

/-- The Golec-Biernat-Wüsthoff profile is bounded above by one. -/
lemma golecBiernatWusthoffProfile_le_one (Qs s : ℝ) :
    golecBiernatWusthoffProfile Qs s ≤ 1 := by
  rw [← sub_nonneg, one_sub_golecBiernatWusthoffProfile]
  positivity

/-- The Golec-Biernat-Wüsthoff profile is nonnegative at nonnegative squared sizes. -/
lemma golecBiernatWusthoffProfile_nonneg (Qs : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ golecBiernatWusthoffProfile Qs s := by
  rw [golecBiernatWusthoffProfile_def, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- At nonzero saturation scale the profile is strictly positive at positive squared sizes. -/
lemma golecBiernatWusthoffProfile_pos {Qs s : ℝ} (hQs : Qs ≠ 0) (hs : 0 < s) :
    0 < golecBiernatWusthoffProfile Qs s := by
  rw [golecBiernatWusthoffProfile_def, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

/-- At fixed saturation scale the profile is differentiable in squared size. -/
@[fun_prop] lemma differentiable_golecBiernatWusthoffProfile (Qs : ℝ) :
    Differentiable ℝ (golecBiernatWusthoffProfile Qs) := by
  unfold golecBiernatWusthoffProfile
  fun_prop

/-- At fixed saturation scale the profile is continuous in squared size. -/
@[fun_prop] lemma continuous_golecBiernatWusthoffProfile (Qs : ℝ) :
    Continuous (golecBiernatWusthoffProfile Qs) :=
  (differentiable_golecBiernatWusthoffProfile Qs).continuous

/-- At nonzero saturation scale the profile tends to one for large squared sizes. -/
lemma tendsto_golecBiernatWusthoffProfile_atTop {Qs : ℝ} (hQs : Qs ≠ 0) :
    Filter.Tendsto (golecBiernatWusthoffProfile Qs) Filter.atTop (nhds 1) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.tendsto_id.const_mul_atTop (by positivity : 0 < Qs ^ 2 / 4))).const_sub 1
  simpa [Function.comp_def, ← golecBiernatWusthoffProfile_def] using h

/-- The **Golec-Biernat-Wüsthoff amplitude** `N x y = 1 - exp (-Q_s² ‖x - y‖² / 4)` at
saturation scale `Q_s`. It is colour transparent; for `Q_s ≠ 0` it saturates at one for a large
dipole and is quadratic at small dipole size, while at `Q_s = 0` it degenerates to the zero
amplitude. Its S-matrix is a Gaussian kernel in the dipole size `‖x - y‖`. -/
def golecBiernatWusthoff (Qs : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  golecBiernatWusthoffProfile Qs (‖x - y‖ ^ 2)

/-- The Golec-Biernat-Wüsthoff amplitude is obtained by evaluating its profile at squared size. -/
lemma golecBiernatWusthoff_eq_profile (Qs : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    golecBiernatWusthoff Qs x y = golecBiernatWusthoffProfile Qs (‖x - y‖ ^ 2) := (rfl)

/-- The Golec-Biernat-Wüsthoff amplitude as an explicit formula in the dipole size, so that
consumers of the amplitude need not unfold the definition. -/
lemma golecBiernatWusthoff_def (Qs : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    golecBiernatWusthoff Qs x y = 1 - Real.exp (-(Qs ^ 2 / 4 * ‖x - y‖ ^ 2)) := by
  rw [golecBiernatWusthoff_eq_profile, golecBiernatWusthoffProfile_def]

/-- The dipole S-matrix `1 - N` of the Golec-Biernat-Wüsthoff amplitude is a Gaussian in the
dipole size `‖x - y‖`. -/
@[simp] lemma one_sub_golecBiernatWusthoff (Qs : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    1 - golecBiernatWusthoff Qs x y = Real.exp (-(Qs ^ 2 / 4 * ‖x - y‖ ^ 2)) := by
  rw [golecBiernatWusthoff_eq_profile, one_sub_golecBiernatWusthoffProfile]

/-- The Golec-Biernat-Wüsthoff amplitude is colour transparent: a dipole of zero size does not
scatter. -/
@[simp] lemma golecBiernatWusthoff_self (Qs : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    golecBiernatWusthoff Qs x x = 0 := by
  simp [golecBiernatWusthoff_eq_profile]

/-- The dipole S-matrix `1 - N` of the Golec-Biernat-Wüsthoff amplitude is the Gaussian kernel
`(x, y) ↦ exp (-Q_s² ‖x - y‖² / 4)` in the dipole size `‖x - y‖`; entrywise this is
`one_sub_golecBiernatWusthoff`. -/
@[simp] lemma dipoleSMatrix_golecBiernatWusthoff (Qs : ℝ) :
    dipoleSMatrix (golecBiernatWusthoff Qs) =
      Matrix.of fun x y : EuclideanSpace ℝ (Fin 2) =>
        Real.exp (-(Qs ^ 2 / 4 * ‖x - y‖ ^ 2)) := by
  ext x y
  simp

/-- The **Golec-Biernat-Wüsthoff amplitude** is admissible for every saturation scale `Q_s`:
its S-matrix is a Gaussian kernel in the dipole size `‖x - y‖`, hence positive semidefinite,
and takes values in `(0, 1]`. -/
theorem isAdmissible_golecBiernatWusthoff (Qs : ℝ) :
    IsAdmissible (golecBiernatWusthoff Qs) := by
  refine ⟨fun x => golecBiernatWusthoff_self Qs x, ?_, fun x y => ?_⟩
  · -- The S-matrix is the real Gaussian kernel in the dipole size, positive semidefinite by
    -- `Matrix.posSemidef_rexp_neg_mul_sq_norm` at `c = Q_s ^ 2 / 4`.
    rw [dipoleSMatrix_golecBiernatWusthoff]
    exact posSemidef_rexp_neg_mul_sq_norm (c := Qs ^ 2 / 4) (by positivity)
  · rw [golecBiernatWusthoff_eq_profile]
    exact golecBiernatWusthoffProfile_le_one Qs _

/-- At vanishing saturation scale the Golec-Biernat-Wüsthoff amplitude is the zero amplitude: the
target is completely transparent. -/
@[simp] lemma golecBiernatWusthoff_zero : golecBiernatWusthoff 0 = 0 := by
  funext x y
  simp [golecBiernatWusthoff_eq_profile]

/-- An amplitude whose S-matrix is a continuous function `φ` of the dipole size that vanishes at
infinity is uniformly continuous in the pair of endpoints. -/
theorem uniformContinuous_uncurry_one_sub_comp_norm_sub {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ₀ : Filter.Tendsto φ Filter.atTop (nhds 0)) :
    UniformContinuous
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 2) ↦ 1 - φ ‖x - y‖) := by
  have hS : UniformContinuous fun r : EuclideanSpace ℝ (Fin 2) ↦ φ ‖r‖ :=
    (hφ.comp continuous_norm).uniformContinuous_of_tendsto_cocompact
      (hφ₀.comp tendsto_norm_cocompact_atTop)
  exact uniformContinuous_const.sub (hS.comp (uniformContinuous_fst.sub uniformContinuous_snd))

/-- The Golec-Biernat-Wüsthoff amplitude is uniformly continuous in the pair of endpoints. For a
nonzero saturation scale its S-matrix `exp (-Q_s² ‖x - y‖² / 4)` is a continuous function of the
dipole size that vanishes at infinity, hence uniformly continuous. -/
theorem uniformContinuous_uncurry_golecBiernatWusthoff (Qs : ℝ) :
    UniformContinuous (Function.uncurry (golecBiernatWusthoff Qs)) := by
  rcases eq_or_ne Qs 0 with rfl | hQs
  · simpa [Function.uncurry_def] using uniformContinuous_const
  have h := ((tendsto_golecBiernatWusthoffProfile_atTop hQs).comp
    (Filter.tendsto_pow_atTop two_ne_zero)).const_sub 1
  rw [sub_self] at h
  simpa only [Function.comp_apply, sub_sub_cancel, ← golecBiernatWusthoff_eq_profile] using
    uniformContinuous_uncurry_one_sub_comp_norm_sub (by fun_prop) h

/-- The zero amplitude, describing a completely transparent target, is admissible. -/
@[simp]
theorem isAdmissible_zero : IsAdmissible 0 := by
  simpa using isAdmissible_golecBiernatWusthoff 0

end SmallX
end QFT
end EpsilonEridani

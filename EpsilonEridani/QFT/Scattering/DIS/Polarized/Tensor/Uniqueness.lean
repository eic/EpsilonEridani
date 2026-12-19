/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Tensor.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Non-degeneracy of the spin-dependent hadronic tensor

On a four-dimensional space, a nonzero volume form and independence of `p, q, S`
allow an adapted basis `(p, q, S, u)`. Evaluation on `(p, u)` detects the first
spin structure, while evaluation on `(S, u)` distinguishes the second provided
`S·q ≠ 0`. These geometric hypotheses imply linear independence of the spin
structures. Coefficient uniqueness for `fromG1G2` additionally requires positive
target mass squared and `p·q ≠ 0`.

An alternating conserved form is determined by its three remaining entries in
this basis, on `(p, S)`, `(p, u)` and `(S, u)`. The spin structures span exactly
the forms whose `(p, S)` entry vanishes. The reflection orthogonal to `p, q, S`
forces this entry to vanish for a parity-conserving spin-linear family, since
spin is an axial vector: its transformation under an isometry `f` is
`det(f) • f S`. The anisotropy of the spectator space ensures that the
reflection direction is non-null.

The linear maps `spinStructureOneLinearMap` and `spinStructureTwoLinearMap`
obey this covariance law. Consequently
`mem_span_spinStructures_iff_exists_axialCovariant` identifies the span with
the space of values of alternating, conserved, axially covariant spin-linear
families at the given spin, and `finrank_span_spinStructures` gives its
dimension. For a massive target with `p·q ≠ 0`,
`existsUnique_eq_fromG1G2_of_axialCovariance` gives the two dimensionless
structure-function values.

The candidate `ε(v, w, p, S)` fails current conservation: taking `v = q`
and `w = u` evaluates the volume form on a basis.

The covariant structures and their spin conventions follow Anselmino, Efremov
and Leader, *Phys. Rept.* **261** (1995), 1, §§2–3, as in
`Polarized.Tensor.Basic`. The determinant covariance argument follows the
construction in `Tensors.Hadronic.parityOddAssumptions_aOfAlt`, using
TauCeti's `AlternatingMap.compLinearMap_eq_det_smul` and determinant-square
law for isometries. The independence proof uses `LinearMap.linearIndependent_pair_of_probes`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

open Kinematics (Bilin DisKinematics)
open Tensors.Hadronic (IsKinematicStabilizer)
open Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}
  {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {K : PolarizedKinematics g}

/-- The first tensor structure as a linear family of spin vectors at fixed
unpolarized kinematics. -/
def spinStructureOneLinearMap (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) :
    V →ₗ[ℝ] Bilin V where
  toFun s := ε.bilinMap ![K.q, s]
  map_add' s t := ε.bilinMap_pair_add_snd K.q s t
  map_smul' c s := ε.bilinMap_pair_smul_snd K.q s c

/-- Evaluation of the first spin-linear family. -/
@[simp low] lemma spinStructureOneLinearMap_apply (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) :
    spinStructureOneLinearMap ε K s = ε.bilinMap ![K.q, s] := (rfl)

/-- At every spin the first family is alternating. -/
theorem isAlt_spinStructureOneLinearMap (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) : (spinStructureOneLinearMap ε K s).IsAlt := by
  rw [spinStructureOneLinearMap_apply]
  exact ε.isAlt_bilinMap _

-- Pre-order simplification of conservation avoids expanding the spin-linear family first.
/-- At every spin the first family is conserved in its first slot. -/
@[simp↓] theorem spinStructureOneLinearMap_conserved_left (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s w : V) : spinStructureOneLinearMap ε K s K.q w = 0 := by
  rw [spinStructureOneLinearMap_apply]
  exact ε.bilinMap_apply_left_eq_zero ![K.q, s] 0 w

/-- At every spin the first family is conserved in its second slot. -/
@[simp↓] theorem spinStructureOneLinearMap_conserved_right (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s v : V) : spinStructureOneLinearMap ε K s v K.q = 0 := by
  rw [spinStructureOneLinearMap_apply]
  exact ε.bilinMap_apply_right_eq_zero ![K.q, s] 0 v

/-- At the normalized spin vector this family gives the existing first structure. -/
@[simp] lemma spinStructureOneLinearMap_apply_S (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureOneLinearMap ε K.toDisKinematics K.S =
      spinStructureOne ε K := by
  rw [spinStructureOneLinearMap_apply, spinStructureOne_def]

/-- The second tensor structure as a linear family of spin vectors at fixed
unpolarized kinematics. Its spin argument in the volume form is
`(p·q) s - (s·q) p`. -/
def spinStructureTwoLinearMap (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) : V →ₗ[ℝ] Bilin V :=
  (spinStructureOneLinearMap ε K).comp
    ((g K.p K.q) • LinearMap.id - (g.flip K.q).smulRight K.p)

/-- Evaluation of the second spin-linear family. -/
@[simp low] lemma spinStructureTwoLinearMap_apply (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) :
    spinStructureTwoLinearMap g ε K s =
      spinStructureOneLinearMap ε K (g K.p K.q • s - g s K.q • K.p) := by
  simp only [spinStructureTwoLinearMap, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.BilinForm.flip_apply]

/-- At every spin the second family is alternating. -/
theorem isAlt_spinStructureTwoLinearMap (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : DisKinematics V) (s : V) : (spinStructureTwoLinearMap g ε K s).IsAlt := by
  rw [spinStructureTwoLinearMap_apply]
  exact isAlt_spinStructureOneLinearMap ε K _

/-- At every spin the second family is conserved in its first slot. -/
@[simp↓] theorem spinStructureTwoLinearMap_conserved_left (g : Bilin V)
    (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) (s w : V) :
    spinStructureTwoLinearMap g ε K s K.q w = 0 := by
  rw [spinStructureTwoLinearMap_apply, spinStructureOneLinearMap_conserved_left]

/-- At every spin the second family is conserved in its second slot. -/
@[simp↓] theorem spinStructureTwoLinearMap_conserved_right (g : Bilin V)
    (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V) (s v : V) :
    spinStructureTwoLinearMap g ε K s v K.q = 0 := by
  rw [spinStructureTwoLinearMap_apply, spinStructureOneLinearMap_conserved_right]

/-- At the normalized spin vector this family gives the existing second structure. -/
@[simp] lemma spinStructureTwoLinearMap_apply_S (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (K : PolarizedKinematics g) : spinStructureTwoLinearMap g ε K.toDisKinematics K.S =
      spinStructureTwo ε K := by
  rw [spinStructureTwoLinearMap_apply, spinStructureOneLinearMap_apply, spinStructureTwo_def]

/-- The first spin-linear family is covariant when the spin transforms as an
axial vector, `s ↦ det(f) • f s`, including for reflections. -/
theorem spinStructureOneLinearMap_axialCovariant (hdim : finrank ℝ V = 4)
    (hnd : g.Nondegenerate) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f) (s v w : V) :
    spinStructureOneLinearMap ε K (LinearMap.det f • f s) (f v) (f w) =
      spinStructureOneLinearMap ε K s v w := by
  let _ : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hdim
  let b := Module.finBasisOfFinrankEq ℝ V hdim
  have hd := TauCeti.BilinForm.IsIsometry.det_sq_eq_one b
    (mem_nonZeroDivisors_iff_ne_zero.mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd))
    (TauCeti.BilinForm.isIsometry_iff.mpr hf.isOrthogonal)
  have he : ![f v, f w, K.q, f s] = f ∘ ![v, w, K.q, s] := by
    ext i
    fin_cases i <;> simp [hf.fixes_right]
  have hεf : ε (f ∘ ![v, w, K.q, s]) = LinearMap.det f * ε ![v, w, K.q, s] := by
    simpa only [AlternatingMap.compLinearMap_apply, IsSMulApply.smul_apply, smul_eq_mul,
      Function.comp_def] using
      congr($(AlternatingMap.compLinearMap_eq_det_smul b ε f) ![v, w, K.q, s])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply, he, hεf, ← mul_assoc, ← pow_two, hd, one_mul]

/-- The second spin-linear family obeys the same axial-vector covariance law. -/
theorem spinStructureTwoLinearMap_axialCovariant (hdim : finrank ℝ V = 4)
    (hnd : g.Nondegenerate) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f) (s v w : V) :
    spinStructureTwoLinearMap g ε K (LinearMap.det f • f s) (f v) (f w) =
      spinStructureTwoLinearMap g ε K s v w := by
  have hg : g (f s) K.q = g s K.q := by
    calc g (f s) K.q = g (f s) (f K.q) := by rw [hf.fixes_right]
      _ = g s K.q := hf.isOrthogonal s K.q
  have he : g K.p K.q • (LinearMap.det f • f s) -
      g (LinearMap.det f • f s) K.q • K.p =
      LinearMap.det f • f (g K.p K.q • s - g s K.q • K.p) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hg, map_sub, hf.fixes_left]
    module
  rw [spinStructureTwoLinearMap_apply, he, spinStructureOneLinearMap_axialCovariant hdim hnd ε K hf,
    spinStructureTwoLinearMap_apply]

/-- Complete the three kinematic vectors to a basis of the four-dimensional space. -/
private theorem exists_spinBasis (hdim : finrank ℝ V = 4)
    (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) :
    ∃ b : Basis (Fin 4) ℝ V, b 0 = K.p ∧ b 1 = K.q ∧ b 2 = K.S := by
  obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_finrank hK (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank hu (by simp [hdim])
  exact ⟨b, by simp [b], by simp [b], by simp [b]⟩

/-- On an adapted basis, the first structure is nonzero on the target momentum
and the fourth basis vector. -/
private theorem spinStructureOne_p_ne_zero (b : Basis (Fin 4) ℝ V)
    (hε : ε ≠ 0) (hp : b 0 = K.p) (hq : b 1 = K.q) (hS : b 2 = K.S) :
    spinStructureOne ε K K.p (b 3) ≠ 0 := by
  rw [spinStructureOne_apply, ← hp, ← hq, ← hS]
  let σ := Equiv.ofBijective (![0, 3, 1, 2] : Fin 4 → Fin 4) (by decide)
  have he : ![b 0, b 3, b 1, b 2] = ⇑(b.reindex σ.symm) := by
    ext i
    fin_cases i <;> simp [σ]
  rw [he]
  exact (ε.map_basis_ne_zero_iff _).mpr hε

/-- On an adapted basis, the second structure differentiates the spin direction
from the target direction when `S·q ≠ 0`. -/
private theorem spinStructureTwo_S_ne_zero (b : Basis (Fin 4) ℝ V)
    (hε : ε ≠ 0) (hp : b 0 = K.p) (hq : b 1 = K.q) (hS : b 2 = K.S)
    (hSq : g K.S K.q ≠ 0) : spinStructureTwo ε K K.S (b 3) ≠ 0 := by
  rw [spinStructureTwo_eq_smul_sub_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, spinStructureOne_apply_S_left_eq_zero,
    smul_eq_mul, mul_zero, zero_sub, neg_ne_zero, AlternatingMap.bilinMap_apply]
  refine mul_ne_zero hSq ?_
  rw [← hp, ← hq, ← hS]
  let σ := Equiv.ofBijective (![2, 3, 1, 0] : Fin 4 → Fin 4) (by decide)
  have he : ![b 2, b 3, b 1, b 0] = ⇑(b.reindex σ.symm) := by
    ext i
    fin_cases i <;> simp [σ]
  rw [he]
  exact (ε.map_basis_ne_zero_iff _).mpr hε

/-- The two spin structures are linearly independent in four dimensions when
the volume form is nonzero, the three kinematic vectors are independent, and
the spin has a nonzero contraction with the probe momentum. -/
theorem linearIndependent_spinStructures (hdim : finrank ℝ V = 4)
    (hε : ε ≠ 0) (hK : LinearIndependent ℝ ![K.p, K.q, K.S])
    (hSq : g K.S K.q ≠ 0) :
    LinearIndependent ℝ ![spinStructureOne ε K, spinStructureTwo ε K] := by
  obtain ⟨b, hp, hq, hS⟩ := exists_spinBasis hdim hK
  let v := g K.p K.q • K.S - g K.S K.q • K.p
  have h₁ : spinStructureOne ε K v (b 3) ≠ 0 := by
    simp only [v, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      spinStructureOne_apply_S_left_eq_zero, smul_eq_mul, mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero hSq (spinStructureOne_p_ne_zero b hε hp hq hS)
  exact LinearMap.linearIndependent_pair_of_probes h₁
    (spinStructureTwo_apply_smul_S_sub_smul_p_left_eq_zero ε K _)
    (spinStructureOne_apply_S_left_eq_zero ε K _)
    (spinStructureTwo_S_ne_zero b hε hp hq hS hSq)

/-- In nondegenerate four-dimensional kinematics the spin structures are
independent exactly when the spin contraction with the probe is nonzero. -/
theorem linearIndependent_spinStructures_iff (hdim : finrank ℝ V = 4)
    (hε : ε ≠ 0) (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) :
    LinearIndependent ℝ ![spinStructureOne ε K, spinStructureTwo ε K] ↔ g K.S K.q ≠ 0 := by
  refine ⟨fun h hSq => ?_, linearIndependent_spinStructures hdim hε hK⟩
  have he := spinStructureTwo_eq_smul_spinStructureOne_of_S_q_eq_zero ε K hSq
  exact one_ne_zero (h.eq_zero_of_pair' (s := g K.p K.q) (t := 1) (by simpa using he.symm)).2

/-- At fixed spin, the two covariant structures span exactly the alternating,
current-conserving tensors that vanish on the pair of target momentum and spin
vector. In an adapted basis the other two independent entries determine the
coefficients. -/
theorem mem_span_spinStructures_iff (hdim : finrank ℝ V = 4) (hε : ε ≠ 0)
    (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) (hSq : g K.S K.q ≠ 0) (W : Bilin V) :
    W ∈ Submodule.span ℝ ({spinStructureOne ε K, spinStructureTwo ε K} : Set (Bilin V)) ↔
      W.IsAlt ∧ (∀ v, W K.q v = 0) ∧ W K.p K.S = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, c, rfl⟩
    exact ⟨((isAlt_spinStructureOne ε K).smul a).add ((isAlt_spinStructureTwo ε K).smul c),
      fun v => by simp, by simp⟩
  · rintro ⟨hAlt, hqW, hpSW⟩
    obtain ⟨b, hp, hq, hS⟩ := exists_spinBasis hdim hK
    have h₁ := spinStructureOne_p_ne_zero b hε hp hq hS
    have h₂ := spinStructureTwo_S_ne_zero b hε hp hq hS hSq
    let u := b 3
    let c := W K.S u / spinStructureTwo ε K K.S u
    let a := (W K.p u - c * spinStructureTwo ε K K.p u) / spinStructureOne ε K K.p u
    let F : Bilin V := a • spinStructureOne ε K + c • spinStructureTwo ε K
    have hAltF : F.IsAlt :=
      ((isAlt_spinStructureOne ε K).smul a).add ((isAlt_spinStructureTwo ε K).smul c)
    have hdiag (v : V) : F v v = W v v := by rw [hAltF.self_eq_zero, hAlt.self_eq_zero]
    have hswap (v w : V) (h : F v w = W v w) : F w v = W w v := by
      rw [← hAltF.neg_eq v w, ← hAlt.neg_eq v w, h]
    have hqF (v : V) : F (b 1) v = W (b 1) v := by simp [hq, F, hqW]
    have hpSF : F (b 0) (b 2) = W (b 0) (b 2) := by simp [hp, hS, F, hpSW]
    have hSu : F (b 2) u = W (b 2) u := by
      rw [hS]
      simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        spinStructureOne_apply_S_left_eq_zero, mul_zero, zero_add, c]
      exact div_mul_cancel₀ _ h₂
    have hpu : F (b 0) u = W (b 0) u := by
      rw [hp]
      simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, a]
      rw [div_mul_cancel₀ _ h₁, sub_add_cancel]
    refine ⟨a, c, LinearMap.BilinForm.ext_basis b ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hdiag _
      | exact hqF _
      | exact hswap _ _ (hqF _)
      | exact hpSF
      | exact hswap _ _ hpSF
      | exact hpu
      | exact hswap _ _ hpu
      | exact hSu
      | exact hswap _ _ hSu

/-- Under the geometric non-degeneracy hypotheses, the span of the two spin
structures has dimension two. -/
theorem finrank_span_spinStructures (hdim : finrank ℝ V = 4) (hε : ε ≠ 0)
    (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) (hSq : g K.S K.q ≠ 0) :
    finrank ℝ (Submodule.span ℝ
      ({spinStructureOne ε K, spinStructureTwo ε K} : Set (Bilin V))) = 2 := by
  rw [← Matrix.range_cons_cons_empty _ _ ![],
    finrank_span_eq_card (linearIndependent_spinStructures hdim hε hK hSq)]
  rfl

/-- The two dimensionless structure-function coefficients of an alternating,
conserved tensor exist uniquely exactly when the tensor vanishes on the target
momentum and spin pair, under the geometric and massive-target hypotheses. -/
theorem existsUnique_eq_fromG1G2_iff (hdim : finrank ℝ V = 4) (hε : ε ≠ 0)
    (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) (hSq : g K.S K.q ≠ 0)
    (hM : 0 < K.M2 g) (hpq : g K.p K.q ≠ 0) (W : Bilin V) :
    (∃! c : ℝ × ℝ, W = fromG1G2 ε K c.1 c.2) ↔
      W.IsAlt ∧ (∀ v, W K.q v = 0) ∧ W K.p K.S = 0 := by
  rw [← mem_span_spinStructures_iff hdim hε hK hSq W, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, hc, _⟩
    rw [fromG1G2_def] at hc
    exact ⟨_, _, hc.symm⟩
  · rintro ⟨a, c, hac⟩
    have hM0 : Real.sqrt (K.M2 g) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have h₁ := div_ne_zero hM0 hpq
    have h₂ := div_ne_zero hM0 (pow_ne_zero 2 hpq)
    let z := (a / (Real.sqrt (K.M2 g) / g K.p K.q),
      c / (Real.sqrt (K.M2 g) / g K.p K.q ^ 2))
    have hz : W = fromG1G2 ε K z.1 z.2 := by
      rw [fromG1G2_def, ← hac]
      simp only [z, mul_div_cancel₀ _ h₁, mul_div_cancel₀ _ h₂]
    refine ⟨z, hz, fun y hy => ?_⟩
    obtain ⟨hy₁, hy₂⟩ := (fromG1G2_inj ε K
      (linearIndependent_spinStructures hdim hε hK hSq) hM hpq).mp (hy.symm.trans hz)
    exact Prod.ext hy₁ hy₂

/-- At spin `s`, axial covariance forces the `(p,s)` entry to vanish if there is a
non-null vector orthogonal to the target momentum, probe momentum and spin. -/
theorem apply_p_spin_eq_zero_of_axialCovariance_of_orthogonal [FiniteDimensional ℝ V]
    (K : DisKinematics V) (s u : V) (hSymm : g.IsSymm)
    (hp : g K.p u = 0) (hq : g K.q u = 0) (hs : g s u = 0) (hnu : g u u ≠ 0)
    (A : V →ₗ[ℝ] Bilin V)
    (hcov : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ v w, A (LinearMap.det f • f s) (f v) (f w) = A s v w) :
    A s K.p s = 0 := by
  have hf : IsKinematicStabilizer g K (g.reflection u) :=
    g.isPairStabilizer_reflection hSymm u (by rwa [hSymm.eq]) (by rwa [hSymm.eq])
  have hfs : g.reflection u s = s :=
    g.reflection_apply_of_orthogonal u s (by rwa [hSymm.eq])
  have h := hcov (g.reflection u) hf K.p s
  rw [g.det_reflection hnu, hfs, hf.fixes_left, neg_one_smul, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply] at h
  linarith

/-- If a spin-linear tensor family satisfies axial covariance at the selected spin `K.S`,
its value there on `(p,S)` vanishes. The spin transforms as `S ↦ det(f) • f S`.
The anisotropy of the spectator space ensures that the reflection fixing all three
vectors is in a non-null direction. -/
theorem apply_p_S_eq_zero_of_axialCovariance (hdim : finrank ℝ V = 4)
    (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) (hSymm : g.IsSymm)
    (han : g.IsAnisotropicOrthogonalCompl K.p K.q)
    (A : V →ₗ[ℝ] Bilin V)
    (hcov : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K.toDisKinematics f →
      ∀ v w, A (LinearMap.det f • f K.S) (f v) (f w) = A K.S v w) :
    A K.S K.p K.S = 0 := by
  let _ : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hdim
  let U := g.orthogonal (Submodule.span ℝ (Set.range ![K.p, K.q, K.S]))
  have hU : finrank ℝ U = 1 := by
    dsimp only [U]
    rw [g.finrank_orthogonal (han.nondegenerate hSymm.isRefl), finrank_span_eq_card hK, hdim]
    rfl
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := U)).mp
    (by omega)
  have hor (i : Fin 3) : g (![K.p, K.q, K.S] i) (u : V) = 0 :=
    (g.mem_orthogonal_iff.mp u.property) _
      (Submodule.subset_span (Set.mem_range_self i))
  have hp : g K.p u = 0 := hor 0
  have hq : g K.q u = 0 := hor 1
  have hS : g K.S u = 0 := hor 2
  have hnu : g (u : V) u ≠ 0 :=
    han.apply_self_ne_zero u hp hq (fun h => hu (Subtype.ext h))
  exact apply_p_spin_eq_zero_of_axialCovariance_of_orthogonal K.toDisKinematics K.S u
    hSymm hp hq hS hnu A hcov

/-- A spin-linear tensor family satisfying axial covariance, alternation and conservation
at the selected spin `K.S` has a unique pair of structure-function values there, under the
geometric, spectator anisotropy and massive-target hypotheses. -/
theorem existsUnique_eq_fromG1G2_of_axialCovariance (hdim : finrank ℝ V = 4)
    (hε : ε ≠ 0) (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) (hSq : g K.S K.q ≠ 0)
    (hM : 0 < K.M2 g) (hpq : g K.p K.q ≠ 0) (hSymm : g.IsSymm)
    (han : g.IsAnisotropicOrthogonalCompl K.p K.q) (A : V →ₗ[ℝ] Bilin V)
    (hcov : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K.toDisKinematics f →
      ∀ v w, A (LinearMap.det f • f K.S) (f v) (f w) = A K.S v w)
    (hAlt : (A K.S).IsAlt) (hcons : ∀ v, A K.S K.q v = 0) :
    ∃! c : ℝ × ℝ, A K.S = fromG1G2 ε K c.1 c.2 :=
  (existsUnique_eq_fromG1G2_iff hdim hε hK hSq hM hpq (A K.S)).mpr
    ⟨hAlt, hcons, apply_p_S_eq_zero_of_axialCovariance hdim hK hSymm han A hcov⟩

/-- The two-dimensional span is exactly the space of values at the given
spin of alternating, conserved, parity-covariant spin-linear tensor families.
Parity covariance uses the axial transformation law for spin. -/
theorem mem_span_spinStructures_iff_exists_axialCovariant (hdim : finrank ℝ V = 4)
    (hε : ε ≠ 0) (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) (hSq : g K.S K.q ≠ 0)
    (hSymm : g.IsSymm) (han : g.IsAnisotropicOrthogonalCompl K.p K.q)
    (W : Bilin V) :
    W ∈ Submodule.span ℝ ({spinStructureOne ε K, spinStructureTwo ε K} : Set (Bilin V)) ↔
      ∃ A : V →ₗ[ℝ] Bilin V, A K.S = W ∧
        (∀ s, (A s).IsAlt ∧ ∀ v, A s K.q v = 0) ∧
        ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K.toDisKinematics f →
          ∀ s v w, A (LinearMap.det f • f s) (f v) (f w) = A s v w := by
  constructor
  · intro h
    obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.mp h
    refine ⟨a • spinStructureOneLinearMap ε K.toDisKinematics +
      c • spinStructureTwoLinearMap g ε K.toDisKinematics, ?_, ?_, ?_⟩
    · simpa only [LinearMap.add_apply, LinearMap.smul_apply, spinStructureOneLinearMap_apply_S,
        spinStructureTwoLinearMap_apply_S] using hac
    · intro s
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      exact ⟨((isAlt_spinStructureOneLinearMap ε K.toDisKinematics s).smul a).add
        ((isAlt_spinStructureTwoLinearMap g ε K.toDisKinematics s).smul c), fun v => by simp⟩
    · intro f hf s v w
      have hnd := han.nondegenerate hSymm.isRefl
      simp only [LinearMap.add_apply, LinearMap.smul_apply,
        spinStructureOneLinearMap_axialCovariant hdim hnd ε K.toDisKinematics hf,
        spinStructureTwoLinearMap_axialCovariant hdim hnd ε K.toDisKinematics hf]
  · rintro ⟨A, rfl, hprops, hcov⟩
    exact (mem_span_spinStructures_iff hdim hε hK hSq _).mpr
      ⟨(hprops K.S).1, (hprops K.S).2,
        apply_p_S_eq_zero_of_axialCovariance hdim hK hSymm han A
          (fun f hf v w => hcov f hf K.S v w)⟩

/-- The excluded spin-linear structure `ε(v,w,p,S)` fails current conservation.
The fourth vector of an adapted basis witnesses nonvanishing in the first slot. -/
theorem exists_bilinMap_p_S_apply_q_ne_zero (hdim : finrank ℝ V = 4) (hε : ε ≠ 0)
    (hK : LinearIndependent ℝ ![K.p, K.q, K.S]) :
    ∃ w, ε.bilinMap ![K.p, K.S] K.q w ≠ 0 := by
  obtain ⟨b, hp, hq, hS⟩ := exists_spinBasis hdim hK
  refine ⟨b 3, ?_⟩
  rw [AlternatingMap.bilinMap_apply, ← hp, ← hq, ← hS]
  let σ := Equiv.ofBijective (![1, 3, 0, 2] : Fin 4 → Fin 4) (by decide)
  have he : ![b 1, b 3, b 0, b 2] = ⇑(b.reindex σ.symm) := by
    ext i
    fin_cases i <;> simp [σ]
  rw [he]
  exact (ε.map_basis_ne_zero_iff _).mpr hε

namespace Witness

/-- The excluded contraction fails current conservation on the explicit
four-dimensional kinematics: `ε(q,e₁,p,S) = -1`. -/
theorem bilinMap_p_S_apply_q_polFour :
    (Pi.basisFun ℝ (Fin 4)).det.bilinMap ![polFour.p, polFour.S] polFour.q ![0, 1, 0, 0] = -1 := by
  rw [AlternatingMap.bilinMap_apply, Pi.basisFun_det_apply, Matrix.det_fin_four]
  norm_num

end Witness

end EpsilonEridani.QFT.Scattering.DIS.Polarized

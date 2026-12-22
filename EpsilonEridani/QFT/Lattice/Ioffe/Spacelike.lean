/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Relativity.Causality.TimeLikeExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import EpsilonEridani.QFT.Lattice.Quasi.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

/-!
# Spacelike Ioffe-time amplitudes

For a fixed positive hadron mass, a future-directed on-shell momentum `P` and a spacelike
separation `z` are classified, up to Minkowski isometry, by the Ioffe time `ν = P · z` and
the invariant separation `s = z² < 0`. In at least one spatial dimension both invariants
can be prescribed independently.

A vector bilocal with straight link, contracted with an insertion vector `w`,
is real-linear in `w`. Under Lorentz covariance (including spatial reflection), its forward
matrix element has the form `2 (P · w) 𝓜(ν,s) + (z · w) 𝓝(ν,s)`. The two complex amplitudes
are unique. At equal time the normalized temporal insertion isolates `𝓜`. The Lorentz
covariance hypothesis concerns the supplied matrix elements, with the other physical
parameters and the renormalization prescription held fixed.

## References

* A. V. Radyushkin, *Quasi-parton distribution functions, momentum distributions, and
  pseudo-parton distribution functions*, Phys. Rev. D 96 (2017) 034025.
* K. Orginos, A. Radyushkin, J. Karpie and S. Zafeiropoulos, *Lattice QCD exploration of
  parton pseudo-distribution functions*, Phys. Rev. D 96 (2017) 094503.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Ioffe

open Lorentz Lorentz.Vector
open scoped InnerProductSpace

/-- A future-directed hadron momentum of mass `M` and a spacelike bilocal separation in
`d + 1` dimensions. -/
@[ext]
structure SpacelikeKinematics (d : ℕ) (M : ℝ) where
  /-- The forward hadron momentum. -/
  p : Vector d
  /-- The separation of the two ends of the bilocal. -/
  z : Vector d
  /-- The momentum is on shell. -/
  minkowskiProduct_p_self : ⟪p, p⟫ₘ = M ^ 2
  /-- The hadron has positive energy. -/
  timeComponent_p_pos : 0 < p.timeComponent
  /-- The separation is strictly spacelike. -/
  minkowskiProduct_z_self_neg : ⟪z, z⟫ₘ < 0

namespace SpacelikeKinematics

attribute [simp] minkowskiProduct_p_self

variable {d : ℕ} {M : ℝ} (K : SpacelikeKinematics d M)

/-- The Ioffe time, with the convention `ν = P · z`. -/
def ioffeTime : ℝ := ⟪K.p, K.z⟫ₘ

theorem ioffeTime_def : K.ioffeTime = ⟪K.p, K.z⟫ₘ := (rfl)

/-- The Minkowski square of the separation, which is strictly negative. -/
def separationSq : ℝ := ⟪K.z, K.z⟫ₘ

theorem separationSq_def : K.separationSq = ⟪K.z, K.z⟫ₘ := (rfl)

theorem separationSq_neg : K.separationSq < 0 := K.minkowskiProduct_z_self_neg

/-- Rest-frame representative of any Ioffe time and any negative invariant separation.
The spatial axis `i` may be chosen arbitrarily. -/
def ofInvariants (hM : 0 < M) (i : Fin d) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    SpacelikeKinematics d M where
  p := ofTimeAndSpatial M 0
  z := ofTimeAndSpatial (ν / M) (EuclideanSpace.single i (√((ν / M) ^ 2 - s.val)))
  minkowskiProduct_p_self := by simp [sq]
  timeComponent_p_pos := by simpa using hM
  minkowskiProduct_z_self_neg := by
    have hsneg : s.val < 0 := s.property
    have hs : 0 ≤ (ν / M) ^ 2 - s.val :=
      sub_nonneg.mpr (hsneg.le.trans (sq_nonneg _))
    simp [← sq, Real.sq_sqrt hs, hsneg]

@[simp]
theorem ofInvariants_p (hM : 0 < M) (i : Fin d) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    (ofInvariants hM i ν s).p = ofTimeAndSpatial M 0 := (rfl)

@[simp]
theorem ofInvariants_z (hM : 0 < M) (i : Fin d) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    (ofInvariants hM i ν s).z =
      ofTimeAndSpatial (ν / M) (EuclideanSpace.single i (√((ν / M) ^ 2 - s.val))) := (rfl)

@[simp]
theorem ioffeTime_ofInvariants (hM : 0 < M) (i : Fin d) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    (ofInvariants hM i ν s).ioffeTime = ν := by
  simp [ioffeTime_def, mul_div_cancel₀ _ hM.ne']

@[simp]
theorem separationSq_ofInvariants (hM : 0 < M) (i : Fin d) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    (ofInvariants hM i ν s).separationSq = s.val := by
  have hsneg : s.val < 0 := s.property
  have hs : 0 ≤ (ν / M) ^ 2 - s.val :=
    sub_nonneg.mpr (hsneg.le.trans (sq_nonneg _))
  simp [separationSq_def, ← sq, Real.sq_sqrt hs]

/-- At fixed nonzero mass, two kinematics are related by a simultaneous Minkowski isometry
exactly when their Ioffe times and invariant separations agree. -/
theorem exists_isometryEquiv_iff {K' : SpacelikeKinematics d M} (hM : M ≠ 0) :
    (∃ e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap,
      e K.p = K'.p ∧ e K.z = K'.z) ↔
      K.ioffeTime = K'.ioffeTime ∧ K.separationSq = K'.separationSq := by
  constructor
  · rintro ⟨e, hp, hz⟩
    have h := e.polar_apply K.p K.z
    rw [hp, hz] at h
    simp only [LinearMap.BilinMap.polar_toQuadraticMap, ContinuousLinearMap.toBilinForm_apply,
      minkowskiProduct_symm K'.z K'.p, minkowskiProduct_symm K.z K.p,
      ← ioffeTime_def] at h
    refine ⟨by linarith, ?_⟩
    simpa [hz, LinearMap.BilinMap.toQuadraticMap_apply, separationSq_def] using (e.map_app K.z).symm
  · rintro ⟨hν, hs⟩
    have hg : ∀ i j : Fin 2, ⟪(![K.p, K.z] : Fin 2 → Vector d) i, ![K.p, K.z] j⟫ₘ =
        ⟪(![K'.p, K'.z] : Fin 2 → Vector d) i, ![K'.p, K'.z] j⟫ₘ := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [← ioffeTime_def, ← separationSq_def, hν, hs,
          minkowskiProduct_symm K.z K.p, minkowskiProduct_symm K'.z K'.p]
    obtain ⟨e, he⟩ := exists_minkowskiIsometryEquiv_of_gram_eq _ _ hg (Finsupp.single 0 1)
      (by simpa using sq_pos_of_ne_zero hM)
    exact ⟨e, by simpa using he 0, by simpa using he 1⟩

/-- The determinant of the Minkowski Gram matrix of `P,z`. -/
def gramDet : ℝ := M ^ 2 * K.separationSq - K.ioffeTime ^ 2

theorem gramDet_def : K.gramDet = M ^ 2 * K.separationSq - K.ioffeTime ^ 2 := (rfl)

/-- The Gram matrix is nondegenerate for a massive hadron and spacelike separation. -/
theorem gramDet_neg (hM : M ≠ 0) : K.gramDet < 0 := by
  rw [gramDet_def]
  exact sub_neg_of_lt (lt_of_lt_of_le
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hM) K.separationSq_neg) (sq_nonneg _))

/-- The vector Minkowski-dual to the momentum in the plane spanned by `P,z` when its Gram
determinant is nonzero. -/
def dualMomentum : Vector d :=
  K.gramDet⁻¹ • (K.separationSq • K.p - K.ioffeTime • K.z)

/-- The vector Minkowski-dual to the separation in the plane spanned by `P,z` when its Gram
determinant is nonzero. -/
def dualSeparation : Vector d :=
  K.gramDet⁻¹ • (M ^ 2 • K.z - K.ioffeTime • K.p)

theorem dualMomentum_def : K.dualMomentum =
    K.gramDet⁻¹ • (K.separationSq • K.p - K.ioffeTime • K.z) := (rfl)

theorem dualSeparation_def : K.dualSeparation =
    K.gramDet⁻¹ • (M ^ 2 • K.z - K.ioffeTime • K.p) := (rfl)

@[simp]
theorem minkowskiProduct_p_dualMomentum (hD : K.gramDet ≠ 0) : ⟪K.p, K.dualMomentum⟫ₘ = 1 := by
  simp only [dualMomentum_def, map_smul, map_sub, smul_eq_mul, minkowskiProduct_p_self,
    ← ioffeTime_def]
  convert inv_mul_cancel₀ hD using 1
  rw [gramDet_def]
  ring

@[simp]
theorem minkowskiProduct_z_dualMomentum : ⟪K.z, K.dualMomentum⟫ₘ = 0 := by
  simp only [dualMomentum_def, map_smul, map_sub, smul_eq_mul,
    minkowskiProduct_symm K.z K.p, ← ioffeTime_def, ← separationSq_def]
  ring

@[simp]
theorem minkowskiProduct_p_dualSeparation : ⟪K.p, K.dualSeparation⟫ₘ = 0 := by
  simp only [dualSeparation_def, map_smul, map_sub, smul_eq_mul,
    minkowskiProduct_p_self, ← ioffeTime_def]
  ring

@[simp]
theorem minkowskiProduct_z_dualSeparation (hD : K.gramDet ≠ 0) : ⟪K.z, K.dualSeparation⟫ₘ = 1 := by
  simp only [dualSeparation_def, map_smul, map_sub, smul_eq_mul,
    minkowskiProduct_symm K.z K.p, ← ioffeTime_def, ← separationSq_def]
  convert inv_mul_cancel₀ hD using 1
  rw [gramDet_def]
  ring

/-- Covariance of a forward vector matrix element, expressed by its contraction with the
insertion vector. It is required for simultaneous Minkowski isometries of physical kinematics,
including spatial reflections, and for all insertion vectors. -/
def IsLorentzCovariant (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ) : Prop :=
  ∀ (K K' : SpacelikeKinematics d M)
    (e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap),
    e K.p = K'.p → e K.z = K'.z → ∀ w, F K' (e w) = F K w

theorem isLorentzCovariant_iff (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ) :
    IsLorentzCovariant F ↔
      ∀ (K K' : SpacelikeKinematics d M)
        (e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
            (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap),
        e K.p = K'.p → e K.z = K'.z → ∀ w, F K' (e w) = F K w := (Iff.rfl)

variable {F F' : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}

/-- The zero matrix element is Lorentz covariant. -/
theorem isLorentzCovariant_zero : IsLorentzCovariant (0 : SpacelikeKinematics d M →
    Vector d →ₗ[ℝ] ℂ) :=
  fun _ _ _ _ _ _ => rfl

/-- The sum of two Lorentz covariant matrix elements is Lorentz covariant. -/
theorem IsLorentzCovariant.add (hF : IsLorentzCovariant F) (hF' : IsLorentzCovariant F') :
    IsLorentzCovariant (F + F') := by
  intro L L' e hp hz w
  simp only [Pi.add_apply, LinearMap.add_apply, hF L L' e hp hz w, hF' L L' e hp hz w]

/-- The negative of a Lorentz covariant matrix element is Lorentz covariant. -/
theorem IsLorentzCovariant.neg (hF : IsLorentzCovariant F) : IsLorentzCovariant (-F) := by
  intro L L' e hp hz w
  simp only [Pi.neg_apply, LinearMap.neg_apply, hF L L' e hp hz w]

/-- A complex scalar multiple of a Lorentz covariant matrix element is Lorentz covariant. -/
theorem IsLorentzCovariant.smul (hF : IsLorentzCovariant F) (c : ℂ) :
    IsLorentzCovariant (c • F) := by
  intro L L' e hp hz w
  simp only [Pi.smul_apply, LinearMap.smul_apply, hF L L' e hp hz w]

/-- Pointwise covariance under every Minkowski isometry fixing both the momentum and separation. -/
def IsStabilizerCovariant (L : Vector d →ₗ[ℝ] ℂ) : Prop :=
  ∀ (e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap),
    e K.p = K.p → e K.z = K.z → ∀ w, L (e w) = L w

theorem isStabilizerCovariant_iff (L : Vector d →ₗ[ℝ] ℂ) :
    K.IsStabilizerCovariant L ↔
      ∀ (e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
          (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap),
        e K.p = K.p → e K.z = K.z → ∀ w, L (e w) = L w := (Iff.rfl)

/-- Global Lorentz covariance implies covariance under the stabilizer at each kinematics. -/
theorem IsLorentzCovariant.isStabilizerCovariant (hF : IsLorentzCovariant F) :
    K.IsStabilizerCovariant (F K) :=
  hF K K

variable {L : Vector d →ₗ[ℝ] ℂ}

/-- A vector matrix element covariant under the stabilizer vanishes on every insertion
orthogonal to both momentum and separation. -/
theorem IsStabilizerCovariant.apply_eq_zero_of_orthogonal (hL : K.IsStabilizerCovariant L)
    (hM : M ≠ 0) {w : Vector d}
    (hp : ⟪K.p, w⟫ₘ = 0) (hz : ⟪K.z, w⟫ₘ = 0) : L w = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  have ht : causalCharacter K.p = .timeLike :=
    (timeLike_iff_norm_sq_pos _).2 (by simpa using sq_pos_of_ne_zero hM)
  let Q := (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap
  have hQ : Q w ≠ 0 := by
    simpa [Q, LinearMap.BilinMap.toQuadraticMap_apply] using
      (minkowskiProduct_self_neg_of_timeLike_orthogonal ht hw hp).ne
  let r := TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero Q w hQ
  let e := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q r
  have hfix (x : Vector d) (hx : ⟪x, w⟫ₘ = 0) : e x = x := by
    have hpolar : QuadraticMap.polar Q w x = 0 := by
      simp [Q, LinearMap.BilinMap.polar_toQuadraticMap, minkowskiProduct_symm w x, hx]
    simpa only [e, r, TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv] using
      TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_apply_of_polar_eq_zero Q w hQ hpolar
  let _ : Invertible (Q w) := invertibleOfNonzero hQ
  have hew : e w = -w := by
    simp only [e, r, TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
      TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_eq,
      TauCeti.QuadraticMap.coe_reflectionOrthogonal, TauCeti.QuadraticMap.reflection_apply_self]
  have h := hL e (hfix K.p hp) (hfix K.z hz) w
  rw [hew, map_neg] at h
  exact (neg_eq_self.mp h)

/-- A matrix element covariant under the stabilizer is determined by its contractions with
the two dual vectors. -/
theorem IsStabilizerCovariant.apply_eq_smul_dualMomentum_add_smul_dualSeparation
    (hL : K.IsStabilizerCovariant L) (hM : M ≠ 0) (w : Vector d) :
    L w = ⟪K.p, w⟫ₘ • L K.dualMomentum + ⟪K.z, w⟫ₘ • L K.dualSeparation := by
  let v := ⟪K.p, w⟫ₘ • K.dualMomentum + ⟪K.z, w⟫ₘ • K.dualSeparation
  have hD := (K.gramDet_neg hM).ne
  have hp : ⟪K.p, w - v⟫ₘ = 0 := by simp [v, hD]
  have hz : ⟪K.z, w - v⟫ₘ = 0 := by simp [v, hD]
  have h := hL.apply_eq_zero_of_orthogonal K hM hp hz
  simpa [v, sub_eq_zero] using h

/-- A Lorentz covariant vector matrix element vanishes on every insertion orthogonal to
both momentum and separation. -/
theorem IsLorentzCovariant.apply_eq_zero_of_orthogonal (hF : IsLorentzCovariant F)
    (hM : M ≠ 0) {w : Vector d}
    (hp : ⟪K.p, w⟫ₘ = 0) (hz : ⟪K.z, w⟫ₘ = 0) : F K w = 0 :=
  (hF.isStabilizerCovariant K).apply_eq_zero_of_orthogonal K hM hp hz

/-- The Lorentz covariant matrix element is determined by its contractions with the two
dual vectors. -/
theorem IsLorentzCovariant.apply_eq_smul_dualMomentum_add_smul_dualSeparation
    (hF : IsLorentzCovariant F) (hM : M ≠ 0) (w : Vector d) :
    F K w = ⟪K.p, w⟫ₘ • F K K.dualMomentum + ⟪K.z, w⟫ₘ • F K K.dualSeparation :=
  (hF.isStabilizerCovariant K).apply_eq_smul_dualMomentum_add_smul_dualSeparation K hM w

variable [NeZero d]

/-- The pair `(𝓜, 𝓝)` of rest-frame amplitudes of a contracted vector matrix element,
normalized so that the kinematic structures are `2 P · w` and `z · w`.
For a Lorentz covariant matrix element, `IsLorentzCovariant.vectorIoffeTimeAmplitudes_eq`
establishes their independence of the representative kinematics. -/
def vectorIoffeTimeAmplitudes (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) : ℂ × ℂ :=
  let L := ofInvariants hM (0 : Fin d) ν s
  (F L L.dualMomentum / 2, F L L.dualSeparation)

theorem vectorIoffeTimeAmplitudes_def (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    vectorIoffeTimeAmplitudes F hM ν s =
      let L := ofInvariants hM (0 : Fin d) ν s
      (F L L.dualMomentum / 2, F L L.dualSeparation) := (rfl)

/-- The spacelike Ioffe-time distribution at fixed separation square `s`, given by the
primary rest-frame amplitude `𝓜(ν,s)`. Lorentz covariance makes this an invariant amplitude. -/
def ioffeTimeDistribution (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) : ℂ :=
  (vectorIoffeTimeAmplitudes F hM ν s).1

theorem ioffeTimeDistribution_def (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    ioffeTimeDistribution F hM ν s = (vectorIoffeTimeAmplitudes F hM ν s).1 := (rfl)

/-- Evaluating the invariant amplitudes at the invariants of any physical kinematics gives
the two dual contractions of its matrix element. -/
theorem IsLorentzCovariant.vectorIoffeTimeAmplitudes_eq (hF : IsLorentzCovariant F)
    (hM : 0 < M) :
    vectorIoffeTimeAmplitudes F hM K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩ =
      (F K K.dualMomentum / 2, F K K.dualSeparation) := by
  let L := ofInvariants hM (0 : Fin d) K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩
  have hν : K.ioffeTime = L.ioffeTime := by simp [L]
  have hs : K.separationSq = L.separationSq := by simp [L]
  obtain ⟨e, hp, hz⟩ := (K.exists_isometryEquiv_iff hM.ne').2 ⟨hν, hs⟩
  have hdet : K.gramDet = L.gramDet := by simp [gramDet_def, hν, hs]
  have hdP : e K.dualMomentum = L.dualMomentum := by
    simp [dualMomentum_def, hdet, hν, hs, hp, hz]
  have hdZ : e K.dualSeparation = L.dualSeparation := by
    simp [dualSeparation_def, hdet, hν, hp, hz]
  have hP := hF K L e hp hz K.dualMomentum
  have hZ := hF K L e hp hz K.dualSeparation
  rw [hdP] at hP
  rw [hdZ] at hZ
  simp [vectorIoffeTimeAmplitudes, L, hP, hZ]

/-- At the invariants of any physical kinematics, the Ioffe-time distribution is the
normalized momentum-dual contraction of the Lorentz covariant matrix element. -/
theorem IsLorentzCovariant.ioffeTimeDistribution_eq (hF : IsLorentzCovariant F)
    (hM : 0 < M) :
    ioffeTimeDistribution F hM K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩ =
      F K K.dualMomentum / 2 := by
  rw [ioffeTimeDistribution_def, hF.vectorIoffeTimeAmplitudes_eq K hM]

/-- A Lorentz-covariant vector matrix element decomposes into the two invariant amplitudes,
for every insertion vector and every spacelike separation. -/
theorem IsLorentzCovariant.apply_eq_smul_fst_add_smul_snd_vectorIoffeTimeAmplitudes
    (hF : IsLorentzCovariant F) (hM : 0 < M) (w : Vector d) :
    let A := vectorIoffeTimeAmplitudes F hM K.ioffeTime
      ⟨K.separationSq, K.separationSq_neg⟩
    F K w = (2 * ⟪K.p, w⟫ₘ) • A.1 + ⟪K.z, w⟫ₘ • A.2 := by
  dsimp only
  rw [hF.vectorIoffeTimeAmplitudes_eq K hM,
    hF.apply_eq_smul_dualMomentum_add_smul_dualSeparation K hM.ne' w]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The normalized insertion with `P · w = 1/2` and `z · w = 0` isolates the first
Ioffe-time amplitude. This includes the temporal insertion at equal time. -/
theorem IsLorentzCovariant.apply_eq_ioffeTimeDistribution (hF : IsLorentzCovariant F)
    (hM : 0 < M) {w : Vector d}
    (hp : ⟪K.p, w⟫ₘ = 1 / 2) (hz : ⟪K.z, w⟫ₘ = 0) :
    F K w = ioffeTimeDistribution F hM K.ioffeTime
      ⟨K.separationSq, K.separationSq_neg⟩ := by
  simpa [ioffeTimeDistribution_def, hp, hz] using
    hF.apply_eq_smul_fst_add_smul_snd_vectorIoffeTimeAmplitudes K hM w

/-- Any pair of amplitudes satisfying the vector decomposition at all spacelike kinematics
equals the invariant amplitudes, on their entire physical domain. -/
theorem vectorIoffeTimeAmplitudes_unique (hM : 0 < M)
    (A : ℝ → Set.Iio (0 : ℝ) → ℂ × ℂ)
    (hA : ∀ (L : SpacelikeKinematics d M) w,
      let a := A L.ioffeTime ⟨L.separationSq, L.separationSq_neg⟩
      F L w = (2 * ⟪L.p, w⟫ₘ) • a.1 + ⟪L.z, w⟫ₘ • a.2) :
    A = vectorIoffeTimeAmplitudes F hM := by
  funext ν s
  let L := ofInvariants hM (0 : Fin d) ν s
  have hP := hA L L.dualMomentum
  have hZ := hA L L.dualSeparation
  have hν : L.ioffeTime = ν := by simp [L]
  have hs : (⟨L.separationSq, L.separationSq_neg⟩ : Set.Iio (0 : ℝ)) = s :=
    Subtype.ext (by simp [L])
  have hD := (L.gramDet_neg hM.ne').ne
  simp only [hν, hs, minkowskiProduct_p_dualMomentum _ hD,
    minkowskiProduct_z_dualMomentum, minkowskiProduct_z_dualSeparation _ hD,
    minkowskiProduct_p_dualSeparation, mul_one, mul_zero, zero_smul, add_zero, one_smul,
    zero_add] at hP hZ
  apply Prod.ext
  · have h : (A ν s).1 = F L L.dualMomentum / 2 := by
      rw [hP, Complex.real_smul, Complex.ofReal_ofNat]
      ring
    simpa only [vectorIoffeTimeAmplitudes, L] using h
  · exact hZ.symm

end SpacelikeKinematics

section QuarkBilocal

open Fermion Fermion.Dirac Particles.Parton.GPD

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {M : ℝ} (W : Particles.Parton.TMD.GaugeLink Lorentz.Vector G)
  (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] Particles.Parton.QuarkSpinor C)
  (f : Flavor) {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
  (u : (p : Lorentz.Vector) → ⟪p, p⟫ₘ = M ^ 2 → 0 < p.timeComponent → MomentumEigenstate T p)

/-- Forward quark vector bilocal at symmetric spacelike endpoints with straight link and
vector insertion `γ⁰ γ·w`. The external momentum eigenstate is supplied on the physical
mass shell. Linearity is in the insertion vector. -/
def forwardVectorBilocal (K : SpacelikeKinematics 3 M) : Lorentz.Vector →ₗ[ℝ] ℂ where
  toFun w := quarkBilocal W ρ ψ (vectorSpinInsertion w) f
    (-(1 / 2 : ℝ) • K.z) ((1 / 2 : ℝ) • K.z)
    (u K.p K.minkowskiProduct_p_self K.timeComponent_p_pos).val
    (u K.p K.minkowskiProduct_p_self K.timeComponent_p_pos).val
  map_add' w w' := by
    simp only [map_add, quarkBilocal_add_spin]
  map_smul' c w := by
    rw [vectorSpinInsertion_smul, quarkBilocal_smul_spin, Complex.real_smul]
    rfl

@[simp]
theorem forwardVectorBilocal_apply (K : SpacelikeKinematics 3 M) (w : Lorentz.Vector) :
    forwardVectorBilocal W ρ ψ f u K w =
      quarkBilocal W ρ ψ (vectorSpinInsertion w) f
        (-(1 / 2 : ℝ) • K.z) ((1 / 2 : ℝ) • K.z)
        (u K.p K.minkowskiProduct_p_self K.timeComponent_p_pos).val
        (u K.p K.minkowskiProduct_p_self K.timeComponent_p_pos).val := (rfl)

/-- The spacelike vector bilocal in an equal-time frame is the equal-time quark profile with
the same insertion and state. -/
theorem forwardVectorBilocal_eq_quarkEqualTimeProfile (K : SpacelikeKinematics 3 M)
    (i : Fin 3) (z : ℝ) (hz : K.z = z • basis (Sum.inr i)) (w : Lorentz.Vector) :
    forwardVectorBilocal W ρ ψ f u K w =
      Quasi.quarkEqualTimeProfile W ρ ψ (vectorSpinInsertion w) f
        (u K.p K.minkowskiProduct_p_self K.timeComponent_p_pos) i z := by
  simp only [forwardVectorBilocal_apply, Quasi.quarkEqualTimeProfile_def, hz, smul_smul]
  congr 2 <;> ring

/-- With the normalized temporal insertion, the equal-time quark profile measures precisely
the first invariant amplitude when the supplied forward matrix element is Lorentz covariant. -/
theorem quarkEqualTimeProfile_temporal_eq_ioffeTimeDistribution
    (hF : SpacelikeKinematics.IsLorentzCovariant (forwardVectorBilocal W ρ ψ f u))
    (hM : 0 < M) (K : SpacelikeKinematics 3 M)
    (i : Fin 3) (z : ℝ) (hz : K.z = z • basis (Sum.inr i)) :
    Quasi.quarkEqualTimeProfile W ρ ψ
        (vectorSpinInsertion ((2 * K.p.timeComponent)⁻¹ • basis (Sum.inl 0))) f
        (u K.p K.minkowskiProduct_p_self K.timeComponent_p_pos) i z =
      SpacelikeKinematics.ioffeTimeDistribution (forwardVectorBilocal W ρ ψ f u)
        hM K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩ := by
  rw [← forwardVectorBilocal_eq_quarkEqualTimeProfile W ρ ψ f u K i z hz]
  apply hF.apply_eq_ioffeTimeDistribution K hM
  · simp only [map_smul, smul_eq_mul, minkowskiProduct_basis_right]
    have hp : K.p.timeComponent ≠ 0 := K.timeComponent_p_pos.ne'
    rw [minkowskiMatrix.inl_0_inl_0, one_mul]
    field_simp [hp]
  · simp [hz, minkowskiProduct_basis_right, minkowskiMatrix]

end QuarkBilocal

end EpsilonEridani.QFT.Lattice.Ioffe

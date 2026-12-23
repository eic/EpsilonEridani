/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.Lattice.Quasi.Basic

/-!
# Spacelike Ioffe-time amplitudes

For a fixed positive hadron mass, a future-directed on-shell momentum `P` and a spacelike
separation `z` are classified, up to Minkowski isometry, by the Ioffe time `ν = P · z` and
the invariant separation `s = z² < 0`. In at least one spatial dimension both invariants
can be prescribed independently. In the cited references the arguments of the same amplitude
are `(-ν, -s)`, since in the (+,−,−,−) signature they use `ν_lit = −P · z` and `−z²`.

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

/-- The Ioffe time, with the convention `ν = P · z`. This is the negative of the Ioffe time
used by Radyushkin (2017) and Orginos et al. (2017) in the (+,−,−,−) signature. -/
def ioffeTime : ℝ := ⟪K.p, K.z⟫ₘ

theorem ioffeTime_def : K.ioffeTime = ⟪K.p, K.z⟫ₘ := (rfl)

/-- The Minkowski square of the separation, which is strictly negative. -/
def separationSq : ℝ := ⟪K.z, K.z⟫ₘ

theorem separationSq_def : K.separationSq = ⟪K.z, K.z⟫ₘ := (rfl)

theorem separationSq_neg : K.separationSq < 0 := K.minkowskiProduct_z_self_neg

private theorem minkowskiProduct_restSeparation_self (M ν : ℝ) (i : Fin d)
    (s : Set.Iio (0 : ℝ)) :
    let z := ofTimeAndSpatial (ν / M) (EuclideanSpace.single i (√((ν / M) ^ 2 - s.val)))
    ⟪z, z⟫ₘ = s.val := by
  have hs : 0 ≤ (ν / M) ^ 2 - s.val :=
    sub_nonneg.mpr (s.property.le.trans (sq_nonneg _))
  simp [← sq, Real.sq_sqrt hs]

/-- Rest-frame representative of any Ioffe time and any negative invariant separation.
The spatial axis `i` may be chosen arbitrarily. -/
def ofInvariants (hM : 0 < M) (i : Fin d) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    SpacelikeKinematics d M where
  p := ofTimeAndSpatial M 0
  z := ofTimeAndSpatial (ν / M) (EuclideanSpace.single i (√((ν / M) ^ 2 - s.val)))
  minkowskiProduct_p_self := by simp [sq]
  timeComponent_p_pos := by simpa using hM
  minkowskiProduct_z_self_neg := by
    rw [minkowskiProduct_restSeparation_self M ν i s]
    exact s.property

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
    (ofInvariants hM i ν s).separationSq = s.val :=
  minkowskiProduct_restSeparation_self M ν i s

/-- At fixed nonzero mass, two kinematics are related by a simultaneous Minkowski isometry
exactly when their Ioffe times and invariant separations agree. -/
theorem exists_isometryEquiv_iff {K' : SpacelikeKinematics d M} (hM : M ≠ 0) :
    (∃ e : (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap.IsometryEquiv
        (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap,
      e K.p = K'.p ∧ e K.z = K'.z) ↔
      K.ioffeTime = K'.ioffeTime ∧ K.separationSq = K'.separationSq := by
  constructor
  · rintro ⟨e, hp, hz⟩
    have he := isOrthogonal_minkowskiIsometryEquiv e
    constructor
    · simpa only [ContinuousLinearMap.toBilinForm_apply, LinearEquiv.coe_toLinearMap,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv, hp, hz, ioffeTime_def] using
        (he K.p K.z).symm
    · simpa only [ContinuousLinearMap.toBilinForm_apply, LinearEquiv.coe_toLinearMap,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv, hz, separationSq_def] using
        (he K.z K.z).symm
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

/-- The Gram matrix is nondegenerate for a massive hadron and spacelike separation. -/
theorem pairGramDet_neg (hM : M ≠ 0) :
    minkowskiProduct.toBilinForm.pairGramDet K.p K.z < 0 := by
  simp only [LinearMap.BilinForm.pairGramDet_def, ContinuousLinearMap.toBilinForm_apply,
    minkowskiProduct_p_self, minkowskiProduct_symm K.z K.p, ← sq, ← ioffeTime_def,
    ← separationSq_def]
  exact sub_neg_of_lt (lt_of_lt_of_le
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hM) K.separationSq_neg) (sq_nonneg _))

/-- The momentum pairs to one with its Minkowski Gram-dual vector at nonzero mass. -/
@[simp]
theorem minkowskiProduct_p_pairDualLeft (hM : M ≠ 0) :
    ⟪K.p, minkowskiProduct.toBilinForm.pairDualLeft K.p K.z⟫ₘ = 1 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    minkowskiProduct.toBilinForm.apply_left_pairDualLeft (K.pairGramDet_neg hM).ne

/-- The separation is orthogonal to the Minkowski Gram-dual vector of the momentum. -/
@[simp]
theorem minkowskiProduct_z_pairDualLeft :
    ⟪K.z, minkowskiProduct.toBilinForm.pairDualLeft K.p K.z⟫ₘ = 0 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    minkowskiProduct.toBilinForm.apply_right_pairDualLeft K.p K.z

/-- The momentum is orthogonal to the Minkowski Gram-dual vector of the separation. -/
@[simp]
theorem minkowskiProduct_p_pairDualRight :
    ⟪K.p, minkowskiProduct.toBilinForm.pairDualRight K.p K.z⟫ₘ = 0 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    minkowskiProduct.toBilinForm.apply_left_pairDualRight K.p K.z

/-- The separation pairs to one with its Minkowski Gram-dual vector at nonzero mass. -/
@[simp]
theorem minkowskiProduct_z_pairDualRight (hM : M ≠ 0) :
    ⟪K.z, minkowskiProduct.toBilinForm.pairDualRight K.p K.z⟫ₘ = 1 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    minkowskiProduct.toBilinForm.apply_right_pairDualRight (K.pairGramDet_neg hM).ne

/-- The orthogonal complement of the momentum and separation is anisotropic at nonzero mass,
because the momentum is timelike. -/
theorem isAnisotropicOrthogonalCompl (hM : M ≠ 0) :
    minkowskiProduct.toBilinForm.IsAnisotropicOrthogonalCompl K.p K.z :=
  isAnisotropicOrthogonalCompl_minkowskiProduct_of_self_pos
    (by simpa using sq_pos_of_ne_zero hM) K.z

/-- Covariance of a forward vector matrix element, expressed by its contraction with the
insertion vector. It is required for simultaneous Minkowski isometries of physical kinematics,
including spatial reflections, and for all insertion vectors. -/
def IsLorentzCovariant (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ) : Prop :=
  ∀ (K K' : SpacelikeKinematics d M) (f : Vector d →ₗ[ℝ] Vector d),
    minkowskiProduct.toBilinForm.IsOrthogonal f →
    f K.p = K'.p → f K.z = K'.z → ∀ w, F K' (f w) = F K w

theorem isLorentzCovariant_iff (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ) :
    IsLorentzCovariant F ↔
      ∀ (K K' : SpacelikeKinematics d M) (f : Vector d →ₗ[ℝ] Vector d),
        minkowskiProduct.toBilinForm.IsOrthogonal f →
        f K.p = K'.p → f K.z = K'.z → ∀ w, F K' (f w) = F K w := (Iff.rfl)

variable {F F' : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}

/-- The zero matrix element is Lorentz covariant. -/
theorem isLorentzCovariant_zero : IsLorentzCovariant (0 : SpacelikeKinematics d M →
    Vector d →ₗ[ℝ] ℂ) :=
  fun _ _ _ _ _ _ _ => rfl

/-- The sum of two Lorentz covariant matrix elements is Lorentz covariant. -/
theorem IsLorentzCovariant.add (hF : IsLorentzCovariant F) (hF' : IsLorentzCovariant F') :
    IsLorentzCovariant (F + F') := by
  intro L L' e he hp hz w
  simp only [Pi.add_apply, LinearMap.add_apply, hF L L' e he hp hz w, hF' L L' e he hp hz w]

/-- The negative of a Lorentz covariant matrix element is Lorentz covariant. -/
theorem IsLorentzCovariant.neg (hF : IsLorentzCovariant F) : IsLorentzCovariant (-F) := by
  intro L L' e he hp hz w
  simp only [Pi.neg_apply, LinearMap.neg_apply, hF L L' e he hp hz w]

/-- A complex scalar multiple of a Lorentz covariant matrix element is Lorentz covariant. -/
theorem IsLorentzCovariant.smul (hF : IsLorentzCovariant F) (c : ℂ) :
    IsLorentzCovariant (c • F) := by
  intro L L' e he hp hz w
  simp only [Pi.smul_apply, LinearMap.smul_apply, hF L L' e he hp hz w]

variable [NeZero d]

/-- The pair `(𝓜, 𝓝)` of rest-frame amplitudes of a contracted vector matrix element,
normalized so that the kinematic structures are `2 P · w` and `z · w`.
For a Lorentz covariant matrix element, `IsLorentzCovariant.vectorIoffeTimeAmplitudes_eq`
establishes their independence of the representative kinematics. -/
def vectorIoffeTimeAmplitudes (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) : ℂ × ℂ :=
  let L := ofInvariants hM (0 : Fin d) ν s
  (F L (minkowskiProduct.toBilinForm.pairDualLeft L.p L.z) / 2,
    F L (minkowskiProduct.toBilinForm.pairDualRight L.p L.z))

theorem vectorIoffeTimeAmplitudes_def (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    vectorIoffeTimeAmplitudes F hM ν s =
      let L := ofInvariants hM (0 : Fin d) ν s
      (F L (minkowskiProduct.toBilinForm.pairDualLeft L.p L.z) / 2,
        F L (minkowskiProduct.toBilinForm.pairDualRight L.p L.z)) := (rfl)

/-- The spacelike Ioffe-time distribution at fixed separation square `s`, given by the
primary rest-frame amplitude `𝓜(ν,s)`. Lorentz covariance makes this an invariant amplitude.
For the conventions of Radyushkin (2017) and Orginos et al. (2017), these arguments
correspond to `(-ν, -s)`. -/
def ioffeTimeDistribution (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) : ℂ :=
  (vectorIoffeTimeAmplitudes F hM ν s).1

theorem ioffeTimeDistribution_def (F : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ)
    (hM : 0 < M) (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    ioffeTimeDistribution F hM ν s = (vectorIoffeTimeAmplitudes F hM ν s).1 := (rfl)

/-- A multiplicative relation on the contracted matrix elements with factor depending only
on the invariant separation induces the same relation on their primary rest-frame amplitudes. -/
theorem ioffeTimeDistribution_eq_mul (hM : 0 < M) {Z : ℝ → ℂ}
    (h : ∀ (L : SpacelikeKinematics d M) w, F L w = Z L.separationSq * F' L w)
    (ν : ℝ) (s : Set.Iio (0 : ℝ)) :
    ioffeTimeDistribution F hM ν s = Z s.val * ioffeTimeDistribution F' hM ν s := by
  simp only [ioffeTimeDistribution_def, vectorIoffeTimeAmplitudes_def,
    h, separationSq_ofInvariants, mul_div_assoc]

omit [NeZero d] in
/-- A nonzero separation-dependent multiplicative factor cancels from the ratio of
two contractions at equal invariant separation. -/
theorem div_eq_div_of_mul_of_separationSq_eq
    {bare ren : SpacelikeKinematics d M → Vector d →ₗ[ℝ] ℂ}
    {K K' : SpacelikeKinematics d M} {w w' : Vector d}
    (hs : K.separationSq = K'.separationSq)
    {Z : ℝ → ℂ} (hZ : Z K.separationSq ≠ 0)
    (hν : bare K w = Z K.separationSq * ren K w)
    (h0 : bare K' w' = Z K'.separationSq * ren K' w') :
    bare K w / bare K' w' = ren K w / ren K' w' := by
  rw [hν, h0, ← hs, mul_div_mul_left _ _ hZ]

/-- Evaluating the invariant amplitudes at the invariants of any physical kinematics gives
the two dual contractions of its matrix element. -/
theorem IsLorentzCovariant.vectorIoffeTimeAmplitudes_eq (hF : IsLorentzCovariant F)
    (hM : 0 < M) :
    vectorIoffeTimeAmplitudes F hM K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩ =
      (F K (minkowskiProduct.toBilinForm.pairDualLeft K.p K.z) / 2,
        F K (minkowskiProduct.toBilinForm.pairDualRight K.p K.z)) := by
  let L := ofInvariants hM (0 : Fin d) K.ioffeTime ⟨K.separationSq, K.separationSq_neg⟩
  have hν : K.ioffeTime = L.ioffeTime := by simp [L]
  have hs : K.separationSq = L.separationSq := by simp [L]
  obtain ⟨e, hp, hz⟩ := (K.exists_isometryEquiv_iff hM.ne').2 ⟨hν, hs⟩
  let g := (minkowskiProduct (d := d)).toBilinForm
  let f := e.toLinearEquiv.toLinearMap
  have he : g.IsOrthogonal f := isOrthogonal_minkowskiIsometryEquiv e
  have hp' : f K.p = L.p := by simpa [f] using hp
  have hz' : f K.z = L.z := by simpa [f] using hz
  have hP := hF K L f he hp' hz' (g.pairDualLeft K.p K.z)
  have hZ := hF K L f he hp' hz' (g.pairDualRight K.p K.z)
  rw [g.pairDualLeft_map he, hp', hz'] at hP
  rw [g.pairDualRight_map he, hp', hz'] at hZ
  rw [vectorIoffeTimeAmplitudes_def]
  dsimp only
  rw [hP, hZ]

/-- A Lorentz-covariant vector matrix element decomposes into the two invariant amplitudes,
for every insertion vector and every spacelike separation. -/
theorem IsLorentzCovariant.apply_eq_smul_fst_add_smul_snd_vectorIoffeTimeAmplitudes
    (hF : IsLorentzCovariant F) (hM : 0 < M) (w : Vector d) :
    let A := vectorIoffeTimeAmplitudes F hM K.ioffeTime
      ⟨K.separationSq, K.separationSq_neg⟩
    F K w = (2 * ⟪K.p, w⟫ₘ) • A.1 + ⟪K.z, w⟫ₘ • A.2 := by
  dsimp only
  rw [hF.vectorIoffeTimeAmplitudes_eq K hM]
  have h := (K.isAnisotropicOrthogonalCompl hM.ne').linearMap_apply_eq_smul_add_smul
    (by norm_num) isSymm_toBilinForm_minkowskiProduct (K.pairGramDet_neg hM.ne').ne
    (L := F K) (fun f hf => by
      ext w
      exact hF K K f hf.isOrthogonal hf.fixes_left hf.fixes_right w) w
  rw [h]
  simp only [ContinuousLinearMap.toBilinForm_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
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
  have hν : L.ioffeTime = ν := by simp [L]
  have hs : (⟨L.separationSq, L.separationSq_neg⟩ : Set.Iio (0 : ℝ)) = s :=
    Subtype.ext (by simp [L])
  have hP : F L (minkowskiProduct.toBilinForm.pairDualLeft L.p L.z) = 2 * (A ν s).1 := by
    simpa [hν, hs, hM.ne'] using
      hA L (minkowskiProduct.toBilinForm.pairDualLeft L.p L.z)
  have hZ : F L (minkowskiProduct.toBilinForm.pairDualRight L.p L.z) = (A ν s).2 := by
    simpa [hν, hs, hM.ne'] using
      hA L (minkowskiProduct.toBilinForm.pairDualRight L.p L.z)
  apply Prod.ext
  · have h : (A ν s).1 = F L (minkowskiProduct.toBilinForm.pairDualLeft L.p L.z) / 2 := by
      rw [hP]
      ring
    simpa only [vectorIoffeTimeAmplitudes_def, L] using h
  · simpa only [vectorIoffeTimeAmplitudes_def, L] using hZ.symm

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
    rw [vectorSpinInsertion_smul, quarkBilocal_smul_spin, Complex.real_smul, RingHom.id_apply]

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
  · simp [hz, minkowskiProduct_basis_right]

end QuarkBilocal

end EpsilonEridani.QFT.Lattice.Ioffe

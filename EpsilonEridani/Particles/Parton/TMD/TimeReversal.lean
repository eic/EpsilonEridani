/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.LeadingTwist
public import EpsilonEridani.Particles.Parton.TMD.Decomposition

/-!
# Time reversal and the T-odd classification of the leading-twist quark TMDs

The eight leading-twist quark TMDs of a spin-half hadron (`TMD.LeadingTwistTMD`) are the
coefficients of eight tensor structures (`TMD.LeadingTwistTMD.tensorStructure`) in the three
leading-twist projections `Φ^[γ⁺]`, `Φ^[γ⁺γ⁵]` and `Φ^[iσ^{t+}γ⁵]` of the correlator, in the
parametrization of Mulders and Tangerman proved complete in
`EpsilonEridani.Particles.Parton.TMD.Decomposition` (`TMD.LeadingTwistProjection.parametrization`).

The antiunitary space-time reflection `PT` fixes four-momenta, so it fixes `x`, `kT` and the
transverse direction `t`, reverses the spin vector `S = (S_L, S_T)` of the hadron, which is an
axial four-vector, and reverses the link path, exchanging the future- and the past-pointing staples
(`TMD.LinkPath.reverse`). On the Dirac structure of each projection it acts by a sign
(`TMD.LeadingTwistProjection.spaceTimeReflectionSign`): `+1` for `γ⁺`, `-1` for `γ⁺γ⁵` and
`iσ^{t+}γ⁵`, from `GTMD.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`
(`TMD.LeadingTwistProjection.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`).
A TMD is **T-even** (`TMD.LeadingTwistTMD.IsTEven`) if its tensor structure, multiplied by that sign
and evaluated at the reversed spin, is unchanged, and **T-odd** (`TMD.LeadingTwistTMD.IsTOdd`) if it
changes sign. Inspecting the eight structures, the Sivers function `f₁T^⊥` and the Boer–Mulders
function `h₁^⊥` are T-odd and the other six are T-even (`TMD.LeadingTwistTMD.isTOdd_iff`,
`TMD.LeadingTwistTMD.isTEven_of_ne`, `TMD.LeadingTwistTMD.isTEven_iff_not_isTOdd`); each structure
is thus multiplied by `-1` or `+1` according to the classification
(`TMD.LeadingTwistTMD.spaceTimeReflectionSign_mul_tensorStructure_neg`).

Summed over the TMDs of a projection (`TMD.LeadingTwistProjection.parametrization_eq_sum`), this
gives the identity `TMD.LeadingTwistProjection.spaceTimeReflectionSign_smul_parametrization_neg`:
the reflection sign of a projection times its parametrization at the reversed spin is its
parametrization with the values of the T-odd TMDs negated. A space-time reflection law of the
projections, `Φ^[Γ](x, kT, S; L) = ±Φ^[Γ](x, kT, -S; L.reverse)` with the sign of `Γ`, once
established, can be combined with this identity and with the injectivity of the parametrization
at `M ≠ 0`, `kT ≠ 0` (`TMD.LeadingTwistProjection.parametrization_injective`) to read off that the
T-odd TMDs take opposite values along the two link paths and the T-even ones agree.

The reflection law itself is neither assumed nor proved in this module. For the field-theoretic
correlator it follows from
`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_leadingTwistProjections` in a
reflection-invariant theory, with hermiticity (`TMD.conjTranspose_regularQuarkDiracMatrix`)
removing the complex conjugation, once the reflected hadron state of spin `S` is identified with
the state of spin `-S`.

The statements hold for values in any real vector space `X`, at a fixed momentum fraction `x` and
flavour, which are suppressed.

## Main definitions

* `TMD.LeadingTwistProjection.spaceTimeReflectionSign`: the sign of space-time reflection on the
  Dirac structure of a projection
  (`TMD.LeadingTwistProjection.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`).
* `TMD.LeadingTwistTMD.IsTEven`, `TMD.LeadingTwistTMD.IsTOdd`: the time-reversal classification.

## Main statements

* `TMD.LeadingTwistTMD.isTOdd_iff`: `f₁T^⊥` and `h₁^⊥` are the T-odd TMDs.
* `TMD.LeadingTwistTMD.isTEven_of_ne`, `TMD.LeadingTwistTMD.isTEven_iff_not_isTOdd`: the other
  six are T-even, and only they are.
* `TMD.LeadingTwistTMD.spaceTimeReflectionSign_mul_tensorStructure_neg`: space-time reflection
  multiplies the tensor structure of a TMD by `-1` if it is T-odd and by `+1` otherwise.
* `TMD.LeadingTwistProjection.spaceTimeReflectionSign_smul_parametrization_neg`: the reflection sign
  times the parametrization at the reversed spin is the parametrization with the T-odd values
  negated.

## References

* D. Boer and P. J. Mulders, *Time-reversal odd distribution functions in leptoproduction*,
  Phys. Rev. D 57 (1998) 5780, arXiv:hep-ph/9711485.
* J. C. Collins, *Leading-twist single-transverse-spin asymmetries: Drell–Yan and deep-inelastic
  scattering*, Phys. Lett. B 536 (2002) 43, arXiv:hep-ph/0204004.
* A. Bacchetta, M. Diehl, K. Goeke, A. Metz, P. J. Mulders and M. Schlegel, *Semi-inclusive deep
  inelastic scattering at small transverse momentum*, JHEP 02 (2007) 093, arXiv:hep-ph/0611265.
-/

public section

noncomputable section

open scoped EuclideanSpace RealInnerProductSpace

namespace EpsilonEridani.Particles.Parton.TMD

open GTMD (Transverse)

namespace LeadingTwistProjection

/-- The sign by which space-time reflection acts on the Dirac structure of a leading-twist
projection: `+1` for `γ⁺` and `-1` for `γ⁺γ⁵` and `iσ^{t+}γ⁵`, so that `S Γ* S` is this sign
times `Γ` for `S = γ⁵γ²` (`spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`). -/
def spaceTimeReflectionSign : LeadingTwistProjection → ℝ
  | vector => 1
  | axial => -1
  | tensor => -1

@[simp] theorem spaceTimeReflectionSign_vector : vector.spaceTimeReflectionSign = 1 := (rfl)

@[simp] theorem spaceTimeReflectionSign_axial : axial.spaceTimeReflectionSign = -1 := (rfl)

@[simp] theorem spaceTimeReflectionSign_tensor : tensor.spaceTimeReflectionSign = -1 := (rfl)

/-- The position of a leading-twist projection among the Dirac structures
`GTMD.leadingTwistProjections` (`γ⁺`, `γ⁺γ⁵`, `iσ^{t₁+}γ⁵`, `iσ^{t₂+}γ⁵`), the tensor projection
taken along the first transverse direction `t₁`. -/
def leadingTwistIndex : LeadingTwistProjection → Fin 4
  | vector => 0
  | axial => 1
  | tensor => 2

@[simp] theorem leadingTwistIndex_vector : vector.leadingTwistIndex = 0 := (rfl)

@[simp] theorem leadingTwistIndex_axial : axial.leadingTwistIndex = 1 := (rfl)

@[simp] theorem leadingTwistIndex_tensor : tensor.leadingTwistIndex = 2 := (rfl)

/-- **The reflection sign is the sign of `S Γ* S = ±Γ`.** Conjugating the Dirac structure of a
leading-twist projection by the spin matrix `S` of space-time reflection after complex
conjugation multiplies it by `spaceTimeReflectionSign`
(`GTMD.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`). -/
theorem spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul
    (L : LinearMap.BilinForm.LightConeBasis (Lorentz.Vector.minkowskiProduct (d := 3)).toBilinForm)
    (t₁ t₂ : Lorentz.Vector) (P : LeadingTwistProjection) :
    spaceTimeReflectionSpin *
        chiralConj (GTMD.leadingTwistProjections L t₁ t₂ P.leadingTwistIndex) *
        spaceTimeReflectionSpin =
      (P.spaceTimeReflectionSign : ℂ) •
        GTMD.leadingTwistProjections L t₁ t₂ P.leadingTwistIndex := by
  rw [GTMD.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul]
  cases P <;> simp

end LeadingTwistProjection

namespace LeadingTwistTMD

/-- A TMD is **T-even** if its tensor structure is invariant under space-time reflection: the
reflection sign of its projection times the structure at the reversed spin is the structure. -/
def IsTEven (D : LeadingTwistTMD) : Prop :=
  ∀ M kT SL ST t, D.projection.spaceTimeReflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
    D.tensorStructure M kT SL ST t

/-- A TMD is **T-odd** if its tensor structure changes sign under space-time reflection: the
reflection sign of its projection times the structure at the reversed spin is minus the
structure. -/
def IsTOdd (D : LeadingTwistTMD) : Prop :=
  ∀ M kT SL ST t, D.projection.spaceTimeReflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
    -D.tensorStructure M kT SL ST t

/-- The defining property of a T-even TMD. -/
theorem isTEven_def {D : LeadingTwistTMD} : D.IsTEven ↔ ∀ M kT SL ST t,
    D.projection.spaceTimeReflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
      D.tensorStructure M kT SL ST t := Iff.rfl

/-- The defining property of a T-odd TMD. -/
theorem isTOdd_def {D : LeadingTwistTMD} : D.IsTOdd ↔ ∀ M kT SL ST t,
    D.projection.spaceTimeReflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
      -D.tensorStructure M kT SL ST t := Iff.rfl

/-- Every tensor structure is nonzero somewhere, at unit mass. -/
private theorem exists_tensorStructure_ne_zero (D : LeadingTwistTMD) :
    ∃ kT SL ST t, D.tensorStructure 1 kT SL ST t ≠ 0 := by
  set e₀ : Transverse := EuclideanSpace.single 0 1
  set e₁ : Transverse := EuclideanSpace.single 1 1
  cases D
  · exact ⟨0, 0, 0, 0, by simp⟩
  · exact ⟨0, 1, 0, 0, by simp⟩
  · exact ⟨0, 0, e₀, e₀, by simp [e₀]⟩
  · exact ⟨e₀, 0, e₁, 0, by simp [e₀, e₁]⟩
  · exact ⟨e₀, 0, 0, e₁, by simp [e₀, e₁]⟩
  · exact ⟨e₀, 0, e₀, 0, by simp [e₀]⟩
  · exact ⟨e₀, 1, 0, e₀, by simp [e₀]⟩
  · exact ⟨e₀, 0, e₀, e₀, by norm_num [e₀]⟩

/-- No TMD is both T-even and T-odd. -/
theorem not_isTEven_and_isTOdd (D : LeadingTwistTMD) : ¬(D.IsTEven ∧ D.IsTOdd) := by
  rintro ⟨he, ho⟩
  obtain ⟨kT, SL, ST, t, h⟩ := D.exists_tensorStructure_ne_zero
  have := (he 1 kT SL ST t).symm.trans (ho 1 kT SL ST t)
  exact h (self_eq_neg.1 this)

/-- **The T-even TMDs.** Every TMD other than `f₁T^⊥` and `h₁^⊥`, namely `f₁`, `g₁L`, `h₁`,
`g₁T`, `h₁L^⊥` and `h₁T^⊥`, is T-even. -/
theorem isTEven_of_ne {D : LeadingTwistTMD} (h₁ : D ≠ f1Tperp) (h₂ : D ≠ h1perp) :
    D.IsTEven := by
  intro M kT SL ST t
  cases D <;> simp_all [inner_neg_left, inner_neg_right] <;> ring

/-- **The T-odd TMDs.** The Sivers function `f₁T^⊥` and the Boer–Mulders function `h₁^⊥` are the
T-odd leading-twist TMDs. -/
@[simp]
theorem isTOdd_iff {D : LeadingTwistTMD} : D.IsTOdd ↔ D = f1Tperp ∨ D = h1perp := by
  refine ⟨fun ho => ?_, ?_⟩
  · by_contra hD
    rw [not_or] at hD
    exact D.not_isTEven_and_isTOdd ⟨isTEven_of_ne hD.1 hD.2, ho⟩
  · rintro (rfl | rfl) M kT SL ST t
    · simp only [projection_f1Tperp, LeadingTwistProjection.spaceTimeReflectionSign_vector,
        tensorStructure_f1Tperp, map_neg, one_mul, neg_div, neg_neg]
    · simp

/-- T-oddness is decidable, by `isTOdd_iff`. -/
instance : DecidablePred IsTOdd := fun _ => decidable_of_iff _ isTOdd_iff.symm

/-- The six TMDs other than `f₁T^⊥` and `h₁^⊥` (`isTOdd_iff`, `isTEven_of_ne`) are the T-even
ones: a TMD is T-even exactly when it is not T-odd. -/
@[simp]
theorem isTEven_iff_not_isTOdd {D : LeadingTwistTMD} : D.IsTEven ↔ ¬D.IsTOdd := by
  refine ⟨fun he ho => D.not_isTEven_and_isTOdd ⟨he, ho⟩, fun ho => ?_⟩
  rw [isTOdd_iff, not_or] at ho
  exact isTEven_of_ne ho.1 ho.2

/-- T-evenness is decidable, by `isTEven_iff_not_isTOdd`. -/
instance : DecidablePred IsTEven := fun _ => decidable_of_iff _ isTEven_iff_not_isTOdd.symm

/-- **Space-time reflection of a tensor structure.** The reflection sign of the projection of a
TMD times its tensor structure at the reversed spin `(-S_L, -S_T)` is minus the structure if the
TMD is T-odd and the structure itself otherwise. -/
theorem spaceTimeReflectionSign_mul_tensorStructure_neg (D : LeadingTwistTMD) (M : ℝ)
    (kT : Transverse) (SL : ℝ) (ST t : Transverse) :
    D.projection.spaceTimeReflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
      if D.IsTOdd then -D.tensorStructure M kT SL ST t else D.tensorStructure M kT SL ST t := by
  split_ifs with h
  · exact h M kT SL ST t
  · exact isTEven_iff_not_isTOdd.2 h M kT SL ST t

end LeadingTwistTMD

namespace LeadingTwistProjection

open LeadingTwistTMD

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {M : ℝ} {kT : Transverse}
  {b : LeadingTwistTMD → X}

/-- **Reflection of the parametrization negates the T-odd values.** The reflection sign of a
projection times its parametrization with the TMD values `b` at the reversed spin `(-S_L, -S_T)`
is its parametrization with the values of the T-odd TMDs negated and the T-even ones unchanged.
-/
theorem spaceTimeReflectionSign_smul_parametrization_neg (P : LeadingTwistProjection) (SL : ℝ)
    (ST t : Transverse) :
    P.spaceTimeReflectionSign • P.parametrization M kT b (-SL) (-ST) t =
      P.parametrization M kT (fun D => if D.IsTOdd then -b D else b D) SL ST t := by
  rw [parametrization_eq_sum, parametrization_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [← (Finset.mem_filter.1 hD).2, smul_smul, spaceTimeReflectionSign_mul_tensorStructure_neg]
  split_ifs <;> simp

end LeadingTwistProjection

end EpsilonEridani.Particles.Parton.TMD

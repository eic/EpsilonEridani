/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.TMD.Decomposition
public import EpsilonEridani.Particles.Parton.TMD.LinkPath

/-!
# Time reversal and the sign change of the T-odd quark TMDs

The eight leading-twist quark TMDs of a spin-half hadron (`TMD.LeadingTwistTMD`) are the
coefficients of eight tensor structures in the three leading-twist projections `Φ^[γ⁺]`,
`Φ^[γ⁺γ⁵]` and `Φ^[iσ^{t+}γ⁵]` of the correlator, in the parametrization of Mulders and Tangerman
proved complete in `EpsilonEridani.Particles.Parton.TMD.Decomposition`
(`TMD.LeadingTwistProjection.parametrization`).

The antiunitary space-time reflection `PT` fixes four-momenta, so it fixes `x`, `kT` and the
transverse direction `t`, reverses the spin vector `S = (S_L, S_T)` of the hadron, which is an
axial four-vector, and reverses the link path, exchanging the future- and the past-pointing staples
(`TMD.LinkPath.reverse`). On the Dirac structure of each projection it acts by a sign
(`TMD.LeadingTwistProjection.reflectionSign`): `+1` for `γ⁺`, `-1` for `γ⁺γ⁵` and `iσ^{t+}γ⁵`
(`GTMD.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`). A TMD is **T-even**
(`TMD.LeadingTwistTMD.IsTEven`) if its tensor structure, multiplied by that sign and evaluated at
the reversed spin, is unchanged, and **T-odd** (`TMD.LeadingTwistTMD.IsTOdd`) if it changes sign.
Inspecting the eight structures, the Sivers function `f₁T^⊥` and the Boer–Mulders function `h₁^⊥`
are T-odd and the other six are T-even (`TMD.LeadingTwistTMD.isTOdd_iff`,
`TMD.LeadingTwistTMD.isTEven_iff_not_isTOdd`).

The **sign-change theorem** is stated once, quantified over the T-odd and the T-even TMDs. Its
hypothesis is the space-time reflection law of the projections,
`Φ^[Γ](x, kT, S; L) = ±Φ^[Γ](x, kT, -S; L.reverse)` with the sign of `Γ`. Under it, at every
nonzero `kT`, a T-odd TMD along the path `L` is minus the same TMD along the reversed path, and a
T-even TMD is equal to it (`TMD.LeadingTwistTMD.eq_neg_of_isTOdd`,
`TMD.LeadingTwistTMD.eq_of_isTEven`). For the two staples this is the sign change
`D(x, kT; future) = -D(x, kT; past)` of the T-odd TMDs
(`TMD.sign_change_stapleFuture_staplePast`). Along the straight line, which reversal fixes, a
T-odd TMD vanishes (`TMD.eq_zero_straight_of_isTOdd`): the staple is what allows the T-odd TMDs
to be nonzero.

The reflection law is a hypothesis here. For the field-theoretic correlator it is
`GTMD.regularQuarkCorrelatorMatrix_spaceTimeReflection_leadingTwistProjections` in a
reflection-invariant theory, with hermiticity
(`TMD.conjTranspose_regularQuarkDiracMatrix`) removing the complex conjugation, once the reflected
hadron state of spin `S` is identified with the state of spin `-S`; that identification of the
hadron spin states is not made in this library. The statements hold for values in any real vector
space `X`, at a fixed momentum fraction `x` and flavour, which are suppressed.

## Main definitions

* `TMD.LeadingTwistTMD`: the eight leading-twist quark TMDs, with their projection and tensor
  structure.
* `TMD.LeadingTwistProjection.parametrization`: the projections of the correlator in terms of the
  values of the eight TMDs at `kT`.
* `TMD.LeadingTwistTMD.IsTEven`, `TMD.LeadingTwistTMD.IsTOdd`: the time-reversal classification.

## Main statements

* `TMD.LeadingTwistTMD.isTOdd_iff`: `f₁T^⊥` and `h₁^⊥` are the T-odd TMDs.
* `TMD.LeadingTwistTMD.eq_neg_of_isTOdd`, `TMD.LeadingTwistTMD.eq_of_isTEven`: the sign-change
  theorem at fixed `kT`.
* `TMD.sign_change_stapleFuture_staplePast`: the sign change between the two staples.
* `TMD.eq_zero_straight_of_isTOdd`: the T-odd TMDs vanish along the straight line.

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

local notation "ω" => Orientation.areaForm (EuclideanSpace.orientation (Fin 2))

/-- The three leading-twist projections of the quark correlator, onto the Dirac structures
`γ⁺` (`vector`), `γ⁺γ⁵` (`axial`) and `iσ^{t+}γ⁵` (`tensor`). -/
inductive LeadingTwistProjection
  /-- The projection onto `γ⁺`. -/
  | vector
  /-- The projection onto `γ⁺γ⁵`. -/
  | axial
  /-- The projection onto `iσ^{t+}γ⁵`, for a transverse direction `t`. -/
  | tensor
  deriving DecidableEq

/-- The eight leading-twist quark TMDs of a spin-half hadron, with the names of Mulders and
Tangerman: the unpolarized distribution `f₁`, the helicity `g₁L`, the transversity `h₁`, the
Sivers function `f₁T^⊥`, the Boer–Mulders function `h₁^⊥`, the worm-gear functions `g₁T` and
`h₁L^⊥`, and the pretzelosity `h₁T^⊥`. -/
inductive LeadingTwistTMD
  /-- The unpolarized distribution `f₁`. -/
  | f1
  /-- The helicity distribution `g₁L`. -/
  | g1L
  /-- The transversity `h₁`. -/
  | h1
  /-- The Sivers function `f₁T^⊥`. -/
  | f1Tperp
  /-- The Boer–Mulders function `h₁^⊥`. -/
  | h1perp
  /-- The worm-gear function `g₁T`. -/
  | g1T
  /-- The worm-gear function `h₁L^⊥`. -/
  | h1Lperp
  /-- The pretzelosity `h₁T^⊥`. -/
  | h1Tperp
  deriving DecidableEq

namespace LeadingTwistProjection

/-- The sign by which space-time reflection acts on the Dirac structure of a leading-twist
projection, `S Γ* S = ±Γ` for `S = γ⁵γ²`
(`GTMD.spaceTimeReflectionSpin_mul_chiralConj_leadingTwistProjections_mul`): `+1` for `γ⁺` and
`-1` for `γ⁺γ⁵` and `iσ^{t+}γ⁵`. -/
def reflectionSign : LeadingTwistProjection → ℝ
  | vector => 1
  | axial => -1
  | tensor => -1

@[simp] theorem reflectionSign_vector : vector.reflectionSign = 1 := (rfl)

@[simp] theorem reflectionSign_axial : axial.reflectionSign = -1 := (rfl)

@[simp] theorem reflectionSign_tensor : tensor.reflectionSign = -1 := (rfl)

end LeadingTwistProjection

namespace LeadingTwistTMD

/-- The leading-twist projection in which a TMD appears: `f₁` and `f₁T^⊥` in `Φ^[γ⁺]`, `g₁L` and
`g₁T` in `Φ^[γ⁺γ⁵]`, and the four `h`-functions in `Φ^[iσ^{t+}γ⁵]`. -/
def projection : LeadingTwistTMD → LeadingTwistProjection
  | f1 | f1Tperp => .vector
  | g1L | g1T => .axial
  | h1 | h1perp | h1Lperp | h1Tperp => .tensor

/-- The tensor structure multiplying a TMD in its projection, for target mass `M`, transverse
parton momentum `kT`, hadron spin `(S_L, S_T)` and, for the tensor projection, transverse
direction `t`; in the transverse Euclidean components of Bacchetta et al.:
`1`, `-ε_T^{ij} kT^i S_T^j / M` for `f₁`, `f₁T^⊥`; `S_L`, `kT · S_T / M` for `g₁L`, `g₁T`; and
`ε_T^{ij} kT^i t^j / M`, `-S_T · t`, `-S_L (kT · t) / M`,
`-((kT · t)(kT · S_T) - ½ kT² S_T · t) / M²` for `h₁^⊥`, `h₁`, `h₁L^⊥`, `h₁T^⊥`. The tensor
structures carry the sign of `Φ^[iσ^{t+}γ⁵] = -t^j Φ^[iσ^{j+}γ⁵]`, as in
`TMD.spinHalf_tensor_covariant_iff`. -/
def tensorStructure (M : ℝ) (kT : Transverse) (SL : ℝ) (ST t : Transverse) :
    LeadingTwistTMD → ℝ
  | f1 => 1
  | f1Tperp => -(ω kT ST / M)
  | g1L => SL
  | g1T => ⟪kT, ST⟫ / M
  | h1perp => ω kT t / M
  | h1 => -⟪ST, t⟫
  | h1Lperp => -(SL * ⟪kT, t⟫ / M)
  | h1Tperp => -((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2)

/-- A TMD is **T-even** if its tensor structure is invariant under space-time reflection: the
reflection sign of its projection times the structure at the reversed spin is the structure. -/
def IsTEven (D : LeadingTwistTMD) : Prop :=
  ∀ M kT SL ST t, D.projection.reflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
    D.tensorStructure M kT SL ST t

/-- A TMD is **T-odd** if its tensor structure changes sign under space-time reflection: the
reflection sign of its projection times the structure at the reversed spin is minus the
structure. -/
def IsTOdd (D : LeadingTwistTMD) : Prop :=
  ∀ M kT SL ST t, D.projection.reflectionSign * D.tensorStructure M kT (-SL) (-ST) t =
    -D.tensorStructure M kT SL ST t

/-- Every tensor structure is nonzero somewhere, at unit mass. -/
private theorem exists_tensorStructure_ne_zero (D : LeadingTwistTMD) :
    ∃ kT SL ST t, D.tensorStructure 1 kT SL ST t ≠ 0 := by
  set e₀ : Transverse := EuclideanSpace.single 0 1
  set e₁ : Transverse := EuclideanSpace.single 1 1
  cases D
  · exact ⟨0, 0, 0, 0, by simp [tensorStructure]⟩
  · exact ⟨0, 1, 0, 0, by simp [tensorStructure]⟩
  · exact ⟨0, 0, e₀, e₀, by simp [tensorStructure, e₀]⟩
  · exact ⟨e₀, 0, e₁, 0, by simp [tensorStructure, e₀, e₁]⟩
  · exact ⟨e₀, 0, 0, e₁, by simp [tensorStructure, e₀, e₁]⟩
  · exact ⟨e₀, 0, e₀, 0, by simp [tensorStructure, e₀]⟩
  · exact ⟨e₀, 1, 0, e₀, by simp [tensorStructure, e₀]⟩
  · exact ⟨e₀, 0, e₀, e₀, by norm_num [tensorStructure, e₀]⟩

/-- No TMD is both T-even and T-odd. -/
theorem not_isTEven_and_isTOdd (D : LeadingTwistTMD) : ¬(D.IsTEven ∧ D.IsTOdd) := by
  rintro ⟨he, ho⟩
  obtain ⟨kT, SL, ST, t, h⟩ := D.exists_tensorStructure_ne_zero
  have := (he 1 kT SL ST t).symm.trans (ho 1 kT SL ST t)
  exact h (self_eq_neg.1 this)

/-- **The T-odd TMDs.** The Sivers function `f₁T^⊥` and the Boer–Mulders function `h₁^⊥` are the
T-odd leading-twist TMDs. -/
theorem isTOdd_iff {D : LeadingTwistTMD} : D.IsTOdd ↔ D = f1Tperp ∨ D = h1perp := by
  constructor
  · intro ho
    by_contra hD
    refine D.not_isTEven_and_isTOdd ⟨fun M kT SL ST t => ?_, ho⟩
    cases D <;> simp_all [tensorStructure, projection, inner_neg_left, inner_neg_right] <;> ring
  · rintro (rfl | rfl) M kT SL ST t
    · simp only [projection, LeadingTwistProjection.reflectionSign_vector, tensorStructure,
        map_neg, one_mul, neg_div, neg_neg]
    · simp [tensorStructure, projection]

/-- **The T-even TMDs.** The six TMDs other than `f₁T^⊥` and `h₁^⊥` (`isTOdd_iff`), namely `f₁`,
`g₁L`, `h₁`, `g₁T`, `h₁L^⊥` and `h₁T^⊥`, are T-even, and only they are. -/
theorem isTEven_iff_not_isTOdd {D : LeadingTwistTMD} : D.IsTEven ↔ ¬D.IsTOdd := by
  refine ⟨fun he ho => D.not_isTEven_and_isTOdd ⟨he, ho⟩, fun ho M kT SL ST t => ?_⟩
  rw [isTOdd_iff, not_or] at ho
  cases D <;> simp_all [tensorStructure, projection, inner_neg_left, inner_neg_right] <;> ring

end LeadingTwistTMD

namespace LeadingTwistProjection

open LeadingTwistTMD

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The leading-twist projection of the correlator, for target mass `M`, at transverse parton
momentum `kT` and hadron spin `(S_L, S_T)`, when the eight TMDs take the values `a` at `kT`: the
sum of `D.tensorStructure M kT SL ST t • a D` over the TMDs `D` of the projection. This is the
parametrization of `TMD.spinHalf_vector_covariant_iff`, `TMD.spinHalf_axial_covariant_iff` and
`TMD.spinHalf_tensor_covariant_iff`. The transverse direction `t` enters only the tensor
projection. -/
def parametrization (P : LeadingTwistProjection) (M : ℝ) (kT : Transverse)
    (a : LeadingTwistTMD → X) (SL : ℝ) (ST t : Transverse) : X :=
  match P with
  | vector => f1.tensorStructure M kT SL ST t • a f1 +
      f1Tperp.tensorStructure M kT SL ST t • a f1Tperp
  | axial => g1L.tensorStructure M kT SL ST t • a g1L +
      g1T.tensorStructure M kT SL ST t • a g1T
  | tensor => h1perp.tensorStructure M kT SL ST t • a h1perp +
      h1.tensorStructure M kT SL ST t • a h1 +
      h1Lperp.tensorStructure M kT SL ST t • a h1Lperp +
      h1Tperp.tensorStructure M kT SL ST t • a h1Tperp

/-- The vector projection is `f₁ - (ε_T^{ij} kT^i S_T^j / M) f₁T^⊥`. -/
@[simp]
theorem parametrization_vector (M : ℝ) (kT : Transverse) (a : LeadingTwistTMD → X) (SL : ℝ)
    (ST t : Transverse) :
    vector.parametrization M kT a SL ST t = a f1 - (ω kT ST / M) • a f1Tperp := by
  simp [parametrization, tensorStructure, neg_smul, sub_eq_add_neg]

/-- The axial projection is `S_L g₁L + (kT · S_T / M) g₁T`. -/
@[simp]
theorem parametrization_axial (M : ℝ) (kT : Transverse) (a : LeadingTwistTMD → X) (SL : ℝ)
    (ST t : Transverse) :
    axial.parametrization M kT a SL ST t = SL • a g1L + (⟪kT, ST⟫ / M) • a g1T := (rfl)

/-- The tensor projection is `(ε_T^{ij} kT^i t^j / M) h₁^⊥ - (S_T · t h₁ + S_L (kT · t / M) h₁L^⊥ +
((kT · t)(kT · S_T) - ½ kT² S_T · t) / M² h₁T^⊥)`. -/
@[simp]
theorem parametrization_tensor (M : ℝ) (kT : Transverse) (a : LeadingTwistTMD → X) (SL : ℝ)
    (ST t : Transverse) :
    tensor.parametrization M kT a SL ST t = (ω kT t / M) • a h1perp -
      (⟪ST, t⟫ • a h1 + (SL * ⟪kT, t⟫ / M) • a h1Lperp +
        ((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2) • a h1Tperp) := by
  simp only [parametrization, tensorStructure]
  module

/-- At nonzero `kT`, the values of the eight TMDs are determined by the three projections
(`TMD.spinHalf_vector_tmds_eq`, `TMD.spinHalf_axial_tmds_eq`, `TMD.spinHalf_tensor_tmds_eq`). -/
theorem parametrization_injective {M : ℝ} (hM : M ≠ 0) {kT : Transverse} (hkT : kT ≠ 0) :
    Function.Injective fun (a : LeadingTwistTMD → X) P SL ST t =>
      parametrization P M kT a SL ST t := by
  intro a b h
  have h' P SL ST t := congrFun (congrFun (congrFun (congrFun h P) SL) ST) t
  simp only at h'
  obtain ⟨h₁, h₂⟩ := spinHalf_vector_tmds_eq hM hkT fun ST => by
    simpa only [parametrization_vector] using h' vector 0 ST 0
  obtain ⟨h₃, h₄⟩ := spinHalf_axial_tmds_eq hM hkT fun SL ST => by
    simpa only [parametrization_axial] using h' axial SL ST 0
  obtain ⟨h₅, h₆, h₇, h₈⟩ := spinHalf_tensor_tmds_eq hM hkT fun SL ST t => by
    simpa only [parametrization_tensor] using h' tensor SL ST t
  funext D
  cases D <;> assumption

end LeadingTwistProjection

namespace LeadingTwistTMD

open LeadingTwistProjection

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {M : ℝ} {kT : Transverse}
  {a b : LeadingTwistTMD → X}

/-- Under space-time reflection, the projection with TMD values `b` at the reversed spin, times
the reflection sign, is the projection with the T-odd values of `b` negated. -/
private theorem reflectionSign_smul_parametrization_neg (P : LeadingTwistProjection) (SL : ℝ)
    (ST t : Transverse) :
    P.reflectionSign • P.parametrization M kT b (-SL) (-ST) t =
      P.parametrization M kT (fun D => if D = f1Tperp ∨ D = h1perp then -b D else b D) SL ST t := by
  cases P <;>
    simp [parametrization, tensorStructure, inner_neg_left, inner_neg_right, smul_add] <;>
    module

/-- The space-time reflection law of the projections at `kT`: the projections with TMD values `a`
are those with values `b` at the reversed spin, times the reflection sign of the projection. -/
private theorem eq_ite_of_reflection (hM : M ≠ 0) (hkT : kT ≠ 0)
    (h : ∀ (P : LeadingTwistProjection) SL ST t, P.parametrization M kT a SL ST t =
      P.reflectionSign • P.parametrization M kT b (-SL) (-ST) t) :
    a = fun D => if D = f1Tperp ∨ D = h1perp then -b D else b D :=
  parametrization_injective hM hkT <| funext₂ fun P SL => funext₂ fun ST t => by
    simp only [h, reflectionSign_smul_parametrization_neg]

/-- **The sign change of the T-odd TMDs.** If the projections with TMD values `a` at a nonzero
`kT` are those with values `b` at the reversed spin, times the reflection sign of each projection,
then each T-odd TMD takes opposite values in `a` and `b`. With `a` and `b` the values along a link
path and along the reversed path, this is the sign change of the T-odd TMDs under reversal of the
link path. -/
theorem eq_neg_of_isTOdd (hM : M ≠ 0) (hkT : kT ≠ 0)
    (h : ∀ (P : LeadingTwistProjection) SL ST t, P.parametrization M kT a SL ST t =
      P.reflectionSign • P.parametrization M kT b (-SL) (-ST) t)
    {D : LeadingTwistTMD} (hD : D.IsTOdd) : a D = -b D := by
  simp [eq_ite_of_reflection hM hkT h, isTOdd_iff.1 hD]

/-- **The T-even TMDs are unchanged.** If the projections with TMD values `a` at a nonzero `kT`
are those with values `b` at the reversed spin, times the reflection sign of each projection, then
each T-even TMD takes the same value in `a` and `b`. -/
theorem eq_of_isTEven (hM : M ≠ 0) (hkT : kT ≠ 0)
    (h : ∀ (P : LeadingTwistProjection) SL ST t, P.parametrization M kT a SL ST t =
      P.reflectionSign • P.parametrization M kT b (-SL) (-ST) t)
    {D : LeadingTwistTMD} (hD : D.IsTEven) : a D = b D := by
  simp [eq_ite_of_reflection hM hkT h, ← isTOdd_iff, isTEven_iff_not_isTOdd.1 hD]

/-- **T-odd TMDs vanish for a reflection-invariant correlator.** If the projections with TMD values
`a` at a nonzero `kT` are themselves at the reversed spin, times the reflection sign of each
projection, as for a link path fixed by reversal, then every T-odd TMD vanishes there. -/
theorem eq_zero_of_isTOdd (hM : M ≠ 0) (hkT : kT ≠ 0)
    (h : ∀ (P : LeadingTwistProjection) SL ST t, P.parametrization M kT a SL ST t =
      P.reflectionSign • P.parametrization M kT a (-SL) (-ST) t)
    {D : LeadingTwistTMD} (hD : D.IsTOdd) : a D = 0 := by
  linear_combination (norm := module) (2⁻¹ : ℝ) • eq_neg_of_isTOdd hM hkT h hD

end LeadingTwistTMD

open LeadingTwistTMD LeadingTwistProjection

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {M : ℝ}

/-- **The sign-change theorem.** Let `F L D r` be the value of the TMD `D` along the link path
`L` at `kT² = r`, and suppose that the projections along the future-pointing staple are those
along the past-pointing staple at the reversed spin, times the reflection sign of each projection.
Then at every nonzero `kT`, each T-odd TMD (the Sivers and Boer–Mulders functions) along the
future staple is minus the same TMD along the past staple, and each T-even TMD is the same along
both. -/
theorem sign_change_stapleFuture_staplePast (hM : M ≠ 0) (F : LinkPath → LeadingTwistTMD → ℝ → X)
    (h : ∀ kT (P : LeadingTwistProjection) SL ST t,
      P.parametrization M kT (fun D => F .stapleFuture D (‖kT‖ ^ 2)) SL ST t =
        P.reflectionSign •
          P.parametrization M kT (fun D => F .staplePast D (‖kT‖ ^ 2)) (-SL) (-ST) t) :
    (∀ D : LeadingTwistTMD, D.IsTOdd → ∀ kT : Transverse, kT ≠ 0 →
      F .stapleFuture D (‖kT‖ ^ 2) = -F .staplePast D (‖kT‖ ^ 2)) ∧
    ∀ D : LeadingTwistTMD, D.IsTEven → ∀ kT : Transverse, kT ≠ 0 →
      F .stapleFuture D (‖kT‖ ^ 2) = F .staplePast D (‖kT‖ ^ 2) :=
  ⟨fun _ hD kT hkT => eq_neg_of_isTOdd hM hkT (h kT) hD,
    fun _ hD kT hkT => eq_of_isTEven hM hkT (h kT) hD⟩

/-- **The T-odd TMDs vanish along the straight link.** Let `F L D r` be the value of the TMD `D`
along the link path `L` at `kT² = r`. If the projections along the straight line, which reversal
fixes (`TMD.LinkPath.reverse_straight`), obey the space-time reflection law, then every T-odd TMD
along the straight line vanishes at every nonzero `kT`. -/
theorem eq_zero_straight_of_isTOdd (hM : M ≠ 0) (F : LinkPath → LeadingTwistTMD → ℝ → X)
    (h : ∀ kT (P : LeadingTwistProjection) SL ST t,
      P.parametrization M kT (fun D => F .straight D (‖kT‖ ^ 2)) SL ST t =
        P.reflectionSign •
          P.parametrization M kT (fun D => F .straight D (‖kT‖ ^ 2)) (-SL) (-ST) t)
    {D : LeadingTwistTMD} (hD : D.IsTOdd) {kT : Transverse} (hkT : kT ≠ 0) :
    F .straight D (‖kT‖ ^ 2) = 0 :=
  eq_zero_of_isTOdd hM hkT (h kT) hD

end EpsilonEridani.Particles.Parton.TMD

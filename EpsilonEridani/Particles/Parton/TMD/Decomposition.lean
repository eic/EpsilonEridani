/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.TwoDimExtensions
public import EpsilonEridani.Mathematics.InnerProductSpace.Orientation
public import EpsilonEridani.Particles.Parton.GTMD.Transverse
import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.Gram.RigidityExtensions
import EpsilonEridani.Mathematics.Analysis.InnerProductSpace.SpecialOrthogonal
import EpsilonEridani.Mathematics.LinearAlgebra.AffineSpace.AffineMapExtensions

/-!
# The leading-twist decomposition of the quark TMD correlator

At fixed momentum fraction `x`, link path and scale, the forward quark correlator of a hadron has
three leading-twist projections, onto the Dirac structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵`
(`EpsilonEridani.Particles.Parton.GTMD.leadingTwistProjections`): the vector, axial and tensor
projections, the last linear in the transverse direction `t`. They are functions of the
transverse parton momentum `kT`. For a spin-half hadron they also depend on the hadron spin
vector `S = (S_L, S_T)`, its longitudinal component and its transverse part, and since the
hadron enters through the spin-density matrix `½ (1 + S · σ)` they are affine in `S`.

Transverse rotations and light-front parity, the reflections of the transverse plane, act on
`kT`, `S_T` and `t` as vectors and on the spin as an axial vector: an isometry `R` of the
transverse plane sends `(S_L, S_T)` to `(det R · S_L, det R • R S_T)`. In a theory invariant under
them the vector projection is invariant, the axial projection is a pseudoscalar (it picks up
`det R`) and the tensor projection is a pseudovector. These laws are the hypotheses of this
module; for the field-theoretic correlator they are what transverse covariance and light-front
parity give in an invariant background, once the spin representatives are fixed, which is not
done here.

The laws are equivalent to the parametrization of Mulders and Tangerman by eight functions of
`kT²`, in the transverse Euclidean components of Bacchetta et al. with target mass `M`:

* `Φ^[γ⁺] = f₁ - (ε_T^{ij} kT^i S_T^j / M) f₁T^⊥`,
* `Φ^[γ⁺γ⁵] = S_L g₁L + (kT · S_T / M) g₁T`,
* `Φ^[iσ^{j+}γ⁵] = S_T^j h₁ + S_L (kT^j / M) h₁L^⊥ + ((kT^j kT^i - ½ kT² δ^{ji}) S_T^i / M²) h₁T^⊥
  + (ε_T^{ji} kT^i / M) h₁^⊥`

(`spinHalf_vector_covariant_iff`, `spinHalf_axial_covariant_iff`,
`spinHalf_tensor_covariant_iff`). The eight values at a nonzero `kT` are determined by the
projections (`spinHalf_vector_tmds_eq`, `spinHalf_axial_tmds_eq`, `spinHalf_tensor_tmds_eq`),
so at each nonzero `kT` the eight structures are a basis of the projections obeying the laws.
Hermiticity of the correlator
(`EpsilonEridani.Particles.Parton.TMD.conjTranspose_regularQuarkDiracMatrix`) makes the
projections real; the statements hold for values in any real vector space `X`, so they apply to
the real projections and equally to complex ones. As in Bacchetta et al., the transversity `h₁`
is the coefficient of `S_T^j` once the trace of the `h₁T^⊥` structure is removed, that is
`h₁ = h₁T + (kT² / 2M²) h₁T^⊥` in terms of the coefficient `h₁T` of `S_T^j` alone.

The antisymmetric tensor is the area form of the standard orientation of `GTMD.Transverse`,
`ε_T^{ij} u^i v^j = u₀ v₁ - u₁ v₀` (`EuclideanSpace.areaForm_orientation_apply`), that is
`ε_T^{12} = 1`. As in `EpsilonEridani.Particles.Parton.GTMD.SpinZero`, the tensor projection is
contracted with `t` through Clifford multiplication, `Φ^[iσ^{t+}γ⁵] = -tʲ Φ^[iσ^{j+}γ⁵]`, so it is
minus the contraction of the last line with `t`; in particular the Boer–Mulders term becomes
`(ε_T^{ij} kT^i t^j / M) h₁^⊥`.

For a spin-zero hadron the projections do not depend on a spin vector, and only `f₁` and `h₁^⊥`
survive: the axial projection vanishes (`exists_spinZero_leadingTwist_tmds`). Neither rotations
nor parity exclude the Sivers function `f₁T^⊥` or the Boer–Mulders function `h₁^⊥`.

## Main definitions

* `LeadingTwistProjection`, `LeadingTwistTMD`: the three leading-twist projections and the eight
  leading-twist TMDs, with the projection (`LeadingTwistTMD.projection`) and tensor structure
  (`LeadingTwistTMD.tensorStructure`) of each TMD.
* `LeadingTwistProjection.parametrization`: the projections in terms of the values of the eight
  TMDs at `kT`.

## Main statements

* `spinHalf_vector_covariant_iff`, `spinHalf_axial_covariant_iff`,
  `spinHalf_tensor_covariant_iff`: the three projections of a spin-half hadron obey the
  transformation laws exactly when they are given by the eight leading-twist TMDs.
* `spinHalf_vector_tmds_eq`, `spinHalf_axial_tmds_eq`, `spinHalf_tensor_tmds_eq`: at nonzero
  `kT` the eight values are determined by the projections.
* `exists_spinZero_leadingTwist_tmds`: for a spin-zero hadron only `f₁` and `h₁^⊥` survive.
* `LeadingTwistProjection.parametrization_injective`: at nonzero `kT` the three projections
  determine the values of the eight TMDs.

## References

* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for polarized
  deep-inelastic leptoproduction*, Nucl. Phys. B 461 (1996) 197, arXiv:hep-ph/9510301.
* D. Boer and P. J. Mulders, *Time-reversal odd distribution functions in leptoproduction*,
  Phys. Rev. D 57 (1998) 5780, arXiv:hep-ph/9711485.
* A. Bacchetta, M. Diehl, K. Goeke, A. Metz, P. J. Mulders and M. Schlegel, *Semi-inclusive deep
  inelastic scattering at small transverse momentum*, JHEP 02 (2007) 093, arXiv:hep-ph/0611265.
-/

public section

open scoped EuclideanSpace RealInnerProductSpace

namespace EpsilonEridani.Particles.Parton.TMD

open GTMD (Transverse)

local notation "ω" => Orientation.areaForm (EuclideanSpace.orientation (Fin 2))

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A transformation law of an affine function of the spin vector, under a sign `d` acting on the
spin, read off at zero spin, on the longitudinal slope and on the transverse linear part. The spin
part of each slope picks up the sign `d` once. -/
private theorem affine_law_parts {Y Y' Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Y']
    [Module ℝ Y'] [AddCommGroup Z] [Module ℝ Z] (f : ℝ × Transverse →ᵃ[ℝ] Y)
    (g : ℝ × Transverse →ᵃ[ℝ] Y') (φ : Y →ₗ[ℝ] Z) (ψ : Y' →ₗ[ℝ] Z) {d : ℝ} (hd : d * d = 1)
    (R : Transverse →ₗ[ℝ] Transverse) (h : ∀ SL ST, φ (f (d * SL, d • R ST)) = ψ (g (SL, ST))) :
    φ (f 0) = ψ (g 0) ∧ φ (f.linear (1, 0)) = d • ψ (g.linear (1, 0)) ∧
      ∀ s, φ (f.linear (0, R s)) = d • ψ (g.linear (0, s)) := by
  have h0 : φ (f 0) = ψ (g 0) := by
    simpa only [mul_zero, map_zero, smul_zero, Prod.mk_zero_zero] using h 0 0
  -- The linear parts are the increments from zero spin.
  have hf S : f.linear S = f S - f 0 := by simp [congrFun f.decomp' S]
  have hg S : g.linear S = g S - g 0 := by simp [congrFun g.decomp' S]
  refine ⟨h0, ?_, fun s => ?_⟩
  · have h1 : φ (f (1, 0)) = ψ (g (d • (1, 0))) := by simpa [hd] using h d 0
    rw [← map_smul, ← map_smul, hf, hg, map_sub, map_sub, ← h0, h1]
  · have h1 : φ (f (0, R s)) = ψ (g (d • (0, s))) := by simpa [smul_smul, hd] using h 0 (d • s)
    rw [← map_smul, ← map_smul, hf, hg, map_sub, map_sub, ← h0, h1]

/-- **The vector projection of a spin-half hadron.** An affine function of the spin vector
`(S_L, S_T)`, depending on the transverse parton momentum `kT`, is invariant under the transverse
isometries `R` acting by `kT ↦ R kT`, `(S_L, S_T) ↦ (det R · S_L, det R • R S_T)` if and only if
it is `f₁ - (ε_T^{ij} kT^i S_T^j / M) f₁T^⊥` with `f₁` (`f1`) and the Sivers function `f₁T^⊥`
(`f1Tperp`) functions of `kT²`. -/
theorem spinHalf_vector_covariant_iff {M : ℝ} (hM : M ≠ 0)
    (vector : Transverse → ℝ × Transverse →ᵃ[ℝ] X) :
    (∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT SL ST,
      vector (R kT) (LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) * SL,
        LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • R ST) =
        vector kT (SL, ST)) ↔
    ∃ f1 f1Tperp : ℝ → X, ∀ kT SL ST,
      vector kT (SL, ST) = f1 (‖kT‖ ^ 2) - (ω kT ST / M) • f1Tperp (‖kT‖ ^ 2) := by
  set o := EuclideanSpace.orientation (Fin 2)
  constructor
  · intro hv
    have hp R kT := affine_law_parts (vector (R kT)) (vector kT) LinearMap.id LinearMap.id
      R.det_mul_self_eq_one R.toLinearEquiv.toLinearMap (hv R kT)
    simp only [LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv] at hp
    -- The unpolarised part is invariant, a function of `‖kT‖²`.
    obtain ⟨f1, hU⟩ := TauCeti.exists_forall_eq_apply_norm_sq (f := fun kT => vector kT 0)
      fun R kT => (hp R kT).1
    -- The longitudinal slope is a pseudoscalar function of `kT` alone, hence zero.
    have hL := TauCeti.pseudoscalar_eq_zero finrank_euclideanSpace_fin.ge
      (f := fun kT => (vector kT).linear (1, 0)) fun R kT => (hp R kT).2.1
    -- The transverse part is pseudovector-valued, `ω (kT, ·)` times a function of `‖kT‖²`.
    obtain ⟨a, ha⟩ := o.exists_forall_apply_eq_areaForm_smul
      (T := fun kT => (vector kT).linear ∘ₗ LinearMap.inr ℝ ℝ Transverse) fun R kT s =>
        (hp R kT).2.2 s
    refine ⟨f1, fun r => -(M • a r), fun kT SL ST => ?_⟩
    have hT := ha kT ST
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply] at hT
    rw [AffineMap.apply_prodMk_eq_apply_zero_add_smul_add, hU kT, hL kT, hT]
    match_scalars <;> field_simp
  · rintro ⟨f1, f1Tperp, h⟩ R kT SL ST
    simp only [h, LinearIsometryEquiv.norm_map, map_smul, smul_eq_mul,
      o.areaForm_comp_linearIsometryEquiv_eq_det_mul, ← mul_assoc,
      LinearIsometryEquiv.det_mul_self_eq_one, one_mul]

/-- **The axial projection of a spin-half hadron.** An affine function of the spin vector
`(S_L, S_T)`, depending on the transverse parton momentum `kT`, is a pseudoscalar under the
transverse isometries `R`, acting by `kT ↦ R kT`, `(S_L, S_T) ↦ (det R · S_L, det R • R S_T)`, if
and only if it is `S_L g₁L + (kT · S_T / M) g₁T` with the helicity distribution `g₁L` (`g1L`) and
the worm-gear function `g₁T` (`g1T`) functions of `kT²`. -/
theorem spinHalf_axial_covariant_iff {M : ℝ} (hM : M ≠ 0)
    (axial : Transverse → ℝ × Transverse →ᵃ[ℝ] X) :
    (∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT SL ST,
      axial (R kT) (LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) * SL,
        LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • R ST) =
        LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • axial kT (SL, ST)) ↔
    ∃ g1L g1T : ℝ → X, ∀ kT SL ST,
      axial kT (SL, ST) = SL • g1L (‖kT‖ ^ 2) + (⟪kT, ST⟫ / M) • g1T (‖kT‖ ^ 2) := by
  set o := EuclideanSpace.orientation (Fin 2)
  constructor
  · intro ha
    have hp R kT := affine_law_parts (axial (R kT)) (axial kT) LinearMap.id
      (LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • LinearMap.id)
      R.det_mul_self_eq_one R.toLinearEquiv.toLinearMap (ha R kT)
    simp only [LinearMap.id_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, smul_smul, LinearIsometryEquiv.det_mul_self_eq_one,
      one_smul] at hp
    -- The unpolarised part is a pseudoscalar function of `kT` alone, hence zero.
    have hU := TauCeti.pseudoscalar_eq_zero finrank_euclideanSpace_fin.ge
      (f := fun kT => axial kT 0) fun R kT => (hp R kT).1
    -- The longitudinal slope is invariant, a function of `‖kT‖²`.
    obtain ⟨g1L, hL⟩ := TauCeti.exists_forall_eq_apply_norm_sq
      (f := fun kT => (axial kT).linear (1, 0)) fun R kT => (hp R kT).2.1
    -- The transverse part is an invariant family of linear forms, `⟪kT, ·⟫` times a function.
    obtain ⟨b, hb⟩ := TauCeti.exists_forall_apply_eq_inner_smul
      (T := fun kT => (axial kT).linear ∘ₗ LinearMap.inr ℝ ℝ Transverse) fun R kT s =>
        (hp R kT).2.2 s
    refine ⟨g1L, fun r => M • b r, fun kT SL ST => ?_⟩
    have hT := hb kT ST
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply] at hT
    rw [AffineMap.apply_prodMk_eq_apply_zero_add_smul_add, hU kT, hL kT, hT]
    match_scalars <;> field_simp
  · rintro ⟨g1L, g1T, h⟩ R kT SL ST
    simp only [h, LinearIsometryEquiv.norm_map, smul_add, smul_smul, real_inner_smul_right,
      LinearIsometryEquiv.inner_map_map, mul_div_assoc']

/-- **The tensor projection of a spin-half hadron.** An affine function of the spin vector
`(S_L, S_T)` with values in linear functionals of a transverse direction `t`, depending on the
transverse parton momentum `kT`, is a pseudovector under the transverse isometries `R`, acting by
`kT ↦ R kT`, `t ↦ R t`, `(S_L, S_T) ↦ (det R · S_L, det R • R S_T)`, if and only if it is
`(ε_T^{ij} kT^i t^j / M) h₁^⊥ - (S_T · t h₁ + S_L (kT · t / M) h₁L^⊥ +
((kT · t)(kT · S_T) - ½ kT² S_T · t) / M² h₁T^⊥)` with the transversity `h₁` (`h1`), the
worm-gear function `h₁L^⊥` (`h1Lperp`), the pretzelosity `h₁T^⊥` (`h1Tperp`) and the
Boer–Mulders function `h₁^⊥` (`h1perp`) functions of `kT²`. The value at `t` is the projection
`Φ^[iσ^{t+}γ⁵] = -t^j Φ^[iσ^{j+}γ⁵]`, hence the overall sign (see the module docstring). -/
theorem spinHalf_tensor_covariant_iff {M : ℝ} (hM : M ≠ 0)
    (tensor : Transverse → ℝ × Transverse →ᵃ[ℝ] (Transverse →ₗ[ℝ] X)) :
    (∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT SL ST t,
      tensor (R kT) (LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) * SL,
        LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • R ST) (R t) =
        LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • tensor kT (SL, ST) t) ↔
    ∃ h1 h1Lperp h1Tperp h1perp : ℝ → X, ∀ kT SL ST t,
      tensor kT (SL, ST) t = (ω kT t / M) • h1perp (‖kT‖ ^ 2) -
        (⟪ST, t⟫ • h1 (‖kT‖ ^ 2) + (SL * ⟪kT, t⟫ / M) • h1Lperp (‖kT‖ ^ 2) +
          ((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2) • h1Tperp (‖kT‖ ^ 2)) := by
  set o := EuclideanSpace.orientation (Fin 2)
  constructor
  · intro hτ
    have hp R kT t := affine_law_parts (tensor (R kT)) (tensor kT) (LinearMap.applyₗ (R t))
      (LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • LinearMap.applyₗ t)
      R.det_mul_self_eq_one R.toLinearEquiv.toLinearMap
      fun SL ST => hτ R kT SL ST t
    simp only [LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, smul_smul, LinearIsometryEquiv.det_mul_self_eq_one,
      one_smul] at hp
    -- The unpolarised part is pseudovector-valued, `ω (kT, ·)` times a function of `‖kT‖²`.
    obtain ⟨p, hpp⟩ := o.exists_forall_apply_eq_areaForm_smul (T := fun kT => tensor kT 0)
      fun R kT t => (hp R kT t).1
    -- The longitudinal slope is an invariant family of linear forms.
    obtain ⟨q, hq⟩ := TauCeti.exists_forall_apply_eq_inner_smul
      (T := fun kT => (tensor kT).linear (1, 0)) fun R kT t => (hp R kT t).2.1
    -- The transverse part is an invariant family of bilinear forms.
    obtain ⟨a, b, hab⟩ := exists_forall_apply_apply_eq_inner_smul_add_inner_mul_inner_smul
      (B := fun kT => (tensor kT).linear ∘ₗ LinearMap.inr ℝ ℝ Transverse) fun R kT s t =>
        (hp R kT t).2.2 s
    refine ⟨fun r => -(a r + (r / 2) • b r), fun r => -(M • q r), fun r => -(M ^ 2 • b r),
      fun r => M • p r, fun kT SL ST t => ?_⟩
    have hT := hab kT ST t
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply] at hT
    rw [AffineMap.apply_prodMk_eq_apply_zero_add_smul_add, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.smul_apply, hpp, hq, hT]
    match_scalars <;> field_simp
    ring
  · rintro ⟨h1, h1Lperp, h1Tperp, h1perp, h⟩ R kT SL ST t
    simp only [h, LinearIsometryEquiv.norm_map, real_inner_smul_left,
      real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
      o.areaForm_comp_linearIsometryEquiv_eq_det_mul]
    have hd := R.det_mul_self_eq_one
    generalize LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) = d at hd ⊢
    rcases mul_self_eq_one_iff.1 hd with rfl | rfl <;> match_scalars <;> ring

/-- **The leading-twist TMDs of a spin-zero hadron.** Vector, axial and tensor projections of the
quark correlator, as functions of the transverse parton momentum `kT`, that are respectively
invariant, pseudoscalar and pseudovector under the linear isometries of the transverse plane, are
given by two functions of `kT²`: the unpolarized distribution `f₁` (`f1`) and the Boer–Mulders
function `h₁^⊥` (`h1perp`); the axial projection vanishes. -/
theorem exists_spinZero_leadingTwist_tmds {M : ℝ} (hM : M ≠ 0) (vector axial : Transverse → X)
    (tensor : Transverse → Transverse →ₗ[ℝ] X)
    (hvector : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT, vector (R kT) = vector kT)
    (haxial : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT,
      axial (R kT) = LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • axial kT)
    (htensor : ∀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) kT t,
      tensor (R kT) (R t) =
        LinearMap.det (R.toLinearEquiv : Transverse →ₗ[ℝ] Transverse) • tensor kT t) :
    ∃ f1 h1perp : ℝ → X, ∀ kT, vector kT = f1 (‖kT‖ ^ 2) ∧ axial kT = 0 ∧
      ∀ t, tensor kT t = (ω kT t / M) • h1perp (‖kT‖ ^ 2) := by
  -- A spin-zero projection is a spin-half projection that does not depend on the spin vector.
  obtain ⟨f1, _, hv⟩ := (spinHalf_vector_covariant_iff hM
    fun kT => AffineMap.const ℝ (ℝ × Transverse) (vector kT)).1 fun R kT _ _ => hvector R kT
  obtain ⟨_, _, ha⟩ := (spinHalf_axial_covariant_iff hM
    fun kT => AffineMap.const ℝ (ℝ × Transverse) (axial kT)).1 fun R kT _ _ => haxial R kT
  obtain ⟨_, _, _, h1perp, ht⟩ := (spinHalf_tensor_covariant_iff hM
    fun kT => AffineMap.const ℝ (ℝ × Transverse) (tensor kT)).1 fun R kT _ _ t => htensor R kT t
  exact ⟨f1, h1perp, fun kT => ⟨by simpa using hv kT 0 0, by simpa using ha kT 0 0,
    fun t => by simpa using ht kT 0 0 t⟩⟩

/-- At nonzero `kT`, the values of `f₁` and `f₁T^⊥` are determined by the vector projection, in
the parametrization of `spinHalf_vector_covariant_iff`. -/
theorem spinHalf_vector_tmds_eq {M : ℝ} (hM : M ≠ 0) {kT : Transverse} (hkT : kT ≠ 0)
    {f1 f1' f1Tperp f1Tperp' : X}
    (h : ∀ ST, f1 - (ω kT ST / M) • f1Tperp = f1' - (ω kT ST / M) • f1Tperp') :
    f1 = f1' ∧ f1Tperp = f1Tperp' := by
  set o := EuclideanSpace.orientation (Fin 2)
  have h0 : f1 = f1' := by simpa using h 0
  have hJ := h (o.rightAngleRotation kT)
  rw [o.areaForm_rightAngleRotation_right, h0, sub_right_inj, real_inner_self_eq_norm_sq] at hJ
  exact ⟨h0, smul_right_injective X (div_ne_zero (by positivity) hM) hJ⟩

/-- At nonzero `kT`, the values of `g₁L` and `g₁T` are determined by the axial projection, in the
parametrization of `spinHalf_axial_covariant_iff`. -/
theorem spinHalf_axial_tmds_eq {M : ℝ} (hM : M ≠ 0) {kT : Transverse} (hkT : kT ≠ 0)
    {g1L g1L' g1T g1T' : X}
    (h : ∀ (SL : ℝ) ST, SL • g1L + (⟪kT, ST⟫ / M) • g1T = SL • g1L' + (⟪kT, ST⟫ / M) • g1T') :
    g1L = g1L' ∧ g1T = g1T' := by
  have hL : g1L = g1L' := by simpa using h 1 0
  have hT := h 0 kT
  rw [zero_smul, zero_smul, zero_add, zero_add, real_inner_self_eq_norm_sq] at hT
  exact ⟨hL, smul_right_injective X (div_ne_zero (by positivity) hM) hT⟩

/-- At nonzero `kT`, the values of `h₁`, `h₁L^⊥`, `h₁T^⊥` and `h₁^⊥` are determined by the tensor
projection, in the parametrization of `spinHalf_tensor_covariant_iff`. -/
theorem spinHalf_tensor_tmds_eq {M : ℝ} (hM : M ≠ 0) {kT : Transverse} (hkT : kT ≠ 0)
    {h1 h1' h1Lperp h1Lperp' h1Tperp h1Tperp' h1perp h1perp' : X}
    (h : ∀ (SL : ℝ) ST t, (ω kT t / M) • h1perp -
        (⟪ST, t⟫ • h1 + (SL * ⟪kT, t⟫ / M) • h1Lperp +
          ((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2) • h1Tperp) =
      (ω kT t / M) • h1perp' -
        (⟪ST, t⟫ • h1' + (SL * ⟪kT, t⟫ / M) • h1Lperp' +
          ((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2) • h1Tperp')) :
    h1 = h1' ∧ h1Lperp = h1Lperp' ∧ h1Tperp = h1Tperp' ∧ h1perp = h1perp' := by
  set o := EuclideanSpace.orientation (Fin 2)
  have hr : ‖kT‖ ^ 2 ≠ 0 := by positivity
  have e1 := h 0 0 (o.rightAngleRotation kT)
  have e2 := h 1 0 kT
  have e3 := h 0 kT kT
  have e4 := h 0 (o.rightAngleRotation kT) (o.rightAngleRotation kT)
  simp only [o.areaForm_rightAngleRotation_right, o.areaForm_apply_self,
    o.inner_rightAngleRotation_right, o.areaForm_rightAngleRotation_left, map_zero,
    LinearMap.zero_apply, real_inner_self_eq_norm_sq,
    inner_zero_left, inner_zero_right, zero_mul, mul_zero, zero_div, zero_smul, add_zero,
    zero_add, sub_zero, one_mul, neg_zero, neg_neg, zero_sub, neg_inj] at e1 e2 e3 e4
  -- `e3` and `e4` pair `h1` with `h1Tperp` along `kT` and across it; their sum and difference
  -- separate the two.
  refine ⟨smul_right_injective X (mul_ne_zero two_ne_zero hr) ?_,
    smul_right_injective X (div_ne_zero hr hM) e2,
    smul_right_injective X (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hM)) ?_,
    smul_right_injective X (div_ne_zero hr hM) e1⟩
  · linear_combination (norm := module) e3 - e4 + e1
  · linear_combination (norm := module) e3 + e4 - e1

/-! ### The eight leading-twist TMDs and the parametrization -/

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
  deriving DecidableEq, Fintype

namespace LeadingTwistTMD

/-- The leading-twist projection in which a TMD appears: `f₁` and `f₁T^⊥` in `Φ^[γ⁺]`, `g₁L` and
`g₁T` in `Φ^[γ⁺γ⁵]`, and the four `h`-functions in `Φ^[iσ^{t+}γ⁵]`. -/
def projection : LeadingTwistTMD → LeadingTwistProjection
  | f1 | f1Tperp => .vector
  | g1L | g1T => .axial
  | h1 | h1perp | h1Lperp | h1Tperp => .tensor

@[simp] theorem projection_f1 : f1.projection = .vector := (rfl)

@[simp] theorem projection_f1Tperp : f1Tperp.projection = .vector := (rfl)

@[simp] theorem projection_g1L : g1L.projection = .axial := (rfl)

@[simp] theorem projection_g1T : g1T.projection = .axial := (rfl)

@[simp] theorem projection_h1 : h1.projection = .tensor := (rfl)

@[simp] theorem projection_h1perp : h1perp.projection = .tensor := (rfl)

@[simp] theorem projection_h1Lperp : h1Lperp.projection = .tensor := (rfl)

@[simp] theorem projection_h1Tperp : h1Tperp.projection = .tensor := (rfl)

/-- The tensor structure multiplying a TMD in its projection, for target mass `M`, transverse
parton momentum `kT`, hadron spin `(S_L, S_T)` and, for the tensor projection, transverse
direction `t`; in the transverse Euclidean components of Bacchetta et al.:
`1`, `-ε_T^{ij} kT^i S_T^j / M` for `f₁`, `f₁T^⊥`; `S_L`, `kT · S_T / M` for `g₁L`, `g₁T`; and
`ε_T^{ij} kT^i t^j / M`, `-S_T · t`, `-S_L (kT · t) / M`,
`-((kT · t)(kT · S_T) - ½ kT² S_T · t) / M²` for `h₁^⊥`, `h₁`, `h₁L^⊥`, `h₁T^⊥`. The tensor
structures carry the sign of `Φ^[iσ^{t+}γ⁵] = -t^j Φ^[iσ^{j+}γ⁵]`, as in
`spinHalf_tensor_covariant_iff`. -/
noncomputable def tensorStructure (M : ℝ) (kT : Transverse) (SL : ℝ) (ST t : Transverse) :
    LeadingTwistTMD → ℝ
  | f1 => 1
  | f1Tperp => -(ω kT ST / M)
  | g1L => SL
  | g1T => ⟪kT, ST⟫ / M
  | h1perp => ω kT t / M
  | h1 => -⟪ST, t⟫
  | h1Lperp => -(SL * ⟪kT, t⟫ / M)
  | h1Tperp => -((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2)

section tensorStructure

variable (M : ℝ) (kT : Transverse) (SL : ℝ) (ST t : Transverse)

@[simp] theorem tensorStructure_f1 : f1.tensorStructure M kT SL ST t = 1 := (rfl)

@[simp] theorem tensorStructure_f1Tperp :
    f1Tperp.tensorStructure M kT SL ST t = -(ω kT ST / M) := (rfl)

@[simp] theorem tensorStructure_g1L : g1L.tensorStructure M kT SL ST t = SL := (rfl)

@[simp] theorem tensorStructure_g1T : g1T.tensorStructure M kT SL ST t = ⟪kT, ST⟫ / M := (rfl)

@[simp] theorem tensorStructure_h1perp : h1perp.tensorStructure M kT SL ST t = ω kT t / M := (rfl)

@[simp] theorem tensorStructure_h1 : h1.tensorStructure M kT SL ST t = -⟪ST, t⟫ := (rfl)

@[simp] theorem tensorStructure_h1Lperp :
    h1Lperp.tensorStructure M kT SL ST t = -(SL * ⟪kT, t⟫ / M) := (rfl)

@[simp] theorem tensorStructure_h1Tperp :
    h1Tperp.tensorStructure M kT SL ST t =
      -((⟪kT, t⟫ * ⟪kT, ST⟫ - ‖kT‖ ^ 2 / 2 * ⟪ST, t⟫) / M ^ 2) := (rfl)

end tensorStructure

end LeadingTwistTMD

namespace LeadingTwistProjection

open LeadingTwistTMD

/-- The leading-twist projection of the correlator, for target mass `M`, at transverse parton
momentum `kT` and hadron spin `(S_L, S_T)`, when the eight TMDs take the values `a` at `kT`: the
sum of `D.tensorStructure M kT SL ST t • a D` over the TMDs `D` of the projection. This is the
parametrization of `spinHalf_vector_covariant_iff`, `spinHalf_axial_covariant_iff` and
`spinHalf_tensor_covariant_iff`. The transverse direction `t` enters only the tensor
projection. -/
noncomputable def parametrization (P : LeadingTwistProjection) (M : ℝ) (kT : Transverse)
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
  simp [parametrization, neg_smul, sub_eq_add_neg]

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
  simp only [parametrization, tensorStructure_h1perp, tensorStructure_h1, tensorStructure_h1Lperp,
    tensorStructure_h1Tperp]
  module

/-- A projection is the sum, over the TMDs `D` that appear in it, of the tensor structure of `D`
times the value of `D`. -/
theorem parametrization_eq_sum (P : LeadingTwistProjection) (M : ℝ) (kT : Transverse)
    (a : LeadingTwistTMD → X) (SL : ℝ) (ST t : Transverse) :
    P.parametrization M kT a SL ST t =
      ∑ D with D.projection = P, D.tensorStructure M kT SL ST t • a D := by
  rw [Finset.sum_filter, show (Finset.univ : Finset LeadingTwistTMD) =
    {f1, f1Tperp, g1L, g1T, h1perp, h1, h1Lperp, h1Tperp} by decide]
  cases P <;> simp [parametrization, add_assoc]

/-- At nonzero `kT`, the values of the eight TMDs are determined by the three projections
(`spinHalf_vector_tmds_eq`, `spinHalf_axial_tmds_eq`, `spinHalf_tensor_tmds_eq`). -/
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

end EpsilonEridani.Particles.Parton.TMD

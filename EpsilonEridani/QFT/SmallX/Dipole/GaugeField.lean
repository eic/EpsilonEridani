/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.WilsonLine
public import TauCeti.Analysis.CStarAlgebra.HamiltonianPropagator
import TauCeti.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Wilson-line configurations from a gauge field

A fast quark crossing a target at transverse position `x` picks up the path-ordered exponential
of the target colour field along its light-cone trajectory,

```
U(x) = P exp( i g ∫ dx⁺ A⁻(x⁺, x) ),
```

with larger light-cone times `x⁺` to the left, which is the convention fixed in
`EpsilonEridani.QFT.SmallX.Dipole.WilsonLine`. This file constructs that path-ordered exponential
and the Wilson-line configuration `SmallX.WilsonConfiguration.ofGaugeField` it defines, so that a
model of the target colour field — such as the random sources of the McLerran–Venugopalan model —
produces a configuration to which the dipole and multipole correlators apply.

A `SmallX.LightConeGaugeField N_c` is the minus component `A⁻(x⁺, x) = A⁻ᵃ(x⁺, x) tᵃ` in the
fundamental representation: a Hermitian `N_c × N_c` matrix at each transverse position and
light-cone time, continuous in the light-cone time. Its Wilson line `SmallX.wilsonLine g A x`
from light-cone time `0` to `x⁺` is the unique solution of

```
∂₊ W(x⁺) = i g A⁻(x⁺, x) W(x⁺),    W(0) = 1,
```

which is the Schrödinger propagator `TauCeti.hamiltonianPropagator` of the Hamiltonian `A⁻` at
the time scale `-g`, that is the left Dyson series of `x⁺ ↦ i g A⁻(x⁺, x)`. It is unitary because
`A⁻` is Hermitian. A target occupying the light-cone times `0 ≤ x⁺ ≤ L` gives the configuration
`ofGaugeField g A L`. For a field supported in `0 ≤ x⁺ ≤ L` this configuration does not change when
`L` is moved beyond the support, so it is the Wilson line over the whole light cone.

A light-cone gauge transformation `Ω(x⁺, x)`, unitary and continuously differentiable in `x⁺`,
acts on the field by `A⁻ ↦ Ω A⁻ Ω† - (i / g) (∂₊Ω) Ω†`. The main theorem,
`SmallX.WilsonConfiguration.ofGaugeField_gaugeTransform`, is that at nonzero coupling `g` the
Wilson line of the transformed field is `Ω(L, x) U(x) Ω(0, x)†`: the configuration transforms by
`SmallX.WilsonConfiguration.gaugeTransform`, with the gauge transformation at the two ends
`x⁺ = L` and `x⁺ = 0` of the target. This is the transformation law that the correlators of a
configuration are built to respect, so that, for instance, `SmallX.dipoleS_gaugeTransform`
applies to the Wilson lines of a gauge field.

Matrices carry no global norm instance, so every statement below, including continuity and
`HasDerivAt` in `x⁺`, is about the product topology on `Matrix (Fin N_c) (Fin N_c) ℂ`, the one
`NormedSpace.exp` uses on matrices. The propagator API of `TauCeti.hamiltonianPropagator` and the
calculus lemmas for `star` and products are stated in a normed (C⋆-)algebra; the proofs open the
`L²` operator norm (`Matrix.Norms.L2Operator`) locally to use them. That norm is built with
`replaceTopology` and `replaceUniformity`, so it induces the product topology definitionally,
which is why those lemmas close the product-topology goals directly. No matrix norm appears in
any statement.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, for the Wilson
line of a target field and its gauge transformation, and McLerran and Venugopalan,
*Phys. Rev.* **D49** (1994) 2233, for the colour field of a large nucleus.

## Main definitions

- `SmallX.LightConeGaugeField`: a Hermitian-matrix-valued field `A⁻(x⁺, x)`, continuous in `x⁺`.
- `SmallX.wilsonLine`: its Wilson line from light-cone time `0` to `x⁺`.
- `SmallX.WilsonConfiguration.ofGaugeField`: the Wilson-line configuration of a target occupying
  the light-cone times `0 ≤ x⁺ ≤ L`.
- `SmallX.LightConeGaugeTransformation`: a unitary-valued `Ω(x⁺, x)`, continuously
  differentiable in `x⁺`; these form a monoid under pointwise multiplication.
- `SmallX.LightConeGaugeField.gaugeTransform`: the gauge transform
  `Ω A⁻ Ω† - (i / g) (∂₊Ω) Ω†` of a field.

## Main results

- `SmallX.hasDerivAt_wilsonLine` and `SmallX.eq_wilsonLine_mul`: the Wilson line solves the
  path-ordering equation, and every solution is the Wilson line times its initial value.
- `SmallX.wilsonLine_mem_unitaryGroup`: the Wilson line is unitary.
- `SmallX.wilsonLine_eq_exp_of_forall_eq`: the Wilson line of a field constant in `x⁺` is the
  matrix exponential `exp (i g x⁺ A⁻)`; `SmallX.WilsonConfiguration.ofGaugeField_zero`: the vacuum
  gives the trivial configuration.
- `SmallX.wilsonLine_eq_of_eqOn_uIcc_zero`: the Wilson line does not change across a light-cone
  interval where the field vanishes, so
  `SmallX.WilsonConfiguration.ofGaugeField_eq_of_eqOn_uIcc_zero` makes the configuration of a
  field supported in `[0, L]` independent of the endpoint.
- `SmallX.LightConeGaugeField.gaugeTransform_one` and
  `SmallX.LightConeGaugeField.gaugeTransform_gaugeTransform`: gauge transformations act on fields.
- `SmallX.wilsonLine_gaugeTransform` and `SmallX.WilsonConfiguration.ofGaugeField_gaugeTransform`:
  gauge covariance of the Wilson line at nonzero coupling `g`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Complex Matrix Set TauCeti

variable {Nc : ℕ}

/-- A **light-cone gauge field** of a target: the minus component `A⁻(x⁺, x) = A⁻ᵃ(x⁺, x) tᵃ`
of the colour field in the fundamental representation, a Hermitian `N_c × N_c` matrix at each
transverse position `x` and light-cone time `x⁺`, continuous in `x⁺`. An `SU(N_c)` field is also
traceless; only hermiticity is required here, which is what makes the Wilson line unitary. -/
structure LightConeGaugeField (Nc : ℕ) where
  /-- The field `A⁻(x⁺, x)`, as a function of the transverse position and then of `x⁺`. -/
  toFun : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin Nc) (Fin Nc) ℂ
  continuous_toFun' : ∀ x, Continuous (toFun x)
  isHermitian_toFun' : ∀ x t, (toFun x t).IsHermitian

namespace LightConeGaugeField

instance : FunLike (LightConeGaugeField Nc) (EuclideanSpace ℝ (Fin 2))
    (ℝ → Matrix (Fin Nc) (Fin Nc) ℂ) where
  coe := toFun
  coe_injective A B h := by cases A; cases B; congr

@[ext]
theorem ext {A B : LightConeGaugeField Nc} (h : ∀ x t, A x t = B x t) : A = B :=
  DFunLike.ext _ _ fun x => funext (h x)

@[simp]
theorem coe_mk (A : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin Nc) (Fin Nc) ℂ) (hc hA) :
    ⇑(⟨A, hc, hA⟩ : LightConeGaugeField Nc) = A :=
  (rfl)

/-- A light-cone gauge field is continuous in the light-cone time. -/
@[fun_prop]
theorem continuous (A : LightConeGaugeField Nc) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (A x) :=
  A.continuous_toFun' x

/-- A light-cone gauge field takes Hermitian values. -/
theorem isHermitian (A : LightConeGaugeField Nc) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (A x t).IsHermitian :=
  A.isHermitian_toFun' x t

/-- The vanishing field, the vacuum. -/
instance : Zero (LightConeGaugeField Nc) :=
  ⟨⟨0, fun _ => continuous_const, fun _ _ => isHermitian_zero⟩⟩

@[simp]
theorem zero_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (0 : LightConeGaugeField Nc) x t = 0 :=
  (rfl)

end LightConeGaugeField

/-- The **Wilson line** of the light-cone gauge field `A` at the transverse position `x`, from
light-cone time `0` to `t`, at coupling `g`: the solution of `∂₊ W = i g A⁻ W` with `W 0 = 1`
(`SmallX.hasDerivAt_wilsonLine`, `SmallX.eq_wilsonLine_mul`), the Schrödinger propagator of the
Hamiltonian `A⁻(·, x)` at the time scale `-g`. For `0 ≤ t` it is the path-ordered exponential
`P exp (i g ∫₀ᵗ A⁻(x⁺, x) dx⁺)` with larger `x⁺` to the left; for `t < 0` it is the inverse of
the Wilson line from `t` to `0`. -/
def wilsonLine (g : ℝ) (A : LightConeGaugeField Nc) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Matrix (Fin Nc) (Fin Nc) ℂ :=
  open scoped Matrix.Norms.L2Operator in
  hamiltonianPropagator (A x) (-g) t

/-- The Wilson line over an empty light-cone interval is the identity. -/
@[simp]
theorem wilsonLine_apply_zero (g : ℝ) (A : LightConeGaugeField Nc)
    (x : EuclideanSpace ℝ (Fin 2)) : wilsonLine g A x 0 = 1 :=
  open scoped Matrix.Norms.L2Operator in
  hamiltonianPropagator_zero _ _

/-- The coefficient `-(-g i) = g i` relating the time scale `-g` of the propagator to the
coupling. -/
private lemma neg_ofReal_neg_mul (g : ℝ) (z : ℂ) : -((-g : ℝ) * z : ℂ) = g * z := by
  push_cast; ring

/-- **The path-ordering equation.** The Wilson line solves `∂₊ W(x⁺) = i g A⁻(x⁺, x) W(x⁺)`:
the field at the latest light-cone time acts on the left. -/
theorem hasDerivAt_wilsonLine (g : ℝ) (A : LightConeGaugeField Nc)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (wilsonLine g A x) ((g * I : ℂ) • (A x t * wilsonLine g A x t)) t := by
  open scoped Matrix.Norms.L2Operator in
  have h := hasDerivAt_hamiltonianPropagator (A.continuous x) (-g) t
  rwa [neg_ofReal_neg_mul] at h

/-- **Uniqueness of the Wilson line.** Every solution of `∂₊ f = i g A⁻ f` is the Wilson line
times its value at light-cone time `0`. -/
theorem eq_wilsonLine_mul {g : ℝ} {A : LightConeGaugeField Nc} {x : EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → Matrix (Fin Nc) (Fin Nc) ℂ}
    (hf : ∀ t, HasDerivAt f ((g * I : ℂ) • (A x t * f t)) t) (t : ℝ) :
    f t = wilsonLine g A x t * f 0 := by
  open scoped Matrix.Norms.L2Operator in
  exact eq_hamiltonianPropagator_mul (A.continuous x) (T := -g)
    (fun s => by rw [neg_ofReal_neg_mul]; exact hf s) t

/-- The Wilson line is continuous in the light-cone time. -/
@[fun_prop]
theorem continuous_wilsonLine (g : ℝ) (A : LightConeGaugeField Nc)
    (x : EuclideanSpace ℝ (Fin 2)) : Continuous (wilsonLine g A x) :=
  open scoped Matrix.Norms.L2Operator in
  continuous_hamiltonianPropagator (A.continuous x) (-g)

/-- **Unitarity of the Wilson line**, from the hermiticity of the field. -/
theorem wilsonLine_mem_unitaryGroup (g : ℝ) (A : LightConeGaugeField Nc)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : wilsonLine g A x t ∈ unitaryGroup (Fin Nc) ℂ := by
  open scoped Matrix.Norms.L2Operator in
  exact hamiltonianPropagator_mem_unitary (A.continuous x)
    (fun s => isHermitian_iff_isSelfAdjoint.1 (A.isHermitian x s)) (-g) t

/-- **Locality of the Wilson line between two light-cone times.** The Wilson line
`W(t) W(s)†` from `s` to `t` depends on the field only on the light-cone interval between `s`
and `t`. -/
theorem wilsonLine_mul_star_congr {g : ℝ} {A B : LightConeGaugeField Nc}
    {x : EuclideanSpace ℝ (Fin 2)} {s t : ℝ} (h : EqOn (A x) (B x) (uIcc s t)) :
    wilsonLine g A x t * star (wilsonLine g A x s) =
      wilsonLine g B x t * star (wilsonLine g B x s) := by
  open scoped Matrix.Norms.L2Operator in
  -- `W(t) W(s)†` is the propagator of the field translated by `s`, over the time `t - s`
  have key (C : LightConeGaugeField Nc) : wilsonLine g C x t * star (wilsonLine g C x s) =
      hamiltonianPropagator (fun r => C x (s + r)) (-g) (t - s) := by
    simp only [wilsonLine]
    rw [hamiltonianPropagator_comp_const_add_eq_mul_star (C.continuous x)
      (fun r => isHermitian_iff_isSelfAdjoint.1 (C.isHermitian x r)), add_sub_cancel]
  open scoped Matrix.Norms.L2Operator in
  rw [key A, key B, hamiltonianPropagator_eq_dysonSeriesLeft,
    hamiltonianPropagator_eq_dysonSeriesLeft]
  refine dysonSeriesLeft_congr fun r hr => ?_
  have hr' := Set.mem_image_of_mem (fun r => s + r) hr
  rw [image_const_add_uIcc, add_zero, add_sub_cancel] at hr'
  simp only [h hr']

/-- The Wilson line at light-cone time `t` depends on the field only on the light-cone interval
between `0` and `t`. -/
theorem wilsonLine_congr {g : ℝ} {A B : LightConeGaugeField Nc} {x : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (h : EqOn (A x) (B x) (uIcc 0 t)) : wilsonLine g A x t = wilsonLine g B x t := by
  simpa using wilsonLine_mul_star_congr (g := g) h

/-- **The Wilson line of a constant field** is the matrix exponential: if `A⁻(x⁺, x) = a` for
all `x⁺`, then `W(t) = exp (i g t a)`. -/
theorem wilsonLine_eq_exp_of_forall_eq {g : ℝ} {A : LightConeGaugeField Nc}
    {x : EuclideanSpace ℝ (Fin 2)} {a : Matrix (Fin Nc) (Fin Nc) ℂ} (h : ∀ s, A x s = a)
    (t : ℝ) : wilsonLine g A x t = NormedSpace.exp ((g * t * I : ℂ) • a) := by
  have hA : A x = fun _ => a := funext h
  open scoped Matrix.Norms.L2Operator in
  rw [wilsonLine, hA, hamiltonianPropagator_const]
  -- Both sides are `NormedSpace.exp`; `congr 2` discharges the agreement of the `L²`-operator
  -- and product-topology instances by defeq, leaving the equality of the scalars.
  congr 2
  push_cast
  ring

/-- The Wilson line of the vacuum is the identity. -/
@[simp]
theorem wilsonLine_zero (g : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    wilsonLine g (0 : LightConeGaugeField Nc) x t = 1 := by
  rw [wilsonLine_eq_exp_of_forall_eq (a := 0) (LightConeGaugeField.zero_apply x), smul_zero,
    NormedSpace.exp_zero]

/-- The Wilson line is constant across a light-cone interval between `L` and `t`, in either
order, on which the field vanishes. -/
theorem wilsonLine_eq_of_eqOn_uIcc_zero {g : ℝ} {A : LightConeGaugeField Nc}
    {x : EuclideanSpace ℝ (Fin 2)} {L t : ℝ} (h : EqOn (A x) 0 (uIcc L t)) :
    wilsonLine g A x t = wilsonLine g A x L := by
  -- the line from `L` to `t` is that of the vacuum, `W(t) W(L)† = 1`
  have h1 : wilsonLine g A x t * star (wilsonLine g A x L) = 1 := by
    simpa using wilsonLine_mul_star_congr (g := g) (B := 0) fun s hs => by simpa using h hs
  calc wilsonLine g A x t
      = wilsonLine g A x t * star (wilsonLine g A x L) * wilsonLine g A x L := by
        rw [Matrix.mul_assoc, Unitary.star_mul_self_of_mem (wilsonLine_mem_unitaryGroup g A x L),
          Matrix.mul_one]
    _ = wilsonLine g A x L := by rw [h1, Matrix.one_mul]

namespace WilsonConfiguration

/-- The **Wilson-line configuration of a gauge field**: the Wilson line of the light-cone gauge
field `A` at coupling `g` across a target occupying the light-cone times `0 ≤ x⁺ ≤ L`,
`U(x) = P exp (i g ∫₀ᴸ A⁻(x⁺, x) dx⁺)`. For a field supported in `0 ≤ x⁺ ≤ L` it is the
Wilson line over the whole light cone: it is unchanged when `L` is moved beyond the support
(`SmallX.WilsonConfiguration.ofGaugeField_eq_of_eqOn_uIcc_zero`). -/
def ofGaugeField (g : ℝ) (A : LightConeGaugeField Nc) (L : ℝ) : WilsonConfiguration Nc :=
  fun x => ⟨wilsonLine g A x L, wilsonLine_mem_unitaryGroup g A x L⟩

@[simp]
theorem coe_ofGaugeField_apply (g : ℝ) (A : LightConeGaugeField Nc) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (ofGaugeField g A L x : Matrix (Fin Nc) (Fin Nc) ℂ) = wilsonLine g A x L :=
  (rfl)

/-- The vacuum gives the trivial configuration, a completely transparent target. -/
@[simp]
theorem ofGaugeField_zero (g L : ℝ) : ofGaugeField g (0 : LightConeGaugeField Nc) L = 1 := by
  ext x : 2
  simp

/-- Once the field vanishes between `L` and `L'`, moving the end of the target from `L` to `L'`
does not change its configuration. In particular, a field supported in `0 ≤ x⁺ ≤ L` has the same
configuration for every endpoint beyond `L`, the Wilson line over the whole light cone. -/
theorem ofGaugeField_eq_of_eqOn_uIcc_zero {g : ℝ} {A : LightConeGaugeField Nc} {L L' : ℝ}
    (h : ∀ x, EqOn (A x) 0 (uIcc L L')) : ofGaugeField g A L' = ofGaugeField g A L := by
  ext x : 1
  exact Subtype.ext (wilsonLine_eq_of_eqOn_uIcc_zero (h x))

end WilsonConfiguration

/-- A **light-cone gauge transformation**: a unitary matrix `Ω(x⁺, x)` at each transverse
position and light-cone time, continuously differentiable in the light-cone time. -/
structure LightConeGaugeTransformation (Nc : ℕ) where
  /-- The gauge transformation `Ω(x⁺, x)`, as a function of the transverse position and then of
  `x⁺`. -/
  toFun : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin Nc) (Fin Nc) ℂ
  mem_unitaryGroup_toFun' : ∀ x t, toFun x t ∈ unitaryGroup (Fin Nc) ℂ
  differentiable_toFun' : ∀ x, Differentiable ℝ (toFun x)
  continuous_deriv_toFun' : ∀ x, Continuous (deriv (toFun x))

namespace LightConeGaugeTransformation

instance : FunLike (LightConeGaugeTransformation Nc) (EuclideanSpace ℝ (Fin 2))
    (ℝ → Matrix (Fin Nc) (Fin Nc) ℂ) where
  coe := toFun
  coe_injective Ω Ω' h := by cases Ω; cases Ω'; congr

@[ext]
theorem ext {Ω Ω' : LightConeGaugeTransformation Nc} (h : ∀ x t, Ω x t = Ω' x t) : Ω = Ω' :=
  DFunLike.ext _ _ fun x => funext (h x)

@[simp]
theorem coe_mk (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin Nc) (Fin Nc) ℂ) (hU hd hc) :
    ⇑(⟨Ω, hU, hd, hc⟩ : LightConeGaugeTransformation Nc) = Ω :=
  (rfl)

/-- A gauge transformation takes unitary values. -/
theorem mem_unitaryGroup (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : Ω x t ∈ unitaryGroup (Fin Nc) ℂ :=
  Ω.mem_unitaryGroup_toFun' x t

/-- Unitarity of a gauge transformation, `Ω Ω† = 1`. -/
@[simp]
theorem mul_star_self (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : Ω x t * star (Ω x t) = 1 :=
  Unitary.mul_star_self_of_mem (Ω.mem_unitaryGroup x t)

/-- Unitarity of a gauge transformation, `Ω† Ω = 1`. -/
@[simp]
theorem star_mul_self (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : star (Ω x t) * Ω x t = 1 :=
  Unitary.star_mul_self_of_mem (Ω.mem_unitaryGroup x t)

/-- Cancellation of `Ω Ω† = 1` on the left. -/
@[simp]
theorem mul_star_cancel_left (Ω : LightConeGaugeTransformation Nc)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (B : Matrix (Fin Nc) (Fin Nc) ℂ) :
    Ω x t * (star (Ω x t) * B) = B := by
  rw [← Matrix.mul_assoc, Ω.mul_star_self, Matrix.one_mul]

/-- Cancellation of `Ω† Ω = 1` on the left. -/
@[simp]
theorem star_mul_cancel_left (Ω : LightConeGaugeTransformation Nc)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (B : Matrix (Fin Nc) (Fin Nc) ℂ) :
    star (Ω x t) * (Ω x t * B) = B := by
  rw [← Matrix.mul_assoc, Ω.star_mul_self, Matrix.one_mul]

/-- A gauge transformation is differentiable in the light-cone time. -/
@[fun_prop]
theorem differentiable (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2)) :
    Differentiable ℝ (Ω x) :=
  Ω.differentiable_toFun' x

/-- The light-cone derivative `∂₊Ω(x⁺, x)` of a gauge transformation. -/
theorem hasDerivAt (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : HasDerivAt (Ω x) (deriv (Ω x) t) t :=
  (Ω.differentiable x t).hasDerivAt

/-- A gauge transformation is continuous in the light-cone time. -/
@[fun_prop]
theorem continuous (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (Ω x) :=
  (Ω.differentiable x).continuous

/-- The light-cone derivative of a gauge transformation is continuous. -/
@[fun_prop]
theorem continuous_deriv (Ω : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (deriv (Ω x)) :=
  Ω.continuous_deriv_toFun' x

/-- `(∂₊Ω) Ω†` is skew-Hermitian, the derivative of `Ω Ω† = 1`. -/
theorem deriv_mul_star_mem_skewAdjoint (Ω : LightConeGaugeTransformation Nc)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (Ω x) t * star (Ω x t) ∈ skewAdjoint (Matrix (Fin Nc) (Fin Nc) ℂ) := by
  -- `Ω Ω† = 1` is constant, so its derivative `Ω' Ω† + Ω Ω'†` vanishes
  have h : deriv (Ω x) t * star (Ω x t) + Ω x t * star (deriv (Ω x) t) = 0 := by
    open scoped Matrix.Norms.L2Operator in
    simpa using (Ω.hasDerivAt x t).star.star_mul_mul_add_star_mul_mul_eq_zero (a := 1)
      (Filter.Eventually.of_forall fun s => by simp)
  rw [skewAdjoint.mem_iff, star_mul, star_star]
  exact eq_neg_of_add_eq_zero_right h

/-- The trivial gauge transformation, `Ω = 1`. -/
instance : One (LightConeGaugeTransformation Nc) :=
  ⟨⟨fun _ _ => 1, fun _ _ => one_mem _, fun _ => by
      open scoped Matrix.Norms.L2Operator in
      exact differentiable_const _, fun _ => by
      open scoped Matrix.Norms.L2Operator in
      simpa only [deriv_const'] using continuous_const⟩⟩

@[simp]
theorem one_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (1 : LightConeGaugeTransformation Nc) x t = 1 :=
  (rfl)

/-- The trivial gauge transformation at a transverse position, as a function of `x⁺`. -/
theorem coe_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : LightConeGaugeTransformation Nc) x = fun _ => 1 :=
  (rfl)

/-- The trivial gauge transformation has vanishing light-cone derivative. -/
@[simp]
theorem deriv_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv ((1 : LightConeGaugeTransformation Nc) x) t = 0 := by
  rw [coe_one_apply]
  open scoped Matrix.Norms.L2Operator in
  exact deriv_const _ _

/-- The pointwise product of gauge transformations, `(Ω₁ Ω₂)(x⁺, x) = Ω₁(x⁺, x) Ω₂(x⁺, x)`:
performing `Ω₂` and then `Ω₁`. -/
instance : Mul (LightConeGaugeTransformation Nc) :=
  ⟨fun Ω₁ Ω₂ => ⟨fun x => Ω₁ x * Ω₂ x,
    fun x t => mul_mem (Ω₁.mem_unitaryGroup x t) (Ω₂.mem_unitaryGroup x t),
    fun x => by
      open scoped Matrix.Norms.L2Operator in
      exact (Ω₁.differentiable x).mul (Ω₂.differentiable x),
    fun x => by
      open scoped Matrix.Norms.L2Operator in
      have hd : deriv (Ω₁ x * Ω₂ x) = deriv (Ω₁ x) * Ω₂ x + Ω₁ x * deriv (Ω₂ x) :=
        funext fun t => deriv_mul (Ω₁.differentiable x t) (Ω₂.differentiable x t)
      rw [hd]
      fun_prop⟩⟩

@[simp]
theorem mul_apply (Ω₁ Ω₂ : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : (Ω₁ * Ω₂) x t = Ω₁ x t * Ω₂ x t :=
  (rfl)

/-- A product of gauge transformations at a transverse position, as a function of `x⁺`. -/
theorem coe_mul_apply (Ω₁ Ω₂ : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2)) :
    (Ω₁ * Ω₂) x = Ω₁ x * Ω₂ x :=
  (rfl)

/-- The light-cone derivative of a product of gauge transformations, by the product rule. -/
@[simp]
theorem deriv_mul (Ω₁ Ω₂ : LightConeGaugeTransformation Nc) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    deriv ((Ω₁ * Ω₂) x) t = deriv (Ω₁ x) t * Ω₂ x t + Ω₁ x t * deriv (Ω₂ x) t := by
  rw [coe_mul_apply]
  open scoped Matrix.Norms.L2Operator in
  exact _root_.deriv_mul (Ω₁.differentiable x t) (Ω₂.differentiable x t)

/-- Light-cone gauge transformations form a monoid under pointwise multiplication. -/
instance : Monoid (LightConeGaugeTransformation Nc) where
  mul_assoc _ _ _ := by ext x t : 1; simp [Matrix.mul_assoc]
  one_mul _ := by ext x t : 1; simp
  mul_one _ := by ext x t : 1; simp

/-- Evaluation of gauge transformations at the light-cone time `t`, as unitary-valued maps on the
transverse plane: a monoid homomorphism. `SmallX.WilsonConfiguration.ofGaugeField_gaugeTransform`
uses it at the two ends of the target. -/
def evalAt (t : ℝ) :
    LightConeGaugeTransformation Nc →* (EuclideanSpace ℝ (Fin 2) → unitaryGroup (Fin Nc) ℂ) where
  toFun Ω x := ⟨Ω x t, Ω.mem_unitaryGroup x t⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_evalAt_apply (t : ℝ) (Ω : LightConeGaugeTransformation Nc)
    (x : EuclideanSpace ℝ (Fin 2)) : (evalAt t Ω x : Matrix (Fin Nc) (Fin Nc) ℂ) = Ω x t :=
  (rfl)

end LightConeGaugeTransformation

namespace LightConeGaugeField

/-- The **gauge transform** of a light-cone gauge field at coupling `g`,
`A⁻ ↦ Ω A⁻ Ω† - (i / g) (∂₊Ω) Ω†`. At nonzero coupling it is the field whose Wilson line is
gauge-rotated by `Ω` at its two ends (`SmallX.wilsonLine_gaugeTransform`). At `g = 0` the
inhomogeneous term `(i / g) (∂₊Ω) Ω†` takes the junk value `0`, and the definition reduces to the
adjoint action `Ω A⁻ Ω†`. -/
def gaugeTransform (g : ℝ) (Ω : LightConeGaugeTransformation Nc) (A : LightConeGaugeField Nc) :
    LightConeGaugeField Nc where
  toFun x t := Ω x t * A x t * star (Ω x t) - (I / g : ℂ) • (deriv (Ω x) t * star (Ω x t))
  continuous_toFun' x := by fun_prop
  isHermitian_toFun' x t := by
    refine IsHermitian.sub ?_ ?_
    · exact isHermitian_mul_mul_conjTranspose _ (A.isHermitian x t)
    · -- a skew-adjoint scalar times a skew-adjoint matrix is self-adjoint
      have hI : (I / g : ℂ) ∈ skewAdjoint ℂ := by simp [skewAdjoint.mem_iff, neg_div]
      exact isHermitian_iff_isSelfAdjoint.2
        (isSelfAdjoint_smul_of_mem_skewAdjoint hI (Ω.deriv_mul_star_mem_skewAdjoint x t))

@[simp]
theorem gaugeTransform_apply (g : ℝ) (Ω : LightConeGaugeTransformation Nc)
    (A : LightConeGaugeField Nc) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    A.gaugeTransform g Ω x t =
      Ω x t * A x t * star (Ω x t) - (I / g : ℂ) • (deriv (Ω x) t * star (Ω x t)) :=
  (rfl)

/-- The trivial gauge transformation acts trivially. -/
@[simp]
theorem gaugeTransform_one (g : ℝ) (A : LightConeGaugeField Nc) : A.gaugeTransform g 1 = A := by
  ext x t : 1
  simp

/-- Gauge transformations of a field compose: performing `Ω₁` and then `Ω₂` is the gauge
transformation `Ω₂ Ω₁`. -/
@[simp]
theorem gaugeTransform_gaugeTransform (g : ℝ) (Ω₁ Ω₂ : LightConeGaugeTransformation Nc)
    (A : LightConeGaugeField Nc) :
    (A.gaugeTransform g Ω₁).gaugeTransform g Ω₂ = A.gaugeTransform g (Ω₂ * Ω₁) := by
  ext x t : 1
  -- `Ω₁ Ω₁† = 1` cancels inside `(Ω₂ Ω₁)'(Ω₂ Ω₁)† = Ω₂' Ω₂† + Ω₂ Ω₁' Ω₁† Ω₂†`
  simp only [gaugeTransform_apply, LightConeGaugeTransformation.deriv_mul,
    LightConeGaugeTransformation.mul_apply, star_mul, mul_sub, sub_mul, add_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, Matrix.mul_assoc, LightConeGaugeTransformation.mul_star_cancel_left]
  module

end LightConeGaugeField

/-- **Gauge covariance of the Wilson line.** At nonzero coupling, the Wilson line of the gauge
transform `Ω A⁻ Ω† - (i / g) (∂₊Ω) Ω†` is the Wilson line of `A⁻` rotated by the gauge
transformation at its two ends, `Ω(t, x) W(t) Ω(0, x)†`. -/
theorem wilsonLine_gaugeTransform {g : ℝ} (hg : g ≠ 0) (Ω : LightConeGaugeTransformation Nc)
    (A : LightConeGaugeField Nc) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    wilsonLine g (A.gaugeTransform g Ω) x t = Ω x t * wilsonLine g A x t * star (Ω x 0) := by
  set V : ℝ → Matrix (Fin Nc) (Fin Nc) ℂ := fun s => Ω x s * wilsonLine g A x s * star (Ω x 0)
  -- `V` solves the path-ordering equation of the transformed field, and `V 0 = 1`
  have hV0 : V 0 = 1 := by simp [V]
  have hgI : (g * I : ℂ) * (I / g) = -1 := by
    field_simp [ofReal_ne_zero.2 hg]
    rw [I_sq]
  suffices hd : ∀ s, HasDerivAt V ((g * I : ℂ) • (A.gaugeTransform g Ω x s * V s)) s by
    simpa [hV0] using (eq_wilsonLine_mul hd t).symm
  intro s
  have hd : HasDerivAt V ((deriv (Ω x) s * wilsonLine g A x s +
      Ω x s * ((g * I : ℂ) • (A x s * wilsonLine g A x s))) * star (Ω x 0)) s := by
    open scoped Matrix.Norms.L2Operator in
    exact ((Ω.hasDerivAt x s).mul (hasDerivAt_wilsonLine g A x s)).mul_const _
  convert hd using 1
  -- cancel `Ω† Ω = 1`, use `(i g) (i / g) = -1`, and collect terms
  simp only [LightConeGaugeField.gaugeTransform_apply, V, sub_mul, smul_mul_assoc,
    Matrix.mul_assoc, LightConeGaugeTransformation.star_mul_cancel_left, smul_sub, smul_smul, hgI]
  simp only [add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
  module

namespace WilsonConfiguration

/-- **Gauge covariance of the configuration of a gauge field.** At nonzero coupling, the
configuration of the gauge-transformed field is the gauge transform, in the sense of
`SmallX.WilsonConfiguration.gaugeTransform`, of the configuration of the field, by the gauge
transformation at the two ends `x⁺ = L` and `x⁺ = 0` of the target. -/
theorem ofGaugeField_gaugeTransform {g : ℝ} (hg : g ≠ 0) (Ω : LightConeGaugeTransformation Nc)
    (A : LightConeGaugeField Nc) (L : ℝ) :
    ofGaugeField g (A.gaugeTransform g Ω) L =
      gaugeTransform (LightConeGaugeTransformation.evalAt L Ω)
        (LightConeGaugeTransformation.evalAt 0 Ω) (ofGaugeField g A L) := by
  ext x : 2
  simp [wilsonLine_gaugeTransform hg]

end WilsonConfiguration

end SmallX
end QFT
end EpsilonEridani

/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.Function.L2Space.PhaseMul
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.PositiveDefinite
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A spectator model with a staple-shaped gauge link

This module constructs a quark correlator that satisfies the hypotheses of
`EpsilonEridani.Particles.Parton.GTMD.Correlator.PositiveDefinite` with a future-pointing staple
whose link does not become trivial at light-cone infinity.

When the quark is removed from the target, a spectator remains, with a position `s = (s⁻, s_T)` in
the null plane and an internal state in a space `E`. Its state space is `L²(ℝ × ℝ², E)`. The quark
field at `a` leaves the spectator in a Gaussian wave packet centred at `a`, and the gauge link acts
by a phase that depends on the light-cone position of the spectator. The potential
`A(z) · w = φ(z⁻ - s⁻) q · w_T` moves with the spectator, so the model is translation covariant.
Its field strength decreases like `|z⁻ - s⁻|⁻³`, and the staple link has the limit
`exp(-i q · (b_T - a_T))`, which displaces the transverse momentum of the quark by `-q`.

The gauge field is an external abelian field without a rapidity divergence. The model shows that the
hypotheses are consistent. It does not regulate the correlator of quantum chromodynamics, and it
imposes no spectral condition, so its momentum distribution is not supported in `0 ≤ x ≤ 1`.

## Main definitions

* `GTMD.SpectatorModel.gaugeLink`, `GTMD.SpectatorModel.quarkField`,
  `GTMD.SpectatorModel.targetState`: the data of the model.
* `GTMD.SpectatorModel.correlator`: its forward quark correlator at a finite cutoff of the staple.

## Main results

* `GTMD.SpectatorModel.isNullPlaneCovariant`, `GTMD.SpectatorModel.isAsymptoticallyFlat`,
  `GTMD.SpectatorModel.isCutoffLimit`: the three hypotheses.
* `GTMD.SpectatorModel.tendsto_correlator`: the limit of the correlator.

## References

* A. V. Belitsky, X. Ji and F. Yuan, *Final state interactions and gauge invariant parton
  distributions*, Nucl. Phys. B 656 (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

open MeasureTheory Filter Topology Lorentz.Vector LightFront Fermion Fermion.Dirac
open scoped InnerProductSpace ComplexConjugate

/-! ### The gauge link -/

/-- The light-cone profile `t / √(1 + t²)` of the gauge potential, which tends to `±1` at `±∞`. -/
private def potential (t : ℝ) : ℝ := t / √(1 + t ^ 2)

/-- The minus component as a linear form. -/
private def minusForm : Module.Dual ℝ Lorentz.Vector where
  toFun := minusComponent
  map_add' := minusComponent_add
  map_smul' := minusComponent_smul

/-- The linear form `w ↦ q · w_T`. -/
private def kickForm (q : Transverse) : Module.Dual ℝ Lorentz.Vector where
  toFun w := ⟪q, transversePart w⟫_ℝ
  map_add' a b := by rw [transversePart_add, inner_add_right]
  map_smul' c a := by rw [transversePart_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]

private theorem minusForm_apply (w : Lorentz.Vector) : minusForm w = minusComponent w := (rfl)

private theorem kickForm_apply (q : Transverse) (w : Lorentz.Vector) :
    kickForm q w = ⟪q, transversePart w⟫_ℝ := (rfl)

private theorem hasDerivAt_sqrt (t : ℝ) : HasDerivAt (fun t => √(1 + t ^ 2)) (potential t) t := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  convert ((hasDerivAt_pow 2 t).const_add 1).sqrt h using 1
  rw [potential]; push_cast; field_simp

private theorem tendsto_potential : Tendsto potential atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (√((t ^ 2)⁻¹ + 1))⁻¹) atTop (𝓝 1) := by
    have := (((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop).add_const 1).sqrt.inv₀
      (by simp)
    simpa using this
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : √(1 + t ^ 2) = t * √((t ^ 2)⁻¹ + 1) := by
    rw [← Real.sqrt_sq ht.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
    congr 1; field_simp
  rw [potential, this]; field_simp

/-- The link of the potential centred at the light-cone position `s`. The divided difference of
`√(1 + t²)` is written in its symmetric form, which is continuous at coinciding light-cone
positions. -/
private theorem ofSeparable_eq (q : Transverse) (s : ℝ) (a b : Lorentz.Vector) :
    TMD.GaugeLink.ofSeparable (fun t => potential (t - s)) (fun t => √(1 + (t - s) ^ 2))
      minusForm (kickForm q) a b = Circle.exp (-(⟪q, transversePart (b - a)⟫_ℝ *
      ((minusComponent a - s) + (minusComponent b - s)) /
        (√(1 + (minusComponent a - s) ^ 2) + √(1 + (minusComponent b - s) ^ 2)))) := by
  rw [TMD.GaugeLink.ofSeparable_apply]
  simp only [minusForm_apply, kickForm_apply, potential]
  congr 2
  have ha := Real.sq_sqrt (show 0 ≤ 1 + (minusComponent a - s) ^ 2 by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ 1 + (minusComponent b - s) ^ 2 by positivity)
  have hpa : 0 < √(1 + (minusComponent a - s) ^ 2) := by positivity
  have hpb : 0 < √(1 + (minusComponent b - s) ^ 2) := by positivity
  split_ifs with h
  · rw [← h]; field_simp
  · have h' := sub_ne_zero.2 (Ne.symm h)
    rw [div_eq_div_iff h' (by positivity)]
    linear_combination ⟪q, transversePart (b - a)⟫_ℝ * (hb - ha)

/-- The gauge link of the model. For a spectator at `s`, it is the link of the abelian potential
`A(z) · w = φ(z⁻ - s⁻) q · w_T` with `φ(t) = t / √(1 + t²)`. The field strength is
`φ'(z⁻ - s⁻) = (1 + (z⁻ - s⁻)²)^(-3/2)` times `q`, so it is centred on the spectator and dies out at
light-cone infinity, where the potential tends to the pure gauge `q`. -/
def gaugeLink (q : Transverse) : TMD.GaugeLink Lorentz.Vector C(ℝ × Transverse, Circle) where
  toFun a b := ⟨fun s => Circle.exp (-(⟪q, transversePart (b - a)⟫_ℝ *
      ((minusComponent a - s.1) + (minusComponent b - s.1)) /
        (√(1 + (minusComponent a - s.1) ^ 2) + √(1 + (minusComponent b - s.1) ^ 2)))), by
    have (s : ℝ × Transverse) : √(1 + (minusComponent a - s.1) ^ 2) +
      √(1 + (minusComponent b - s.1) ^ 2) ≠ 0 := by positivity
    fun_prop (disch := exact this _)⟩
  toFun_swap_eq_inv' a b := by
    ext1 s
    simp only [ContinuousMap.coe_mk, inv_apply, ← ofSeparable_eq]
    exact TMD.GaugeLink.apply_swap_eq_inv _ _ _
  toFun_mul_toFun' a b m hm := by
    ext1 s
    simp only [ContinuousMap.coe_mk, mul_apply, ← ofSeparable_eq]
    exact TMD.GaugeLink.apply_mul_apply_of_mem_segment _ hm

/-- The straight link from `a` to `b` for a spectator at `s`. -/
theorem gaugeLink_apply (q : Transverse) (a b : Lorentz.Vector) (s : ℝ × Transverse) :
    gaugeLink q a b s = Circle.exp (-(⟪q, transversePart (b - a)⟫_ℝ *
      ((minusComponent a - s.1) + (minusComponent b - s.1)) /
        (√(1 + (minusComponent a - s.1) ^ 2) + √(1 + (minusComponent b - s.1) ^ 2)))) := (rfl)

private theorem pathLink_gaugeLink_apply (q : Transverse) (l : List Lorentz.Vector)
    (s : ℝ × Transverse) :
    (gaugeLink q).pathLink l s = (TMD.GaugeLink.ofSeparable (fun t => potential (t - s.1))
      (fun t => √(1 + (t - s.1) ^ 2)) minusForm (kickForm q)).pathLink l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [TMD.GaugeLink.pathLink_cons_cons, TMD.GaugeLink.pathLink_cons_cons, mul_apply, ih,
        gaugeLink_apply, ofSeparable_eq]

/-- Translating both ends of a link along the null plane is translating the spectator back. -/
private theorem gaugeLink_add_add (q : Transverse) (a b : Lorentz.Vector) (c s : ℝ × Transverse) :
    gaugeLink q (a + ofLightFront 0 c.1 c.2) (b + ofLightFront 0 c.1 c.2) s =
      gaugeLink q a b (s - c) := by
  have h (x : ℝ) : x + c.1 - s.1 = x - (s.1 - c.1) := by ring
  rw [gaugeLink_apply, gaugeLink_apply, add_sub_add_right_eq_sub]
  simp only [minusComponent_add, minusComponent_ofLightFront, h, Prod.fst_sub]

/-! ### Wave packets of the spectator -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]

private instance : (volume : Measure (ℝ × Transverse)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The Gaussian `exp(-b (s⁻² + s_T²))` on the null plane. -/
def gauss (b : ℝ) (s : ℝ × Transverse) : ℝ := Real.exp (-b * (s.1 ^ 2 + ‖s.2‖ ^ 2))

theorem gauss_def (b : ℝ) (s : ℝ × Transverse) :
    gauss b s = Real.exp (-b * (s.1 ^ 2 + ‖s.2‖ ^ 2)) := (rfl)

theorem gauss_pos (b : ℝ) (s : ℝ × Transverse) : 0 < gauss b s := Real.exp_pos _

theorem gauss_nonneg (b : ℝ) (s : ℝ × Transverse) : 0 ≤ gauss b s := (gauss_pos b s).le

@[fun_prop]
theorem continuous_gauss (b : ℝ) : Continuous (gauss b) := by unfold gauss; fun_prop

/-- The Fourier transform of the Gaussian. -/
theorem integral_phase_mul_gauss {b : ℝ} (hb : 0 < b) (w : ℝ × Transverse) :
    ∫ z : ℝ × Transverse, Complex.exp (↑(w.1 * z.1 + ⟪w.2, z.2⟫_ℝ) * Complex.I) * (gauss b z : ℂ) =
      (Real.pi / b : ℂ) ^ (3 / 2 : ℂ) * (gauss (4 * b)⁻¹ w : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    Complex.I (WithLp.toLp 2 w)
  have hn (v : ℝ × Transverse) : ‖WithLp.toLp 2 v‖ ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  have hr : Module.finrank ℝ (WithLp 2 (ℝ × Transverse)) = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Transverse)).finrank_eq]; simp
  rw [← (WithLp.volume_preserving_toLp ℝ Transverse).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × Transverse)).measurableEmbedding, hr] at h
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [gauss, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.ofReal_pow, hn]
    congr 1
    simp [WithLp.prod_inner_apply]
    ring
  · simp only [gauss, Complex.ofReal_exp, ← Complex.ofReal_pow, hn]
    congr 2
    simp; field_simp; ring

theorem integral_gauss {b : ℝ} (hb : 0 < b) :
    (∫ z : ℝ × Transverse, (gauss b z : ℂ)) = (Real.pi / b : ℂ) ^ (3 / 2 : ℂ) := by
  have h := integral_phase_mul_gauss hb 0
  simpa [gauss] using h

theorem integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable (gauss b) := by
  by_contra h
  have h1 := integral_gauss hb
  rw [integral_complex_ofReal, integral_undef h] at h1
  rw [Complex.ofReal_zero, eq_comm, Complex.cpow_eq_zero_iff] at h1
  simp [Real.pi_ne_zero, hb.ne'] at h1

private theorem memLp_packet (a : ℝ × Transverse) (e : E) :
    MemLp (fun s => (gauss 1 (s - a) : ℂ) • e) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  refine (((integrable_gauss two_pos).comp_sub_right a).mul_const (‖e‖ ^ 2)).congr
    (ae_of_all _ fun s => ?_)
  beta_reduce
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (gauss_nonneg _ _), mul_pow]
  congr 1
  simp only [gauss, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The states of the spectator: square-integrable functions of its position `(s⁻, s_T)` in the null
plane, with values in the space `E` of its internal states. -/
abbrev SpectatorSpace (E : Type*) [NormedAddCommGroup E] : Type _ :=
  Lp E 2 (volume : Measure (ℝ × Transverse))

/-- The state of a spectator in the Gaussian wave packet `exp(-(s - a)²)` centred at the point `a`
of the null plane, with internal state `e`. -/
def packet (a : ℝ × Transverse) : E →ₗ[ℂ] SpectatorSpace E where
  toFun e := (memLp_packet a e).toLp _
  map_add' e e' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun s => smul_add _ _ _)
  map_smul' c e := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun s => smul_comm _ _ _)

/-- The wave function of a wave packet. -/
theorem coeFn_packet (a : ℝ × Transverse) (e : E) :
    packet a e =ᵐ[volume] fun s => (gauss 1 (s - a) : ℂ) • e := (memLp_packet a e).coeFn_toLp

/-- The overlap of two wave packets at separation `z`, with a phase `u` between them. -/
private theorem inner_packet (u : C(ℝ × Transverse, Circle)) (z : ℝ × Transverse) (e e' : E) :
    ⟪packet (-((2⁻¹ : ℝ) • z)) e, phaseMul u (packet ((2⁻¹ : ℝ) • z) e')⟫_ℂ =
      gauss 2⁻¹ z * (∫ s, (u s : ℂ) * gauss 2 s) * ⟪e, e'⟫_ℂ := by
  rw [inner_phaseMul, mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_packet (-((2⁻¹ : ℝ) • z)) e, coeFn_packet ((2⁻¹ : ℝ) • z) e'] with s h h'
  have hg : gauss 1 (s - -((2⁻¹ : ℝ) • z)) * gauss 1 (s - (2⁻¹ : ℝ) • z) =
      gauss 2⁻¹ z * gauss 2 s := by
    simp only [gauss, ← Real.exp_add]
    congr 1
    have hp := parallelogram_law_with_norm ℝ s.2 ((2⁻¹ : ℝ) • z.2)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hp
    simp only [sub_neg_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    linear_combination -hp
  rw [h, h', inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hg' := congrArg (fun x : ℝ => (x : ℂ)) hg
  push_cast at hg'
  linear_combination ((u s : ℂ) * ⟪e, e'⟫_ℂ) * hg'

/-- Translation of the spectator by a vector `c` of the null plane. -/
def translate (c : ℝ × Transverse) : SpectatorSpace E →ₗᵢ[ℂ] SpectatorSpace E :=
  Lp.compMeasurePreservingₗᵢ ℂ (· - c) (measurePreserving_sub_right volume c)

/-- Translation moves the argument of the wave function. -/
theorem coeFn_translate (c : ℝ × Transverse) (f : SpectatorSpace E) :
    translate c f =ᵐ[volume] fun s => f (s - c) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume c)

/-- Translations move the centre of a wave packet. -/
theorem translate_packet (a c : ℝ × Transverse) (e : E) :
    translate c (packet a e) = packet (a + c) e := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate c (packet a e), coeFn_packet (a + c) e,
    (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae (coeFn_packet a e)]
    with s h h' h''
  rw [h, h', h'', sub_sub, add_comm c]

private theorem phaseMul_translate {u u' : C(ℝ × Transverse, Circle)} {c : ℝ × Transverse}
    (h : ∀ s, u' s = u (s - c)) (f : SpectatorSpace E) :
    phaseMul u' (translate c f) = translate c (phaseMul u f) := by
  obtain rfl : u' = u.comp ⟨(· - c), by fun_prop⟩ := ContinuousMap.ext h
  exact phaseMul_compMeasurePreservingₗᵢ _ (measurePreserving_sub_right volume c) u f

/-! ### The quark field -/

/-- The translations of a target with states `ι` and momentum `p`, which act by the phase
`exp(i p · c)`. -/
def translationRep (ι : Type*) (p : Lorentz.Vector) :
    Representation ℂ (Multiplicative Lorentz.Vector) (ι → ℂ) where
  toFun c := Complex.exp (↑⟪p, c.toAdd⟫ₘ * Complex.I) • LinearMap.id
  map_one' := by ext1 w; simp
  map_mul' a b := by
    ext1 w
    simp [smul_smul, ← Complex.exp_add, add_mul, add_comm]

omit [Fintype ι] in
/-- A translation acts on every target state by the same phase. -/
theorem translationRep_apply (p : Lorentz.Vector) (c : Lorentz.Vector) (w : ι → ℂ) :
    translationRep ι p (Multiplicative.ofAdd c) w = Complex.exp (↑⟪p, c⟫ₘ * Complex.I) • w := (rfl)

/-- The target state with label `α` and momentum `p`. -/
def targetState [DecidableEq ι] (p : Lorentz.Vector) (α : ι) :
    MomentumEigenstate (translationRep ι p) p :=
  ⟨Pi.single α 1, fun a => translationRep_apply p a _⟩

omit [Fintype ι] in
@[simp]
theorem val_targetState [DecidableEq ι] (p : Lorentz.Vector) (α : ι) :
    (targetState p α).val = Pi.single α 1 := (rfl)

/-- The amplitude to remove a quark, bilinear in the target state and the test functional of the
quark spin. -/
private def amplitude (u : ι × Fin 4 → E) : (ι → ℂ) →ₗ[ℂ] QuarkSpinor E :=
  LinearMap.mk₂ ℂ (fun w ℓ => ∑ a, (w a.1 * ℓ (chiralBasis a.2)) • u a)
    (fun w w' ℓ => by simp [add_mul, add_smul, Finset.sum_add_distrib])
    (fun c w ℓ => by simp [mul_assoc, mul_smul, Finset.smul_sum])
    (fun w ℓ ℓ' => by simp [mul_add, add_smul, Finset.sum_add_distrib])
    (fun c w ℓ => by simp [mul_left_comm _ c, mul_smul, Finset.smul_sum])

private theorem amplitude_single [DecidableEq ι] (u : ι × Fin 4 → E) (α : ι) (i : Fin 4) :
    amplitude u (Pi.single α 1) (chiralBasis.coord i) = u (α, i) := by
  simp only [amplitude, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single (α, i)]
  · simp
  · rintro ⟨β, j⟩ _ h
    by_cases hβ : β = α
    · subst hβ
      have : j ≠ i := fun h' => h (by rw [h'])
      simp [this]
    · simp [hβ]
  · simp

/-- The quark field of the model. Applied at `a` to the target state `α`, its spin component `i`
leaves the spectator in the wave packet centred at the null-plane coordinates of `a`, with internal
state `u (α, i)`. -/
def quarkField (p : Lorentz.Vector) (u : ι × Fin 4 → E) (_ : Unit) (a : Lorentz.Vector) :
    (ι → ℂ) →ₗ[ℂ] QuarkSpinor (SpectatorSpace E) :=
  Complex.exp (-(↑⟪p, a⟫ₘ * Complex.I)) •
    (amplitude u).compr₂ (packet (minusComponent a, transversePart a))

private theorem quarkField_apply (p : Lorentz.Vector) (u : ι × Fin 4 → E) (f : Unit)
    (a : Lorentz.Vector) (w : ι → ℂ) (ℓ : Module.Dual ℂ Dirac) :
    quarkField p u f a w ℓ = Complex.exp (-(↑⟪p, a⟫ₘ * Complex.I)) •
      packet (minusComponent a, transversePart a) (amplitude u w ℓ) := (rfl)

/-- The spin component `i` of the quark field on the target state `α`. -/
theorem quarkField_single_coord [DecidableEq ι] (p : Lorentz.Vector) (u : ι × Fin 4 → E) (f : Unit)
    (a : Lorentz.Vector) (α : ι) (i : Fin 4) :
    quarkField p u f a (Pi.single α 1) (chiralBasis.coord i) =
      Complex.exp (-(↑⟪p, a⟫ₘ * Complex.I)) •
        packet (minusComponent a, transversePart a) (u (α, i)) := by
  rw [quarkField_apply, amplitude_single]

/-- The model is covariant under the translations of the null plane. -/
theorem isNullPlaneCovariant (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E) (f : Unit) :
    IsNullPlaneCovariant (gaugeLink q) phaseMul (quarkField p u) f (translationRep ι p)
      translate where
  link_add c a b ξ := phaseMul_translate (gaugeLink_add_add q a b c) ξ
  field_add c a w ℓ := by
    rw [quarkField_apply, quarkField_apply, translationRep_apply, map_smul,
      LinearMap.smul_apply, map_smul, map_smul, translate_packet, smul_smul, ← Complex.exp_add]
    simp only [minusComponent_add, minusComponent_ofLightFront, transversePart_add,
      transversePart_ofLightFront, map_add]
    congr 2
    push_cast
    ring

/-! ### The limit of the staple -/

local notation "E[" i "," j "]" =>
  Matrix.toLin chiralBasis chiralBasis (Matrix.single i j (1 : ℂ))

/-- As the cutoff of the legs is removed, the link along the future-pointing staple from `a` to `b`
tends to the phase `exp(-i q · (b_T - a_T))`, for every position of the spectator. -/
theorem tendsto_pathLink_gaugeLink (q : Transverse) (a b : Lorentz.Vector) (s : ℝ × Transverse) :
    Tendsto (fun Λ : ℝ => (gaugeLink q).pathLink
      (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ a b) s) atTop
      (𝓝 (Circle.exp (-⟪q, transversePart (b - a)⟫_ℝ))) := by
  have h := TMD.LinkPath.tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable
    (n := ofLightFront 0 1 0) (φ := fun t => potential (t - s.1))
    (Ψ := fun t => √(1 + (t - s.1) ^ 2)) (f := minusForm) (g := kickForm q)
    (fun t => (hasDerivAt_sqrt (t - s.1)).comp_sub_const t s.1)
    (tendsto_potential.comp (tendsto_atTop_add_const_right _ (-s.1) tendsto_id))
    (by simp [minusForm_apply]) (by simp [kickForm_apply]) a b
  simp only [pathLink_gaugeLink_apply]
  rwa [mul_one, kickForm_apply] at h

/-- The gauge link of the model is flat at light-cone infinity. -/
theorem isAsymptoticallyFlat (q : Transverse) (S : Set Lorentz.Vector) :
    TMD.LinkPath.stapleFuture.IsAsymptoticallyFlat (gaugeLink q)
      (phaseMul (E := E) (p := 2) (μ := volume)) (ofLightFront 0 1 0) S := by
  refine TMD.LinkPath.isAsymptoticallyFlat_iff.2 fun a _ b _ c _ ξ => ?_
  suffices h : ∀ s, _ by
    simpa only [map_one, LinearIsometryEquiv.coe_one, id_eq] using tendsto_phaseMul (v := 1) h ξ
  intro s
  have h := ((tendsto_pathLink_gaugeLink q a b s).mul (tendsto_pathLink_gaugeLink q b c s)).mul
    (tendsto_pathLink_gaugeLink q c a s)
  rw [← Circle.exp_add, ← Circle.exp_add, show -⟪q, transversePart (b - a)⟫_ℝ +
    -⟪q, transversePart (c - b)⟫_ℝ + -⟪q, transversePart (a - c)⟫_ℝ = 0 by
      simp only [transversePart_sub, inner_sub_right]; ring, Circle.exp_zero] at h
  simpa only [mul_apply, one_apply] using h

/-- The staple link between the field points at separation `z`. -/
private def stapleLink (q : Transverse) (Λ : ℝ) (z : ℝ × Transverse) : C(ℝ × Transverse, Circle) :=
  (gaugeLink q).pathLink (TMD.LinkPath.stapleFuture.cutoffPath (ofLightFront 0 1 0) Λ
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)))

private theorem stapleLink_apply (q : Transverse) (Λ : ℝ) (z s : ℝ × Transverse) :
    stapleLink q Λ z s = Circle.exp (-(⟪q, z.2⟫_ℝ *
      ((-(z.1 / 2) + Λ - s.1) + (z.1 / 2 + Λ - s.1)) /
        (√(1 + (-(z.1 / 2) + Λ - s.1) ^ 2) + √(1 + (z.1 / 2 + Λ - s.1) ^ 2)))) := by
  have hg (c : ℝ) : kickForm q (c • ofLightFront 0 1 0) = 0 := by simp [kickForm_apply]
  rw [stapleLink, pathLink_gaugeLink_apply, TMD.LinkPath.cutoffPath_stapleFuture,
    TMD.GaugeLink.pathLink_staplePath_eq_transverseLink_of_legs_eq_one,
    TMD.GaugeLink.transverseLink_def, ofSeparable_eq]
  · have hz : (2 : ℝ)⁻¹ • z.2 + (2 : ℝ)⁻¹ • z.2 = z.2 := by module
    have hb : -(z.1 / 2) + Λ + z.1 - s.1 = z.1 / 2 + Λ - s.1 := by ring
    simp [hz, hb]
  · exact TMD.GaugeLink.ofSeparable_apply_eq_one_of_apply_sub_eq_zero _ _ _ _
      (by rw [add_sub_cancel_left, hg])
  · refine TMD.GaugeLink.ofSeparable_apply_eq_one_of_apply_sub_eq_zero _ _ _ _ ?_
    rw [show ∀ x y v : Lorentz.Vector, y - (x + v + (y - x)) = (-1 : ℝ) • v by intros; module,
      smul_smul, hg]

private theorem tendsto_stapleLink (q : Transverse) (z s : ℝ × Transverse) :
    Tendsto (fun Λ => stapleLink q Λ z s) atTop (𝓝 (Circle.exp (-⟪q, z.2⟫_ℝ))) := by
  have h := tendsto_pathLink_gaugeLink q (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) s
  rwa [transversePart_sub, transversePart_ofLightFront, transversePart_ofLightFront,
    show (2 : ℝ)⁻¹ • z.2 - -((2 : ℝ)⁻¹ • z.2) = z.2 by module] at h

private theorem quarkLightFrontProfile_eq [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (f : Unit) (Λ : ℝ) (a b : ι × Fin 4) (z : ℝ × Transverse) :
    quarkLightFrontProfile (gaugeLink q) phaseMul (quarkField p u) E[a.2,b.2] f
        TMD.LinkPath.stapleFuture Λ (targetState p a.1) (targetState p b.1) z =
      Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
        (gauss 2⁻¹ z * (∫ s, (stapleLink q Λ z s : ℂ) * gauss 2 s) * ⟪u a, u b⟫_ℂ) := by
  have h1 : (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))) =
      -(ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) := by
    rw [← neg_one_smul ℝ (ofLightFront _ _ _), ← ofLightFront_smul]
    simp
  have hp : ⟪p, ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)⟫ₘ =
      (plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) / 2 := by
    rw [minkowskiProduct_symm, minkowskiProduct_ofLightFront_left, real_inner_smul_left,
      real_inner_comm]
    ring
  rw [quarkLightFrontProfile_single, val_targetState, val_targetState, quarkField_single_coord,
    quarkField_single_coord, map_smul, inner_smul_left, inner_smul_right]
  have hz : ((z.1 / 2, (2 : ℝ)⁻¹ • z.2) : ℝ × Transverse) = (2⁻¹ : ℝ) • z := by
    ext1 <;> simp; ring
  have hz' : ((-(z.1 / 2), -((2 : ℝ)⁻¹ • z.2)) : ℝ × Transverse) = -((2⁻¹ : ℝ) • z) := by
    rw [← hz, Prod.neg_mk]
  simp only [minusComponent_ofLightFront, transversePart_ofLightFront, hz, hz']
  rw [← mul_assoc]
  refine congrArg₂ _ ?_ (inner_packet _ z _ _)
  rw [h1, map_neg, hp, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The light-front profiles of the model with the legs of the staple at light-cone infinity. The
factor `exp(-i q · z_T)` is the phase of the staple. -/
def limitProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E) (z : ℝ × Transverse) :
    Matrix (ι × Fin 4) (ι × Fin 4) ℂ := Matrix.of fun a b =>
  Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
    (gauss 2⁻¹ z * ((Circle.exp (-⟪q, z.2⟫_ℝ) : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ)) *
      ⟪u a, u b⟫_ℂ)

omit [Fintype ι] in
theorem limitProfile_apply (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (z : ℝ × Transverse) (a b : ι × Fin 4) :
    limitProfile q p u z a b =
      Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
        (gauss 2⁻¹ z * ((Circle.exp (-⟪q, z.2⟫_ℝ) : ℂ) * (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ)) *
          ⟪u a, u b⟫_ℂ) := (rfl)

private theorem norm_phase_mul_gauss_le (w : C(ℝ × Transverse, Circle)) (s : ℝ × Transverse) :
    ‖(w s : ℂ) * gauss 2 s‖ ≤ gauss 2 s := by
  simp [abs_of_nonneg (gauss_nonneg 2 s)]

private theorem aestronglyMeasurable_phase_mul_gauss (w : C(ℝ × Transverse, Circle)) :
    AEStronglyMeasurable fun s : ℝ × Transverse => (w s : ℂ) * gauss 2 s :=
  (by fun_prop : Continuous fun s : ℝ × Transverse =>
    (w s : ℂ) * gauss 2 s).aestronglyMeasurable

private theorem norm_integral_le (w : C(ℝ × Transverse, Circle)) :
    ‖∫ s, (w s : ℂ) * gauss 2 s‖ ≤ ∫ s, gauss 2 s :=
  norm_integral_le_of_norm_le (integrable_gauss two_pos) (ae_of_all _ (norm_phase_mul_gauss_le w))

private theorem norm_profile_le [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (f : Unit) (Λ : ℝ) (a b : ι × Fin 4) (z : ℝ × Transverse) :
    ‖quarkLightFrontProfile (gaugeLink q) phaseMul (quarkField p u) E[a.2,b.2] f
        TMD.LinkPath.stapleFuture Λ (targetState p a.1) (targetState p b.1) z‖ ≤
      gauss 2⁻¹ z * ((∫ s, gauss 2 s) * (∑ c, ‖u c‖) ^ 2) := by
  rw [quarkLightFrontProfile_eq, ← neg_mul, ← Complex.ofReal_neg, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (gauss_nonneg _ _), mul_assoc]
  have hu (c) : ‖u c‖ ≤ ∑ c, ‖u c‖ :=
    Finset.single_le_sum (f := fun c => ‖u c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  refine mul_le_mul_of_nonneg_left (mul_le_mul (norm_integral_le _) ?_ (norm_nonneg _)
    (integral_nonneg fun s => gauss_nonneg 2 s)) (gauss_nonneg _ _)
  rw [sq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hu a) (hu b) (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

private theorem continuous_integral_stapleLink (q : Transverse) (Λ : ℝ) :
    Continuous fun z => ∫ s, (stapleLink q Λ z s : ℂ) * gauss 2 s := by
  refine continuous_of_dominated (bound := gauss 2)
    (fun z => aestronglyMeasurable_phase_mul_gauss _)
    (fun z => ae_of_all _ (norm_phase_mul_gauss_le _)) (integrable_gauss two_pos)
    (ae_of_all _ fun s => ?_)
  simp only [stapleLink_apply, Circle.coe_exp]
  have (z : ℝ × Transverse) : √(1 + (-(z.1 / 2) + Λ - s.1) ^ 2) +
    √(1 + (z.1 / 2 + Λ - s.1) ^ 2) ≠ 0 := by positivity
  fun_prop (disch := exact this _)

/-- **The correlator of the model converges as the cutoff of the staple is removed**, with a common
integrable bound. -/
theorem isCutoffLimit [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (f : Unit) :
    IsCutoffLimit (gaugeLink q) phaseMul (quarkField p u) f TMD.LinkPath.stapleFuture
      (targetState p) (limitProfile q p u) where
  integrable Λ α β := by
    rw [forall_integrable_quarkLightFrontProfile_iff]
    intro i j
    refine Integrable.mono' ((integrable_gauss (inv_pos.2 two_pos)).mul_const _) ?_
      (ae_of_all _ (norm_profile_le q p u f Λ (α, i) (β, j)))
    rw [funext (quarkLightFrontProfile_eq q p u f Λ (α, i) (β, j))]
    have := continuous_integral_stapleLink q Λ
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  tendsto a b z := by
    simp only [quarkLightFrontProfile_eq, limitProfile, Matrix.of_apply]
    refine ((Tendsto.const_mul _ ?_).mul_const _).const_mul _
    have hN := integral_gauss two_pos
    rw [Complex.ofReal_ofNat] at hN
    rw [← hN, ← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (gauss 2)
      (Eventually.of_forall fun Λ => aestronglyMeasurable_phase_mul_gauss _)
      (Eventually.of_forall fun Λ => ae_of_all _ (norm_phase_mul_gauss_le _))
      (integrable_gauss two_pos) (ae_of_all _ fun s => ?_)
    exact (((by fun_prop : Continuous ((↑) : Circle → ℂ)).tendsto _).comp
      (tendsto_stapleLink q z s)).mul_const _
  dominated := ⟨_, (integrable_gauss (inv_pos.2 two_pos)).mul_const _,
    Eventually.of_forall fun Λ a b => ae_of_all _ (norm_profile_le q p u f Λ a b)⟩
  continuousAt_zero a b := by
    simp only [limitProfile, Matrix.of_apply, Circle.coe_exp]
    fun_prop

/-- The momentum distribution of the quark in the model with the staple at light-cone infinity, up
to normalization. It is a Gaussian in `x p⁺ - p⁺` and in `k_T - p_T + q`: the staple displaces the
transverse momentum by `-q`. -/
def momentumDensity (q : Transverse) (p : Lorentz.Vector) (x : ℝ) (kT : Transverse) : ℝ :=
  Real.pi ^ 3 * gauss 2⁻¹ (x * plusComponent p - plusComponent p, kT - transversePart p + q)

theorem momentumDensity_def (q : Transverse) (p : Lorentz.Vector) (x : ℝ) (kT : Transverse) :
    momentumDensity q p x kT = Real.pi ^ 3 *
      gauss 2⁻¹ (x * plusComponent p - plusComponent p, kT - transversePart p + q) := (rfl)

theorem momentumDensity_pos (q : Transverse) (p : Lorentz.Vector) (x : ℝ) (kT : Transverse) :
    0 < momentumDensity q p x kT := mul_pos (pow_pos Real.pi_pos 3) (gauss_pos _ _)

omit [Fintype ι] in
/-- The limiting profiles in momentum space. -/
theorem lightFrontFourier_limitProfile (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (x : ℝ) (kT : Transverse) (a b : ι × Fin 4) :
    lightFrontFourier (x * plusComponent p) kT (fun z => limitProfile q p u z a b) =
      momentumDensity q p x kT * ⟪u a, u b⟫_ℂ := by
  have h := integral_phase_mul_gauss (inv_pos.2 two_pos)
    (x * plusComponent p - plusComponent p, -(kT - transversePart p + q))
  have hpi : (Real.pi / 2 : ℂ) ^ (3 / 2 : ℂ) * (Real.pi / ((2⁻¹ : ℝ) : ℂ)) ^ (3 / 2 : ℂ) =
      (Real.pi : ℂ) ^ 3 := by
    have h1 : ((Real.pi / 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) * ((Real.pi * 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) =
        ((Real.pi ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul_cpow (by positivity), ← Complex.ofReal_mul]
      congr 2; ring
    have h2 : ((Real.pi ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ) = (Real.pi : ℂ) ^ 3 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast_mul Real.pi_pos.le]
      norm_num
    rw [← h2, ← h1]
    push_cast
    simp [div_eq_mul_inv]
  have hg : gauss (4 * 2⁻¹)⁻¹
      (x * plusComponent p - plusComponent p, -(kT - transversePart p + q)) =
      gauss 2⁻¹ (x * plusComponent p - plusComponent p, kT - transversePart p + q) := by
    simp only [gauss, norm_neg]; norm_num
  rw [hg] at h
  rw [momentumDensity_def, Complex.ofReal_mul, Complex.ofReal_pow, ← hpi,
    mul_assoc _ _ (gauss _ _ : ℂ), ← h,
    lightFrontFourier_def, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [limitProfile, Matrix.of_apply, Circle.coe_exp]
  have he : Complex.exp (↑(x * plusComponent p * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) *
      Complex.exp (-(↑(plusComponent p * z.1 - ⟪transversePart p, z.2⟫_ℝ) * Complex.I)) *
      Complex.exp (↑(-⟪q, z.2⟫_ℝ) * Complex.I) =
      Complex.exp (↑((x * plusComponent p - plusComponent p) * z.1 +
        ⟪-(kT - transversePart p + q), z.2⟫_ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [inner_neg_left, inner_add_left, inner_sub_left]
    push_cast; ring
  rw [← he]
  ring

/-! ### The correlator -/

/-- The forward quark correlator of the model between the target states `α` and `β`, with the legs
of the future-pointing staple cut off at `Λ`. -/
def correlator [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) : ℂ :=
  regularQuarkCorrelator (gaugeLink q) (phaseMul (E := E) (p := 2) (μ := volume))
    (quarkField p u) A () TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β)
    ((isCutoffLimit q p u ()).integrable Λ α β A) x kT

theorem correlator_def [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector) (u : ι × Fin 4 → E)
    (A : Module.End ℂ Dirac) (Λ : ℝ) (α β : ι) (x : ℝ) (kT : Transverse) :
    correlator q p u A Λ α β x kT =
      regularQuarkCorrelator (gaugeLink q) (phaseMul (E := E) (p := 2) (μ := volume))
        (quarkField p u) A () TMD.LinkPath.stapleFuture Λ (targetState p α) (targetState p β)
        ((isCutoffLimit q p u ()).integrable Λ α β A) x kT := (rfl)

/-- The limit of the correlator as the cutoff of the staple is removed. -/
theorem tendsto_correlator [DecidableEq ι] (q : Transverse) (p : Lorentz.Vector)
    (u : ι × Fin 4 → E) (A : Module.End ℂ Dirac) (α β : ι) (x : ℝ) (kT : Transverse) :
    Tendsto (fun Λ => correlator q p u A Λ α β x kT) atTop (𝓝 ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
      ∑ i, ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j *
        (momentumDensity q p x kT * ⟪u (α, i), u (β, j)⟫_ℂ))) := by
  have h := (isCutoffLimit q p u ()).tendsto_regularQuarkCorrelator A α β x kT
  simp only [lightFrontFourier_limitProfile] at h
  exact h

end EpsilonEridani.Particles.Parton.GTMD.SpectatorModel

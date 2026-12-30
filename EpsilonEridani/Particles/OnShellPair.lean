/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Physlib.Relativity.Causality.TimeLike

/-!
# Two momenta on a common mass shell

`OnShellPair d M` is a pair of momenta `p`, `p'` on the mass shell `⟪p, p⟫ₘ = ⟪p', p'⟫ₘ = M²` in
`d + 1`-dimensional Minkowski space: the incoming and outgoing momenta of an elastic transition
`h(p) → h(p')` of a particle of mass `M`. It is the common base of the off-forward kinematics
`EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics` of generalized parton distributions,
which adds a light-like direction and positive plus-momenta, and of the elastic kinematics
`EpsilonEridani.Particles.Hadron.GravitationalFormFactors.ElasticKinematics` of gravitational
form factors, which adds positive energies.

The derived vectors are the average momentum `P = (p + p') / 2` (`avgMomentum`) and the momentum
transfer `Δ = p' - p` (`delta`), with the invariant `t = Δ²` (`tMom`). Every Minkowski pairing
among `p`, `p'`, `P`, `Δ` is a function of `M²` and `t`: `Δ² = t`, `P · Δ = 0`, `P² = M² - t / 4`,
`p · p' = M² - t / 2`, `p · Δ = -t / 2`, `p' · Δ = t / 2` and `P · p = P · p' = M² - t / 4`.
They are the identities for two vectors of equal Minkowski square of
`EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions`. Pairings are
stated with the arguments in the order `P`, `p`, `p'`, `Δ`; the other order follows from
`Lorentz.Vector.minkowskiProduct_symm`, except for `P · Δ = 0`, which is stated in both orders.
The squares and `P · Δ = 0` are `@[simp]`; the other pairings are rewrite lemmas, since `simp`
cannot reorient a pairing. A vector orthogonal to `P` and `Δ` is orthogonal to `p` and `p'`
(`minkowskiProduct_p_eq_zero_of_spectator`, `minkowskiProduct_pPrime_eq_zero_of_spectator`).

The spatial part of `P` is the average of those of `p` and `p'` (`spatialPart_avgMomentum_eq`),
and under a Lorentz transformation `Λ` of the pair, `P`, `Δ` and `t` transform accordingly:
`P` and `Δ` are carried by `Λ` (`avgMomentum_eq_of_smul`, `delta_eq_of_smul`) and `t` is invariant
(`tMom_eq_of_smul`). The transfer vanishes exactly in the forward direction `p = p'`
(`delta_eq_zero_iff`), where the average momentum is the momentum itself
(`avgMomentum_eq_p_of_p_eq_pPrime`).
Exchanging the momenta (`swap`) preserves `P` and `t` and negates `Δ`. Reflecting both momenta in
the hyperplane orthogonal to a vector `e` (`reflect`) reflects `P` and `Δ` and preserves `t`
(`tMom_reflect`). A reflection orthogonal to `P` and `Δ` fixes the pair (`reflect_eq_self`), and
the one in a non-null `Δ` exchanges the momenta (`reflect_delta`).

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41
  (arXiv:hep-ph/0307382), §3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles

open Lorentz Lorentz.Vector
open scoped InnerProductSpace

/-- Two momenta `p`, `p'` on the mass shell of a particle of mass `M` in `d + 1`-dimensional
Minkowski space, the incoming and outgoing momenta of an elastic transition `h(p) → h(p')`. -/
@[ext]
structure OnShellPair (d : ℕ) (M : ℝ) where
  /-- The incoming momentum. -/
  p : Vector d
  /-- The outgoing momentum. -/
  pPrime : Vector d
  /-- The incoming momentum is on the mass shell. -/
  minkowskiProduct_p_self : ⟪p, p⟫ₘ = M ^ 2
  /-- The outgoing momentum is on the mass shell. -/
  minkowskiProduct_pPrime_self : ⟪pPrime, pPrime⟫ₘ = M ^ 2

namespace OnShellPair

attribute [simp] minkowskiProduct_p_self minkowskiProduct_pPrime_self

variable {d : ℕ} {M : ℝ} (K : OnShellPair d M)

/-- Every nonzero vector orthogonal to the incoming momentum of a nonzero-mass pair is
spacelike. -/
theorem minkowskiProduct_self_neg_of_orthogonal_p (hm : M ≠ 0) {e : Vector d}
    (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) : ⟪e, e⟫ₘ < 0 :=
  minkowskiProduct_self_neg_of_timeLike_orthogonal
    ((timeLike_iff_norm_sq_pos _).2 (by rw [K.minkowskiProduct_p_self]; positivity)) he
    (by simpa [minkowskiProduct_symm] using hp)

/-- The average momentum `P = (p + p') / 2`. -/
def avgMomentum : Vector d := (2⁻¹ : ℝ) • (K.p + K.pPrime)

lemma avgMomentum_def : K.avgMomentum = (2⁻¹ : ℝ) • (K.p + K.pPrime) := (rfl)

/-- The momentum transfer `Δ = p' - p`. -/
def delta : Vector d := K.pPrime - K.p

lemma delta_def : K.delta = K.pPrime - K.p := (rfl)

/-- The invariant momentum transfer `t = Δ²`. -/
def tMom : ℝ := ⟪K.delta, K.delta⟫ₘ

lemma tMom_def : K.tMom = ⟪K.delta, K.delta⟫ₘ := (rfl)

/-- Exchange the incoming and outgoing momenta. -/
def swap : OnShellPair d M where
  p := K.pPrime
  pPrime := K.p
  minkowskiProduct_p_self := K.minkowskiProduct_pPrime_self
  minkowskiProduct_pPrime_self := K.minkowskiProduct_p_self

@[simp] lemma p_swap : K.swap.p = K.pPrime := (rfl)
@[simp] lemma pPrime_swap : K.swap.pPrime = K.p := (rfl)
@[simp] lemma swap_swap : K.swap.swap = K := by ext <;> simp

@[simp]
lemma avgMomentum_swap : K.swap.avgMomentum = K.avgMomentum := by
  simp [avgMomentum_def, add_comm]

@[simp]
lemma delta_swap : K.swap.delta = -K.delta := by
  simp [delta_def, neg_sub]

@[simp]
lemma tMom_swap : K.swap.tMom = K.tMom := by
  rw [tMom_def, tMom_def, delta_swap, ← neg_one_smul ℝ K.delta, minkowskiProduct_smul_self]
  norm_num

/-- The momentum transfer vanishes exactly in the forward direction `p = p'`. -/
@[simp]
lemma delta_eq_zero_iff : K.delta = 0 ↔ K.p = K.pPrime := by
  rw [delta_def, sub_eq_zero]
  exact eq_comm

/-- In the forward direction `p = p'` the average momentum is the momentum itself, `P = p`. -/
lemma avgMomentum_eq_p_of_p_eq_pPrime (h : K.p = K.pPrime) : K.avgMomentum = K.p := by
  rw [avgMomentum_def, ← h]
  module

/-- The invariant square of the momentum transfer is `t`, `Δ² = t`. -/
@[simp]
lemma minkowskiProduct_delta_self_eq : ⟪K.delta, K.delta⟫ₘ = K.tMom := (rfl)

lemma p_eq_avgMomentum_sub : K.p = K.avgMomentum - (2⁻¹ : ℝ) • K.delta := by
  rw [avgMomentum_def, delta_def]
  module

lemma pPrime_eq_avgMomentum_add : K.pPrime = K.avgMomentum + (2⁻¹ : ℝ) • K.delta := by
  rw [avgMomentum_def, delta_def]
  module

/-- The two momenta have the same Minkowski square. -/
lemma minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self :
    ⟪K.p, K.p⟫ₘ = ⟪K.pPrime, K.pPrime⟫ₘ := by
  rw [K.minkowskiProduct_p_self, K.minkowskiProduct_pPrime_self]

/-- The product of the two momenta is `p · p' = M² - t / 2`. -/
lemma minkowskiProduct_p_pPrime_eq : ⟪K.p, K.pPrime⟫ₘ = M ^ 2 - K.tMom / 2 := by
  rw [tMom_def, delta_def]
  exact minkowskiProduct_eq_of_minkowskiProduct_self_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self

/-- For an elastic transition the average momentum is orthogonal to the transfer, `P · Δ = 0`. -/
@[simp]
lemma minkowskiProduct_avgMomentum_delta_eq_zero : ⟪K.avgMomentum, K.delta⟫ₘ = 0 := by
  rw [avgMomentum_def, delta_def, map_smul, _root_.smul_apply, minkowskiProduct_add_sub_eq,
    K.minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self, sub_self, _root_.smul_zero]

/-- For an elastic transition the transfer is orthogonal to the average momentum, `Δ · P = 0`. -/
@[simp]
lemma minkowskiProduct_delta_avgMomentum_eq_zero : ⟪K.delta, K.avgMomentum⟫ₘ = 0 := by
  rw [minkowskiProduct_symm, minkowskiProduct_avgMomentum_delta_eq_zero]

/-- The invariant mass squared of the average momentum, `P² = M² - t / 4`. -/
@[simp]
lemma minkowskiProduct_avgMomentum_self_eq :
    ⟪K.avgMomentum, K.avgMomentum⟫ₘ = M ^ 2 - K.tMom / 4 := by
  rw [avgMomentum_def, minkowskiProduct_smul_self,
    minkowskiProduct_add_self_eq_of_minkowskiProduct_self_eq K.minkowskiProduct_p_self
      K.minkowskiProduct_pPrime_self, tMom_def, delta_def]
  ring

/-- The incoming momentum paired with the transfer is `p · Δ = -t / 2`. -/
lemma minkowskiProduct_p_delta_eq : ⟪K.p, K.delta⟫ₘ = -K.tMom / 2 := by
  rw [tMom_def, delta_def]
  exact minkowskiProduct_sub_right_eq_neg_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq
    K.minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self

/-- The outgoing momentum paired with the transfer is `p' · Δ = t / 2`. -/
lemma minkowskiProduct_pPrime_delta_eq : ⟪K.pPrime, K.delta⟫ₘ = K.tMom / 2 := by
  rw [tMom_def, delta_def, minkowskiProduct_symm]
  exact minkowskiProduct_sub_left_eq_minkowskiProduct_self_div_two_of_minkowskiProduct_self_eq
    K.minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self

/-- The average momentum paired with the incoming momentum is `P · p = M² - t / 4`. -/
lemma minkowskiProduct_avgMomentum_p_eq : ⟪K.avgMomentum, K.p⟫ₘ = M ^ 2 - K.tMom / 4 := by
  simp [K.p_eq_avgMomentum_sub]

/-- The average momentum paired with the outgoing momentum is `P · p' = M² - t / 4`. -/
lemma minkowskiProduct_avgMomentum_pPrime_eq :
    ⟪K.avgMomentum, K.pPrime⟫ₘ = M ^ 2 - K.tMom / 4 := by
  simp [K.pPrime_eq_avgMomentum_add]

/-- The sum of the two momenta paired with any vector is twice the average momentum paired with
it, `(p + p') · w = 2 P · w`. -/
lemma minkowskiProduct_p_add_pPrime_eq (w : Vector d) :
    ⟪K.p + K.pPrime, w⟫ₘ = 2 * ⟪K.avgMomentum, w⟫ₘ := by
  simp [avgMomentum_def]
  ring

/-- A vector orthogonal to the average momentum `P` and the transfer `Δ` is orthogonal to the
incoming momentum `p = P - Δ / 2`. -/
lemma minkowskiProduct_p_eq_zero_of_spectator {e : Vector d} (hPe : ⟪K.avgMomentum, e⟫ₘ = 0)
    (hΔe : ⟪K.delta, e⟫ₘ = 0) : ⟪K.p, e⟫ₘ = 0 := by
  simp [K.p_eq_avgMomentum_sub, hPe, hΔe]

/-- A vector orthogonal to the average momentum `P` and the transfer `Δ` is orthogonal to the
outgoing momentum `p' = P + Δ / 2`. -/
lemma minkowskiProduct_pPrime_eq_zero_of_spectator {e : Vector d} (hPe : ⟪K.avgMomentum, e⟫ₘ = 0)
    (hΔe : ⟪K.delta, e⟫ₘ = 0) : ⟪K.pPrime, e⟫ₘ = 0 := by
  simp [K.pPrime_eq_avgMomentum_add, hPe, hΔe]

/-- The spatial part of the average momentum is the average of the two spatial momenta. -/
lemma spatialPart_avgMomentum_eq :
    K.avgMomentum.spatialPart = (2⁻¹ : ℝ) • (K.p.spatialPart + K.pPrime.spatialPart) := by
  rw [avgMomentum_def, spatialPart_smul, spatialPart_add]

/-! ### Lorentz transformations of the pair -/

/-- Two pairs related by a Lorentz transformation `Λ`, `p₂ = Λ p₁` and `p₂' = Λ p₁'`, have
average momenta related by it, `P₂ = Λ P₁`. -/
lemma avgMomentum_eq_of_smul {K' : OnShellPair d M} {Λ : LorentzGroup d}
    (hp : K'.p = Λ • K.p) (hp' : K'.pPrime = Λ • K.pPrime) :
    K'.avgMomentum = Λ • K.avgMomentum := by
  rw [avgMomentum_def, avgMomentum_def, hp, hp', smul_comm, Lorentz.Vector.smul_add]

/-- Two pairs related by a Lorentz transformation `Λ`, `p₂ = Λ p₁` and `p₂' = Λ p₁'`, have
transfers related by it, `Δ₂ = Λ Δ₁`. -/
lemma delta_eq_of_smul {K' : OnShellPair d M} {Λ : LorentzGroup d}
    (hp : K'.p = Λ • K.p) (hp' : K'.pPrime = Λ • K.pPrime) : K'.delta = Λ • K.delta := by
  rw [delta_def, delta_def, hp, hp', ← smul_sub]

/-- Two pairs related by a Lorentz transformation `Λ`, `p₂ = Λ p₁` and `p₂' = Λ p₁'`, have the
same `t`. -/
lemma tMom_eq_of_smul {K' : OnShellPair d M} {Λ : LorentzGroup d}
    (hp : K'.p = Λ • K.p) (hp' : K'.pPrime = Λ • K.pPrime) : K'.tMom = K.tMom := by
  rw [tMom_def, tMom_def, K.delta_eq_of_smul hp hp', minkowskiProduct_invariant]

/-! ### Reflections of the pair -/

section Reflection

local notation "η" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := d))

/-- The reflection of the pair in the hyperplane orthogonal to a vector `e`: both momenta are
reflected. For a null `e` it is the pair itself. -/
def reflect (e : Vector d) : OnShellPair d M where
  p := LinearMap.BilinForm.reflection η e K.p
  pPrime := LinearMap.BilinForm.reflection η e K.pPrime
  minkowskiProduct_p_self := by
    rw [minkowskiProduct_reflection_reflection, K.minkowskiProduct_p_self]
  minkowskiProduct_pPrime_self := by
    rw [minkowskiProduct_reflection_reflection, K.minkowskiProduct_pPrime_self]

variable (e : Vector d)

@[simp] lemma p_reflect : (K.reflect e).p = LinearMap.BilinForm.reflection η e K.p := (rfl)

@[simp]
lemma pPrime_reflect : (K.reflect e).pPrime = LinearMap.BilinForm.reflection η e K.pPrime := (rfl)

/-- Reflecting twice in the same vector gives back the pair. -/
@[simp] lemma reflect_reflect : (K.reflect e).reflect e = K := by ext1 <;> simp

/-- Reflecting the pair commutes with exchanging its momenta. -/
@[simp] lemma swap_reflect : (K.reflect e).swap = K.swap.reflect e := (rfl)

@[simp]
lemma avgMomentum_reflect :
    (K.reflect e).avgMomentum = LinearMap.BilinForm.reflection η e K.avgMomentum := by
  simp only [avgMomentum_def, p_reflect, pPrime_reflect, map_smul, map_add]

@[simp] lemma delta_reflect : (K.reflect e).delta = LinearMap.BilinForm.reflection η e K.delta := by
  simp only [delta_def, p_reflect, pPrime_reflect, map_sub]

/-- A reflection preserves the invariant momentum transfer. -/
@[simp] lemma tMom_reflect : (K.reflect e).tMom = K.tMom := by
  rw [tMom_def, tMom_def, delta_reflect, minkowskiProduct_reflection_reflection]

variable {e}

/-- A reflection orthogonal to the average momentum and to the transfer fixes the pair. -/
lemma reflect_eq_self (hPe : ⟪K.avgMomentum, e⟫ₘ = 0) (hΔe : ⟪K.delta, e⟫ₘ = 0) :
    K.reflect e = K := by
  have hp := K.minkowskiProduct_p_eq_zero_of_spectator hPe hΔe
  have hp' := K.minkowskiProduct_pPrime_eq_zero_of_spectator hPe hΔe
  rw [minkowskiProduct_symm] at hp hp'
  exact OnShellPair.ext (reflection_apply_of_orthogonal hp) (reflection_apply_of_orthogonal hp')

/-- When the transfer `Δ` is not null, the reflection in it exchanges the two momenta. -/
lemma reflect_delta (hΔ : ⟪K.delta, K.delta⟫ₘ ≠ 0) : K.reflect K.delta = K.swap := by
  have h := K.minkowskiProduct_p_self_eq_minkowskiProduct_pPrime_self.symm
  rw [delta_def] at hΔ
  refine OnShellPair.ext ?_ ?_
  · rw [p_reflect, delta_def, p_swap, reflection_sub_apply_right h hΔ]
  · rw [pPrime_reflect, delta_def, pPrime_swap, reflection_sub_apply_left h hΔ]

end Reflection

end OnShellPair

end Particles
end EpsilonEridani

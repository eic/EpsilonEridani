/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GPD.InvariantFunctions
public import EpsilonEridani.Particles.Parton.GPD.Tensor.Transversity

/-!
# The chiral-odd GPDs of the quark correlator

The straight-link quark correlator with the tensor insertion `i σ^{n̂ a}`, between the states
`|p, u⟩` and `|p', v⟩` of a spin-half target, is for each vector `a` orthogonal to the light-cone
direction `n̂` a sesquilinear form in the spinors `v` and `u`. The generalized parton distributions
`gpdHT`, `gpdET`, `gpdHTtilde` and `gpdETtilde` are four functions extracted from these forms. In a
theory covariant under the reflection that fixes the kinematics they are the coefficients, common to
all `a`, of the structures of `tensorGpdVertex` in twice the correlator.

For one `a` the forms are a four-dimensional space, so the correlators at the two transverse
directions have eight components, of which four coefficients can describe only half. The reflection
in the hyperplane spanned by `p`, `p'` and `n̂`, with normal `e`, selects that half: the vector
components of the correlator along the transfer `w = Δ + 2 ξ P` and the axial components of the
correlator along `e`. The coefficients are defined from these four components
(`onShellTensorGpdDecomposition`), so no symmetry is needed to define them. Below the
minimum-transfer boundary `e` is unique up to a factor, which cancels because the correlator and the
vertex are both linear in `a`. The coefficients therefore satisfy the defining equation for every
normal `e` (`onShellTensorGpdDecomposition_tensorGpdCoefficients`), and the choice of one in the
definition does not matter.

That the four functions give the whole correlator needs parity, which makes the other four
components vanish. Suppose that a map `κ` of the space `C` preserves the inner product and commutes
with the links along the light cone, and that the states and the quark field on the light cone are
covariant under the reflection, with `κ` acting on `C`. Then for every real `a` with `n̂ · a = 0`
the correlator is
`½ vbar [i σ^{n̂a} H_T + (/n̂ Δ·a - /a Δ·n̂) E_T / (2M) + (Δ·a - P·a Δ·n̂) Htilde_T / M²
  + (/n̂ P·a - /a) Etilde_T / M] u`
(`regularQuarkCorrelator_tensor_eq`). No other functions satisfy this equation, with or without
parity (`gpdHT_gpdET_gpdHTtilde_gpdETtilde_eq_of_forall`). Zero skewness is included in both.

The correlators are functions of the momentum fraction here, so the light-cone profiles are assumed
integrable. The values of the GPDs are complex: that they are real uses hermiticity and time
reversal, which are not imposed.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac spaceTime
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor)
  {M : ℝ} {T : Representation ℂ (Multiplicative Lorentz.Vector) H} (K : OffForwardKinematics 3 M)
  (Φ' : SpinorStates T K.pPrime M) (Φ : SpinorStates T K.p M)
  (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
  (hT : ∀ a, ⟪K.normalizedLightConeDirection, a⟫ₘ = 0 → ∀ v u,
    Integrable (quarkLightConeProfile W ρ ψ
      (tensorSpinInsertion K.normalizedLightConeDirection a) f K (Φ'.state v) (Φ.state u)))

local notation "n̂" => K.normalizedLightConeDirection
local notation "w" => K.deltaOrthN

/-! ### The correlator with a tensor insertion -/

/-- The quark correlator with the tensor insertion `i σ^{n̂ a}` between spin-half states, as a
sesquilinear form in the target spinors. It is real-linear in the vector `a` orthogonal to `n̂`. -/
def tensorQuarkCorrelatorForm (x : ℝ) : LinearMap.ker (minkowskiProduct n̂).toLinearMap →ₗ[ℝ]
    diracSolutionSpace K.pPrime M →ₗ⋆[ℂ] diracSolutionSpace K.p M →ₗ[ℂ] ℂ where
  toFun a := quarkCorrelatorForm W ρ ψ (tensorSpinInsertion n̂ a) f K Φ' Φ
    (hT a (LinearMap.mem_ker.1 a.property)) x
  map_add' a b := by
    ext v u
    simp only [quarkCorrelatorForm_apply, LinearMap.add_apply, Submodule.coe_add, map_add]
    exact regularQuarkCorrelator_add_spin ..
  map_smul' r a := by
    ext v u
    simp only [quarkCorrelatorForm_apply, LinearMap.smul_apply, Submodule.coe_smul, map_smul,
      ← Complex.coe_smul, RingHom.id_apply]
    exact regularQuarkCorrelator_smul_spin ..

@[simp]
theorem tensorQuarkCorrelatorForm_apply (x : ℝ)
    (a : LinearMap.ker (minkowskiProduct n̂).toLinearMap)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x a v u =
      regularQuarkCorrelator W ρ ψ (tensorSpinInsertion n̂ a) f K (Φ'.state v) (Φ.state u)
        (hT a (LinearMap.mem_ker.1 a.property) v u) x :=
  quarkCorrelatorForm_apply ..

/-- The tensor correlator vanishes along the light-cone direction, because `σ^{n̂ n̂} = 0`. -/
@[simp]
theorem tensorQuarkCorrelatorForm_normalizedLightConeDirection (x : ℝ)
    (h : n̂ ∈ LinearMap.ker (minkowskiProduct n̂).toLinearMap) :
    tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x ⟨n̂, h⟩ = 0 := by
  ext v u
  have h0 := regularQuarkCorrelator_smul_spin W ρ ψ (tensorSpinInsertion n̂ n̂) f K (Φ'.state v)
    (Φ.state u) (hT _ (LinearMap.mem_ker.1 h) v u) 0 x
  simpa using h0

/-! ### The invariant functions -/

/-- The chiral-odd coefficients read from the vector components of the tensor correlator along the
transfer `w` and its axial components along a given normal `e ≠ 0` to the kinematics. -/
private def tensorGpdCoefficientsOfNormal {e : Lorentz.Vector} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0)
    (hp' : ⟪e, K.pPrime⟫ₘ = 0) (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (x : ℝ) :
    Fin 4 → ℂ :=
  (2 : ℂ) • (onShellTensorGpdDecomposition K hm ht he hp hp' hn).symm
    (((onShellGpdDecomposition K hm ht).symm (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x
      ⟨w, LinearMap.mem_ker.2
        K.minkowskiProduct_normalizedLightConeDirection_deltaOrthN_eq_zero⟩)).1,
    ((onShellGpdDecomposition K hm ht).symm (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x
      ⟨e, LinearMap.mem_ker.2 ((minkowskiProduct_symm _ _).trans hn)⟩)).2)

/-- The four chiral-odd coefficients `(H_T, E_T, Htilde_T, Etilde_T)` of the quark correlator at
momentum fraction `x`: twice the coefficients that `onShellTensorGpdDecomposition` assigns to the
vector components of the tensor correlator along the transfer `w` and its axial components along a
normal `e` to the kinematics. The result is the same for every normal
(`onShellTensorGpdDecomposition_tensorGpdCoefficients`). -/
def tensorGpdCoefficients (x : ℝ) : Fin 4 → ℂ :=
  have he := (K.exists_ne_zero_orthogonal le_rfl hm).choose_spec
  tensorGpdCoefficientsOfNormal W ρ ψ f K Φ' Φ hm ht hT he.1 he.2.1 he.2.2.1 he.2.2.2 x

private theorem exists_tensorGpdCoefficients_eq_ofNormal (x : ℝ) :
    ∃ (e : Lorentz.Vector) (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
      (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0),
      tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x =
        tensorGpdCoefficientsOfNormal W ρ ψ f K Φ' Φ hm ht hT he hp hp' hn x :=
  ⟨_, _, _, _, _, rfl⟩

/-- The chiral-odd GPD `H_T(x)` of a spin-half target at fixed kinematics: component 0 of
`tensorGpdCoefficients`. Under the reflection covariance of `regularQuarkCorrelator_tensor_eq` it is
twice the coefficient of `i σ^{n̂ a}` in the quark correlator with that insertion. -/
def gpdHT (x : ℝ) : ℂ := tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x 0

/-- The chiral-odd GPD `E_T(x)` of a spin-half target at fixed kinematics: component 1 of
`tensorGpdCoefficients`. Under the reflection covariance of `regularQuarkCorrelator_tensor_eq` it is
twice the coefficient of `(/n̂ Δ·a - /a Δ·n̂) / (2M)` in the quark correlator with the insertion
`i σ^{n̂ a}`. -/
def gpdET (x : ℝ) : ℂ := tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x 1

/-- The chiral-odd GPD `Htilde_T(x)` of a spin-half target at fixed kinematics: component 2 of
`tensorGpdCoefficients`. Under the reflection covariance of `regularQuarkCorrelator_tensor_eq` it is
twice the coefficient of `(Δ·a - P·a Δ·n̂) / M²` in the quark correlator with the insertion
`i σ^{n̂ a}`. -/
def gpdHTtilde (x : ℝ) : ℂ := tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x 2

/-- The chiral-odd GPD `Etilde_T(x)` of a spin-half target at fixed kinematics: component 3 of
`tensorGpdCoefficients`. Under the reflection covariance of `regularQuarkCorrelator_tensor_eq` it is
twice the coefficient of `(/n̂ P·a - /a) / M` in the quark correlator with the insertion
`i σ^{n̂ a}`. -/
def gpdETtilde (x : ℝ) : ℂ := tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x 3

/-- The four functions are the components of `tensorGpdCoefficients`. -/
theorem gpdHT_gpdET_gpdHTtilde_gpdETtilde_eq_tensorGpdCoefficients (x : ℝ) :
    ![gpdHT W ρ ψ f K Φ' Φ hm ht hT x, gpdET W ρ ψ f K Φ' Φ hm ht hT x,
      gpdHTtilde W ρ ψ f K Φ' Φ hm ht hT x, gpdETtilde W ρ ψ f K Φ' Φ hm ht hT x] =
        tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x := by
  ext i; fin_cases i <;> rfl

section Normal

variable {e : Lorentz.Vector} (he : e ≠ 0) (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
  (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0)

/-- **Independence of the normal.** For every normal `e ≠ 0` to the kinematics, half the chiral-odd
coefficients correspond to the vector components of the tensor correlator along the transfer `w` and
its axial components along `e`. -/
theorem onShellTensorGpdDecomposition_tensorGpdCoefficients (x : ℝ) :
    onShellTensorGpdDecomposition K hm ht he hp hp' hn
        ((1 / 2 : ℂ) • tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x) =
      (((onShellGpdDecomposition K hm ht).symm (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x
        ⟨w, LinearMap.mem_ker.2
          K.minkowskiProduct_normalizedLightConeDirection_deltaOrthN_eq_zero⟩)).1,
      ((onShellGpdDecomposition K hm ht).symm (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x
        ⟨e, LinearMap.mem_ker.2 ((minkowskiProduct_symm _ _).trans hn)⟩)).2) := by
  obtain ⟨e₀, he₀, hp₀, hp₀', hn₀, hc⟩ :=
    exists_tensorGpdCoefficients_eq_ofNormal W ρ ψ f K Φ' Φ hm ht hT x
  let e₀' : LinearMap.ker (minkowskiProduct n̂).toLinearMap :=
    ⟨e₀, LinearMap.mem_ker.2 ((minkowskiProduct_symm _ _).trans hn₀)⟩
  obtain ⟨r, rfl⟩ := K.exists_eq_smul_of_orthogonal hm ht he₀ hp₀ hp₀' hn₀ hp hp' hn
  -- the defining equation, for the normal `e₀` chosen in the definition
  have h₀ : onShellTensorGpdDecomposition K hm ht he₀ hp₀ hp₀' hn₀
      ((1 / 2 : ℂ) • tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x) =
      (((onShellGpdDecomposition K hm ht).symm (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x
        ⟨w, LinearMap.mem_ker.2
          K.minkowskiProduct_normalizedLightConeDirection_deltaOrthN_eq_zero⟩)).1,
      ((onShellGpdDecomposition K hm ht).symm
        (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x e₀')).2) := by
    rw [hc, tensorGpdCoefficientsOfNormal, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero,
      one_smul, LinearEquiv.apply_symm_apply]
  have hr : tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x
      ⟨r • e₀, LinearMap.mem_ker.2 ((minkowskiProduct_symm _ _).trans hn)⟩ =
        (r : ℂ) • tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x e₀' := by
    rw [← SetLike.mk_smul_mk _ r e₀ e₀'.property, map_smul]
    exact (Complex.coe_smul r (tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x e₀')).symm
  rw [onShellTensorGpdDecomposition_apply] at h₀ ⊢
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
  refine Prod.ext h1 ?_
  dsimp only at h2 ⊢
  rw [hr, tensorGpdVertex_smul, map_smul _ (r : ℂ), map_smul _ (r : ℂ), map_smul _ (r : ℂ),
    Prod.smul_snd, Prod.smul_snd, h2]

end Normal

/-! ### Uniqueness -/

/-- **Uniqueness of the chiral-odd GPDs.** Coefficients that represent the tensor correlator by the
four chiral-odd structures, for all `a` orthogonal to `n̂` and all target spinors, are `H_T`, `E_T`,
`Htilde_T` and `Etilde_T`. -/
theorem gpdHT_gpdET_gpdHTtilde_gpdETtilde_eq_of_forall {x : ℝ} {c : Fin 4 → ℂ}
    (h : ∀ a (ha : ⟪n̂, a⟫ₘ = 0) v u,
      regularQuarkCorrelator W ρ ψ (tensorSpinInsertion n̂ a) f K (Φ'.state v) (Φ.state u)
        (hT a ha v u) x = 1 / 2 * diracBilinear v (tensorGpdVertex K a c) u) :
    ![gpdHT W ρ ψ f K Φ' Φ hm ht hT x, gpdET W ρ ψ f K Φ' Φ hm ht hT x,
      gpdHTtilde W ρ ψ f K Φ' Φ hm ht hT x, gpdETtilde W ρ ψ f K Φ' Φ hm ht hT x] = c := by
  obtain ⟨e, he, hp, hp', hn⟩ := K.exists_ne_zero_orthogonal le_rfl hm
  have hB (a : LinearMap.ker (minkowskiProduct n̂).toLinearMap) :
      tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x a =
        diracBilinearForm K.p K.pPrime M (tensorGpdVertex K a ((1 / 2 : ℂ) • c)) := by
    ext v u
    rw [tensorQuarkCorrelatorForm_apply, h _ a.property, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, diracBilinearForm_apply, smul_eq_mul]
  rw [gpdHT_gpdET_gpdHTtilde_gpdETtilde_eq_tensorGpdCoefficients]
  refine smul_right_injective _ (one_div_ne_zero (two_ne_zero (α := ℂ))) ?_
  apply (onShellTensorGpdDecomposition K hm ht he hp hp' hn).injective
  dsimp only
  rw [onShellTensorGpdDecomposition_tensorGpdCoefficients, hB, hB,
    onShellTensorGpdDecomposition_apply]

/-! ### Existence in a parity-invariant theory -/

section Parity

variable {e : Lorentz.Vector} (hp : ⟪e, K.p⟫ₘ = 0) (hp' : ⟪e, K.pPrime⟫ₘ = 0)
  (hn : ⟪e, K.normalizedLightConeDirection⟫ₘ = 0) (U : H → H) (κ : C → C)
  (hκ : ∀ c d, ⟪κ c, κ d⟫_ℂ = ⟪c, d⟫_ℂ)
  (hW : ∀ (s : ℝ) (c : C), ρ (W (-(s / 2) • K.normalizedLightConeDirection)
    ((s / 2) • K.normalizedLightConeDirection)) (κ c) =
      κ (ρ (W (-(s / 2) • K.normalizedLightConeDirection)
        ((s / 2) • K.normalizedLightConeDirection)) c))
  (hψ : ∀ (s : ℝ) (φ : H) (ℓ : Module.Dual ℂ Dirac),
    ψ f (s • K.normalizedLightConeDirection) (U φ) ℓ =
      κ (QuarkSpinor.endLift (reflectionSpin e) (ψ f (s • K.normalizedLightConeDirection) φ) ℓ))
  (hΦ' : ∀ v, Φ'.toLinearMap (diracReflectionSolution hp' M v) = U (Φ'.toLinearMap v))
  (hΦ : ∀ u, Φ.toLinearMap (diracReflectionSolution hp M u) = U (Φ.toLinearMap u))
  (he : e ≠ 0)

include hn hκ hW hψ hΦ' hΦ he

/-- **The chiral-odd decomposition of the tensor correlator.** Consider a massive spin-half target
strictly below the minimum-transfer boundary. Suppose that the states and the quark field on the
light cone are covariant under the reflection that fixes the kinematics, with a map `κ` of `C` that
preserves the inner product and commutes with the links along the light cone. Then for every `a`
orthogonal to `n̂` the quark correlator with insertion `i σ^{n̂ a}` between the states `|p, u⟩` and
`|p', v⟩` is half the bilinear of the tensor vertex with coefficients `H_T`, `E_T`, `Htilde_T` and
`Etilde_T`, which do not depend on `a`. The skewness may be zero. -/
theorem regularQuarkCorrelator_tensor_eq (x : ℝ) {a : Lorentz.Vector} (ha : ⟪n̂, a⟫ₘ = 0)
    (v : diracSolutionSpace K.pPrime M) (u : diracSolutionSpace K.p M) :
    regularQuarkCorrelator W ρ ψ (tensorSpinInsertion n̂ a) f K (Φ'.state v) (Φ.state u)
        (hT a ha v u) x =
      1 / 2 * diracBilinear v (tensorGpdVertex K a
        ![gpdHT W ρ ψ f K Φ' Φ hm ht hT x, gpdET W ρ ψ f K Φ' Φ hm ht hT x,
          gpdHTtilde W ρ ψ f K Φ' Φ hm ht hT x, gpdETtilde W ρ ψ f K Φ' Φ hm ht hT x]) u := by
  have hee := (K.minkowskiProduct_self_neg_of_orthogonal_p hm he hp).ne
  have hew := K.minkowskiProduct_deltaOrthN_eq_zero_of_orthogonal hp hp'
  have hne : ⟪n̂, e⟫ₘ = 0 := (minkowskiProduct_symm _ _).trans hn
  have hne' : e ∈ LinearMap.ker (minkowskiProduct n̂).toLinearMap := LinearMap.mem_ker.2 hne
  have hc := onShellTensorGpdDecomposition_tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT he hp hp'
    hn x
  rw [onShellTensorGpdDecomposition_apply] at hc
  set B := tensorQuarkCorrelatorForm W ρ ψ f K Φ' Φ hT x with hB
  set c := (1 / 2 : ℂ) • tensorGpdCoefficients W ρ ψ f K Φ' Φ hm ht hT x with hc'
  set w' : LinearMap.ker (minkowskiProduct n̂).toLinearMap :=
    ⟨w, LinearMap.mem_ker.2 K.minkowskiProduct_normalizedLightConeDirection_deltaOrthN_eq_zero⟩
  -- the reflection fixes the correlator along `w`, which therefore has no axial part
  have hBw : B w' = diracBilinearForm K.p K.pPrime M (tensorGpdVertex K w c) := by
    refine (onShellGpdDecomposition K hm ht).symm.injective
      (Prod.ext (congrArg Prod.fst hc).symm ?_)
    rw [onShellGpdDecomposition_symm_tensorGpdVertex_deltaOrthN_snd_eq_zero K hm ht]
    refine onShellGpdDecomposition_symm_snd_eq_zero K hm ht he hp hp' hn
      (quarkCorrelatorForm_diracReflectionSolution W ρ ψ _ f K Φ' Φ hp hp' U κ hκ hW hψ hΦ' hΦ
        _ ?_ x)
    rw [reflectionSpin_congr_tensorSpinInsertion hee, reflection_apply_of_orthogonal hn,
      reflection_apply_of_orthogonal hew]
  -- it reverses the correlator along `e`, which therefore has no vector part
  have hBe : B ⟨e, hne'⟩ = diracBilinearForm K.p K.pPrime M (tensorGpdVertex K e c) := by
    refine (onShellGpdDecomposition K hm ht).symm.injective
      (Prod.ext ?_ (congrArg Prod.snd hc).symm)
    rw [onShellGpdDecomposition_symm_tensorGpdVertex_fst_eq_zero_of_orthogonal K hm ht he hp hp' hn]
    refine onShellGpdDecomposition_symm_fst_eq_zero K hm ht he hp hp' hn
      (quarkCorrelatorForm_diracReflectionSolution W ρ ψ _ f K Φ' Φ hp hp' U κ hκ hW hψ hΦ' hΦ
        _ ?_ x)
    rw [reflectionSpin_congr_tensorSpinInsertion hee, reflection_apply_of_orthogonal hn,
      reflection_apply_self hee, map_neg, _root_.smul_neg, _root_.neg_smul,
      neg_neg]
  obtain ⟨b, d, r, h⟩ := K.exists_eq_smul_add_smul_deltaOrthN_add_smul ht hne
    ((minkowskiProduct_symm _ _).trans hew) hee ha
  -- both sides are linear in `a` and vanish along `n̂`
  have hBa : B ⟨a, LinearMap.mem_ker.2 ha⟩ =
      diracBilinearForm K.p K.pPrime M (tensorGpdVertex K a c) := by
    have ha' : (⟨a, LinearMap.mem_ker.2 ha⟩ : LinearMap.ker (minkowskiProduct n̂).toLinearMap) =
        b • ⟨n̂, LinearMap.mem_ker.2 K.minkowskiProduct_normalizedLightConeDirection_self⟩ +
          d • w' + r • ⟨e, hne'⟩ :=
      Subtype.ext (by simpa using h)
    rw [ha', map_add, map_add, map_smul, map_smul, map_smul, hBw, hBe, hB,
      tensorQuarkCorrelatorForm_normalizedLightConeDirection, h]
    simp
  have hvu := LinearMap.congr_fun₂ hBa v u
  rw [hB, tensorQuarkCorrelatorForm_apply, diracBilinearForm_apply, hc', map_smul,
    diracBilinear_smul] at hvu
  rw [gpdHT_gpdET_gpdHTtilde_gpdETtilde_eq_tensorGpdCoefficients]
  exact hvu

end Parity

end EpsilonEridani.Particles.Parton.GPD

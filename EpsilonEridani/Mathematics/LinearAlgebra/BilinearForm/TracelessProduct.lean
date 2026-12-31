/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.TracelessSelfAdjoint
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Symmetric traceless products of vectors orthogonal to a given vector

For a bilinear form `g` on a space `V` of dimension `n` and a vector `p` with `g p p ≠ 0`, the
symmetric traceless product of two vectors `a` and `b` is the endomorphism

  `(a ⊗ b + b ⊗ a) / 2 - (g a b / (n - 1)) (1 - p ⊗ p / g p p)`,

where `a ⊗ b` stands for `v ↦ g a v • b`. When `g` is symmetric, `2 ≠ 0` and `n ≠ 1` in the base
field, and `a`, `b` are orthogonal to `p`, it is self-adjoint, traceless and annihilates `p`, so it
lies in TauCeti's `LinearMap.BilinForm.tracelessSelfAdjointSubmodule g p`.

For a spin-one particle of momentum `p` and mass `M` in four dimensions, with a real polarization
vector `E` orthogonal to `p` and of norm `-M²`, the product of `E` with itself is the tensor
polarization `E ⊗ E + (M² - p ⊗ p) / 3` of the state.

## Main definitions

* `LinearMap.BilinForm.tracelessProduct g p`: the symmetric traceless product, bilinear in the two
  vectors.

## Main statements

* `LinearMap.BilinForm.tracelessProduct_mem_tracelessSelfAdjointSubmodule`: for vectors orthogonal
  to `p` the product is self-adjoint, traceless and annihilates `p`.
* `LinearMap.BilinForm.iIsOrtho.eq_sum_erase_smul_tracelessProduct`: conversely, a self-adjoint
  traceless endomorphism that annihilates `p` is a combination of the products of the vectors of an
  orthogonal basis of the complement of `p`.
* `LinearMap.BilinForm.iIsOrtho.sum_erase_inv_smul_tracelessProduct_self`: the products of the
  vectors of an orthogonal basis of the complement of `p` with themselves, weighted by their inverse
  norms, add up to zero.
* `LinearMap.IsOrthogonal.comp_tracelessProduct`: an isometry of `g` intertwines the product of two
  vectors with that of their images.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module (Basis End finrank)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The symmetric traceless product
`(a ⊗ b + b ⊗ a) / 2 - (g a b / (n - 1)) (1 - p ⊗ p / g p p)` of two vectors `a` and `b` of a space
of dimension `n`, as an endomorphism, with `a ⊗ b` standing for `v ↦ g a v • b`. It is traceless
for symmetric `g` with `g p p ≠ 0`, `2 ≠ 0` and `n ≠ 1` in `K`, and `a`, `b` orthogonal to `p`
(`tracelessProduct_mem_tracelessSelfAdjointSubmodule`). -/
noncomputable def tracelessProduct (g : BilinForm K V) (p : V) : V →ₗ[K] V →ₗ[K] End K V :=
  LinearMap.mk₂ K (fun a b => (2⁻¹ : K) • ((g a).smulRight b + (g b).smulRight a)
      - (g a b / (finrank K V - 1)) • (1 - (g p p)⁻¹ • (g p).smulRight p))
    (fun a a' b => by ext v; simp; module) (fun c a b => by ext v; simp; module)
    (fun a b b' => by ext v; simp; module) (fun c a b => by ext v; simp; module)

/-- The symmetric traceless product as an endomorphism. -/
lemma tracelessProduct_apply (g : BilinForm K V) (p a b : V) :
    g.tracelessProduct p a b = (2⁻¹ : K) • ((g a).smulRight b + (g b).smulRight a)
      - (g a b / (finrank K V - 1)) • (1 - (g p p)⁻¹ • (g p).smulRight p) := (rfl)

/-- The value of the symmetric traceless product on a vector. -/
lemma tracelessProduct_apply_apply (g : BilinForm K V) (p a b v : V) :
    g.tracelessProduct p a b v = (2⁻¹ : K) • (g a v • b + g b v • a)
      - (g a b / (finrank K V - 1)) • (v - (g p v / g p p) • p) := by
  simp [tracelessProduct_apply, smul_smul, div_eq_inv_mul]

/-- The symmetric traceless product as a tensor. -/
lemma apply_tracelessProduct_apply_apply (g : BilinForm K V) (p a b v w : V) :
    g (g.tracelessProduct p a b v) w = (g a v * g b w + g b v * g a w) / 2
      - g a b / (finrank K V - 1) * (g v w - g p v * g p w / g p p) := by
  simp only [tracelessProduct_apply_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- For a symmetric form the symmetric traceless product is symmetric in the two vectors. -/
lemma tracelessProduct_comm {g : BilinForm K V} (hSymm : g.IsSymm) (p a b : V) :
    g.tracelessProduct p a b = g.tracelessProduct p b a := by
  rw [tracelessProduct_apply, tracelessProduct_apply, hSymm.eq a b, add_comm ((g a).smulRight b)]

/-- The symmetric traceless product of two vectors orthogonal to `p` is self-adjoint, traceless and
annihilates `p`. -/
theorem tracelessProduct_mem_tracelessSelfAdjointSubmodule [FiniteDimensional K V]
    [NeZero (2 : K)] {g : BilinForm K V} (hSymm : g.IsSymm) {p a b : V} (hp : g p p ≠ 0)
    (hn : (finrank K V : K) ≠ 1) (ha : g p a = 0) (hb : g p b = 0) :
    g.tracelessProduct p a b ∈ g.tracelessSelfAdjointSubmodule p := by
  refine mem_tracelessSelfAdjointSubmodule_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [tracelessProduct_apply]
    exact ((hSymm.isSelfAdjoint_smulRight_add_smulRight a b).smul _).sub
      ((isAdjointPair_id.sub ((hSymm.isAdjointPair_smulRight p p).smul _)).smul _)
  · have hn' : (finrank K V : K) - 1 ≠ 0 := sub_ne_zero.mpr hn
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    simp only [tracelessProduct_apply, map_sub, map_add, map_smul, trace_smulRight, trace_one,
      smul_eq_mul, hSymm.eq b a]
    field_simp
    ring
  · rw [tracelessProduct_apply_apply, hSymm.eq a, hSymm.eq b, ha, hb, div_self hp]
    simp

/-- A multiple of the symmetric traceless product on a vector, with the multiple distributed over
the two rank-one parts and the trace part. -/
private lemma smul_tracelessProduct_apply_apply (g : BilinForm K V) (p a b v : V) (c : K) :
    c • g.tracelessProduct p a b v = (2⁻¹ : K) • ((c * g a v) • b + (c * g b v) • a)
      - (c * g a b) • ((finrank K V - 1 : K)⁻¹ • (v - (g p v / g p p) • p)) := by
  rw [tracelessProduct_apply_apply]
  module

/-- Let `b` be an orthogonal basis of non-null vectors, one of which is `p = b i₀`. A self-adjoint
traceless endomorphism that annihilates `p` is a combination of the symmetric traceless products of
the other basis vectors, with its components in the basis as coefficients. -/
theorem iIsOrtho.eq_sum_erase_smul_tracelessProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    [NeZero (2 : K)] {g : BilinForm K V} {b : Basis ι K V} (hb : g.iIsOrtho b)
    (hb₀ : ∀ i, g (b i) (b i) ≠ 0) {i₀ : ι} {A : End K V}
    (hA : A ∈ g.tracelessSelfAdjointSubmodule (b i₀)) :
    A = ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
      (g (A (b i)) (b j) / (g (b i) (b i) * g (b j) (b j))) •
        g.tracelessProduct (b i₀) (b i) (b j) := by
  obtain ⟨hsa, htr, h0⟩ := mem_tracelessSelfAdjointSubmodule_iff.mp hA
  have hSymm : g.IsSymm := hb.isSymm
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hs (i j : ι) : g (A (b i)) (b j) = g (A (b j)) (b i) := by rw [hsa, hSymm.eq]
  obtain ⟨c, hc⟩ : ∃ c : ι → ι → K, ∀ i j,
      g (A (b i)) (b j) / (g (b i) (b i) * g (b j) (b j)) = c i j := ⟨_, fun _ _ => rfl⟩
  have hcs (i j : ι) : c i j = c j i := by rw [← hc, ← hc, hs, mul_comm]
  -- The components along `p` vanish, so the sums may run over the whole basis.
  have hc₀ (j : ι) : c i₀ j = 0 := by simp [← hc, h0]
  have hsum (i : ι) : ∑ j ∈ Finset.univ.erase i₀, c i j • g.tracelessProduct (b i₀) (b i) (b j) =
      ∑ j, c i j • g.tracelessProduct (b i₀) (b i) (b j) :=
    Finset.sum_erase _ (by rw [hcs, hc₀, zero_smul])
  simp only [hc, hsum]
  rw [Finset.sum_erase _ (by simp [hc₀])]
  ext v
  -- The two rank-one parts of the products each add up to `A v`.
  have hi (i : ι) : ∑ j, (c i j * g (b i) v) • b j = (g (b i) v / g (b i) (b i)) • A (b i) := by
    conv_rhs => rw [← hb.sum_div_smul_basis hb₀ (A (b i)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc, hSymm.eq (b j) (A (b i)), smul_smul]
    congr 1
    ring
  have h₁ : ∑ i, ∑ j, (c i j * g (b i) v) • b j = A v := by
    simp only [hi, ← map_smul, ← map_sum, hb.sum_div_smul_basis hb₀]
  have h₂ : ∑ i, ∑ j, (c i j * g (b j) v) • b i = A v := by
    rw [Finset.sum_comm, ← h₁]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcs]
  -- The trace parts add up to the trace of `A`, which vanishes.
  have h₃ : ∑ i, ∑ j, c i j * g (b i) (b j) = 0 := by
    rw [← htr, hb.trace_eq_sum_div hb₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [iIsOrtho_def.mp hb i j hj.symm, mul_zero])
      (by simp), ← hc, hSymm.eq (b i) (A (b i))]
    have := hb₀ i
    field_simp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_tracelessProduct_apply_apply,
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, h₁, h₂]
  simp only [← Finset.sum_smul, h₃, zero_smul, sub_zero]
  rw [← two_smul K (A v), inv_smul_smul₀ h2]

/-- Let `b` be an orthogonal basis of non-null vectors, one of which is `p = b i₀`. The symmetric
traceless products of the other basis vectors with themselves, weighted by the inverse norms
`(g (b i) (b i))⁻¹`, add up to zero: the sum is the traceless part of the metric. -/
theorem iIsOrtho.sum_erase_inv_smul_tracelessProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    [NeZero (2 : K)] {g : BilinForm K V} {b : Basis ι K V} (hb : g.iIsOrtho b)
    (hb₀ : ∀ i, g (b i) (b i) ≠ 0) (hn : (finrank K V : K) ≠ 1) (i₀ : ι) :
    ∑ i ∈ Finset.univ.erase i₀, (g (b i) (b i))⁻¹ • g.tracelessProduct (b i₀) (b i) (b i) = 0 := by
  have hn' : (finrank K V : K) - 1 ≠ 0 := sub_ne_zero.mpr hn
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext v
  have hterm (i : ι) : (g (b i) (b i))⁻¹ • g.tracelessProduct (b i₀) (b i) (b i) v =
      (g (b i) v / g (b i) (b i)) • b i
        - (finrank K V - 1 : K)⁻¹ • (v - (g (b i₀) v / g (b i₀) (b i₀)) • b i₀) := by
    have hi := hb₀ i
    rw [tracelessProduct_apply_apply]
    match_scalars <;> field_simp
    ring
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₀)]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hb.sum_div_smul_basis hb₀,
    ← Module.finrank_eq_card_basis b, ← Nat.cast_smul_eq_nsmul K]
  match_scalars <;> field_simp <;> ring

/-- An isometry of `g` intertwines the symmetric traceless product of two vectors with that of
their images. -/
lemma _root_.LinearMap.IsOrthogonal.comp_tracelessProduct {g : BilinForm K V} {f : V →ₗ[K] V}
    (hf : g.IsOrthogonal f) (p a b : V) :
    f ∘ₗ g.tracelessProduct p a b = g.tracelessProduct (f p) (f a) (f b) ∘ₗ f := by
  ext v
  simp only [LinearMap.comp_apply, tracelessProduct_apply_apply, map_sub, map_add, map_smul, hf _ _]

end LinearMap.BilinForm

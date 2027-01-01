/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Germ

/-!
# The germ of a function at a point where it is meromorphic

Tau Ceti's `TauCeti.meromorphicGerms.mk f hf` is the germ at `a` of a function `f`, given a proof
`hf` that `f` is meromorphic at `a`. For a family of functions `F p`, meromorphic at `a` for the
parameters `p` in a set `U`, this does not define a function of `p`. `meromorphicGermOf f a` is the
same germ when `f` is meromorphic at `a`, and `0` otherwise, so that `p ↦ meromorphicGermOf (F p) a`
is a family of germs defined for all `p`.

## Main definitions

* `EpsilonEridani.meromorphicGermOf`: the germ of `f` at `a` if `f` is meromorphic at `a`, and `0`
  otherwise.

## Main statements

* `EpsilonEridani.coe_meromorphicGermOf`: if `f` is meromorphic at `a`, then `f` represents
  `meromorphicGermOf f a`.
* `EpsilonEridani.meromorphicGermOf_eq_iff`: if `f` is meromorphic at `a`, then
  `meromorphicGermOf f a` is the only germ that `f` represents.
* `EpsilonEridani.meromorphicGermOf_congr`: the germ depends only on the values of `f` near `a`, off
  `a`.
* `EpsilonEridani.meromorphicGermOf_add`, `EpsilonEridani.meromorphicGermOf_mul`,
  `EpsilonEridani.meromorphicGermOf_neg`, `EpsilonEridani.meromorphicGermOf_inv`,
  `EpsilonEridani.meromorphicGermOf_div`, `EpsilonEridani.meromorphicGermOf_pow`,
  `EpsilonEridani.meromorphicGermOf_zpow`, `EpsilonEridani.meromorphicGermOf_sum` and
  `EpsilonEridani.meromorphicGermOf_prod`: for functions meromorphic at `a`, the germ is compatible
  with the algebraic operations; for negatives and inverses this holds for every function.
* `EpsilonEridani.meromorphicGermOf_sub_const_self` and `EpsilonEridani.meromorphicGermOf_fun_id`:
  the germ of `z - a` is Tau Ceti's local coordinate `TauCeti.meromorphicGerms.coordinate`, and that
  of `z` is the coordinate plus the constant `a`.
-/

public section

open Filter TauCeti Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {a : 𝕜}

namespace EpsilonEridani

open Classical in
/-- The germ of `f` at `a` if `f` is meromorphic at `a`, and `0` otherwise. -/
noncomputable def meromorphicGermOf (f : 𝕜 → 𝕜) (a : 𝕜) : meromorphicGerms 𝕜 a :=
  if hf : MeromorphicAt f a then meromorphicGerms.mk f hf else 0

/-- For `f` meromorphic at `a`, `meromorphicGermOf f a` is Tau Ceti's germ of `f`. -/
theorem meromorphicGermOf_eq_mk (hf : MeromorphicAt f a) :
    meromorphicGermOf f a = meromorphicGerms.mk f hf :=
  dite_eq_left hf

/-- If `f` is not meromorphic at `a`, then `meromorphicGermOf f a` is `0`. -/
@[simp]
theorem meromorphicGermOf_of_not_meromorphicAt (hf : ¬MeromorphicAt f a) :
    meromorphicGermOf f a = 0 :=
  dite_eq_right hf

/-- A function meromorphic at `a` represents its germ. -/
@[simp]
theorem coe_meromorphicGermOf (hf : MeromorphicAt f a) :
    (meromorphicGermOf f a : Germ (𝓝[≠] a) 𝕜) = f := by
  rw [meromorphicGermOf_eq_mk hf, meromorphicGerms.coe_mk]

/-- For `f` meromorphic at `a`, a germ is `meromorphicGermOf f a` if and only if `f` represents
it. -/
theorem meromorphicGermOf_eq_iff (hf : MeromorphicAt f a) {φ : meromorphicGerms 𝕜 a} :
    meromorphicGermOf f a = φ ↔ (φ : Germ (𝓝[≠] a) 𝕜) = f := by
  rw [← SetLike.coe_eq_coe, coe_meromorphicGermOf hf, eq_comm]

/-- Functions that agree on a punctured neighbourhood of `a` have the same germ. -/
theorem meromorphicGermOf_congr (h : f =ᶠ[𝓝[≠] a] g) :
    meromorphicGermOf f a = meromorphicGermOf g a := by
  by_cases hf : MeromorphicAt f a
  · rwa [meromorphicGermOf_eq_mk hf, meromorphicGermOf_eq_mk (hf.congr h),
      meromorphicGerms.mk_eq_mk_iff]
  · rw [meromorphicGermOf_of_not_meromorphicAt hf,
      meromorphicGermOf_of_not_meromorphicAt fun hg ↦ hf (hg.congr h.symm)]

/-- The germ of a constant function is the constant; in particular the germs of `0` and `1` are `0`
and `1`. -/
@[simp]
theorem meromorphicGermOf_const (c : 𝕜) :
    meromorphicGermOf (fun _ ↦ c) a = algebraMap 𝕜 (meromorphicGerms 𝕜 a) c := by
  rw [meromorphicGermOf_eq_mk (.const c a), meromorphicGerms.mk_const]

/-- The germ of a sum of functions meromorphic at `a` is the sum of the germs. -/
@[simp]
theorem meromorphicGermOf_add (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGermOf (fun z ↦ f z + g z) a = meromorphicGermOf f a + meromorphicGermOf g a := by
  rw [meromorphicGermOf_eq_mk hf, meromorphicGermOf_eq_mk hg,
    meromorphicGermOf_eq_mk (hf.fun_add hg)]
  exact meromorphicGerms.mk_add hf hg

/-- The germ of a product of functions meromorphic at `a` is the product of the germs. -/
@[simp]
theorem meromorphicGermOf_mul (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGermOf (fun z ↦ f z * g z) a = meromorphicGermOf f a * meromorphicGermOf g a := by
  rw [meromorphicGermOf_eq_mk hf, meromorphicGermOf_eq_mk hg,
    meromorphicGermOf_eq_mk (hf.fun_mul hg)]
  exact meromorphicGerms.mk_mul hf hg

/-- The germ of the negative of a function is the negative of the germ. No hypothesis is needed: if
`f` is not meromorphic at `a`, then neither is its negative, and both sides are `0`. -/
@[simp]
theorem meromorphicGermOf_neg (f : 𝕜 → 𝕜) (a : 𝕜) :
    meromorphicGermOf (fun z ↦ -f z) a = -meromorphicGermOf f a := by
  by_cases hf : MeromorphicAt f a
  · simpa only [neg_one_mul, meromorphicGermOf_const, map_neg, map_one] using
      meromorphicGermOf_mul (.const (-1) a) hf
  · rw [meromorphicGermOf_of_not_meromorphicAt hf, neg_zero]
    exact meromorphicGermOf_of_not_meromorphicAt (mt MeromorphicAt.neg_iff.1 hf)

/-- The germ of a difference of functions meromorphic at `a` is the difference of the germs. -/
@[simp]
theorem meromorphicGermOf_sub (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGermOf (fun z ↦ f z - g z) a = meromorphicGermOf f a - meromorphicGermOf g a := by
  simp only [sub_eq_add_neg, meromorphicGermOf_add hf hg.fun_neg, meromorphicGermOf_neg]

/-- The germ of the inverse of a function is the inverse of the germ. No hypothesis is needed: if
`f` is not meromorphic at `a`, then neither is its inverse, and both sides are `0`. -/
@[simp]
theorem meromorphicGermOf_inv (f : 𝕜 → 𝕜) (a : 𝕜) :
    meromorphicGermOf (fun z ↦ (f z)⁻¹) a = (meromorphicGermOf f a)⁻¹ := by
  by_cases hf : MeromorphicAt f a
  · rw [meromorphicGermOf_eq_mk hf, meromorphicGermOf_eq_mk hf.fun_inv]
    exact meromorphicGerms.mk_inv hf
  · rw [meromorphicGermOf_of_not_meromorphicAt hf, inv_zero]
    exact meromorphicGermOf_of_not_meromorphicAt (mt MeromorphicAt.inv_iff.1 hf)

/-- The germ of a quotient of functions meromorphic at `a` is the quotient of the germs. -/
@[simp]
theorem meromorphicGermOf_div (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGermOf (fun z ↦ f z / g z) a = meromorphicGermOf f a / meromorphicGermOf g a := by
  simp only [div_eq_mul_inv, meromorphicGermOf_mul hf hg.fun_inv, meromorphicGermOf_inv]

/-- The germ of an integral power of a function meromorphic at `a` is the power of the germ. -/
@[simp]
theorem meromorphicGermOf_zpow (hf : MeromorphicAt f a) (n : ℤ) :
    meromorphicGermOf (fun z ↦ f z ^ n) a = meromorphicGermOf f a ^ n := by
  rw [meromorphicGermOf_eq_mk hf, meromorphicGermOf_eq_mk (hf.fun_zpow n)]
  exact meromorphicGerms.mk_zpow hf n

/-- The germ of a natural power of a function meromorphic at `a` is the power of the germ. -/
@[simp]
theorem meromorphicGermOf_pow (hf : MeromorphicAt f a) (n : ℕ) :
    meromorphicGermOf (fun z ↦ f z ^ n) a = meromorphicGermOf f a ^ n := by
  simpa only [zpow_natCast] using meromorphicGermOf_zpow hf n

/-- The germ at `a` of `z - a` is the local coordinate `TauCeti.meromorphicGerms.coordinate a`. The
priority is above that of `meromorphicGermOf_sub`, which would split the difference. -/
@[simp high]
theorem meromorphicGermOf_sub_const_self (a : 𝕜) :
    meromorphicGermOf (fun z ↦ z - a) a = meromorphicGerms.coordinate a := by
  rw [meromorphicGerms.coordinate_eq_mk]
  exact meromorphicGermOf_eq_mk _

/-- The germ at `a` of the identity function is the local coordinate plus the constant `a`. For
`a = 0` it is the coordinate, which `simp` cannot obtain from `meromorphicGermOf_sub_const_self`
because it rewrites `z - 0` to `z` first. -/
@[simp]
theorem meromorphicGermOf_fun_id (a : 𝕜) :
    meromorphicGermOf (fun z ↦ z) a =
      meromorphicGerms.coordinate a + algebraMap 𝕜 (meromorphicGerms 𝕜 a) a := by
  simpa only [sub_add_cancel, meromorphicGermOf_sub_const_self, meromorphicGermOf_const] using
    meromorphicGermOf_add (f := fun z ↦ z - a) (g := fun _ ↦ a) (by fun_prop) (.const a a)

/-- The germ of a finite sum of functions meromorphic at `a` is the sum of the germs. -/
@[simp]
theorem meromorphicGermOf_sum {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜}
    (hf : ∀ i ∈ s, MeromorphicAt (f i) a) :
    meromorphicGermOf (fun z ↦ ∑ i ∈ s, f i z) a = ∑ i ∈ s, meromorphicGermOf (f i) a := by
  rw [← SetLike.coe_eq_coe, coe_meromorphicGermOf (MeromorphicAt.fun_sum hf), ← Finset.sum_fn]
  calc ((∑ i ∈ s, f i : 𝕜 → 𝕜) : Germ (𝓝[≠] a) 𝕜)
      = ∑ i ∈ s, (f i : Germ (𝓝[≠] a) 𝕜) := by
        -- the coercion of functions to germs is the ring hom `Germ.coeRingHom`
        simpa only [Germ.coe_coeRingHom] using
          map_sum (Germ.coeRingHom (𝓝[≠] a) (R := 𝕜)) f s
    _ = ∑ i ∈ s, ((meromorphicGermOf (f i) a : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) :=
        Finset.sum_congr rfl fun i hi ↦ (coe_meromorphicGermOf (hf i hi)).symm
    _ = ((∑ i ∈ s, meromorphicGermOf (f i) a : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) :=
        (AddSubmonoidClass.coe_finsetSum _ s).symm

/-- The germ of a finite product of functions meromorphic at `a` is the product of the germs. -/
@[simp]
theorem meromorphicGermOf_prod {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜}
    (hf : ∀ i ∈ s, MeromorphicAt (f i) a) :
    meromorphicGermOf (fun z ↦ ∏ i ∈ s, f i z) a = ∏ i ∈ s, meromorphicGermOf (f i) a := by
  rw [← SetLike.coe_eq_coe, coe_meromorphicGermOf (MeromorphicAt.fun_prod hf), ← Finset.prod_fn]
  calc ((∏ i ∈ s, f i : 𝕜 → 𝕜) : Germ (𝓝[≠] a) 𝕜)
      = ∏ i ∈ s, (f i : Germ (𝓝[≠] a) 𝕜) := by
        -- the coercion of functions to germs is the ring hom `Germ.coeRingHom`
        simpa only [Germ.coe_coeRingHom] using
          map_prod (Germ.coeRingHom (𝓝[≠] a) (R := 𝕜)) f s
    _ = ∏ i ∈ s, ((meromorphicGermOf (f i) a : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) :=
        Finset.prod_congr rfl fun i hi ↦ (coe_meromorphicGermOf (hf i hi)).symm
    _ = ((∏ i ∈ s, meromorphicGermOf (f i) a : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) :=
        (SubmonoidClass.coe_finsetProd _ s).symm

end EpsilonEridani

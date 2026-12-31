module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.NonLocalRing
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.LocalRing.Subring
import Mathlib.Tactic.TypeStar

/-!
# Basic results about local elements and local rings.

## Main definitions

* `IsLocalElement`: an element `a` of an `F`-algebra `A` is *local* iff
    it belongs to a local `F`-subalgebra of `A`.
* `localElements`: the set of all local elements in an `F`-algebra `A`.
* `IsLocallyGenerated`: an `F`-algebra `A` is *locally generated* if
    the local elements of `A` generate `A` as a vector space over `F`.

## Main results

* `IsLocalElement.integral`: if a local element `a` of an `F`-algebra `A` is
    integral then it belongs to a finite-dimensional local `F`-subalgebra of `A`.
* `IsLocalRing.of_all_isLocalElement`: if all elements of an `F`-algebra are local then
  the algebra is local.
* `exists_surjective_algHom_prod_of_not_isLocalRing`: a non-local `F`-algebra `A` admits
  a surjective `F`-algebra homomorphism onto a product of two fields `K₁ × K₂`.
* `IsLocalRing.of_isLocallyGenerated`: generic theorem used to reduce: given
  * `Q`: a property of field extensions of `F`;
  * `hQ`: proof that `Q K` holds for every field `K` with a surjective `f : A →ₐ[F] K`;
  * `hKK`: proof that `K₁ × K₂` is not locally generated if `Q K₁` and `Q K₂`;
  the `F`-algebra `A` is local if it is locally generated.
-/

@[expose] public section

variable (F : Type*)
variable {A A' : Type*}
variable [Field F] [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A']

/-- An element `a` of an `F`-algebra `A` is *local* iff it belongs to
a local `F`-subalgebra of `A`. -/
def IsLocalElement (a : A) : Prop :=
  ∃ B : Subalgebra F A, IsLocalRing B ∧ a ∈ B

/-- In a local `F`-algebra, all elements are local -/
theorem IsLocalElement.of_isLocalRing [IsLocalRing A] (a : A) : IsLocalElement F a :=
  ⟨⊤, Subsemiring.topEquiv.symm.isLocalRing, Subsemiring.mem_top a⟩

/-- If all elements of an `F`-algebra are local then the algebra is local. -/
theorem IsLocalRing.of_all_isLocalElement [Nontrivial A] (ha : ∀ a : A, IsLocalElement F a) :
    IsLocalRing A :=
  .of_isUnit_or_isUnit_one_sub_self fun a ↦
    let ⟨B, _, haB⟩ := ha a
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨a, haB⟩ : B)).imp (.map B.val) (.map B.val)

variable {F}

/-- A power of a local element is a local element. -/
theorem IsLocalElement.pow {a : A} (ha : IsLocalElement F a) (n : ℕ) : IsLocalElement F (a ^ n) :=
  let ⟨B, hB, haB⟩ := ha
  ⟨B, hB, B.pow_mem haB n⟩

/-- A homomorphism of algebras maps local elements to local elements. -/
theorem IsLocalElement.map [Nontrivial A'] (f : A →ₐ[F] A')
    {a : A} (ha : IsLocalElement F a) : IsLocalElement F (f a) :=
  let ⟨B, _, haB⟩ := ha
  let g : B →ₐ[F] A' := f.comp B.val
  ⟨g.range, .of_surjective' (R := B) g.rangeRestrict g.rangeRestrict_surjective,
    g.mem_range.mpr ⟨⟨a, haB⟩, rfl⟩⟩

/-- If a local element `a` of an `F`-algebra `A` is integral then it belongs to
a finite-dimensional local `F`-subalgebra of `A`. -/
theorem IsLocalElement.integral {a : A} (hi : IsIntegral F a) (hl : IsLocalElement F a) :
    ∃ B : Subalgebra F A, IsLocalRing B ∧ FiniteDimensional F B ∧ a ∈ B :=
  let B := Algebra.adjoin F {a}
  have hfd := Algebra.finite_adjoin_simple_of_isIntegral hi
  have hu (b : B) := IsArtinianRing.isUnit_of_isIntegral_of_nonZeroDivisor (.of_finite F b)
  let ⟨_, _, ha⟩ := hl
  ⟨B, .of_subring' (Algebra.adjoin_singleton_le ha) hu, hfd, Algebra.self_mem_adjoin_singleton F a⟩

/-- If `(a₁, a₂) : K₁ × K₂` is local then `minpoly F a₁ = minpoly F a₂`. -/
theorem IsLocalElement.minpoly_eq_minpoly {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] {a : K₁ × K₂} (hi : IsIntegral F a) (hl : IsLocalElement F a) :
    minpoly F a.1 = minpoly F a.2 := by
  obtain ⟨B, _, _, ha⟩ := hl.integral hi
  have : IsArtinianRing B := .of_finite F B
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  let _ : Field B := IsArtinianRing.isField_of_isReduced_of_isLocalRing B |>.toField
  let a' : B := ⟨a, ha⟩
  let f₁ : B →ₐ[F] K₁ := (AlgHom.fst F K₁ K₂).comp B.val
  let f₂ : B →ₐ[F] K₂ := (AlgHom.snd F K₁ K₂).comp B.val
  exact (minpoly.algHom_eq f₁ f₁.injective a').trans (minpoly.algHom_eq f₂ f₂.injective a').symm

variable (F A) in
/-- Set of all local elements of an `F`-algebra `A`. -/
def localElements : Set A := {a : A | IsLocalElement F a}

variable (F A) in
/-- An `F`-algebra `A` is *locally generated* if the local elements of `A` generate `A` as
a vector space over `F`. -/
def IsLocallyGenerated : Prop := Submodule.span F (localElements F A) = ⊤

/-- If `F`-algebra `A` is locally generated and `f : A →ₐ[F] A'` is a surjective `F`-algebra
homomorphism, then `F`-algebra `A'` is also locally generated. -/
theorem IsLocallyGenerated.map_surjective [Nontrivial A'] {f : A →ₐ[F] A'}
    (hf : Function.Surjective f) (h : IsLocallyGenerated F A) : IsLocallyGenerated F A' := by
  rw [IsLocallyGenerated, eq_top_iff, ← LinearMap.range_eq_top_of_surjective f.toLinearMap hf,
    LinearMap.range_eq_map, ← h, Submodule.map_span]
  exact Submodule.span_mono fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hx.map f

/-- On a locally generated `F`-algebra, (semi)linear maps that agree on local elements are
equal. -/
theorem IsLocallyGenerated.linearMap_ext {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {σ : F →+* R} {f g : A →ₛₗ[σ] M} (hLG : IsLocallyGenerated F A)
    (h : ∀ a, IsLocalElement F a → f a = g a) : f = g :=
  LinearMap.ext_on hLG h

variable (F) in
/-- If an `F`-algebra `A` is not local, then there is a surjective `F`-algebra homomorphism
from `A` onto a product of two fields `K₁ × K₂`. This is the `F`-algebra version of
`IsLocalRing.exists_surjective_of_not_isLocalRing`. -/
theorem exists_surjective_algHom_prod_of_not_isLocalRing.{u} {A : Type u} [CommRing A]
    [Nontrivial A] [Algebra F A] (h : ¬IsLocalRing A) :
    ∃ (K₁ K₂ : Type u) (_ : Field K₁) (_ : Field K₂) (_ : Algebra F K₁) (_ : Algebra F K₂)
      (f : A →ₐ[F] K₁ × K₂), Function.Surjective f := by
  let ⟨K₁, K₂, _, _, f, hf⟩ := IsLocalRing.exists_surjective_of_not_isLocalRing h
  /- introduce compatible `F`-algebra structures -/
  let _ : Algebra F K₁ := RingHom.fst K₁ K₂ |>.comp f |>.comp (algebraMap F A) |>.toAlgebra
  let _ : Algebra F K₂ := RingHom.snd K₁ K₂ |>.comp f |>.comp (algebraMap F A) |>.toAlgebra
  /- promote `f` to an `F`-algebra homomorphism -/
  exact ⟨K₁, K₂, _, _, _, _, { f with commutes' := fun _ ↦ rfl }, hf⟩

/-- Generic theorem.
Given
  * `Q`: a property of field extensions of `F`;
  * `hQ`: proof that `Q K` holds for every field `K` with a surjective `f : A →ₐ[F] K`;
  * `hKK`: proof that `K₁ × K₂` is not locally generated if `Q K₁` and `Q K₂`;
the `F`-algebra `A` is local if it is locally generated. -/
theorem IsLocalRing.of_isLocallyGenerated.{u} {A : Type u} [CommRing A] [Nontrivial A]
    [Algebra F A] {Q : ∀ (K : Type u) [Field K] [Algebra F K], Prop}
    (hQ : ∀ {K} [Field K] [Algebra F K] (f : A →ₐ[F] K), Function.Surjective f → Q K)
    (hKK : ∀ {K₁ K₂} [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂],
      Q K₁ → Q K₂ → ¬IsLocallyGenerated F (K₁ × K₂))
    (hLG : IsLocallyGenerated F A) : IsLocalRing A := by
  by_contra h
  obtain ⟨K₁, K₂, _, _, _, _, f, hf⟩ := exists_surjective_algHom_prod_of_not_isLocalRing F h
  exact hKK (hQ ((AlgHom.fst F K₁ K₂).comp f) (Prod.fst_surjective.comp hf))
    (hQ ((AlgHom.snd F K₁ K₂).comp f) (Prod.snd_surjective.comp hf)) (hLG.map_surjective hf)

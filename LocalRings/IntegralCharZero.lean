module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs

public import LocalRings.Basic

import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.Tactic.TypeStar

/-!
# Results for integral (algebraic) algebras in characteristic 0

## Main results

* `IsLocalRing.of_isLocallyGenerated_of_isIntegral_of_charZero`: an integral (equivalently
  algebraic) algebra over a field of characteristic 0 is local if it is locally generated.
-/

public section

variable {F A K₁ K₂ : Type*}
variable [Field F] [CommRing A] [Algebra F A]
variable [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]
variable [CharZero F]

/-- For integral (equivalently algebraic) extensions `K₁`, `K₂` of a field `F` of
characteristic 0, the `F`-algebra `K₁ × K₂` is not locally generated. -/
theorem not_isLocallyGenerated_prod_of_isIntegral_of_charZero [Algebra.IsIntegral F K₁]
    [Algebra.IsIntegral F K₂] : ¬IsLocallyGenerated F (K₁ × K₂) := by
  let T : K₁ × K₂ →ₗ[F] F :=
    Algebra.normalizedTrace F K₁ ∘ₗ LinearMap.fst F K₁ K₂ -
      Algebra.normalizedTrace F K₂ ∘ₗ LinearMap.snd F K₁ K₂
  intro hLG
  /- `T` vanishes on local elements, hence everywhere. -/
  have hT : T = 0 := by
    refine hLG.linearMap_ext fun α hαl ↦ ?_
    have hα₁i := Algebra.IsIntegral.isIntegral (R := F) α.1
    have hα₂i := Algebra.IsIntegral.isIntegral (R := F) α.2
    have hα := hαl.minpoly_eq_minpoly (hα₁i.pair hα₂i)
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply,
      Algebra.normalizedTrace_def, smul_eq_mul, LinearMap.coe_snd, LinearMap.zero_apply,
      sub_eq_zero, T]
    exact congrArg₂ (fun (x : ℕ) (y : F) ↦ (x : F)⁻¹ * y)
      /- finrank = finrank -/
      (IntermediateField.adjoin.finrank hα₂i ▸ hα ▸ IntermediateField.adjoin.finrank hα₁i)
      /- trace = trace -/
      (trace_adjoinSimpleGen hα₂i ▸ hα ▸ trace_adjoinSimpleGen hα₁i)
  /- But `T` is nonzero. -/
  refine Algebra.normalizedTrace_ne_zero F K₁ (LinearMap.ext fun x ↦ ?_)
  simpa [T] using congr($hT (x, 0))

/-- Integral (equivalently algebraic) algebras of characteristic 0 are local if they are
locally generated. -/
theorem IsLocalRing.of_isLocallyGenerated_of_isIntegral_of_charZero [Nontrivial A]
    [Algebra.IsIntegral F A] (hLG : IsLocallyGenerated F A) : IsLocalRing A :=
  .of_isLocallyGenerated (Q := fun K _ _ ↦ Algebra.IsIntegral F K)
    (fun f hf ↦ .of_surjective f hf)
    (fun _ _ ↦ not_isLocallyGenerated_prod_of_isIntegral_of_charZero) hLG

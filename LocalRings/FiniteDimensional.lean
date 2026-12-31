module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.Trace.Defs

public import LocalRings.Basic

import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.TypeStar

/-!
# Results for finite-dimensional algebras

## Main results

* `IsLocalRing.of_isLocallyGenerated_of_finiteDimensional`: a finite-dimensional algebra is local
  if it is locally generated.
-/

public section

section Frobenius

variable (F : Type*) {E K : Type*} [Field F] [Field E] [Field K]
variable [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
variable [FiniteDimensional F E] [FiniteDimensional E K]
variable [Algebra.IsSeparable F E] [IsPurelyInseparable E K]
variable (p : ℕ) [ExpChar F p] [ExpChar E p]

/-- In exponential characteristic `p`, the composition of the trace map for separable part and
iterated Frobenius for purely inseparable one is non-trivial. -/
theorem trace_comp_iterateFrobenius_ne_zero {s : ℕ} (hs : IsPurelyInseparable.exponent E K ≤ s) :
    (Algebra.trace F E).comp (IsPurelyInseparable.iterateFrobeniusₛₗ F E K p hs) ≠ 0 := by
  simp only [ne_eq, DFunLike.ne_iff, LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  /- Trace is surjective, so there is `a : E` with `Algebra.trace F E a = 1` -/
  obtain ⟨a, ha⟩ := Algebra.trace_surjective F E 1
  refine ⟨algebraMap E K a, IsPurelyInseparable.iterateFrobeniusₛₗ_algebraMap F E K p hs a ▸ ?_⟩
  have hsep : IsSeparable F a := Algebra.IsSeparable.isSeparable F a
  let ⟨hn, hc⟩ := mul_ne_zero_iff.mp (trace_eq_finrank_mul_minpoly_nextCoeff F a ▸ ha ▸ one_ne_zero)
  rw [← ne_eq, trace_eq_finrank_mul_minpoly_nextCoeff, mul_ne_zero_iff]
  constructor
  · rwa [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable F E hsep p s]
  · rw [← iterateFrobenius_def, minpoly.iterateFrobenius_of_isSeparable p s hsep,
      Polynomial.nextCoeff_map (iterateFrobenius F p s).injective, iterateFrobenius_def,
      neg_ne_zero]
    exact pow_ne_zero _ <| neg_ne_zero.mp hc

end Frobenius

section FiniteDimensional

variable {F A K₁ K₂ : Type*}
variable [Field F] [CommRing A] [Algebra F A]
variable [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]

open IntermediateField in
/-- For finite-dimensional extensions `K₁`, `K₂` of `F`, the `F`-algebra `K₁ × K₂`
is not locally generated. -/
theorem not_isLocallyGenerated_prod_of_finiteDimensional [FiniteDimensional F K₁]
    [FiniteDimensional F K₂] : ¬IsLocallyGenerated F (K₁ × K₂) := by
  obtain ⟨p, _⟩ := ExpChar.exists F
  let E₁ := separableClosure F K₁
  let E₂ := separableClosure F K₂
  have : IsPurelyInseparable E₁ K₁ := separableClosure.isPurelyInseparable F K₁
  have : IsPurelyInseparable E₂ K₂ := separableClosure.isPurelyInseparable F K₂
  have : ExpChar E₁ p := expChar_of_injective_ringHom (algebraMap F E₁).injective p
  have : ExpChar E₂ p := expChar_of_injective_ringHom (algebraMap F E₂).injective p
  /- Purely inseparable part. -/
  let r₁ : ℕ := IsPurelyInseparable.exponent E₁ K₁
  let r₂ : ℕ := IsPurelyInseparable.exponent E₂ K₂
  let r := max r₁ r₂
  have hr₁ := le_max_left r₁ r₂
  have hr₂ := le_max_right r₁ r₂
  /- Separable part. -/
  let b₁ := Module.finrank F E₁
  let b₂ := Module.finrank F E₂
  let d : ℕ := Nat.gcd b₁ b₂
  have hb₁d : d ∣ b₁ := Nat.gcd_dvd_left b₁ b₂
  have hb₂d : d ∣ b₂ := Nat.gcd_dvd_right b₁ b₂
  let a₁ : F := (b₁ / d : ℕ)
  let a₂ : F := (b₂ / d : ℕ)
  /- Define the semilinear map `T : K₁ × K₂ →ₛₗ[σ] F`. -/
  let T₁ := Algebra.trace F E₁ ∘ₛₗ IsPurelyInseparable.iterateFrobeniusₛₗ F E₁ K₁ p hr₁ ∘ₛₗ
    LinearMap.fst F K₁ K₂
  let T₂ := Algebra.trace F E₂ ∘ₛₗ IsPurelyInseparable.iterateFrobeniusₛₗ F E₂ K₂ p hr₂ ∘ₛₗ
    LinearMap.snd F K₁ K₂
  let T : K₁ × K₂ →ₛₗ[_] F := a₂ • T₁ - a₁ • T₂
  intro hLG
  /- `T` vanishes on local elements, hence everywhere. -/
  have hT : T = 0 := by
    refine hLG.linearMap_ext fun ⟨α₁, α₂⟩ hα ↦ ?_
    replace hα := hα.pow _ |>.minpoly_eq_minpoly (.of_finite F (α₁ ^ p ^ r, α₂ ^ p ^ r))
    rw [← IsPurelyInseparable.algebraMap_iterateFrobeniusₛₗ F E₁ K₁ p hr₁ α₁,
      ← IsPurelyInseparable.algebraMap_iterateFrobeniusₛₗ F E₂ K₂ p hr₂ α₂,
      minpoly.algebraMap_eq (algebraMap E₁ K₁).injective,
      minpoly.algebraMap_eq (algebraMap E₂ K₂).injective] at hα
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coe_comp, LinearMap.coe_fst,
      Function.comp_apply, smul_eq_mul, LinearMap.coe_snd, LinearMap.zero_apply, sub_eq_zero, T,
      a₂, T₁, a₁, T₂]
    set β₁ : E₁ := IsPurelyInseparable.iterateFrobeniusₛₗ F E₁ K₁ p hr₁ α₁
    set β₂ : E₂ := IsPurelyInseparable.iterateFrobeniusₛₗ F E₂ K₂ p hr₂ α₂
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, trace_eq_finrank_mul_minpoly_nextCoeff,
      ← mul_assoc, ← mul_assoc, hα, ← Nat.cast_mul, ← Nat.cast_mul]
    apply congrArg fun x : ℕ ↦ (x : F) * _
    rw [Nat.div_mul_right_comm hb₁d, Nat.div_mul_right_comm hb₂d]
    apply congrArg fun x ↦ x / d
    dsimp only [b₁, b₂]
    rw [← Module.finrank_mul_finrank F F⟮β₁⟯ E₁, ← Module.finrank_mul_finrank F F⟮β₂⟯ E₂,
      IntermediateField.adjoin.finrank (.of_finite F β₂),
      IntermediateField.adjoin.finrank (.of_finite F β₁), hα]
    ring
  /- But `T` is nonzero, since `a₁` and `a₂` cannot both vanish in `F`. -/
  have ha : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra! ha
    simp only [a₁, a₂, CharP.cast_eq_zero_iff F (ringChar F)] at ha
    have hd : 0 < d := Nat.gcd_pos_of_pos_left b₂ Module.finrank_pos
    exact CharP.ringChar_ne_one <| Nat.dvd_one.mp <|
      Nat.coprime_div_gcd_div_gcd hd ▸ Nat.dvd_gcd ha.1 ha.2
  rcases ha with ha₁ | ha₂
  · refine trace_comp_iterateFrobenius_ne_zero F p hr₂ (LinearMap.ext fun x ↦ ?_)
    simpa [T, T₁, T₂, ha₁] using congr($hT (0, x))
  · refine trace_comp_iterateFrobenius_ne_zero F p hr₁ (LinearMap.ext fun x ↦ ?_)
    simpa [T, T₁, T₂, ha₂] using congr($hT (x, 0))

/-- Finite-dimensional algebras are local if they are locally generated. -/
theorem IsLocalRing.of_isLocallyGenerated_of_finiteDimensional [Nontrivial A]
    [FiniteDimensional F A] (hLG : IsLocallyGenerated F A) : IsLocalRing A :=
  .of_isLocallyGenerated (Q := fun K _ _ ↦ FiniteDimensional F K)
    (fun f hf ↦ .of_surjective f.toLinearMap hf)
    (fun _ _ ↦ not_isLocallyGenerated_prod_of_finiteDimensional) hLG

end FiniteDimensional

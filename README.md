# Local rings and algebras - an algorithmic characterization

Lean 4 formalization of the algorithmic characterization of local
`F`-algebras in:
  * M. Staromiejski, *Polynomial-time locality tests for finite rings*,
    J. Algebra, 379 (2013), pp. 441-452;
  * Z. Jelonek and M. Staromiejski, *A note on locality of algebras*,
    Journal of Algebra, 433 (2015), pp. 231-242.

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
    * `hKK`: proof that `K₁ × K₂` cannot be locally generated if `Q K₁` and `Q K₂`;

    the `F`-algebra `A` is local if it is locally generated.
  * `IsLocalRing.of_isLocallyGenerated_of_finiteDimensional`: a finite-dimensional algebra
    is local if it is locally generated.
  * `IsLocalRing.of_isLocallyGenerated_of_isIntegral_of_charZero`: an integral (equivalently
    algebraic) algebra over a field of characteristic 0 is local if it is locally generated.

import Mathlib

/-!
# Homomorphisms from projective modules

Source: https://mathoverflow.net/questions/195433
Credit: @koolkao

## The problem (as the source states it)

Let $B$ be a $A$-algebra which is free of finite rank as $A$-module. Let $X$ be a finitely
generated projective left $B$ module. (So $X$ is also a f.g. projective $A$ module.) Are these
homomorphism groups naturally isomorphic as right $B$-modules?
$$\mathrm{Hom}_A(X,A)\stackrel{?}{\cong} \mathrm{Hom}_B(X,B).$$
[...] So my question is: Are these two $B$-modules always naturally isomorphic? (At least for the
case of a division ring $B$ over a field $A$)

## Formalization notes

* `A` is a commutative ring and `B` an `A`-algebra (`Algebra A B`, `B` a possibly noncommutative
  ring) that is free (`Module.Free A B`) and of finite rank (`Module.Finite A B`) as an `A`-module.
* `X` is a left `B`-module that is finitely generated (`Module.Finite B X`) and projective
  (`Module.Projective B X`); its `A`-module structure is the one restricted along `A → B`
  (`Module A X` with `IsScalarTower A B X`).
* `Hom_A(X, A)` is `X →ₗ[A] A` and `Hom_B(X, B)` is `X →ₗ[B] B` (left-linear maps into `B` as a
  left module over itself). Their right `B`-actions are the ones in the thread:
  `(φ · b)(x) = φ (b • x)` (`homAAct`) and `(f · b)(x) = f x * b` (`homBAct`).
* An isomorphism of right `B`-modules is encoded as an additive equivalence
  `θ : (X →ₗ[A] A) ≃+ (X →ₗ[B] B)` with `θ (φ · b) = θ φ · b` for all `φ`, `b`.
* The answer is no, so `main` is the negation of "for all such `A`, `B`, `X` there is such an
  isomorphism". This refutes the existence of any isomorphism, natural or not, so it also refutes
  natural isomorphism. (The parenthetical special case of a division ring `B` over a field `A`
  is not part of `main`.)
* `A`, `B`, `X` range over `Type`.
-/

namespace OMA.S_mo_195433

/-- The right `B`-action on `Hom_A(X, A)`: `(φ · b)(x) = φ (b • x)`. -/
def homAAct {A B X : Type} [CommRing A] [Ring B] [Algebra A B] [AddCommGroup X] [Module B X]
    [Module A X] [IsScalarTower A B X] (φ : X →ₗ[A] A) (b : B) : X →ₗ[A] A where
  toFun x := φ (b • x)
  map_add' x y := by rw [smul_add, map_add]
  map_smul' a x := by rw [smul_comm b a x, map_smul]; rfl

/-- The right `B`-action on `Hom_B(X, B)`: `(f · b)(x) = f x * b`. -/
def homBAct {B X : Type} [Ring B] [AddCommGroup X] [Module B X]
    (f : X →ₗ[B] B) (b : B) : X →ₗ[B] B where
  toFun x := f x * b
  map_add' x y := by rw [map_add, add_mul]
  map_smul' c x := by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]; rfl

theorem main :
    ¬ ∀ (A B X : Type) [CommRing A] [Ring B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
      [AddCommGroup X] [Module B X] [Module A X] [IsScalarTower A B X]
      [Module.Projective B X] [Module.Finite B X],
      ∃ θ : (X →ₗ[A] A) ≃+ (X →ₗ[B] B), ∀ (φ : X →ₗ[A] A) (b : B),
        θ (homAAct φ b) = homBAct (θ φ) b := by
  sorry

end OMA.S_mo_195433

import Mathlib

/-!
# Is the (left or right) Bol property isotopy-invariant?

Source: https://mathoverflow.net/questions/401128

Status: MathOverflow 401128 had no answers in the catalogue snapshot. `main` states the
affirmative answer: each of the two Bol identities, separately, is preserved by loop isotopies.

Question (saolof, MathOverflow 401128, 2021; CC BY-SA 4.0). It is well known that a loop
satisfies both the left Bol property `(x(yx))z = x(y(xz))` and the right Bol property
`((zx)y)x = z((xy)x)` if and only if it is a Moufang loop. It is also well known that the Moufang
property is preserved by loop isotopies. Are the left and right Bol identities preserved
individually by loop isotopies?

Formalization notes:
* A loop is a set with a binary operation `mul` and a two-sided identity `e` such that for all
  `a, b` the equations `mul a x = b` and `mul y a = b` have unique solutions `x` and `y`.
* An isotopy from `(L, mul)` to `(M, mul')` is a triple of bijections `α β γ : L ≃ M` with
  `γ (mul x y) = mul' (α x) (β y)` for all `x y`.
* "Preserved by loop isotopies" is read as: whenever a loop satisfying the identity is isotopic to
  another loop, the other loop satisfies the identity too. `main` asserts this for the left Bol
  identity and for the right Bol identity, each on its own.
-/

namespace OMA.S_mo_401128

universe u v

/-- `(L, mul, e)` is a loop. -/
structure IsLoop {L : Type u} (mul : L → L → L) (e : L) : Prop where
  one_mul : ∀ x, mul e x = x
  mul_one : ∀ x, mul x e = x
  left_div : ∀ a b, ∃! x, mul a x = b
  right_div : ∀ a b, ∃! y, mul y a = b

/-- The left Bol identity `(x(yx))z = x(y(xz))`. -/
def LeftBol {L : Type u} (mul : L → L → L) : Prop :=
  ∀ x y z, mul (mul x (mul y x)) z = mul x (mul y (mul x z))

/-- The right Bol identity `((zx)y)x = z((xy)x)`. -/
def RightBol {L : Type u} (mul : L → L → L) : Prop :=
  ∀ x y z, mul (mul (mul z x) y) x = mul z (mul (mul x y) x)

/-- `(α, β, γ)` is an isotopy from `(L, mul)` to `(M, mul')`. -/
def IsIsotopy {L : Type u} {M : Type v} (mul : L → L → L) (mul' : M → M → M)
    (α β γ : L ≃ M) : Prop :=
  ∀ x y, γ (mul x y) = mul' (α x) (β y)

/-- Both Bol identities are, separately, invariant under loop isotopy. -/
theorem main :
    (∀ (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M) (e' : M)
      (α β γ : L ≃ M), IsLoop mul e → IsLoop mul' e' → IsIsotopy mul mul' α β γ →
      LeftBol mul → LeftBol mul') ∧
    (∀ (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M) (e' : M)
      (α β γ : L ≃ M), IsLoop mul e → IsLoop mul' e' → IsIsotopy mul mul' α β γ →
      RightBol mul → RightBol mul') := by
  sorry

end OMA.S_mo_401128

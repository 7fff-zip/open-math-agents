import Mathlib

/-!
# OEIS A288350

OEIS name: Lexically smallest string of n digits from 1...9, such that no formula using the single
digits in the given order exists that evaluates to 0.

Data: 1, 12, 124, 1251, 12721, 169896, 8985898 (keywords fini, full).

The rules for the formulas (comment in the entry): The formula may use any combination of the four
binary operators +, -, *, /, the unary minus and parentheses. All digits have to be used exactly
once and in the given order. Concatenation of the digits is not allowed. 0/0 in the evaluation of
expressions makes the result invalid.

Conjecture (catalogue text): The last term a(7)=8985898, which is the only string of 7 digits for
which it is not possible to construct an expression with result 0, is conjectured to be the last
sequence term, i.e. for all strings of 8 or more digits expressions with result 0 can be found.

Reading. A formula is a tree (`Formula`) whose leaves are single digits and whose inner nodes are
the unary minus or one of the four binary operations; the tree shape plays the role of the
parentheses. `Formula.digits` lists the digits of the leaves from left to right, so a formula uses
the digit string `s` exactly once each and in the given order when `f.digits = s`; there is no
concatenation. `Formula.eval` evaluates in the rationals and returns `none` as soon as a division
by zero occurs anywhere in the formula (so 0/0, and any other division by zero, makes the result
invalid). `RepresentsZero s` says that some formula on the digit string `s` has value 0. These
definitions are the same as in the statement for the companion sequence A288351.

The sequence has a term a(n) exactly when some string of n digits from 1 to 9 does not represent
0 (the term is the lexically smallest such string), so a(7) is the last term exactly when every
string of 8 or more digits from 1 to 9 represents 0. That is the statement `main`; a string of
`n` digits from 1 to 9 is encoded as a map `s : Fin n → Fin 9` (digit = value + 1). The facts about
7-digit strings quoted in the conjecture (8985898 is the only one that does not represent 0) are
data of the entry and are not part of the conjectured claim.
-/

namespace OMA.S_oeis_a288350

/-- Formulas built from single digits with the unary minus and the binary operations
`+`, `-`, `*`, `/`; the tree structure gives the parenthesization. -/
inductive Formula : Type
  | digit (d : ℕ)
  | neg (f : Formula)
  | add (f g : Formula)
  | sub (f g : Formula)
  | mul (f g : Formula)
  | div (f g : Formula)

/-- The digits used by a formula, read from left to right. -/
def Formula.digits : Formula → List ℕ
  | .digit d => [d]
  | .neg f => f.digits
  | .add f g => f.digits ++ g.digits
  | .sub f g => f.digits ++ g.digits
  | .mul f g => f.digits ++ g.digits
  | .div f g => f.digits ++ g.digits

/-- The value of a formula in `ℚ`, or `none` if a division by zero occurs anywhere in it. -/
def Formula.eval : Formula → Option ℚ
  | .digit d => some (d : ℚ)
  | .neg f =>
    match f.eval with
    | some x => some (-x)
    | none => none
  | .add f g =>
    match f.eval, g.eval with
    | some x, some y => some (x + y)
    | _, _ => none
  | .sub f g =>
    match f.eval, g.eval with
    | some x, some y => some (x - y)
    | _, _ => none
  | .mul f g =>
    match f.eval, g.eval with
    | some x, some y => some (x * y)
    | _, _ => none
  | .div f g =>
    match f.eval, g.eval with
    | some x, some y => if y = 0 then none else some (x / y)
    | _, _ => none

/-- The digit string `s` admits a formula, using its digits once each in the given order,
that evaluates to `0`. -/
def RepresentsZero (s : List ℕ) : Prop :=
  ∃ f : Formula, f.digits = s ∧ f.eval = some 0

/-- The conjecture of OEIS A288350 (a(7) = 8985898 is the last term): every string of `n ≥ 8`
digits from 1 to 9 (a map `s : Fin n → Fin 9` stands for the string with digits `s i + 1`)
admits a formula of value `0`. -/
theorem main : ∀ n ≥ 8, ∀ s : Fin n → Fin 9,
    RepresentsZero (List.ofFn (fun i => (s i : ℕ) + 1)) := by sorry

end OMA.S_oeis_a288350

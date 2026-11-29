import Mathlib

/-!
# OEIS A349960: values of A067095 in order of appearance

Source: https://oeis.org/A349960
Credit: Sudharsan Rajendiran

A067095(m) = floor(X/Y), where X is the concatenation in increasing order of the first m even numbers
(A019520(m)) and Y that of the first m odd numbers (A019519(m)). A349960 lists the values taken by
A067095 in order of their appearance (offset 1: 2, 1, 18, 181, 1817, ...). The OEIS entry considers
u(n) = a(n)/10^(k-1), where k is the number of decimal digits of a(n), notes that u(n) is convergent,
and conjectures (value found by Giorgos Kalogeropoulos) that its limit is 1.81757197277277957...

Conventions: the conjecture is stated as the existence of a limit `c` of u(n) whose decimal expansion
begins 1.81757197277277957, i.e. 1.81757197277277957 <= c < 1.81757197277277958. The n-th value in
order of appearance is A067095 at the n-th index m >= 1 (in increasing order) at which a value not
taken at any earlier index m' >= 1 occurs.
-/

namespace OMA.S_oeis_a349960

/-- A019520(n): concatenation of the first `n` positive even numbers (`0` for `n = 0`). -/
def catEven : ℕ → ℕ
  | 0 => 0
  | n + 1 => catEven n * 10 ^ (Nat.digits 10 (2 * (n + 1))).length + 2 * (n + 1)

/-- A019519(n): concatenation of the first `n` odd numbers (`0` for `n = 0`). -/
def catOdd : ℕ → ℕ
  | 0 => 0
  | n + 1 => catOdd n * 10 ^ (Nat.digits 10 (2 * n + 1)).length + (2 * n + 1)

/-- A067095(m) = floor(A019520(m) / A019519(m)). -/
def f (m : ℕ) : ℕ := catEven m / catOdd m

/-- Indices `m ≥ 1` at which `f` takes a value it has not taken at any earlier index `≥ 1`. -/
def IsNew (m : ℕ) : Prop := 1 ≤ m ∧ ∀ j, 1 ≤ j → j < m → f j ≠ f m

/-- A349960(n) for `n ≥ 1`: the n-th distinct value of A067095 in order of appearance. -/
noncomputable def a (n : ℕ) : ℕ := f (Nat.nth IsNew (n - 1))

/-- u(n) = a(n) / 10^(k-1) where `k` is the number of decimal digits of a(n). -/
noncomputable def u (n : ℕ) : ℝ := (a n : ℝ) / 10 ^ ((Nat.digits 10 (a n)).length - 1)

theorem main :
    ∃ c : ℝ, Filter.Tendsto u Filter.atTop (nhds c) ∧
      (1.81757197277277957 : ℝ) ≤ c ∧ c < 1.81757197277277958 := by
  sorry

end OMA.S_oeis_a349960

import Mathlib

/-!
# A non-principal primitive Dirichlet character takes a value other than 0 and 1 on Fibonacci numbers

Source: https://mathoverflow.net/questions/374689
Credit: Sudharsan Rajendiran

Let `F_n` be the Fibonacci sequence and `χ` a non-principal primitive Dirichlet character. The
question asks whether there always exists `n` with `χ(F_n) ≠ 0, 1`. (The asker adds that ignoring
finitely many characters of each order would also be acceptable; we state the question as asked,
for every such character. Z.-W. Sun conjectured a related statement for Legendre symbols, see
OEIS A241568.)

Conventions: a Dirichlet character of modulus `k` is `χ : DirichletCharacter ℂ k`; primitive is
`χ.IsPrimitive` and non-principal is `χ ≠ 1`. `F_n` is `Nat.fib n`, reduced into `ZMod k`.
-/

namespace OMA.S_mo_374689

theorem main :
    ∀ (k : ℕ) (χ : DirichletCharacter ℂ k), χ.IsPrimitive → χ ≠ 1 →
      ∃ n : ℕ, χ (Nat.fib n : ZMod k) ≠ 0 ∧ χ (Nat.fib n : ZMod k) ≠ 1 := by
  sorry

end OMA.S_mo_374689

import Mathlib

/-!
# ABC quality of coprime integer triangles

Source: https://mathoverflow.net/questions/316564
Credit: @marcusbuffett

The question considers triples `a ≤ b ≤ c` of pairwise coprime positive
integers that form an integer triangle, degenerate case `a + b = c`
included, so `c ≤ a + b`. It conjectures that the quality
`q = log c / log rad(abc)` is always less than `2`, where `rad n` is the
product of the distinct primes dividing `n`. The postscript adds the
obtuse-triangle condition `a ^ 2 + b ^ 2 ≤ c ^ 2`.

`main` states that both versions of the conjecture fail.
-/

namespace OMA.S_mo_316564

/-- The quality bound `q < 2` for a triple, with `rad(abc)` the product of
the distinct prime factors of `abc`. -/
theorem main :
    (¬ ∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c →
        Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → c ≤ a + b →
        Real.log c / Real.log (∏ p ∈ (a * b * c).primeFactors, p) < 2) ∧
    (¬ ∀ a b c : ℕ, 0 < a → a ≤ b → b ≤ c →
        Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → c ≤ a + b →
        a ^ 2 + b ^ 2 ≤ c ^ 2 →
        Real.log c / Real.log (∏ p ∈ (a * b * c).primeFactors, p) < 2) := by
  sorry

end OMA.S_mo_316564

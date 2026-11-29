import Mathlib

/-!
# Residue classes deleted by the twin-prime sieve

Source: https://mathoverflow.net/questions/402208
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For each prime p ≥ 5, the proposed sieve deletes the classes ±⌊(p+3)/6⌋.
We verify that these are exactly the classes for which 6n is congruent to
1 or −1 modulo p, the congruences that make one of 6n − 1 and 6n + 1 divisible
by p.
-/

namespace OMA.S_mo_402208

theorem main : ∀ p n : ℕ, p.Prime → 5 ≤ p →
    let a := (p + 3)/6
    (n % p = a ∨ n % p = p - a) ↔
      (6*n % p = 1 ∨ 6*n % p = p - 1) := by
  sorry

end OMA.S_mo_402208
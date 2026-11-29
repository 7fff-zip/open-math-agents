import Mathlib

/-!
# OEIS A339602: Eventual odd-even frequency comparison in the XOR recurrence

Source: https://oeis.org/A339602

A030101 reverses the base-two digits. We use eventual comparison
of counts in finite prefixes for the stated frequency comparison.
-/

namespace OMA.S_oeis_a339602

def reverseBits (x : ℕ) : ℕ :=
  Nat.ofDigits 2 (Nat.digits 2 x).reverse

def term : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Nat.xor (term n) (reverseBits (term (n + 1))) + 1

def prefixCount (m x : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => term i = x).card

theorem main :
    ∀ p : ℕ, Odd p → ∃ N : ℕ,
      ∀ m ≥ N, prefixCount m (p + 1) < prefixCount m p := by
  sorry

end OMA.S_oeis_a339602

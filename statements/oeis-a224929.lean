import Mathlib

/-!
# A224929: Primes such that concatenation of two adjacent terms and two adjacent digits is also prime.

Source: https://oeis.org/A224929
Credit: @Aryan-Poonacha

The OEIS program starts with 2, 3. It tests the full decimal concatenation
and every adjacent two-digit block, including the block across the join.
Finite prefixes are stored newest first, so occurrence does not assume
that the greedy search continues forever.
-/

namespace OMA.S_oeis_a224929

def allowedDigit (d : ℕ) : Prop := d ∈ [1, 3, 7, 9]

def follows (p q : ℕ) : Prop :=
  let word := (Nat.digits 10 p).reverse ++ (Nat.digits 10 q).reverse
  q.Prime ∧ (Nat.ofDigits 10 word.reverse).Prime ∧
    (∀ d ∈ word, allowedDigit d) ∧ word.IsChain (fun a b => (10*a + b).Prime)

def generated : List ℕ → Prop
  | [] => False
  | [q] => q = 2
  | [q,p] => q = 3 ∧ p = 2
  | q :: p :: r :: rest =>
      generated (p :: r :: rest) ∧
      IsLeast {z : ℕ | z ∉ p :: r :: rest ∧ follows p z} q

theorem main : ∀ p : ℕ, p.Prime → p % 3 = 1 →
    (∀ d ∈ Nat.digits 10 p, allowedDigit d) →
    ∃ earlier : List ℕ, generated (p :: earlier) := by
  sorry

end OMA.S_oeis_a224929

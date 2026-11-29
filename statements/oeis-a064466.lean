import Mathlib

/-!
# A064466: a(0) = 6 and a(n) = Min { m > a(n-1) | both a(n-1) - p and m - p are prime for some prime p } for n > 0.

Source: https://oeis.org/A064466
Credit: @Aryan-Poonacha

Claim of the entry (Reinhard Zumkeller, 2001): The initially very frequent case a(k+1) = a(k) + 2 means that there is
a twin prime (q, q + 2) with a(k+1) = p + (q + 2) and a(k) = p + q. This might illustrate a certain coherence of two
famous conjectures: Goldbach and twin primes.

Reading. The mathematical claim is the first sentence: whenever a(k+1) = a(k) + 2 for some k >= 0, there are primes
p and q with q + 2 prime, a(k+1) = p + (q + 2) and a(k) = p + q. The words initially very frequent and the second
sentence are commentary and are not formalised. The minimum in the definition is Nat sInf; the differences are
natural-number subtractions, which is harmless because a truncated difference is 0, and 0 is not prime.
-/

namespace OMA.S_oeis_a064466

/-- The sequence of the entry, offset 0. -/
noncomputable def a : ℕ → ℕ
  | 0 => 6
  | n + 1 => sInf {m : ℕ | a n < m ∧ ∃ p : ℕ, p.Prime ∧ (a n - p).Prime ∧ (m - p).Prime}

theorem main :
    ∀ k : ℕ, a (k + 1) = a k + 2 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q + 2).Prime ∧ a (k + 1) = p + (q + 2) ∧ a k = p + q := by
  sorry

end OMA.S_oeis_a064466

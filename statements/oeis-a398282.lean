import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Sufficient condition for noninjectivity in a nonempty totient fiber

For the sequence A398282, Miles Englezou gives a sufficient condition for
there to be no exponent producing an injective nonempty fiber. The condition
is that two distinct Fermat primes F and G at most 65537 have p(F−1)+1 and
p(G−1)+1 prime. The accompanying sequence program excludes empty fibers.

Source: https://oeis.org/A398282
-/

namespace OMA.S_oeis_a398282

def SmallFermatPrime (q : ℕ) : Prop :=
  q.Prime ∧ ∃ i : ℕ, q = 2 ^ (2 ^ i) + 1 ∧ q ≤ 65537

theorem main : ∀ (p F G : ℕ), p.Prime → SmallFermatPrime F →
    SmallFermatPrime G → F ≠ G → (p * (F - 1) + 1).Prime →
    (p * (G - 1) + 1).Prime → ∀ (r : ℕ), 0 < r →
    (∃ m : ℕ, Nat.totient m = p * 2 ^ r) →
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  sorry

end OMA.S_oeis_a398282

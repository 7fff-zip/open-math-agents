import Mathlib

/-!
# OEIS A337479: primitive elements of A337386

Source: https://oeis.org/A337479
Credit: Sudharsan Rajendiran

A337479 lists the numbers `k` for which `σ(A003961(k)) ≥ 2 * A003961(k)`, but no proper divisor of
`k` satisfies the same condition. Here A003961 is the prime shift: every prime factor `p` of `k`
is replaced by the next prime, keeping exponents. Peter Munn conjectured (Sep 24 2020) that every
positive integer is either a (possibly trivial) multiple of a term of this sequence or divides
infinitely many terms of this sequence.

Conventions: the next prime after a prime `p` is `Nat.nth Nat.Prime (Nat.primeCounting p)`;
the prime shift is `k.factorization.prod fun p e => nextPrime p ^ e` (so `shift 1 = 1`);
`σ` is `ArithmeticFunction.sigma 1`; a proper divisor of `k` is a divisor `d ∣ k` with `d < k`.
-/

namespace OMA.S_oeis_a337479

/-- The next prime after the prime `p` (the `(π(p)+1)`-th prime). -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting p)

/-- A003961, the prime shift: replace each prime factor `p` of `k` by the next prime. -/
noncomputable def shift (k : ℕ) : ℕ := k.factorization.prod fun p e => nextPrime p ^ e

/-- The defining condition of A337386: `σ(shift k) ≥ 2 * shift k`. -/
def Cond (k : ℕ) : Prop :=
  2 * shift k ≤ ArithmeticFunction.sigma 1 (shift k)

/-- `k` is a term of A337479: `k ≥ 1` satisfies `Cond` and no proper divisor of `k` does. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ Cond k ∧ ∀ d : ℕ, d ∣ k → d < k → ¬ Cond d

theorem main :
    ∀ n : ℕ, 0 < n →
      (∃ t : ℕ, IsTerm t ∧ t ∣ n) ∨ Set.Infinite {t : ℕ | IsTerm t ∧ n ∣ t} := by
  sorry

end OMA.S_oeis_a337479

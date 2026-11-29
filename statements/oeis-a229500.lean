import Mathlib

/-!
# OEIS A229500: lesser Fermi-Dirac twin primes that are not lesser twin primes

Source: https://oeis.org/A229500
Credit: Sudharsan Rajendiran

A229500 lists the smaller members `n` of Fermi-Dirac twin primes (A229064: `n ≥ 5` with both `n`
and `n + 2` in A050376, the numbers of the form `p^(2^k)` with `p` prime and `k ≥ 0`) which are not
the smaller of a pair of ordinary twin primes (A001359). The entry (Vladimir Shevelev) conjectures
that the sequence is infinite, and that only finitely many primes have the form `3^(2^k) + 2`
(equivalently, the sequence contains only finitely many squares). We state both conjectures as a
conjunction.

Conventions: a Fermi-Dirac prime is `n = p ^ 2 ^ k` with `p` prime and `k : ℕ`; the smaller of
ordinary twin primes means `n` and `n + 2` are both prime.
-/

namespace OMA.S_oeis_a229500

/-- Fermi-Dirac primes (A050376): numbers of the form `p^(2^k)` with `p` prime and `k ≥ 0`. -/
def IsFDPrime (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ n = p ^ 2 ^ k

/-- Membership in A229500: `n ≥ 5`, `n` and `n + 2` are Fermi-Dirac primes, and `n`, `n + 2`
are not both prime. -/
def InSeq (n : ℕ) : Prop :=
  5 ≤ n ∧ IsFDPrime n ∧ IsFDPrime (n + 2) ∧ ¬ (n.Prime ∧ (n + 2).Prime)

theorem main :
    Set.Infinite {n : ℕ | InSeq n} ∧ Set.Finite {k : ℕ | (3 ^ 2 ^ k + 2).Prime} := by
  sorry

end OMA.S_oeis_a229500

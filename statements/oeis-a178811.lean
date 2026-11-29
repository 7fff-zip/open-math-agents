import Mathlib

/-!
# OEIS A178811: longest runs of consecutive integers with the prime signature of A025487(n)

Source: https://oeis.org/A178811
Credit: Sudharsan Rajendiran

A178811(n) is the smallest integer that begins the longest run of consecutive integers with the
prime signature of A025487(n), where A025487 lists the products of primorials (the least number of
each prime signature). Jon E. Schoenfield conjectured (Dec 02 2023): a(n) = A025487(n) if A025487(n)
is a powerful number; i.e., if A025487(n) is powerful, then there exists no run of two or more
consecutive integers with the same prime signature as that of A025487(n). We state this second
(run) form.

Conventions: the prime signature of `m` is the multiset of the exponents in its prime factorization,
`m.primeFactors.val.map m.factorization` (empty for `m = 1`). A positive `m` is a product of
primorials iff its exponents are nonincreasing along the primes: `p ≤ q` primes implies
`m.factorization q ≤ m.factorization p`. Powerful means `p ∣ m → p ^ 2 ∣ m` for every prime `p`.
Runs consist of positive integers `x, x + 1`.
-/

namespace OMA.S_oeis_a178811

/-- The prime signature of `m`: the multiset of exponents in the prime factorization of `m`. -/
def sig (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map m.factorization

/-- `m` is a term of A025487 (a product of primorials): positive with exponents nonincreasing
along the primes. -/
def IsProdPrimorials (m : ℕ) : Prop :=
  0 < m ∧ ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → m.factorization q ≤ m.factorization p

/-- `m` is powerful (A001694): every prime dividing `m` divides it at least twice. -/
def IsPowerful (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

theorem main :
    ∀ m : ℕ, IsProdPrimorials m → IsPowerful m →
      ∀ x : ℕ, 1 ≤ x → ¬ (sig x = sig m ∧ sig (x + 1) = sig m) := by
  sorry

end OMA.S_oeis_a178811

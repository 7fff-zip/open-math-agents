import Mathlib

/-!
# A118534: a(n) is the largest k such that prime(n+1) = prime(n) + (prime(n) mod k), or 0 if no such k exists.

Source: https://oeis.org/A118534
Credit: @sobrien032

Definition (Rémi Eismann, 2006, 2008; offset 1): `prime n` is the `n`-th prime
in increasing order, with `prime 1 = 2`. The second component of the OEIS
offset `1,3` records the position of the first term greater than 1 in
absolute value. The sequence is indexed by `n ≥ 1`.

The admissible moduli are positive integers. A modulus greater than
`prime n` leaves remainder `prime n`, so it would make `prime (n + 1)`
equal to the composite number `2 * prime n`. Thus the maximum can be taken
over `1 ≤ k ≤ prime n`. The finite supremum in ℕ is 0 for the empty set.
For example, at `n = 5` the primes are 11 and 13 and the largest modulus is 9.

"Under the twin prime conjecture prime(n+1)-prime(n) = 2 infinitely often, and from that we can conclude that k=prime(n)-2 infinitely often. [Roderick MacPhee, Jul 24 2012]"

The hypothesis says there are infinitely many primes `p` for which
`p + 2` is prime. Both conclusions concern infinitely many indices
`n ≥ 1`. The `k` in the second conclusion is the largest admissible
modulus, as in the sequence name. Natural subtraction is exact in both
conclusions because consecutive primes increase and `prime n ≥ 2`.
The entry separately records the finite comparison with A062234 for
`5 ≤ n ≤ 1000`.
-/

namespace OMA.S_oeis_a118534

/-- The `n`-th prime, counted from `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The greatest positive admissible modulus, with default value 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (prime n)).filter
    (fun k => prime (n + 1) = prime n + prime n % k)).sup id

/-- The twin prime conjecture in its usual form. -/
def TwinPrimeConjecture : Prop := {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- The twin prime conjecture implies both infinite-occurrence claims in A118534. -/
theorem main : TwinPrimeConjecture →
    {n : ℕ | 1 ≤ n ∧ prime (n + 1) - prime n = 2}.Infinite ∧
    {n : ℕ | 1 ≤ n ∧ a n = prime n - 2}.Infinite := by
  sorry

end OMA.S_oeis_a118534

import Mathlib

/-!
# A349997: tail minima of the count of primes between consecutive
squares

Source: https://oeis.org/A349997
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` such that the number of primes in any
interval `[j^2, (j+1)^2]`, `j > k`, is not less than the number of
primes in the interval `[k^2, (k+1)^2]`; equivalently (entry formula),
`A014085(k) >= A014085(a(n))` for all `k >= a(n)`, where `A014085(j)`
counts the primes in `[j^2, (j+1)^2]`.

Conjecture (verbatim in the entry): "All terms are empirical subject
to the validity of Legendre's conjecture and the boundedness of the
scatter band of A014085." `main` states the conjectural content: each
listed term `k` really is a tail minimum, i.e. no later interval
`[j^2, (j+1)^2]`, `j >= k`, contains fewer primes.

## Encoding

* `cnt j` is the number of primes in `[j^2, (j+1)^2]` - `A014085(j)`.
* `main`: for every listed `k`, `cnt j >= cnt k` for all `j >= k`,
  the weak form of the tail-minimum condition (the entry's `k >= a(n)`
  formula includes `j = k`).
-/

namespace OMA.S_oeis_a349997

/-- `A014085 j`: the number of primes in `[j^2, (j+1)^2]`. -/
def cnt (j : ℕ) : ℕ :=
  ((Finset.Icc (j ^ 2) ((j + 1) ^ 2)).filter Nat.Prime).card

/-- The conjecture in A349997: every listed term `k` is a position
where `cnt k` is the minimum of `cnt` over all `j >= k`. -/
theorem main :
    ∀ k ∈ ({1, 7, 11, 17, 18, 26, 27, 32, 46, 50, 56, 58, 85, 88, 92,
      137, 143, 145, 152, 157, 178, 188, 194, 200, 201, 208, 225, 232,
      253, 263, 279, 297, 327, 331, 339, 360, 433, 451, 485, 506, 536,
      541} : Finset ℕ),
      ∀ j : ℕ, k ≤ j → cnt k ≤ cnt j := by
  sorry

end OMA.S_oeis_a349997

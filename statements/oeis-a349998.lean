import Mathlib

/-!
# A349998: strict tail minima of the count of primes between
consecutive squares

Source: https://oeis.org/A349998
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` such that the number of primes in any
interval `[j^2, (j+1)^2]`, `j > k`, exceeds the number of primes in
the interval `[k^2, (k+1)^2]`; equivalently (entry formula),
`A014085(k) > A014085(a(n))` for all `k > a(n)`, where `A014085(j)`
counts the primes in `[j^2, (j+1)^2]`.

Conjecture (verbatim in the entry): "All terms are empirical subject
to the validity of Legendre's conjecture and the boundedness of the
scatter band of A014085." `main` states the conjectural content: each
listed term `k` really is a strict tail minimum, i.e. every later
interval `[j^2, (j+1)^2]`, `j > k`, contains more primes.

## Encoding

* `cnt j` is the number of primes in `[j^2, (j+1)^2]` - `A014085(j)`.
* `main`: for every listed `k`, `cnt j > cnt k` for all `j > k`, the
  strict tail-minimum condition of the entry.
-/

namespace OMA.S_oeis_a349998

/-- `A014085 j`: the number of primes in `[j^2, (j+1)^2]`. -/
def cnt (j : ℕ) : ℕ :=
  ((Finset.Icc (j ^ 2) ((j + 1) ^ 2)).filter Nat.Prime).card

/-- The conjecture in A349998: every listed term `k` is a position
where `cnt k` is strictly smaller than `cnt j` for all `j > k`. -/
theorem main :
    ∀ k ∈ ({5, 9, 14, 17, 23, 26, 30, 42, 49, 55, 56, 80, 85, 89, 119,
      137, 143, 149, 156, 174, 178, 188, 194, 200, 207, 219, 228, 247,
      261, 263, 279, 297, 327, 335, 356, 425, 433, 451, 485, 506, 536,
      600} : Finset ℕ),
      ∀ j : ℕ, k < j → cnt k < cnt j := by
  sorry

end OMA.S_oeis_a349998

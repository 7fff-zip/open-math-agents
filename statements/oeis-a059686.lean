import Mathlib

/-!
# A059686: Grimm numbers

Source: https://oeis.org/A059686
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the largest `k` such that for each `m` in
`{n+1, n+2, ..., n+k}` there corresponds a different prime factor
`p_m`, i.e. the map `m ↦ p_m` is injective and `p_m` is a prime divisor
of `m`.

Conjecture (the conjecture of Grimm discussed in the entry, cf. Guy
(2004) cited there): whenever `n+1, ..., n+k` are consecutive composite
integers, each of them can be assigned a different prime factor. This
is the classical conjecture of Grimm (1969): a set of injective prime
divisors always exists for a run of consecutive composite numbers.

## Encoding

* `Assigns n m f`: `f i` is a prime divisor of `n + i` for
  `1 ≤ i ≤ m`, and `f` is injective on that index range.
* `main`: for every run `n+1, ..., n+m` of composite numbers such an
  assignment exists. Since a prime `n + i` is its own only possible
  prime factor, restricting to runs of composites is the faithful and
  customary form of Grimm's conjecture.
-/

namespace OMA.S_oeis_a059686

/-- `f` assigns to each integer `n + i`, `1 ≤ i ≤ m`, a prime factor
`f i`, different integers receiving different prime factors. -/
def Assigns (n m : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ m → Nat.Prime (f i) ∧ f i ∣ (n + i)) ∧
    ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → f i = f j → i = j

/-- Grimm's conjecture: any run of `m` consecutive composite integers
`n + 1, ..., n + m` admits an injective assignment of prime
factors. -/
theorem main :
    ∀ n m : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ m → ¬ Nat.Prime (n + i)) →
      ∃ f : ℕ → ℕ, Assigns n m f := by
  sorry

end OMA.S_oeis_a059686

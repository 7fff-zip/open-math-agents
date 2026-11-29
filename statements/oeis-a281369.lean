import Mathlib

/-!
# OEIS A281369: orbit of 25 under the map m -> A280864(m)

Source: https://oeis.org/A281369
Credit: Sudharsan Rajendiran

A281369 is the orbit `25, A280864(25), A280864(A280864(25)), ...` (offset 1), where A280864 (offset 1)
is the lexicographically earliest infinite sequence of distinct positive terms such that, for any
prime `p`, any run of consecutive multiples of `p` has length exactly 2. The entry says that
the orbit containing 25 appears to be the first infinite orbit. We state: the
forward orbit of 25 never repeats a value (so it is infinite), and every `m` with `1 ≤ m < 25` lies on
a finite cycle (`t^[k] m = m` for some `k ≥ 1`), so 25 is the least starting point of an infinite orbit.

Conventions: A280864 is computed by the greedy rule of its Mathematica program: with `r` and `s`
the radicals of the last two terms, `w = gcd(r, s)` (forbidden primes) and `m = r / w` (required
primes), the next term is the least unused positive multiple of `m` coprime to `w`; starting from
`a(1) = 1, a(2) = 2`. `terms k = [a (k+2), ..., a 1]` (newest first) and `t n` reads off `a(n)`.
`rad n = ∏ p ∈ n.primeFactors, p`.
-/

namespace OMA.S_oeis_a281369

/-- The radical of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The next term of A280864 after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  let w := Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))
  let m := rad (l.getD 0 1) / w
  sInf {k | 0 < k ∧ m ∣ k ∧ k ∉ l ∧ Nat.Coprime w k}

/-- `terms k = [a (k+2), ..., a 1]` for A280864, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A280864(n) for `n ≥ 1`. -/
noncomputable def t (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: the orbit of 25 under A280864 is infinite (its terms are pairwise distinct) and it
is the first infinite orbit: every `1 ≤ m < 25` is periodic. -/
theorem main :
    (∀ i j : ℕ, t^[i] 25 = t^[j] 25 → i = j) ∧
      ∀ m : ℕ, 1 ≤ m → m < 25 → ∃ k : ℕ, 1 ≤ k ∧ t^[k] m = m := by
  sorry

end OMA.S_oeis_a281369

import Mathlib

/-!
# OEIS A281370: orbit of 25 under the inverse of the map m -> A280864(m)

Source: https://oeis.org/A281370
Credit: Sudharsan Rajendiran

A281370 is the orbit of 25 under the inverse of A280864: `b(1) = 25` and `A280864(b(k+1)) = b(k)`
(offset 1), where A280864 (offset 1)
is the lexicographically earliest infinite sequence of distinct positive terms such that, for any
prime `p`, any run of consecutive multiples of `p` has length exactly 2. The entry says that
the orbit containing 25 appears to be the first infinite orbit. For the
inverse orbit we state: there is an infinite backward orbit of 25, i.e. a sequence `b` of positive
integers with `b 0 = 25`, `A280864(b (k+1)) = b k` for all `k`, and pairwise distinct terms (so the
orbit of 25 under the inverse map is defined at every step and is infinite).

Conventions: A280864 is computed by the greedy rule of its Mathematica program: with `r` and `s`
the radicals of the last two terms, `w = gcd(r, s)` (forbidden primes) and `m = r / w` (required
primes), the next term is the least unused positive multiple of `m` coprime to `w`; starting from
`a(1) = 1, a(2) = 2`. `terms k = [a (k+2), ..., a 1]` (newest first) and `t n` reads off `a(n)`.
`rad n = ∏ p ∈ n.primeFactors, p`.
-/

namespace OMA.S_oeis_a281370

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

/-- Conjecture: the orbit of 25 under the inverse of A280864 is infinite: there is an injective
backward orbit `b` of positive integers starting at 25. -/
theorem main :
    ∃ b : ℕ → ℕ, b 0 = 25 ∧ (∀ k, 1 ≤ b k) ∧ (∀ k, t (b (k + 1)) = b k) ∧
      Function.Injective b := by
  sorry

end OMA.S_oeis_a281370

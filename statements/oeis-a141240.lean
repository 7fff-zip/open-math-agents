import Mathlib

/-!
# OEIS A141240: least k making k P (k P - 1) - 1 prime, iterated from P(0) = 31

Source: https://oeis.org/A141240
Credit: Sudharsan Rajendiran

Starting with `P(0) = 31`, A141240(n) (offset 1) is the least `k = k(n) >= 1` such that
`k P(n-1) (k P(n-1) - 1) - 1` is prime, and this prime is `P(n)`. Charles R Greathouse IV remarked
(Dec 27 2011) that under the Bunyakovsky conjecture, `a(n)` exists for every `n`.

Conventions: we state this conditional claim. The Bunyakovsky conjecture is stated in its standard
form: every `f ∈ ℤ[X]` of degree at least 1 with positive leading coefficient, irreducible in `ℤ[X]`,
and such that no prime divides all values `f(m)` (`m ∈ ℤ`), takes infinitely many prime values
`f(m)` at natural numbers `m` (measured as `(f.eval m).natAbs`). `P n` is the 0-indexed chain of
primes, the next prime being taken at the least `k` (the `sInf`, which is `0` if no `k` exists).
The conclusion is that at every step `n` a suitable `k >= 1` exists, i.e. `a(n + 1)` exists.
-/

namespace OMA.S_oeis_a141240

/-- The Bunyakovsky conjecture. -/
def Bunyakovsky : Prop :=
  ∀ f : Polynomial ℤ, 1 ≤ f.natDegree → 0 < f.leadingCoeff → Irreducible f →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ f.eval m) →
      Set.Infinite {m : ℕ | (f.eval (m : ℤ)).natAbs.Prime}

/-- The value `k P (k P - 1) - 1`. -/
def g (P k : ℕ) : ℕ := k * P * (k * P - 1) - 1

/-- The least `k >= 1` with `g P k` prime (`0` if there is none). -/
noncomputable def leastK (P : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ (g P k).Prime}

/-- The primes `P(n)`: `P(0) = 31`, `P(n+1) = g (P n) (leastK (P n))`. -/
noncomputable def P : ℕ → ℕ
  | 0 => 31
  | n + 1 => g (P n) (leastK (P n))

theorem main : Bunyakovsky → ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (g (P n) k).Prime := by
  sorry

end OMA.S_oeis_a141240

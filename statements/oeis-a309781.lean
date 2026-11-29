import Mathlib

/-!
# OEIS A309781: smallest even number with n odd prime divisors of a special kind

Source: https://oeis.org/A309781
Credit: @max-otc

a(n) is the smallest even m having exactly n distinct odd prime divisors p, each with some k, 0 < k < p-1, such that p-k divides m-k. Offset 1.
Stated conjecture: for n > 1, a(n) is squarefree and for every odd prime p dividing a(n), a(n)/p - 1 is composite with least prime divisor q < p. Also, no term (n ≥ 1) is divisible by 3.
Divisibility is taken in ℤ.
Not stated here: the remark that a(1) is the only known nonsquarefree term, and the remarks on 7 and 97-smoothness.
-/

namespace OMA.S_oeis_a309781

/-- p has the property with respect to m: some k with 0 < k < p-1 gives p-k ∣ m-k. -/
def Good (m p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k + 1 < p ∧ ((p : ℤ) - k) ∣ ((m : ℤ) - k)

/-- The odd prime divisors of m. -/
def oddPF (m : ℕ) : Finset ℕ := (Nat.primeFactors m).filter (fun p => p ≠ 2)

/-- a n is the least even m with exactly n odd prime divisors, all Good. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | Even m ∧ (oddPF m).card = n ∧ ∀ p ∈ oddPF m, Good m p}

theorem main :
    (∀ n : ℕ, 1 < n →
      Squarefree (a n) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a n →
        (1 < a n / p - 1 ∧ ¬ Nat.Prime (a n / p - 1) ∧ Nat.minFac (a n / p - 1) < p)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ a n) := by
  sorry

end OMA.S_oeis_a309781

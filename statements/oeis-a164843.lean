import Mathlib

/-!
# OEIS A164843: smallest magic constant of an n X n magic square with distinct prime entries

Source: https://oeis.org/A164843
Credit: @max-otc

Claim: for n ≥ 3, a(n) ≥ m(n), where m(n) is the smallest integer of the same parity as n
that is ≥ (Sum_{k=1..n^2} prime(k+1))/n. Conjecture: for n > 4, a(n) = m(n) or a(n) = m(n)+2.
Conventions: offset 3. prime(j) is Nat.nth Nat.Prime (j-1), so prime(k+1) is Nat.nth Nat.Prime k.
The condition S/n ≤ m is written as S ≤ m*n. The statement is the conjunction of the inequality
(for all n ≥ 3) and the conjecture (for all n > 4).
-/

namespace OMA.S_oeis_a164843

/-- `IsMagicPrime n s`: there is an n×n array of pairwise distinct primes whose rows, columns
and both diagonals all sum to `s`. -/
def IsMagicPrime (n s : ℕ) : Prop :=
  ∃ f : Fin n → Fin n → ℕ,
    Function.Injective (fun p : Fin n × Fin n => f p.1 p.2) ∧
    (∀ i j, (f i j).Prime) ∧
    (∀ i, ∑ j, f i j = s) ∧
    (∀ j, ∑ i, f i j = s) ∧
    (∑ i, f i i = s) ∧
    (∑ i, f i (Fin.rev i) = s)

/-- a(n): the smallest magic constant of an n×n magic square with distinct prime entries. -/
noncomputable def a (n : ℕ) : ℕ := sInf {s : ℕ | IsMagicPrime n s}

/-- m(n): the smallest integer of the same parity as n that is ≥ (∑_{k=1..n^2} prime(k+1))/n. -/
noncomputable def m (n : ℕ) : ℕ :=
  sInf {t : ℕ | t % 2 = n % 2 ∧ (∑ k ∈ Finset.Icc 1 (n ^ 2), Nat.nth Nat.Prime k) ≤ t * n}

theorem main :
    (∀ n : ℕ, 3 ≤ n → m n ≤ a n) ∧
    (∀ n : ℕ, 4 < n → a n = m n ∨ a n = m n + 2) := by
  sorry

end OMA.S_oeis_a164843

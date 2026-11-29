import FormalConjectures.ErdosProblems.«456»

-- Reduction Erdos456.erdos_456.parts.iii.R1 of Erdős Problem 456 — iii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Maximal-proper-divisor `sInf`-free reduction of Erdős Problem 456 (iii)

For every odd prime `q ≥ 3`:
1. `Erdos456.m (q - 1) = q` holds unconditionally, since `φ(q) = q - 1` while `0 < φ(k) < k ≤ q - 1`
   for all `2 ≤ k < q` and `φ(1) = 1 < q - 1`.
2. Any `n` with `m n = q` divides `φ(q) = q - 1`; if `n < q - 1`, then `n` divides `(q - 1) / r`
   for some prime `r ∣ (q - 1)`. Thus `∀ n, m n = q ↔ n = q - 1` is equivalent to every maximal
   proper divisor `(q - 1) / r` dividing `φ(k)` for some `0 < k < q`.

This eliminates `Erdos456.m`, `sInf`, `Set.Infinite`, and the universal quantifier over `n : ℕ`.
-/

namespace OMA.R_Erdos456_erdos_456_parts_iii_R1

/-- Bridge: `m (q - 1) = q` for odd primes and maximal proper divisor factorization reduce
`Erdos456.erdos_456.parts.iii` to checking `(q - 1) / r ∣ φ(k)` for prime divisors `r ∣ q - 1`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧ 3 ≤ q ∧
    ∀ r : ℕ, r.Prime → r ∣ (q - 1) → ∃ k : ℕ, 0 < k ∧ k < q ∧ ((q - 1) / r) ∣ Nat.totient k) →
  {q : ℕ | q.Prime ∧ ∀ n : ℕ, Erdos456.m n = q ↔ n = q - 1}.Infinite

/-- Open core: for every `N : ℕ`, there exists an odd prime `q ≥ N` (`3 ≤ q`) such that for every
prime `r ∣ (q - 1)`, there exists `0 < k < q` with `((q - 1) / r) ∣ Nat.totient k`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧ 3 ≤ q ∧
    ∀ r : ℕ, r.Prime → r ∣ (q - 1) → ∃ k : ℕ, 0 < k ∧ k < q ∧ ((q - 1) / r) ∣ Nat.totient k

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos456_erdos_456_parts_iii_R1

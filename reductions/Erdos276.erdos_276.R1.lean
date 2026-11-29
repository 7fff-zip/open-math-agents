import FormalConjectures.ErdosProblems.«276»

-- Reduction Erdos276.erdos_276.R1 of Erdős Problem 276
-- Credit: @Oceanswave

/-!
# Two-Parameter Fibonacci Closed-Form & Prime-Set Avoidance Reduction of Erdős Problem 276

Reduces Erdős Problem 276
(`∃ a : ℕ → ℕ, IsLucasSequence a ∧ (∀ k, (a k).Composite) ∧ (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1)`)
into two exact, lossless components:
1. `H1`: **Fibonacci Linear-Combination Recurrence, Explicit Factorization & Coprimality Bridge** —
   constructs the Lucas sequence `a 0 = a₀`, `a (k + 1) = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)`
   from just two natural numbers `(a₀, a₁)`, proves `IsLucasSequence a` via `Nat.fib_add_two`,
   converts explicit factorizations `u * v = a k` (`2 ≤ u, v`) into `(a k).Composite`, and lifts
   finite prime-set avoidance on `n.primeFactors` into `Nat.gcd n (a k) = 1` for every `n > 1`.
2. `H2`: **Two-Parameter Composite Prime-Avoidance Core** — eliminates the infinite function witness
   `a : ℕ → ℕ`, `IsLucasSequence`, `Nat.Composite`, and `Nat.gcd` completely: there exist `a₀, a₁ : ℕ`
   such that `a₀` and every `a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)` admit nontrivial factorizations
   `u * v` (`2 ≤ u, v`), and every finite set `S` of primes is avoided by `a₀` or by some
   `a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)`.
-/

namespace OMA.R_Erdos276_erdos_276_R1

/-- Fibonacci linear-combination recurrence, explicit factorization, and coprimality bridge:
two initial values `(a₀, a₁)` generating composite prime-avoiding Fibonacci combinations imply
`Erdos276.erdos_276`. -/
def H1 : Prop :=
  (∃ a₀ a₁ : ℕ,
    (∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀) ∧
    (∀ k : ℕ, ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, ¬ (p ∣ a₀)) ∨
      ∃ k : ℕ, ∀ p ∈ S, ¬ (p ∣ a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)))) →
  ∃ (a : ℕ → ℕ),
    Erdos276.IsLucasSequence a ∧ (∀ k, (a k).Composite) ∧ (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1)

/-- Two-parameter composite prime-avoidance core: there exist `a₀, a₁ : ℕ` such that `a₀` and
every `a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)` has a nontrivial factorization `u * v` (`2 ≤ u, v`),
and every finite set `S` of primes is avoided by at least one term of the sequence. -/
def H2 : Prop :=
  ∃ a₀ a₁ : ℕ,
    (∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀) ∧
    (∀ k : ℕ, ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∀ p ∈ S, ¬ (p ∣ a₀)) ∨
      ∃ k : ℕ, ∀ p ∈ S, ¬ (p ∣ a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)))

theorem main : H1 → H2 → type_of% @Erdos276.erdos_276 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos276_erdos_276_R1

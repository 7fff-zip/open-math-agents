import FormalConjectures.Paper.PrimeTuples

/-!
# Prime tuples conjecture: split off the degenerate tuples

If all k linear forms a_i n + b_i coincide, the tuple is a single form a n + b, admissibility
forces gcd(a, b) = 1, and the statement is Dirichlet's theorem on primes in arithmetic
progressions. H1 records this case, H2 is the genuine conjecture for tuples with at least two
distinct forms (already open for n, n + 2).
-/

-- Credit: @dogaozden

namespace OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1

/-- Tuples whose forms all coincide (Dirichlet's theorem). -/
def H1 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    (∀ i j, a i = a j ∧ b i = b j) →
    Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}

/-- Tuples with at least two distinct forms. -/
def H2 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    ¬ (∀ i j, a i = a j ∧ b i = b j) →
    Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}

theorem main : H1 → H2 → type_of% @PrimeTuplesConjecture.prime_tuples_conjecture := by
  intro h1 h2 k hk a b hab
  by_cases h : ∀ i j, a i = a j ∧ b i = b j
  · exact h1 hk a b hab h
  · exact h2 hk a b hab h

end OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1

import FormalConjectures.Wikipedia.Andrica

/-!
# Andrica's conjecture: split off the first fifty indices

H1 is `√p_{n+1} - √p_n < 1` for the indices `n < 50` (primes up to 233), a finite
verification: it follows from the integer inequality `(p_{n+1} - p_n - 1)^2 < 4 p_n`, checked
against the table of the first 51 primes. H2 is the conjecture for `n ≥ 50`.
-/

-- Credit: @dogaozden

namespace OMA.R_Andrica_andrica_conjecture_R2

/-- The indices below fifty. -/
def H1 : Prop := ∀ n : ℕ, n < 50 →
    Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

/-- The open part: indices from fifty on. -/
def H2 : Prop := ∀ n : ℕ, 50 ≤ n →
    Real.sqrt ((n+1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1

theorem main : H1 → H2 → type_of% @Andrica.andrica_conjecture := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 50 with hn | hn
  · exact h1 n hn
  · exact h2 n hn

end OMA.R_Andrica_andrica_conjecture_R2

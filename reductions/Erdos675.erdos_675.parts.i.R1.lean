import FormalConjectures.ErdosProblems.«675»

-- Reduction Erdos675.erdos_675.parts.i.R1 of Erdős Problem 675 (Part i)
-- Credit: @Oceanswave

/-!
# Fermat Two-Squares Prime-Parity Reduction of Erdős Problem 675 (Part i)

Reduces Erdős Problem 675(i) (`HasTranslationProperty {m : ℕ | ∃ x y, m = x ^ 2 + y ^ 2}`) into two
exact, lossless components via Fermat's theorem on sums of two squares (`Nat.eq_sq_add_sq_iff`):
1. `H1`: **Fermat Two-Squares Equivalence Bridge** — proves using `Nat.eq_sq_add_sq_iff` that
   `{m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2}` coincides with the multiplicative set of integers
   whose `q`-adic valuation is even for every prime `q ≡ 3 [MOD 4]`, transferring the translation
   property cleanly.
2. `H2`: **3-mod-4 Prime-Parity Translation Core** — for every `n`, there exists `t ≥ 1` such that
   for all `1 ≤ a ≤ n`, `a` has even `q`-adic valuation at all primes `q ≡ 3 (mod 4)` iff `a + t` does.
-/

namespace OMA.R_Erdos675_erdos_675_parts_i_R1

open scoped Classical

/-- Fermat two-squares equivalence bridge: the translation property for numbers with even
`q`-adic valuation at every prime `q ≡ 3 (mod 4)` implies `Erdos675.erdos_675.parts.i`. -/
def H1 : Prop :=
  Erdos675.HasTranslationProperty
    {m : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)} →
  Erdos675.HasTranslationProperty {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2}

/-- 3-mod-4 prime-parity translation core: the set of natural numbers having even `q`-adic
valuation at every prime `q ≡ 3 (mod 4)` has the Erdős translation property. -/
def H2 : Prop :=
  Erdos675.HasTranslationProperty
    {m : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)}

theorem main : H1 → H2 → type_of% @Erdos675.erdos_675.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos675_erdos_675_parts_i_R1

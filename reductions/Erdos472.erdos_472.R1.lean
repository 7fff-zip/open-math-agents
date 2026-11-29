import FormalConjectures.ErdosProblems.«472»

-- Reduction Erdos472.erdos_472.R1 of Erdős Problem 472
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Deterministic finite-seed reduction of Erdős Problem 472

In an Ulam prime extension `q`, every term is prime and `q` is strictly increasing, so for each
`t ≥ m` the map `i ↦ q (t - 1) + q i - 1` is strictly increasing and always exceeds `q (t - 1)`.
Consequently the least eligible next prime is uniquely determined as `q (t - 1) + p - 1` for the
**first** element `p` of the current strictly increasing prefix making `q (t - 1) + p - 1` prime.

Expressing this deterministic `k`-step extension directly via `Nat.rec` on finite lists `L : List ℕ`
eliminates the existential over an infinite sequence `q : ℕ → ℕ` as well as `IsLeast`,
`EligibleNextPrime`, `InitialPrimeSegment`, and `UlamPrimeExtension` completely.
-/

namespace OMA.R_Erdos472_erdos_472_R1

/-- Bridge: monotonicity of the deterministic greedy extension and minimality of `List.find?`
reduce `Erdos472.erdos_472` to existence of a finite strictly increasing prime seed `L` whose
deterministic extension never stalls. -/
def H1 : Prop :=
  (∃ L : List ℕ, L ≠ [] ∧ (∀ p ∈ L, p.Prime) ∧ L.Pairwise (· < ·) ∧
    ∀ k : ℕ,
      let s : List ℕ := Nat.rec L (fun _ prev =>
        match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
        | some p => prev ++ [prev.getLastD 0 + p - 1]
        | none => prev) k
      ∃ p ∈ s, (s.getLastD 0 + p - 1).Prime) →
  ∃ m : ℕ, ∃ q : ℕ → ℕ, Erdos472.UlamPrimeExtension m q

/-- Open core: there exists a nonempty strictly increasing list `L` of primes such that at every
step `k`, the `k`-step deterministic greedy extension contains an element `p` with
`last + p - 1` prime. -/
def H2 : Prop :=
  ∃ L : List ℕ, L ≠ [] ∧ (∀ p ∈ L, p.Prime) ∧ L.Pairwise (· < ·) ∧
    ∀ k : ℕ,
      let s : List ℕ := Nat.rec L (fun _ prev =>
        match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
        | some p => prev ++ [prev.getLastD 0 + p - 1]
        | none => prev) k
      ∃ p ∈ s, (s.getLastD 0 + p - 1).Prime

theorem main : H1 → H2 → type_of% @Erdos472.erdos_472 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos472_erdos_472_R1

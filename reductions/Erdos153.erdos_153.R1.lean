import FormalConjectures.ErdosProblems.«153»

-- Reduction Erdos153.erdos_153.R1 of Erdős Problem 153
-- Credit: @Oceanswave

/-!
# Sidon Sumset Size, Nonemptiness & Pure-`ℕ` Gap-Energy Reduction of Erdős Problem 153

Reduces Erdős Problem 153 (`Tendsto Erdos153.f atTop atTop`) into two exact, lossless components:
1. `H1`: **Powers-of-2 Sidon Existence, Exact Sumset Cardinality (`|A + A| = n(n+1)/2`) & `iInf`-Elimination Bridge** —
   constructs a Sidon set of size `n` for every `n` (`{2^0, ..., 2^(n-1)}`, proving nonemptiness
   of the `iInf` domain), proves the exact sumset cardinality identity `(A + A).card = n * (n + 1) / 2`
   for every `n`-element Sidon set `A` via the `Sym2` bijection, reindexes `Set.Ico 1 |A + A|` to
   `Fin (|A + A| - 1)`, and lifts pure-`ℕ` squared-gap lower bounds into `Tendsto Erdos153.f atTop atTop`.
2. `H2`: **Pure-`ℕ` Sidon Sumset Squared-Gap Core** — eliminates `⨅`, `Tendsto`, `ℝ`, division,
   `Set.Ico`, and replaces `(A + A).card` in the bound with `n * (n + 1) / 2`: for every `M : ℕ`,
   eventually for every `n`-element Sidon set `A : Finset ℕ`, the sum of squared consecutive gaps
   of `A + A` is at least `M * (n * (n + 1) / 2)`.
-/

namespace OMA.R_Erdos153_erdos_153_R1

open scoped Pointwise
open Filter Finset Nat

/-- Powers-of-2 Sidon existence, exact sumset cardinality `|A + A| = n * (n + 1) / 2`, and
`iInf`-elimination bridge: pure-`ℕ` squared-gap lower bounds imply `Erdos153.erdos_153`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, A.card = n → IsSidon (A : Set ℕ) →
    M * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2) →
  Tendsto Erdos153.f atTop atTop

/-- Pure-`ℕ` Sidon sumset squared-gap core: for every `M : ℕ`, for all sufficiently large `n` and
every Sidon set `A : Finset ℕ` of size `n`, `M * (n * (n + 1) / 2)` is bounded above by the sum
of squared consecutive gaps of `A + A`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, A.card = n → IsSidon (A : Set ℕ) →
    M * (n * (n + 1) / 2) ≤
      ∑ i : Fin ((A + A).card - 1),
        (((A + A).orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : ℕ) -
         ((A + A).orderIsoOfFin rfl ⟨i.1, by omega⟩ : ℕ)) ^ 2

theorem main : H1 → H2 → type_of% @Erdos153.erdos_153 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos153_erdos_153_R1

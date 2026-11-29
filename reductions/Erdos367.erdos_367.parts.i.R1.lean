import FormalConjectures.ErdosProblems.«367»

/-!
# Erdős Problem 367 (i): split off windows of length at most 2

For k ≤ 2 the bound is trivial, as van Doorn notes: the 2-full part B₂(m) divides m, so the
product over a window of length k ≤ 2 starting at n is at most (n + 2)² ≤ 4n², which is
n^(2 + o(1)). H1 records these lengths; H2 is the open part, k ≥ 3, where the stronger bound
≪ n² is known to fail (`Erdos367.erdos_367.variants.k_ge_three_lower`).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos367_erdos_367_parts_i_R1

open Asymptotics Filter Erdos367

/-- The n^(2+o(1)) bound for windows of length 1 and 2. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

/-- The n^(2+o(1)) bound for every window length k ≥ 3. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

theorem main : H1 → H2 → type_of% @Erdos367.erdos_367.parts.i := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 3 with h | h
  · exact h1 k hk (by omega)
  · exact h2 k h

end OMA.R_Erdos367_erdos_367_parts_i_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Squarefree cofactors by prime squares (`R1.H2.R1.H2.R1.H2.R3.H3.R1.H1.R1`)

The step asks for `B ≥ 35` and `T` such that more than `T / B` of the `u < T` make every one of
the 18 numbers `q = M / (i + 1) * (B! (u + 1)) - 1` squarefree with all prime factors above `B`
at most `sqrt (2 n)`.

`H1` is the prime-square test for squarefreeness: a natural number not divisible by `p * p`
for any prime `p` is squarefree.

`H2` is the step with `Squarefree q` written as that prime-square test. By `H1` every `u`
counted by `H2` is counted by the step, so `H2` gives the step. (The two conditions are in
fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1

open Finset
open scoped Classical

/-- A natural number with no prime square divisor is squarefree. -/
def H1 : Prop :=
  ∀ q : ℕ, (∀ p : ℕ, p.Prime → ¬ p * p ∣ q) → Squarefree q

/-- The step with squarefreeness given by the prime-square test. -/
def H2 : Prop :=
  ∃ B : ℕ, 35 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ,
      T / B <
        ((range T).filter (fun u =>
          let n := M * (B.factorial * (u + 1)) - 1
          ∀ i ∈ range 18,
            let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
            (∀ p : ℕ, p.Prime → ¬ p * p ∣ q) ∧
            ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨B, hB, T, hT⟩ := h2
  refine ⟨B, hB, T, lt_of_lt_of_le hT (card_le_card ?_)⟩
  intro u hu
  rw [mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  intro n i hi q
  exact ⟨h1 q (hu.2 i hi).1, (hu.2 i hi).2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1

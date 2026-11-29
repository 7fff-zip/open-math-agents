import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R4.H1.R2.H2.R1.H2.R1.H2.R1.H2.

/-!
# Erdős 1052, the exponent of 2: six prime factors excluded, seven or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least six distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step in the line of Subbarao and Warren): no unitary perfect number
  has exactly six distinct prime factors. The equation `∏ (1 + q_i) = 2 ∏ q_i` has 39,849
  solutions in integers `2 ≤ q_1 < ... < q_6` (the largest entry is `4294967295`), and none of
  them is pairwise coprime.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least seven distinct prime factors. It is a restriction of the step, so not stronger. The
  fifth known unitary perfect number has twelve distinct prime factors; whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-- No unitary perfect number has exactly six distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 6

/-- The open core: bounded exponent of 2 once there are at least seven prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hc => ?_⟩
  have h6 := h1 n hn
  exact hA n hn (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
-- Re-run after the statement or reduction merged upstream.

import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2.

/-!
# Erdős 1052: eight and nine prime factors excluded, ten or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least eight distinct prime factors. Write the unitary prime-power parts of a unitary perfect
number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification step; the nine-factor case is part of Wall's theorem of 1988 that a new
  unitary perfect number has at least nine odd prime-power components): no unitary perfect number has eight or nine distinct prime factors.
  It is a finite statement, proved by a bounded search over sorted pairwise coprime solutions of
  `∏ (1 + q_i) = 2 ∏ q_i`. The search uses that exactly one part is a power of `2`, the count of
  factors `2` on both sides, the fact that the reduced denominator of the running ratio divides
  the product of the remaining parts, and a pivot on a known prime of that denominator.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at least ten distinct prime
  factors. It is a restriction of the step, so not stronger. Whether there are infinitely many
  unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

/-- No unitary perfect number has eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn hc => hB n hn ?_⟩
  by_contra hlt
  exact h1 n hn hc (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

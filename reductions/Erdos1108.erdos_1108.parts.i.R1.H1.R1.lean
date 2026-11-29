import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1
import Mathlib

/-!
# Squares among sums of distinct factorials: the local obstruction modulo `7!`

Target: step `Erdos1108.erdos_1108.parts.i.R1.H1`, only finitely many sums of distinct factorials
are perfect squares.

Write `a = ∑_{n ∈ S} n!`. Every `n!` with `n ≥ 7` is divisible by `7! = 5040`, so modulo `5040`
the number `a` is congruent to its small part `s = ∑_{n ∈ S, n < 7} n!`, one of the `64` subset
sums of `1!, …, 6!`. Exactly `10` of them, `0, 1, 9, 25, 121, 144, 721, 729, 841, 865`, are
squares modulo `5040`; each of the other `54` is a non-residue modulo `16`, `9`, `5` or `7`.

* `H1`: the sums whose small part is one of the `54` non-residues (there are no squares at all);
* `H2`: the sums whose small part is one of the `10` residues, where no congruence obstruction
  modulo `7!` remains.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1

/-- Squares whose small part `∑_{n ∈ S, n < 7} n!` is not a square modulo `7!`. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ a = ∑ n ∈ S, n.factorial ∧
    (∑ n ∈ S.filter (· < 7), n.factorial) ∉
      ({0, 1, 9, 25, 121, 144, 721, 729, 841, 865} : Finset ℕ) ∧ ∃ m : ℕ, m ^ 2 = a}

/-- Squares whose small part is a square modulo `7!`. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ a = ∑ n ∈ S, n.factorial ∧
    (∑ n ∈ S.filter (· < 7), n.factorial) ∈
      ({0, 1, 9, 25, 121, 144, 721, 729, 841, 865} : Finset ℕ) ∧ ∃ m : ℕ, m ^ 2 = a}

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨⟨S, hS, ha⟩, hm⟩
  by_cases h : (∑ n ∈ S.filter (· < 7), n.factorial) ∈
      ({0, 1, 9, 25, 121, 144, 721, 729, 841, 865} : Finset ℕ)
  · exact Or.inr ⟨S, hS, ha, h, hm⟩
  · exact Or.inl ⟨S, hS, ha, h, hm⟩

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1

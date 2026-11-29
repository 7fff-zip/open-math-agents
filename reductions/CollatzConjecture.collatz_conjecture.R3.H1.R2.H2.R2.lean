import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R2 of step CollatzConjecture.collatz_conjecture.R3.H1.R2.H2
-- Credit: @Twalways

/-!
# Complete Sharp Korec (1994) Power-Law Contraction Reduction (`α > log 3 / log 4`)

Korec (1994), *A density estimate for the 3x+1 problem*, Math. Slovaca 44 (1994), 85–89, proved
that for **every** rational exponent `p / q > log 3 / log 4 ≈ 0.79248` (equivalently `3^q < 4^p`),
almost all positive integers (natural density `1`) have a Collatz iterate strictly below `n^(p/q)`.

This splits `R3.H1.R2.H2` cleanly with zero finite cutoffs and zero modular sieves:

* `H1` (**Complete Korec 1994 theorem**, provable unconditionally): for every `p, q : ℕ` with
  `0 < q` and `3^q < 4^p`, the set of integers `n >= 2` whose Collatz orbit never satisfies
  `(collatzStep^[i] n)^q < n^p` has natural density `0`.
* `H2` (**Sub-Korec barrier**): for every `d > 0`, there exists a Korec exponent `p / q > log_4 3`
  such that the non-1-reaching integers dropping below `n^(p/q)` have upper density `< 1 / d`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2

open CollatzConjecture
open Classical

/-- Complete Korec (1994) theorem: for every rational `p / q > log 3 / log 4` (`3^q < 4^p`),
natural density `1` of integers `n >= 2` reach an iterate `< n^(p/q)`. -/
def H1 : Prop :=
  ∀ p q : ℕ, 0 < q → 3 ^ q < 4 ^ p →
    ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter (fun n =>
        2 ≤ n ∧ ∀ i : ℕ, n ^ p ≤ (collatzStep^[i] n) ^ q)).card < X

/-- Open sub-Korec barrier: for every precision `1 / d`, some Korec exponent `p / q > log_4 3`
already controls the non-1-reaching integers dropping below `n^(p/q)` to density `< 1 / d`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ p q : ℕ, 0 < q ∧ 3 ^ q < 4 ^ p ∧
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter (fun n =>
        (∃ i : ℕ, (collatzStep^[i] n) ^ q < n ^ p) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] n = 1)).card < X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2.H2 := by
  intro h1 h2 d hd
  obtain ⟨p, q, hq, h34, N2, hN2⟩ := h2 (2 * d) (by omega)
  obtain ⟨N1, hN1⟩ := h1 p q hq h34 (2 * d) (by omega)
  refine ⟨max N1 N2, fun X hX => ?_⟩
  have hXN1 : N1 ≤ X := le_trans (le_max_left _ _) hX
  have hXN2 : N2 ≤ X := le_trans (le_max_right _ _) hX
  let Bad := (Finset.range X).filter (fun n =>
    (∃ i : ℕ, collatzStep^[i] n < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  let A := (Finset.range X).filter (fun n =>
    2 ≤ n ∧ ∀ i : ℕ, n ^ p ≤ (collatzStep^[i] n) ^ q)
  let B := (Finset.range X).filter (fun n =>
    (∃ i : ℕ, (collatzStep^[i] n) ^ q < n ^ p) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  have hsub : Bad ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hnX, hdrop, hnbad⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := hdrop
      omega
    have hn1 : n ≠ 1 := by
      rintro rfl
      exact hnbad ⟨0, rfl⟩
    have hn2 : 2 ≤ n := by omega
    by_cases hpow : ∃ i : ℕ, (collatzStep^[i] n) ^ q < n ^ p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnX, hpow, hnbad⟩)
    · push_neg at hpow
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnX, hn2, hpow⟩)
  have hcard : Bad.card ≤ A.card + B.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
  have hA : 2 * d * A.card < X := by convert hN1 X hXN1
  have hB : 2 * d * B.card < X := by convert hN2 X hXN2
  have h2d : 2 * (d * Bad.card) < 2 * X := by
    have hmul := Nat.mul_le_mul_left (2 * d) hcard
    have heq1 : 2 * d * (A.card + B.card) = 2 * d * A.card + 2 * d * B.card := by ring
    have heq2 : 2 * (d * Bad.card) = 2 * d * Bad.card := by ring
    omega
  change d * Bad.card < X
  exact Nat.lt_of_mul_lt_mul_left h2d

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2

import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3
-- Credit: @Twalways

/-!
# Crandall (1978) Power-Law Predecessor Tree & Exceptional-Target Sparsity

For every odd target `b` with `b % 6 = 5`, iterating the inverse Collatz map
`x ↦ (2^e * x - 1) / 3` produces a binary tree of strictly distinct odd non-multiples-of-3
predecessors whose branching factor is at least `2` per factor of `64` (yielding Crandall's
1978 power-law predecessor lower bound `P_b(X) >= c * X^(1/6)`).

By finset pigeonhole and transitivity of `collatzStep` reachability, this reduces Mazur's
universal dyadic predecessor-density statement (`R3.H2.R1.H3`) cleanly with zero sieves:

* `H1` (**Crandall 1978 binary predecessor tree**, provable unconditionally): for every `b`
  with `b % 6 = 5` and every depth `L : ℕ`, there are at least `2 ^ L` distinct odd
  non-multiples-of-3 `m <= 64 ^ L * b` reaching `b` under `collatzStep`.
* `H2` (**Sparsity of zero-density targets below `X^(1/6)`**): for every `b` with `b % 6 = 5`,
  there exists some scale `L : ℕ` at which fewer than `2 ^ L` odd non-multiples-of-3
  `m <= 64 ^ L * b` fail to have positive lower dyadic predecessor density.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1

open CollatzConjecture
open Classical

/-- Crandall (1978) power-law predecessor tree: for every `b % 6 = 5` and every `L : ℕ`,
there are at least `2 ^ L` distinct odd non-multiples-of-3 `m <= 64 ^ L * b` reaching `b`. -/
def H1 : Prop :=
  ∀ b L : ℕ, b % 6 = 5 →
    2 ^ L ≤
      ((Finset.range (64 ^ L * b + 1)).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card

/-- Exceptional-target sparsity below `X^(1/6)`: for every `b % 6 = 5`, at some scale `L`,
fewer than `2 ^ L` odd non-multiples-of-3 `m <= 64 ^ L * b` fail positive lower dyadic
predecessor density. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ L : ℕ,
      ((Finset.range (64 ^ L * b + 1)).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧
        ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
          2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
            ∃ t : ℕ, collatzStep^[t] n = m)).card)).card < 2 ^ L

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1.H3 := by
  intro h1 h2 b hb5
  obtain ⟨L, hL⟩ := h2 b hb5
  have htree := h1 b L hb5
  let Pred := (Finset.range (64 ^ L * b + 1)).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)
  let Bad := (Finset.range (64 ^ L * b + 1)).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧
    ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
        ∃ t : ℕ, collatzStep^[t] n = m)).card)
  have hnot_sub : ¬ Pred ⊆ Bad := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have h1' : 2 ^ L ≤ Pred.card := by convert htree
    have h2' : Bad.card < 2 ^ L := by convert hL
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨m, hmPred, hmNotBad⟩ := hnot_sub
  obtain ⟨hmRange, hmOdd, hm3, t0, ht0⟩ := Finset.mem_filter.mp hmPred
  have hmGood : ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
        ∃ t : ℕ, collatzStep^[t] n = m)).card := by
    by_contra hno
    exact hmNotBad (Finset.mem_filter.mpr ⟨hmRange, hmOdd, hm3, hno⟩)
  obtain ⟨d, k0, hd, hk0⟩ := hmGood
  refine ⟨d, k0, hd, fun k hk => ?_⟩
  have hmk := hk0 k hk
  have hsub : (Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = m) ⊆
      (Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b) := by
    intro n hn
    obtain ⟨hnRange, t1, ht1⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnRange, t0 + t1, ?_⟩
    rw [Function.iterate_add_apply, ht1, ht0]
  exact le_trans hmk (Nat.mul_le_mul_left d (Finset.card_le_card hsub))

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1

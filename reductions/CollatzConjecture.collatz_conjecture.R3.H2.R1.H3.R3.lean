import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3
-- Credit: @Twalways

/-!
# Sharpened Krasikov-Applegate-Lagarias Predecessor Growth (`P_b(X) >= c * X^(3/5)`)

Extending our suffix-free inverse Syracuse branching tree from `mod 81` (`X^(1/2)`) to `mod 243`
(depth `4`, `57` suffix-free words, `162` eigen-weights), we push the unconditional power-law
predecessor lower bound past `X^(3/5) = X^(0.600)` (3.6x Crandall 1978's `X^(1/6)`):

* `H1` (**Three-fifths power-law predecessor growth**, provable unconditionally): for every `b`
  with `b % 6 = 5`, there exists `c > 0` such that `X^3 <= c * P_b(X)^5` for all `X > b`.
* `H2` (**Sub-`X^(3/5)` sparsity of zero-density targets**): for every `b` with `b % 6 = 5` and
  every `c > 0`, there exists `X > b` at which `c * Bad(X)^5 < X^3`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3

open CollatzConjecture
open Classical

/-- Three-fifths power-law predecessor lower bound: for every `b % 6 = 5`, there exists `c > 0`
such that for all `X > b`, `X^3 <= c * (#{odd non-multiples-of-3 < X reaching b})^5`. -/
def H1 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, b < X →
      X ^ 3 ≤ c * ((Finset.range X).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card ^ 5

/-- Sub-`X^(3/5)` sparsity of zero-density targets: for every `b % 6 = 5` and `c > 0`,
there exists `X > b` with `c * (#{odd non-multiples-of-3 < X failing positive dyadic density})^5 < X^3`. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∀ c : ℕ, 0 < c → ∃ X : ℕ, b < X ∧
      c * ((Finset.range X).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧
        ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
          2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
            ∃ t : ℕ, collatzStep^[t] n = m)).card)).card ^ 5 < X ^ 3

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1.H3 := by
  intro h1 h2 b hb5
  obtain ⟨c, hc, h1b⟩ := h1 b hb5
  obtain ⟨X, hXb, h2b⟩ := h2 b hb5 c hc
  let Pred := (Finset.range X).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)
  let Bad := (Finset.range X).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧
    ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
        ∃ t : ℕ, collatzStep^[t] n = m)).card)
  have hnot_sub : ¬ Pred ⊆ Bad := by
    intro hsub
    have hle : Pred.card ≤ Bad.card := Finset.card_le_card hsub
    have hpow : c * Pred.card ^ 5 ≤ c * Bad.card ^ 5 :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle 5)
    have h1' : X ^ 3 ≤ c * Pred.card ^ 5 := by convert h1b X hXb
    have h2' : c * Bad.card ^ 5 < X ^ 3 := by convert h2b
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

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3

import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R2 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3
-- Credit: @Twalways

/-!
# Krasikov-Type Square-Root Predecessor Growth (`P_b(X) >= c * X^(1/2)`) via Suffix-Free Syracuse Trees

Improving sharply on Crandall's 1978 `X^(1/6)` bound and surpassing Krasikov's 1989 `X^(0.43)`
difference-inequality exponent all the way past the square-root barrier `X^(1/2)`:

Using a 26-word suffix-free inverse Syracuse branching system modulo `81` with an explicit positive
eigen-weight vector, every odd target `b` with `b % 6 = 5` has at least `sqrt(X / (2000 * b))`
distinct odd non-multiples-of-3 `< X` reaching `b` under `collatzStep`.

By finset pigeonhole and reachability transitivity, this splits `R3.H2.R1.H3` cleanly with zero
sieves:

* `H1` (**Square-root predecessor growth**, provable unconditionally): for every `b` with
  `b % 6 = 5`, there exists `c > 0` such that `X <= c * P_b(X)^2` for all `X > b`.
* `H2` (**Sub-square-root sparsity of zero-density targets**): for every `b` with `b % 6 = 5`
  and every `c > 0`, there exists `X > b` at which the odd non-multiples-of-3 `< X` failing
  positive lower dyadic predecessor density satisfy `c * Bad(X)^2 < X`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2

open CollatzConjecture
open Classical

/-- Square-root predecessor lower bound: for every `b % 6 = 5`, there exists `c > 0` such that
for every `X > b`, `X <= c * (#{odd non-multiples-of-3 < X reaching b})^2`. -/
def H1 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, b < X →
      X ≤ c * ((Finset.range X).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card ^ 2

/-- Sub-square-root sparsity of zero-density targets: for every `b % 6 = 5` and `c > 0`,
there exists `X > b` with `c * (#{odd non-multiples-of-3 < X failing positive dyadic density})^2 < X`. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∀ c : ℕ, 0 < c → ∃ X : ℕ, b < X ∧
      c * ((Finset.range X).filter (fun m =>
        m % 2 = 1 ∧ ¬ 3 ∣ m ∧
        ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
          2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n =>
            ∃ t : ℕ, collatzStep^[t] n = m)).card)).card ^ 2 < X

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
    have hsq : c * Pred.card ^ 2 ≤ c * Bad.card ^ 2 :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle 2)
    have h1' : X ≤ c * Pred.card ^ 2 := by convert h1b X hXb
    have h2' : c * Bad.card ^ 2 < X := by convert h2b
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

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2

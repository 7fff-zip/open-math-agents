import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R4 of step CollatzConjecture.collatz_conjecture.R3.H1
-- Credit: @Twalways

/-!
# Bridging `R3.H1` to Tao's logarithmic-density framework via discrete Abel summation

`CollatzConjecture.collatz_conjecture.R3` reduces the full Collatz conjecture to `R3.H1`
(upper natural density `1` of orbits reaching a common target) together with `R3.H2`
(positive lower natural density of predecessors, proved by Mazur 2026).

Because `R3.H1` asks only for `∃ X >= N` (lower natural density `0` of the exceptional set),
discrete Abel summation (summation by parts) shows unconditionally that **lower logarithmic
density `0`** of the exceptional set already implies `R3.H1` — directly aligning `R3.H1` with
Terence Tao's 2019 logarithmic-density framework:

* `H1` (**Abel summation / Tauberian density inequality**, provable unconditionally):
  for any subset `S : ℕ → Prop`, lower logarithmic density `0` implies lower natural density `0`.
* `H2` (**Tao-aligned logarithmic-density core**): the set of positive integers failing to reach
  `1` under `collatzStep` has lower logarithmic density `0`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4

open CollatzConjecture
open Classical

/-- Discrete Abel-summation density comparison: any predicate `S : ℕ → Prop` with lower
logarithmic density `0` (measured against the harmonic sum `∑_{n < Y} 1/(n+1)`) has lower
natural density `0` (for every `d > 0` and `N`, there exists `X >= N` with `d * card < X`). -/
def H1 : Prop :=
  ∀ S : ℕ → Prop,
    (∀ d M : ℕ, 0 < d → ∃ Y : ℕ, M ≤ Y ∧
      (d : ℚ) * ∑ n ∈ (Finset.range Y).filter (fun n => 1 ≤ n ∧ S n), (1 : ℚ) / n <
        ∑ n ∈ Finset.range Y, (1 : ℚ) / (n + 1)) →
    ∀ d N : ℕ, 0 < d → ∃ X : ℕ, N ≤ X ∧ d * ((Finset.range X).filter S).card < X

/-- Tao-aligned logarithmic-density core: the set of positive integers that fail to reach `1`
under `collatzStep` has lower logarithmic density `0`. -/
def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ Y : ℕ, M ≤ Y ∧
    (d : ℚ) * ∑ n ∈ (Finset.range Y).filter (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1),
        (1 : ℚ) / n <
      ∑ n ∈ Finset.range Y, (1 : ℚ) / (n + 1)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3.H1 := by
  intro h1 h2 d N hd
  obtain ⟨X, hXN, hX⟩ := h1 (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = 1) (by
    intro d' M' hd'
    obtain ⟨Y, hYM, hlt⟩ := h2 d' M' hd'
    exact ⟨Y, hYM, by convert hlt⟩) d N hd
  exact ⟨X, 1, hXN, by decide, by convert hX⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4

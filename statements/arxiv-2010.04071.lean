import Mathlib

/-!
# The 2L − 1 Conjecture for completeness of positive linear recurrence sequences

Source: E. Bołdyriew, J. Haviland, P. Lâm, J. Lentfer, S. J. Miller, F. Trejos Suárez,
*An Introduction to Completeness of Positive Linear Recurrence Sequences*,
https://arxiv.org/abs/2010.04071, Conjecture 3.3 (the 2L − 1 Conjecture).

Definition 1.1: `{Hₙ}ₙ≥₁` is a positive linear recurrence sequence (PLRS) defined by `[c₁, …, c_L]`
if `L`, `c₁`, `c_L` are positive, the `cᵢ` are non-negative integers,
`Hₙ₊₁ = c₁Hₙ + ⋯ + c_L Hₙ₊₁₋L` for `n ≥ L`, and the initial conditions are `H₁ = 1` and
`Hₙ₊₁ = c₁Hₙ + ⋯ + cₙH₁ + 1` for `1 ≤ n < L`.

Definition 1.4: a sequence of positive integers is complete if every positive integer is a sum of
distinct terms of the sequence (each term used at most once).

Definition 2.3: the `n`-th Brown's gap is `B_{H,n} = 1 + ∑_{i=1}^{n-1} Hᵢ − Hₙ`.

Conjecture 3.3: the PLRS defined by `[c₁, …, c_L]` is complete if `B_{H,n} ≥ 0` for all
`n ≤ 2L − 1`.

Formalization notes:
* The coefficients are a function `c : ℕ → ℕ`, of which only `c 1, …, c L` are used, and the
  sequence is a function `H : ℕ → ℕ`, of which only `H 1, H 2, …` are used. `IsPLRS L c H` holds
  exactly when `H` is the PLRS defined by `[c 1, …, c L]` (the conditions determine `H`).
* Brown's gaps are integers; `n` ranges over `1 ≤ n ≤ 2L − 1`.
* Completeness: every positive integer is `∑_{i ∈ S} Hᵢ` for a finite set `S` of indices `≥ 1`.
-/

namespace OMA.S_arxiv_2010_04071

open Finset

/-- `H` is the PLRS defined by the coefficients `[c 1, …, c L]` (Definition 1.1). -/
def IsPLRS (L : ℕ) (c H : ℕ → ℕ) : Prop :=
  0 < L ∧ 0 < c 1 ∧ 0 < c L ∧ H 1 = 1 ∧
    (∀ n, 1 ≤ n → n < L → H (n + 1) = (∑ i ∈ Icc 1 n, c i * H (n + 1 - i)) + 1) ∧
    ∀ n, L ≤ n → H (n + 1) = ∑ i ∈ Icc 1 L, c i * H (n + 1 - i)

/-- Brown's gap `B_{H,n} = 1 + ∑_{i=1}^{n-1} Hᵢ − Hₙ` (Definition 2.3). -/
def brownGap (H : ℕ → ℕ) (n : ℕ) : ℤ := 1 + ∑ i ∈ Ico 1 n, (H i : ℤ) - H n

/-- Every positive integer is a sum of distinct terms `Hᵢ`, `i ≥ 1` (Definition 1.4). -/
def IsComplete (H : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) ∧ ∑ i ∈ S, H i = m

/-- Conjecture 3.3 (the 2L − 1 Conjecture). -/
theorem main : ∀ (L : ℕ) (c H : ℕ → ℕ), IsPLRS L c H →
    (∀ n, 1 ≤ n → n ≤ 2 * L - 1 → 0 ≤ brownGap H n) → IsComplete H := by
  sorry

end OMA.S_arxiv_2010_04071

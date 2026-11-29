import Mathlib

/-!
# How many ways to win a game between two teams with arbitrary player skills

Source: https://mathoverflow.net/questions/467651/how-many-ways-to-win-a-game-between-two-teams-with-arbitrary-player-skills
Credit: @xor2k

The question (MathOverflow 467651) reads:
  Suppose we have n ≥ 4 players p_1,⋯,p_n of a game between two teams: team A and team B
  (disjoint sets, each with two or more players, so that |A|+|B|=n). Assume that each player p_i
  has a skill value a_i (a positive real number, but we can also assume it's a positive integer).
  Team A wins if and only if ∑_{p_i∈A} a_i > ∑_{p_i∈B} a_i (hence, team B loses; if the two sums
  are equal we have a tie). Assume that no player has a skill value greater than the sum of the
  values of the remaining players.
  For integer k, n/2 ≤ k ≤ n-2, let w_k be the number of different k-sets A (sets of cardinality
  k) that we can form so that A wins or ties.
  [...]
  I have two questions:
  1- [...] Intuitively, the smallest number of winning (or tieing) k-sets seems to be
  binom(n-1,k-1), which is achieved with one player with great value and all others with very
  small value (again, for k such that n/2 ≤ k ≤ n-2). [...] However, I was not able to give a
  rigorous proof of this.
  2- Suppose it is true that binom(n-1,k-1) ≤ w_k ≤ binom(n,k). Given an integer m in this
  interval, does there exist an n-tuple of skill values so that w_k=m?

What is stated: question 2 only, as asked: for all n ≥ 4, all k with n/2 ≤ k ≤ n-2 and every
integer m with binom(n-1,k-1) ≤ m ≤ binom(n,k), there is a tuple of skill values (positive, none
greater than the sum of the others) with w_k = m. Question 1 (the lower bound
binom(n-1,k-1) ≤ w_k) is a different claim and is not part of this statement; question 2 is
posed under the supposition that question 1 holds, which only serves to define the interval for
m and is not a hypothesis of anything here.

Conventions and reading choices:
* Players are `Fin n`; the skill values are real numbers `a : Fin n → ℝ` (the question allows
  positive reals; restricting to positive integers would only make the existence harder).
* Team A is a `Finset (Fin n)` and team B is its complement `Aᶜ` (the teams partition the
  players). For n/2 ≤ k ≤ n-2 a k-set A and its complement both have at least two players.
* A wins or ties means `∑ i ∈ Aᶜ, a i ≤ ∑ i ∈ A, a i`; `w n k a` counts the k-sets A doing so.
* n/2 ≤ k is written `n ≤ 2 * k`.
* No player has a skill value greater than the sum of the values of the remaining players:
  `a i ≤ ∑ j ∈ univ.erase i, a j` for every i.
-/

namespace OMA.S_mo_467651

open Finset

/-- `w_k`: the number of `k`-sets `A` of players such that team `A` wins or ties against the
team of the remaining players. -/
noncomputable def w (n k : ℕ) (a : Fin n → ℝ) : ℕ :=
  (univ.filter (fun A : Finset (Fin n) => A.card = k ∧ ∑ i ∈ Aᶜ, a i ≤ ∑ i ∈ A, a i)).card

/-- Question 2: every integer `m` between `binom(n-1,k-1)` and `binom(n,k)` is the value of
`w_k` for some admissible tuple of skill values. -/
theorem main : ∀ n k m : ℕ, 4 ≤ n → n ≤ 2 * k → k ≤ n - 2 →
    (n - 1).choose (k - 1) ≤ m → m ≤ n.choose k →
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ (∀ i, a i ≤ ∑ j ∈ univ.erase i, a j) ∧ w n k a = m := by
  sorry

end OMA.S_mo_467651

import Mathlib

/-!
# A084519: indecomposable ground-state 3-ball juggling sequences

Source: https://oeis.org/A084519 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A084519(n) is the number of indecomposable ground-state 3-ball juggling sequences of period `n`.
Offset `1`, data `1, 1, 3, 13, 47, 173, 639, 2357, 8695, ...`.

Conjecture (Benoit Cloitre, 2003): `a(1) = a(2) = 1`, `a(3) = 3` and
`a(n) = 3 a(n-1) + 2 a(n-2) + 2 a(n-3)` for `n ≥ 4`.
(The entry notes that this was later established by Chung and Graham; this file states it
from the definition.)

Conventions (the standard landing-time description of juggling). Time is discrete. In the ground
state of a 3-ball juggler, the three balls are due to land at times `0, 1, 2`. A sequence of
period `n` is a list of throw heights `t 0, ..., t (n-1)`; at time `i`, `t i = 0` means nothing
is thrown, and `t i > 0` means the ball in hand is thrown so that it lands at time `i + t i`.
The sequence is valid when:
* no two balls land at the same time (the landing times `j + t j` of the actual throws are
  distinct and differ from the initial landing times `0, 1, 2`);
* at every time `i < n` a throw is made exactly when a ball lands at time `i`;
* after the `n` throws the juggler is back in the ground state: the balls still in the air at
  time `n` land exactly at times `n, n+1, n+2`.
The state at an intermediate time `m` is the set of landing times `≥ m` of the initial balls and
of the balls thrown before time `m`; it is the ground state when that set is `{m, m+1, m+2}`.
A ground-state sequence is indecomposable when it is not in the ground state at any time
`0 < m < n` (i.e. it is not a concatenation of shorter ground-state sequences).
Brute force over these definitions gives `a(1..7) = 1, 1, 3, 13, 47, 173, 639`, and the numbers
of all ground-state sequences of period `1..7` are `1, 2, 6, 24, 96, 384, 1536` (A084509).
-/

namespace OMA.S_oeis_a084519

/-- The state at time `m` is the ground state: the balls due to land at times `≥ m`
(initial balls, landing at `0, 1, 2`, and balls thrown before time `m`) land exactly at
`m, m+1, m+2`. -/
def GroundAt (n : ℕ) (t : Fin n → ℕ) (m : ℕ) : Prop :=
  ∀ x : ℕ, m ≤ x →
    ((x < 3 ∨ ∃ j : Fin n, (j : ℕ) < m ∧ 0 < t j ∧ (j : ℕ) + t j = x) ↔ x < m + 3)

/-- `t` is a ground-state 3-ball juggling sequence of period `n`. -/
def IsGroundState (n : ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ j k : Fin n, 0 < t j → 0 < t k → (j : ℕ) + t j = (k : ℕ) + t k → j = k) ∧
  (∀ j : Fin n, 0 < t j → 3 ≤ (j : ℕ) + t j) ∧
  (∀ i : Fin n, 0 < t i ↔ ((i : ℕ) < 3 ∨ ∃ j : Fin n, 0 < t j ∧ (j : ℕ) + t j = i)) ∧
  GroundAt n t n

/-- A ground-state sequence is indecomposable if it never returns to the ground state
strictly between times `0` and `n`. -/
def Indecomposable (n : ℕ) (t : Fin n → ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m < n → ¬ GroundAt n t m

/-- A084519(n): the number of indecomposable ground-state 3-ball juggling sequences of
period `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : Fin n → ℕ | IsGroundState n t ∧ Indecomposable n t}

/-- The A084519 conjecture. -/
theorem main : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧
    ∀ n : ℕ, 4 ≤ n → a n = 3 * a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) := by
  sorry

end OMA.S_oeis_a084519

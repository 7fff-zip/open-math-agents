import Mathlib

/-!
# MathOverflow 165093: Is it always optimal to evenly split the search space in the Rényi-Ulam game?

Source: https://mathoverflow.net/questions/165093
Credit: Sudharsan Rajendiran

In the Rényi-Ulam game with at most `e` lies, a state is `(x_0, ..., x_e)`, where `x_i` is the number of
candidate elements that would require exactly `i` lies; a question is `(q_0, ..., q_e)` with `q_i ≤ x_i`,
the numbers of elements of each class for which the answer would be YES. The goal is to reach a state
with at most one candidate, minimizing the number of questions in the worst case. The question asks
whether, from a state `(2x_0, ..., 2x_e)`, the even splitting question `(x_0, ..., x_e)` is always
optimal. We state that it is (the title's claim).

Conventions: after a YES answer, the elements in the question keep their class and the others move up one
class (class `e + 1` is discarded), and symmetrically for NO. `Win k s` means the questioner can reach at
most one candidate from `s` within `k` more questions. Optimality of the even split: whenever some
question leaves both answers winnable in `k` questions, so does the even split.
-/

namespace OMA.S_mo_165093

/-- The value of `f` at the previous class (`0` for class `0`). -/
def prev {e : ℕ} (f : Fin (e + 1) → ℕ) (i : Fin (e + 1)) : ℕ :=
  if (i : ℕ) = 0 then 0 else f ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- The state after the answer YES to question `q` in state `s`. -/
def yesState {e : ℕ} (s q : Fin (e + 1) → ℕ) : Fin (e + 1) → ℕ :=
  fun i => q i + (prev s i - prev q i)

/-- The state after the answer NO to question `q` in state `s`. -/
def noState {e : ℕ} (s q : Fin (e + 1) → ℕ) : Fin (e + 1) → ℕ :=
  fun i => (s i - q i) + prev q i

/-- `Win k s`: from state `s` the questioner can reach at most one candidate within `k` questions,
whatever the answers. -/
def Win {e : ℕ} : ℕ → (Fin (e + 1) → ℕ) → Prop
  | 0, s => ∑ i, s i ≤ 1
  | k + 1, s => ∑ i, s i ≤ 1 ∨
      ∃ q : Fin (e + 1) → ℕ, q ≤ s ∧ Win k (yesState s q) ∧ Win k (noState s q)

theorem main :
    ∀ e : ℕ, ∀ x : Fin (e + 1) → ℕ, ∀ k : ℕ,
      (∃ q : Fin (e + 1) → ℕ, q ≤ (fun i => 2 * x i) ∧
        Win k (yesState (fun i => 2 * x i) q) ∧ Win k (noState (fun i => 2 * x i) q)) →
      Win k (yesState (fun i => 2 * x i) x) ∧ Win k (noState (fun i => 2 * x i) x) := by
  sorry

end OMA.S_mo_165093

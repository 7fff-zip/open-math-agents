import Mathlib

/-!
# A263716: Irregular triangle read by rows: numbers in the Collatz conjecture in the order of their first appearance.

Source: https://oeis.org/A263716
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a263716

/-- The Collatz step, with 1 fixed to mark the end of its trajectory. -/
def step (x : ℕ) : ℕ :=
  if x = 1 then 1 else if 2 ∣ x then x / 2 else 3 * x + 1

def firstMissing (s : Finset ℕ) : ℕ := Nat.find (Infinite.exists_notMem_finset s)

/-- The pair consists of the previously seen entries and the current entry.
Marking 0 seen from the start keeps row seeds positive. After a repeated
successor (including at 1), the next nonempty row starts at the least unseen
positive integer, since a row whose seed has already appeared is empty.
Source: https://oeis.org/A263716 -/
def traversal : ℕ → Finset ℕ × ℕ
  | 0 => ({0}, 1)
  | n + 1 =>
    let (seen, x) := traversal n
    let visited := insert x seen
    (visited, if step x ∈ visited then firstMissing visited else step x)

def a (n : ℕ) : ℕ := (traversal n).2

theorem main :
    Filter.Tendsto a Filter.atTop Filter.atTop ∧
    ((∀ x : ℕ, 0 < x → ∃ t : ℕ, step^[t] x = 1) →
      Function.Injective a ∧ Set.range a = Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a263716

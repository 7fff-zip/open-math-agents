import Mathlib

/-!
# OEIS A393685: Record runtimes of the ternary Turing machine 840971

Sources: https://oeis.org/A393685 and https://oeis.org/A393684

The least significant ternary digit is at the initial head position 0.
The input extends to the left, and all other cells start at zero. The
machine starts in the state labeled false and halts on the first move
past the initial position to the right.
-/

namespace OMA.S_oeis_a393685

structure Configuration where
  state : Bool
  head : ℤ
  tape : ℤ → Fin 3

def rule (s : Bool) (symbol : Fin 3) : Bool × Fin 3 × ℤ :=
  match s, symbol.val with
  | false, 0 => (true, 0, -1)
  | false, 1 => (false, 2, -1)
  | false, _ => (false, 1, 1)
  | true, 0 => (true, 2, 1)
  | true, 1 => (false, 0, -1)
  | true, _ => (true, 1, -1)

def step (c : Configuration) : Configuration :=
  let (state, symbol, direction) := rule c.state (c.tape c.head)
  ⟨state, c.head + direction, fun i => if i = c.head then symbol else c.tape i⟩

def initial (n : ℕ) : Configuration :=
  ⟨false, 0, fun i =>
    if i ≤ 0 then Fin.ofNat 3 ((Nat.digits 3 n).getD i.natAbs 0) else 0⟩

def HaltedAfter (n ticks : ℕ) : Prop := 0 < ((step^[ticks]) (initial n)).head

theorem main :
    ∃ runtime : ℕ → ℕ,
      (∀ n : ℕ, 0 < n → IsLeast {ticks | HaltedAfter n ticks} (runtime n)) ∧
      ∀ n : ℕ, 0 < n →
        (∀ m : ℕ, 0 < m → m < n → runtime m < runtime n) ↔
          ∃ e : ℕ, 0 < e ∧ n = (3 ^ e - 1) / 2 := by
  sorry

end OMA.S_oeis_a393685

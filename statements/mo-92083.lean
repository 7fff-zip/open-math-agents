import Mathlib

/-!
Use zero-based positions. Splitting a word puts the even input indices first
and the odd indices second, recursively in each block. Compute this one-step
index permutation, decompose it into cycles, and take the least common multiple
of their lengths. This gives the least positive return time valid for every
word, including an injectively labelled word. Repeated letters can return sooner.
Source: https://mathoverflow.net/q/92083
-/

namespace OMA.S_mo_92083

def interleave (n : ℕ) : Fin ((n+1)/2) ⊕ Fin (n/2) ≃ Fin n where
  toFun
    | .inl i => ⟨2*i.val, by omega⟩
    | .inr i => ⟨2*i.val+1, by omega⟩
  invFun i := if h : i.val % 2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩
  left_inv i := by
    rcases i with i|i
    · simp [Nat.mul_div_cancel_left]
    · simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.reduceMod, Nat.one_mod, Nat.one_ne_zero, ↓reduceDIte, Sum.inr.injEq]
      congr 1 <;> omega
  right_inv i := by
    by_cases h : i.val % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> apply Fin.ext <;> dsimp <;> omega

def indices : (n : ℕ) → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | n+2 =>
    let a := (n+2+1)/2
    let b := (n+2)/2
    let split : Fin (n+2) ≃ (Fin a ⊕ Fin b) :=
      (finCongr (show n+2 = a+b by dsimp [a,b]; omega)).trans finSumFinEquiv.symm
    (split.trans ((indices a).sumCongr (indices b))).trans (interleave (n+2))
termination_by n => n
decreasing_by all_goals omega

def reorder {n : ℕ} {α : Type} (s : Fin n → α) : Fin n → α := fun i => s (indices n i)

def answer (n : ℕ) : ℕ := (indices n).cycleType.lcm

theorem main : ∀ n : ℕ, 0 < answer n ∧ ∀ t : ℕ,
    (∀ (α : Type) (s : Fin n → α), reorder^[t] s = s) ↔ answer n ∣ t := by sorry

end OMA.S_mo_92083

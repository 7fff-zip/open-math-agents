import Mathlib

/-!
# An effective period bound and finite period test for Finch's sequence

Source: https://mathoverflow.net/questions/50678
Credit: @marcusbuffett

Here k = m+1 and the initial block starts at index zero. The least eventual period is obtained by a finite comparison of successive length-k windows and is at most 3 times 2^(k-1). The last bound uses the fact that each first difference is either zero or one.
-/

namespace OMA.S_mo_50678

theorem main :
    ∀ (m : ℕ) (x : ℕ → ZMod 3),
      (∀ i < m, x i = 0) → x m = 1 →
      (∀ n, x (n+m+1) = x (n+m) + x n ^ 2) →
      let B := 3 * 2^m
      let T := m + B
      let test := (Finset.Icc 1 B).filter fun p =>
        ∀ i : Fin (m+1), x (T+i.val+p) = x (T+i.val)
      ∃ h : test.Nonempty, IsLeast
        {p : ℕ | 0 < p ∧ ∃ n, ∀ j, x (n+j+p) = x (n+j)} (test.min' h) ∧
        test.min' h ≤ B := by sorry

end OMA.S_mo_50678

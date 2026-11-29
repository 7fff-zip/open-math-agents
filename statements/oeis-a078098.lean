import Mathlib.Data.Nat.Dist

/-!
# A078098: A linear bound on the eventual values of an absolute-difference recurrence

Source: https://oeis.org/A078098 (Benoît Cloitre)
Credit: @Alienchisel

For each positive n, start the recurrence at 1, 1, and 2*n+1. The next
term is the absolute difference between the latest term and the sum of
the other two terms. The OEIS entry defines a(n) as the larger of the
two values in the eventual alternating tail. The conjecture is that
a(n)/n is bounded by a constant independent of n.
-/

namespace OMA.S_oeis_a078098

/-- Three consecutive terms starting at the given zero-based index. -/
def window (n : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 2 * n + 1)
  | k + 1 =>
    let (x, y, z) := window n k
    (y, z, Nat.dist z (x + y))

def u (n k : ℕ) : ℕ := (window n k).1

theorem main :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ∃ t : ℕ, ∀ k : ℕ, t ≤ k →
        u n (k + 2) = u n k ∧ u n k ≤ C * n := by
  sorry

end OMA.S_oeis_a078098

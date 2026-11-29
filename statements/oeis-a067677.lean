import Mathlib

/-
# A067677: Second Borve conjecture (zero-only diagonals)

Let c(m) be the m-th composite number (c(1) = 4) and let p(n) be the n-th
prime. The prime-composite array B has B(m, n) equal to the highest power of
p(n) dividing c(m). The m-th diagonal consists of the entries
B(m, 1), B(m + 1, 2), B(m + 2, 3), and so on.

The Second Borve Conjecture states that there are infinitely many diagonals
that are zero-only, that is, infinitely many m for which no entry of the m-th
diagonal is nonzero. Since B(m + k, k + 1) = 0 exactly when the prime p(k + 1)
does not divide c(m + k), this is formalized as the infinitude of the set of
m such that p(k + 1) does not divide c(m + k) for every k.

Numerically, the 40 published terms are reproduced exactly by this criterion
(checking each diagonal to depth 200), and the leading diagonals have no
dividing index up to depth 200000.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a067677

noncomputable def nthComposite (m : ℕ) : ℕ :=
  Nat.nth (fun n => 4 ≤ n ∧ ¬ Nat.Prime n) (m - 1)

theorem main :
    Set.Infinite {m : ℕ | ∀ k : ℕ,
      ¬ (Nat.nth Nat.Prime k ∣ nthComposite (m + k))} := by
  sorry

end OMA.S_oeis_a067677

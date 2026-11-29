import Mathlib

/-
# A067681: Third Borve conjecture (zero-only diagonals and antidiagonals)

Let c(m) be the m-th composite number (c(1) = 4) and p(n) the n-th prime.
The prime-composite array B has B(m, n) equal to the highest power of p(n)
dividing c(m), so B(m, n) = 0 exactly when p(n) does not divide c(m).

The m-th diagonal consists of B(m, 1), B(m + 1, 2), B(m + 2, 3), and so on,
while the m-th antidiagonal consists of B(m, 1), B(m - 1, 2), ..., B(1, m).

The Third Borve Conjecture states that there are infinitely many m for which
both the m-th diagonal and the m-th antidiagonal are zero-only. This is
formalized as the infinitude of the set of m such that p(k + 1) does not
divide c(m + k) for every k, and p(j) does not divide c(m - j + 1) for every
j with 1 <= j <= m.

Numerically, the 38 published terms are reproduced exactly by this criterion
(checking each diagonal to depth 1000), and further examples continue to
appear up to m = 50000.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a067681

noncomputable def nthComposite (m : ℕ) : ℕ :=
  Nat.nth (fun n => 4 ≤ n ∧ ¬ Nat.Prime n) (m - 1)

theorem main :
    Set.Infinite {m : ℕ |
      (∀ k : ℕ, ¬ (Nat.nth Nat.Prime k ∣ nthComposite (m + k))) ∧
      (∀ j ∈ Finset.Icc 1 m,
        ¬ (Nat.nth Nat.Prime (j - 1) ∣ nthComposite (m - j + 1)))} := by
  sorry

end OMA.S_oeis_a067681

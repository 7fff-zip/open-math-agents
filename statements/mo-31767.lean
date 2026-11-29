import Mathlib

/-!
# MathOverflow 31767: lexicographic indexing of binary sequences of fixed weight

Source: https://mathoverflow.net/questions/31767
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for low-complexity bijections from T_k^n = {x in {0,1}^n : sum x_i = k} onto
{1, ..., C(n,k)}. As the lexicographic example it gives f(x) = sum_{k=1}^n x_k * C(n-k, w_k) with
w_k = sum_{i >= k} x_i.

Formalization notes:
* This formalizes only that the quoted lexicographic scheme is a bijection onto {1, ..., C(n,k)},
  for all lengths n <= 8 and all weights k <= n (a finite check), not for all n.
* The formula as quoted takes the values 0, ..., C(n,k)-1 (the rank of x in lexicographic order,
  counted from 0), so the claimed bijection onto {1, ..., C(n,k)} is `f x + 1`.
* Positions are indexed from 0 here: position i (0-based) is position k = i + 1 of the question,
  so the binomial is C(n - 1 - i, w) with w the sum of x_j over j >= i.
-/

namespace OMA.S_mo_31767

/-- The lexicographic index of the question (before the shift by one). -/
def lexIdx (n : ℕ) (x : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (x i : ℕ) * Nat.choose (n - 1 - (i : ℕ)) (∑ j ∈ Finset.Ici i, (x j : ℕ))

theorem main : ∀ n : ℕ, n ≤ 8 → ∀ k : ℕ, k ≤ n →
    Set.BijOn (fun x : Fin n → Fin 2 => lexIdx n x + 1)
      {x : Fin n → Fin 2 | ∑ i, (x i : ℕ) = k} (Set.Icc 1 (Nat.choose n k)) := by sorry

end OMA.S_mo_31767

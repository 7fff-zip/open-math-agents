import Mathlib

/-!
# Two sequences of ratios built from the numbers p^n q^m

Source: https://mathoverflow.net/questions/509849
Credit: Sudharsan Rajendiran

Let `p, q > 1` be multiplicatively independent integers and let `s_1 < s_2 < ...` list the set
`S = {p^n q^m : n, m ≥ 0}`. Put `r_k = s_{k+1}/s_k` and let `(a_k)` be `(r_k)` with repeated values
deleted, keeping the order of first occurrence. Let `b_1 = a_1`, `b_2 = a_2` and, for `n ≥ 2`,
`b_{n+1} = b_j / b_i` where `b_i < b_j` are the two smallest numbers among `b_1, ..., b_n`.
The asker conjectures (verified for `p, q < 50`) that `a_k = b_k` for all `k ≥ 1`. We state this.

Conventions: all sequences here are indexed from `0` (our `a k` is the source's `a_{k+1}`, and so on).
Multiplicative independence of positive integers is `p ^ n = q ^ m → n = 0 ∧ m = 0`. The two smallest
numbers are the minimum `m1` of the list of values and the least value strictly above `m1`.
-/

namespace OMA.S_mo_509849

/-- Membership in `S = {p^n q^m}`. -/
def InS (p q x : ℕ) : Prop := ∃ n m : ℕ, x = p ^ n * q ^ m

/-- The elements of `S` in increasing order, from `s 0 = 1`. -/
noncomputable def s (p q : ℕ) (k : ℕ) : ℕ := Nat.nth (InS p q) k

/-- Adjacent ratios `r k = s (k+1) / s k`. -/
noncomputable def r (p q : ℕ) (k : ℕ) : ℚ := (s p q (k + 1) : ℚ) / (s p q k : ℚ)

/-- Index `i` is the first occurrence of the value `r i`. -/
def FirstOcc (p q : ℕ) (i : ℕ) : Prop := ∀ j < i, r p q j ≠ r p q i

/-- The ratios with repeats deleted, in order of first occurrence. -/
noncomputable def a (p q : ℕ) (k : ℕ) : ℚ := r p q (Nat.nth (FirstOcc p q) k)

/-- Minimum of a list of rationals (for a nonempty list). -/
def lmin (L : List ℚ) : ℚ := L.foldr min (L.headD 0)

/-- The list `[b 0, ..., b (n+1)]`. -/
noncomputable def bl (p q : ℕ) : ℕ → List ℚ
  | 0 => [a p q 0, a p q 1]
  | n + 1 =>
    let L := bl p q n
    let m1 := lmin L
    let m2 := lmin (L.filter (fun t => m1 < t))
    L ++ [m2 / m1]

/-- The recursive sequence `b`. -/
noncomputable def b (p q : ℕ) (k : ℕ) : ℚ := (bl p q k).getD k 0

theorem main :
    ∀ p q : ℕ, 1 < p → 1 < q → (∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) →
      ∀ k : ℕ, a p q k = b p q k := by
  sorry

end OMA.S_mo_509849

import Mathlib

/-!
# OEIS A129817: Number of alternating fixed-point-free permutations on n letters

Source: https://oeis.org/A129817
Credit: Sudharsan Rajendiran

A129817(n), offset 0, counts the alternating (down-up: `p1 > p2 < p3 > ...`) fixed-point-free
permutations of `n` letters; A129815(n) counts the reverse alternating (up-down: `p1 < p2 > p3 < ...`)
fixed-point-free ones, and A000111(n) counts all down-up permutations (Euler zigzag numbers).
Vladimir Shevelev (Apr 29 2008) conjectured that for `n ≥ 3`,
`A000111(2n)/A129817(2n) < e < A000111(2n)/A129815(2n)`, so that the first quotient increases while
the second decreases, both tending to `e`. We state the conjunction of the inequalities, the
monotonicity for `n ≥ 3`, and the two limits, over `ℝ`.

Conventions: permutations of `Fin n` (letters and positions `0..n-1`, so a fixed point is
`σ i = i`); down-up means `σ (i+1) < σ i` for even `i` and `σ i < σ (i+1)` for odd `i`, up-down the
reverse.
-/

namespace OMA.S_oeis_a129817

/-- `σ` is down-up (alternating): it descends at even positions and ascends at odd ones. -/
def DownUp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val → σ j < σ i) ∧ (Odd i.val → σ i < σ j)

/-- `σ` is up-down (reverse alternating): it ascends at even positions and descends at odd ones. -/
def UpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val → σ i < σ j) ∧ (Odd i.val → σ j < σ i)

open Classical in
/-- A000111(n): the number of down-up permutations of `n` letters. -/
noncomputable def E (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => DownUp σ).card

open Classical in
/-- A129817(n): the number of down-up fixed-point-free permutations of `n` letters. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => DownUp σ ∧ ∀ i, σ i ≠ i).card

open Classical in
/-- A129815(n): the number of up-down fixed-point-free permutations of `n` letters. -/
noncomputable def b (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => UpDown σ ∧ ∀ i, σ i ≠ i).card

/-- The quotient `A000111(2n)/A129817(2n)`. -/
noncomputable def r (n : ℕ) : ℝ := (E (2 * n) : ℝ) / a (2 * n)

/-- The quotient `A000111(2n)/A129815(2n)`. -/
noncomputable def s (n : ℕ) : ℝ := (E (2 * n) : ℝ) / b (2 * n)

theorem main :
    (∀ n : ℕ, 3 ≤ n → r n < Real.exp 1 ∧ Real.exp 1 < s n) ∧
    (∀ n : ℕ, 3 ≤ n → r n < r (n + 1) ∧ s (n + 1) < s n) ∧
    Filter.Tendsto r Filter.atTop (nhds (Real.exp 1)) ∧
    Filter.Tendsto s Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a129817

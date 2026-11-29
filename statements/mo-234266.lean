import Mathlib

/-!
# Periodic strings

Source: https://mathoverflow.net/questions/234266

Let `S = [a_1 ... a_n]_t` be the word `a_1 ... a_n` repeated `t` times, with `n > 1`, `t > 1`,
and `n` minimal (`S` is not a power of a shorter word). The question asks whether appending a
word `c_1 ... c_k` to `S` can give another periodic word `S' = [b_1 ... b_m]_s` with `m > 1`,
`s > 1` and all letters `b_j` taken from the letters `a_i`, other than in the trivial case where
`c` is itself a power of `a_1 ... a_n`. The asker is particularly interested in the case `k < n`.

The answer stated here: yes, such a nontrivial case exists, even with `k < n`.
Words are lists of natural numbers.
-/

namespace OMA.S_mo_234266

/-- The word `w` repeated `t` times. -/
def rep (w : List ℕ) (t : ℕ) : List ℕ := (List.replicate t w).flatten

/-- There are words `a`, `c`, `b` and exponents `t`, `s` with `|a| > 1`, `t > 1`, `a` of minimal
length among the words whose powers give `rep a t`, `c` nonempty, shorter than `a` and not a power
of `a`, `|b| > 1`, `s > 1`, every letter of `b` a letter of `a`, and `rep a t ++ c = rep b s`. -/
theorem main :
    ∃ (a c b : List ℕ) (t s : ℕ),
      1 < a.length ∧ 1 < t ∧
      (∀ (w : List ℕ) (r : ℕ), rep w r = rep a t → a.length ≤ w.length) ∧
      c ≠ [] ∧ c.length < a.length ∧ (∀ v : ℕ, c ≠ rep a v) ∧
      1 < b.length ∧ 1 < s ∧ (∀ x ∈ b, x ∈ a) ∧
      rep a t ++ c = rep b s := by
  sorry

end OMA.S_mo_234266

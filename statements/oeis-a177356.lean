import Mathlib
/-
# A177356: first zero in the rumor sequence

Source: https://oeis.org/A177356

A rumor sequence is defined as follows: fix integers `b > 1` and
`n > 0`, set `z 0` to any integer, and for `k > 0` let `z k` be the
least nonnegative residue of `b * z (k - 1)` modulo `k + n`.  The
rumor sequence conjecture states that every such sequence is
eventually `0`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the conjecture for all parameters.  Since the first step
reduces `z 0` modulo `1 + n`, letting `z 0` range over `ℕ` is
equivalent to ranging over all integers.  An independent computation
reproduced all `66` published first-zero indices for `b = 2`,
`z 0 = 1`, and every sequence with `2 <= b <= 8`, `1 <= n <= 8`,
`0 <= z 0 <= 49` reached `0` within two million steps.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a177356

/-- The rumor sequence with parameters `b` and `n` starting at `z0`:
`z 0 = z0` and `z (k + 1)` is the least nonnegative residue of
`b * z k` modulo `k + 1 + n`. -/
def rumorSeq (b n z0 : ℕ) : ℕ → ℕ
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)

/-- Conjecture: every rumor sequence is eventually `0`. -/
theorem main :
    ∀ (b n z0 : ℕ), 1 < b → 0 < n → ∃ m : ℕ, rumorSeq b n z0 m = 0 := by
  sorry

end OMA.S_oeis_a177356

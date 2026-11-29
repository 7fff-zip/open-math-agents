import Mathlib

/-!
# Word complexity of primes mod 4

Source: https://mathoverflow.net/questions/195995
Credit: @petepp2

Let `p_k` be the `k`-th odd prime and let `w` be the infinite binary word with
`w_k = (p_k - 1)/2 mod 2`, i.e. `w_k = 1` iff `p_k ≡ 3 (mod 4)`. The word complexity `f_w(n)` is
the number of distinct subwords of length `n`. The question asks what is known about `f_w(n)`; the
Cramér model suggests `f_w(n) = 2^n` for every `n`, and the source records that this seems open.

We state this expected answer: every binary word of length `n` occurs as a block of consecutive
entries of `w`, which is equivalent to `f_w(n) = 2^n` for all `n`. Odd primes are indexed from `0`
(`oddPrime 0 = 3`); the shift of index does not affect the set of subwords.
-/

namespace OMA.S_mo_195995

/-- The `k`-th odd prime, indexed from `0` (`oddPrime 0 = 3`, `oddPrime 1 = 5`, ...). -/
noncomputable def oddPrime (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p ≠ 2) k

/-- MathOverflow 195995 (expected answer): every finite binary pattern occurs among consecutive odd
primes read modulo `4` (`true` for a prime `≡ 3 (mod 4)`), so the word complexity is `2^n`. -/
theorem main : ∀ n : ℕ, ∀ b : Fin n → Bool, ∃ k : ℕ,
    ∀ i : Fin n, (oddPrime (k + i) % 4 = 3 ↔ b i = true) := by
  sorry

end OMA.S_mo_195995

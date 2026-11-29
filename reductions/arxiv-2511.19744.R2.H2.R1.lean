import OMAReductions.R_arxiv_2511_19744_R2
import Mathlib

/-!
# Toda primes, the 5-avoiding case: the first two generations of the closure of `{3}`

Target: step `arxiv-2511.19744.R2.H2`: if `n` is odd, squarefree, `3 ∣ n`, `5 ∤ n` and every prime
factor `r` of `n` has `r - 1 ∣ 4n`, then `n` has a Toda prime other than `5`.

A prime `p` with `p ∤ 4`, `p ∤ p - 1`, `p - 1 ∣ 4n` and `p ∤ n` is a Toda prime of `n`. Starting
from `3 ∣ n`, the `5`-avoiding closure of `{3}` begins with
* `7` and `13` (`6, 12 ∣ 4 · 3`);
* then `29, 43` (needing `7`), `53, 79, 157` (needing `13`), `547, 1093` (needing `7` and `13`).
If any of these nine primes does not divide `n`, the first one in this order that does not is
a Toda prime of `n` (all its predecessors needed for `p - 1 ∣ 4n` divide `n`). So:

* `H1`: `n` is not a multiple of `N₀ = 3 · 7 · 13 · 29 · 43 · 53 · 79 · 157 · 547 · 1093`;
* `H2`: `N₀ ∣ n`, the hard core (next generation: `59 = 2 · 29 + 1`, `107 = 2 · 53 + 1`,
  `173 = 4 · 43 + 1`, `317 = 4 · 79 + 1`, ...).
-/

-- Credit: @dogaozden

namespace OMA.R_arxiv_2511_19744_R2_H2_R1

open OMA.S_arxiv_2511_19744

/-- The case `3 · 7 · 13 · 29 · 43 · 53 · 79 · 157 · 547 · 1093 ∤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ∣ n → ¬ 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    ¬ (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ n →
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p

/-- The case `3 · 7 · 13 · 29 · 43 · 53 · 79 · 157 · 547 · 1093 ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ∣ n → ¬ 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ n →
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2.H2 := by
  intro h1 h2 n hsq hodd h3 h5 hself
  by_cases h : (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ n
  · exact h2 n hsq hodd h3 h5 hself h
  · exact h1 n hsq hodd h3 h5 hself h

end OMA.R_arxiv_2511_19744_R2_H2_R1

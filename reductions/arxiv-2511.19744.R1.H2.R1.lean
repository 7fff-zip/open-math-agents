import OMAReductions.R_arxiv_2511_19744_R1
import Mathlib

/-!
# Toda primes of multiples of 273: the eight first-generation candidates

Target: step `arxiv-2511.19744.R1.H2`, every positive multiple `n` of `273 = 3 · 7 · 13` has two
distinct Toda primes (odd primes `p` with `p - 1 ∣ 4n` and `gcd(p, 4n / (p - 1)) = 1`).

For `273 ∣ n` the small primes `3, 7, 13` divide `n` and are never Toda primes of `n`. The next
candidates are the eight primes `p` with `p - 1 ∣ 4 · 273 = 1092`:
`5, 29, 43, 53, 79, 157, 547, 1093` (`p - 1 = 4, 28, 42, 52, 78, 156, 546, 1092`).
Each of them divides neither `4` nor `p - 1`, so it is a Toda prime of `n` exactly when it does
not divide `n`.

* `H1`: at least two of the eight candidates do not divide `n` (then those two are Toda primes);
* `H2`: at most one of them fails to divide `n`, so `n` is a multiple of at least seven of them
  as well as of `273`: the hard core, where one must climb to second-generation primes such as
  `11 = 2 · 5 + 1`, `59 = 2 · 29 + 1`, `173 = 4 · 43 + 1`, and so on.
-/

-- Credit: @dogaozden

namespace OMA.R_arxiv_2511_19744_R1_H2_R1

open OMA.S_arxiv_2511_19744

/-- Two of the candidates `5, 29, 43, 53, 79, 157, 547, 1093` do not divide `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 273 ∣ n →
    2 ≤ (({5, 29, 43, 53, 79, 157, 547, 1093} : Finset ℕ).filter (fun p => ¬ p ∣ n)).card →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

/-- At most one of the candidates `5, 29, 43, 53, 79, 157, 547, 1093` fails to divide `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 273 ∣ n →
    (({5, 29, 43, 53, 79, 157, 547, 1093} : Finset ℕ).filter (fun p => ¬ p ∣ n)).card ≤ 1 →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H2 := by
  intro h1 h2 n hn h273
  rcases le_or_gt 2 (({5, 29, 43, 53, 79, 157, 547, 1093} : Finset ℕ).filter
      (fun p => ¬ p ∣ n)).card with h | h
  · exact h1 n hn h273 h
  · exact h2 n hn h273 (by omega)

end OMA.R_arxiv_2511_19744_R1_H2_R1

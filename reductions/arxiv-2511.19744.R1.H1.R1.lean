import OMAReductions.R_arxiv_2511_19744_R1
import Mathlib

/-!
# Toda primes of multiples of 55: first-generation candidates along both branches

Target: step `arxiv-2511.19744.R1.H1`, every positive multiple `n` of `55 = 5 · 11` has two
distinct Toda primes (odd primes `p` with `p - 1 ∣ 4n` and `gcd(p, 4n / (p - 1)) = 1`).

For `55 ∣ n` the primes `5` and `11` divide `n` and are never Toda primes. An odd prime `p` with
`p - 1 ∣ 4n` that does not divide `n` is a Toda prime. The candidates come from the divisors of
`4n` that are forced by the known prime factors of `n`:

* if `3 ∤ n`: `3` (`p - 1 = 2`) is a Toda prime, and so is `23` (`22 ∣ 220`) unless `23 ∣ n`;
  if moreover `23 ∣ n`, then `4 · 5 · 11 · 23 = 5060 ∣ 4n` and the primes
  `47, 461, 1013, 2531` (`p - 1 = 46, 460, 1012, 2530`) are Toda primes unless they divide `n`;
* if `3 ∣ n`: `660 = 4 · 165 ∣ 4n`, and the primes `7, 13, 23, 31, 61, 67, 331, 661`
  (`p - 1 ∣ 660`) are Toda primes unless they divide `n`.

* `H1`: one of these first-generation candidates (two of them when `3 ∣ n`) does not divide `n`;
* `H2`: the hard core. Either `3 ∤ n` and `n` is a multiple of `23, 47, 461, 1013, 2531`, or
  `3 ∣ n` and all but at most one of `7, 13, 23, 31, 61, 67, 331, 661` divide `n`; one must climb
  to the next generation of the Sophie Germain-like chains.
-/

-- Credit: @dogaozden

namespace OMA.R_arxiv_2511_19744_R1_H1_R1

open OMA.S_arxiv_2511_19744

/-- A first-generation candidate along the branch fixed by `3 ∣ n` does not divide `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 55 ∣ n →
    ((¬ 3 ∣ n ∧ (¬ 23 ∣ n ∨
        (23 ∣ n ∧ ∃ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), ¬ p ∣ n))) ∨
      (3 ∣ n ∧ 2 ≤ (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter
        (fun p => ¬ p ∣ n)).card)) →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

/-- Every first-generation candidate (all but at most one when `3 ∣ n`) divides `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 55 ∣ n →
    ((¬ 3 ∣ n ∧ 23 ∣ n ∧ ∀ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), p ∣ n) ∨
      (3 ∣ n ∧ (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter
        (fun p => ¬ p ∣ n)).card ≤ 1)) →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H1 := by
  intro h1 h2 n hn h55
  by_cases h3 : 3 ∣ n
  · rcases le_or_gt 2 (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter
        (fun p => ¬ p ∣ n)).card with h | h
    · exact h1 n hn h55 (Or.inr ⟨h3, h⟩)
    · exact h2 n hn h55 (Or.inr ⟨h3, by omega⟩)
  · by_cases h23 : 23 ∣ n
    · by_cases hall : ∀ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), p ∣ n
      · exact h2 n hn h55 (Or.inl ⟨h3, h23, hall⟩)
      · push_neg at hall
        exact h1 n hn h55 (Or.inl ⟨h3, Or.inr ⟨h23, hall⟩⟩)
    · exact h1 n hn h55 (Or.inl ⟨h3, Or.inl h23⟩)

end OMA.R_arxiv_2511_19744_R1_H1_R1

import OMAReductions.R_oeis_a071387_R1
import Mathlib

/-!
# Carmichael's totient conjecture for `2520 ∣ x`: a prime dividing `x` exactly once

Target: step `oeis-a071387.R1.H2`. Let `2520 ∣ x` and let `p` be a prime with `p ∣ x` but
`p² ∤ x`, such that every prime factor of `p - 1` lies in `{2, 3, 5, 7}`. Writing `x = p m` with
`p ∤ m`, every prime factor of `p - 1` divides `m` (it divides `2520`, hence `x`, and is not `p`),
so `y = (p - 1) m` satisfies `φ(y) = (p - 1) φ(m) = φ(p m) = φ(x)`, and `y < x`.

The primes below `100` with `7`-smooth predecessor are
`5, 7, 11, 13, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97`.

* `H1`: one of these primes divides `x` exactly once (explicit partner `(p - 1) x / p`);
* `H2`: each of them that divides `x` does so at least squared; in particular `25 · 49 ∣ x`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a071387_R1_H2_R1

/-- Some prime with `7`-smooth predecessor divides `x` exactly once. -/
def H1 : Prop := ∀ x p : ℕ, 1 ≤ x → 2520 ∣ x →
  p ∈ ([5, 7, 11, 13, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97] : List ℕ) → p ∣ x → ¬ p ^ 2 ∣ x →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- Every such prime dividing `x` divides it at least squared. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x → 2520 ∣ x →
  (∀ p ∈ ([5, 7, 11, 13, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

theorem main : H1 → H2 → OMA.R_oeis_a071387_R1.H2 := by
  intro h1 h2 x hx hd
  by_cases h : ∀ p ∈ ([5, 7, 11, 13, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97] : List ℕ),
      p ∣ x → p ^ 2 ∣ x
  · exact h2 x hx hd h
  · push_neg at h
    obtain ⟨p, hp, hpx, hp2⟩ := h
    exact h1 x p hx hd hp hpx hp2

end OMA.R_oeis_a071387_R1_H2_R1

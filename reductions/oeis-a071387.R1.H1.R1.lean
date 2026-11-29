import OMAReductions.R_oeis_a071387_R1
import Mathlib

/-!
# Carmichael's totient conjecture for `252 ∣ x`, `8 ∤ x`: a prime dividing `x` exactly once

Target: step `oeis-a071387.R1.H1`. Under `252 ∣ x` (so `2, 3, 7 ∣ x`), let `p` be a prime with `p ∣ x`,
`p² ∤ x`, such that every prime factor of `p - 1` lies in `{2, 3, 7}`. Writing `x = p m` with
`p ∤ m`, every prime factor of `p - 1` divides `m` (it divides `x` and is not `p`), so
`y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(p m) = φ(x)` and `y < x`.

The primes below `260` with `p - 1` supported on `{2, 3, 7}` (`3` divides `x` squared) are
`5, 7, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257`.

* `H1`: one of these primes divides `x` exactly once (explicit partner `(p - 1) x / p`);
* `H2`: each of them that divides `x` divides it at least squared.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a071387_R1_H1_R1

/-- Some prime with `{2, 3, 7}`-supported predecessor divides `x` exactly once. -/
def H1 : Prop := ∀ x p : ℕ, 1 ≤ x → 252 ∣ x → ¬ 8 ∣ x →
  p ∈ ([5, 7, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ) → p ∣ x → ¬ p ^ 2 ∣ x →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- Every such prime dividing `x` divides it at least squared. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x → 252 ∣ x → ¬ 8 ∣ x →
  (∀ p ∈ ([5, 7, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

theorem main : H1 → H2 → OMA.R_oeis_a071387_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases h : ∀ p ∈ ([5, 7, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x
  · exact h2 x hx hd h8 h
  · push_neg at h
    obtain ⟨p, hp, hpx, hp2⟩ := h
    exact h1 x p hx hd h8 hp hpx hp2

end OMA.R_oeis_a071387_R1_H1_R1

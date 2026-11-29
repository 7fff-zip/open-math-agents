import OMAReductions.R_oeis_a014573_R1
import Mathlib

/-!
# Carmichael's totient conjecture for `1806² ∣ x`, `8 ∣ x`: a prime dividing `x` exactly once

Target: step `oeis-a014573.R1.H1`. Let `1806² ∣ x` (so `2, 3, 7, 43 ∣ x`) and let `p` be a prime with
`p ∣ x` but `p² ∤ x`, such that every prime factor of `p - 1` lies in `{2, 3, 7, 43}`. Writing
`x = p m` with `p ∤ m`, every prime factor of `p - 1` divides `m` (it divides `1806`, hence `x`,
and is not `p`), so `y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(p m) = φ(x)` and `y < x`.

The primes below `260` with `p - 1` supported on `{2, 3, 7, 43}`, other than `3, 7, 43` themselves
(which divide `x` squared), are `5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257`.

* `H1`: one of these primes divides `x` exactly once (explicit partner `(p - 1) x / p`);
* `H2`: each of them that divides `x` divides it at least squared.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a014573_R1_H1_R1

/-- Some prime with `{2, 3, 7, 43}`-supported predecessor divides `x` exactly once. -/
def H1 : Prop := ∀ x p : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ) → p ∣ x → ¬ p ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Every such prime dividing `x` divides it at least squared. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a014573_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases h : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x
  · exact h2 x hx hd h8 h
  · push_neg at h
    obtain ⟨p, hp, hpx, hp2⟩ := h
    exact h1 x p hx hd h8 hp hpx hp2

end OMA.R_oeis_a014573_R1_H1_R1

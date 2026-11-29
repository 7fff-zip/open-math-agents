import Mathlib

/-!
# Conjectures for primes p ≡ 1 (mod 3)

Source: https://mathoverflow.net/questions/348741
Credit: @jarrettbranch

Every prime `p ≡ 1 (mod 3)` is uniquely `a_p^2 + a_p b_p + b_p^2` with integers `a_p > b_p > 0`, and
uniquely `c_p^2 + c_p d_p + d_p^2` with positive integers `c_p, d_p`, `c_p - d_p ≡ 1 (mod 3)`. The
question states (Z.-W. Sun):
*Conjecture 1. Σ_{p ≤ N, p ≡ 1 (3)} ((a_p - b_p)/3) = O(√N) for N ≥ 1* (Jacobi symbol);
*Conjecture 2. Σ c_p / Σ d_p = 1 + O(1/√N) for N ≥ 7*;
*Conjecture 3. lim_{N→∞} Σ c_p / Σ b_p = 1 + √3/2* (sums over primes `p ≤ N`, `p ≡ 1 (mod 3)`).

Conventions:
* By uniqueness, a sum over primes of a quantity attached to the representation is a sum over the
  representing pairs: pairs `(a, b)` with `a > b > 0` and `a^2 + ab + b^2 = p` a prime `≤ N` with
  `p ≡ 1 (mod 3)`, resp. pairs `(c, d)` of positive integers with `c - d ≡ 1 (mod 3)` and
  `c^2 + cd + d^2 = p`. All variables range over `[0, N]`, which contains every representation.
* The `O`-statements are given with explicit constants `C`.
* `main` states the three conjectures, as a conjunction.
-/

namespace OMA.S_mo_348741

open Filter Topology

/-- `p` is a prime `≡ 1 (mod 3)` and `≤ N`. -/
abbrev Good (N p : ℕ) : Prop := p.Prime ∧ p % 3 = 1 ∧ p ≤ N

/-- `Σ_p g(a_p, b_p)` over the primes `p ≤ N`, `p ≡ 1 (mod 3)`. -/
noncomputable def sumAB (N : ℕ) (g : ℕ → ℕ → ℤ) : ℤ :=
  ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
    if b < a ∧ 0 < b ∧ Good N (a ^ 2 + a * b + b ^ 2) then g a b else 0

/-- `Σ_p g(c_p, d_p)` over the primes `p ≤ N`, `p ≡ 1 (mod 3)`. -/
noncomputable def sumCD (N : ℕ) (g : ℕ → ℕ → ℤ) : ℤ :=
  ∑ c ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1),
    if 0 < c ∧ 0 < d ∧ ((c : ℤ) - d) % 3 = 1 ∧ Good N (c ^ 2 + c * d + d ^ 2) then g c d else 0

/-- Conjectures 1–3 of mo-348741. -/
theorem main :
    (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(sumAB N fun a b => jacobiSym ((a : ℤ) - b) 3 : ℝ)| ≤ C * Real.sqrt N) ∧
    (∃ C : ℝ, ∀ N : ℕ, 7 ≤ N →
      |((sumCD N fun c _ => c : ℤ) : ℝ) / (sumCD N fun _ d => d : ℤ) - 1| ≤ C / Real.sqrt N) ∧
    Tendsto (fun N : ℕ => ((sumCD N fun c _ => c : ℤ) : ℝ) / (sumAB N fun _ b => b : ℤ))
      atTop (𝓝 (1 + Real.sqrt 3 / 2)) := by
  sorry

end OMA.S_mo_348741

import Mathlib

/-!
# Non-Wieferich primes in arithmetic progressions

Source: https://mathoverflow.net/questions/500007
Credit: @jarrettbranch

A prime `p` is Wieferich to base `a` if `a^{p-1} ≡ 1 (mod p^2)`. Under abc, there are infinitely many
non-Wieferich primes `p ≡ 1 (mod k)` (Graves–Murty). The question expects the same for any residue
class: *take b coprime to k and ask for non-Wieferich primes p ≡ b (mod k)*.

Conventions:
* `a ≥ 2`, `k ≥ 1`, `gcd(b, k) = 1`.
* `main` states the expected statement (unconditionally): there are infinitely many primes
  `p ≡ b (mod k)` that are not Wieferich to base `a`.
-/

namespace OMA.S_mo_500007

/-- Infinitely many non-Wieferich primes in every coprime residue class. -/
theorem main : ∀ a k b : ℕ, 2 ≤ a → 1 ≤ k → Nat.Coprime b k →
    {p : ℕ | p.Prime ∧ p % k = b % k ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite := by
  sorry

end OMA.S_mo_500007

import Mathlib

/-!
# Orders of p and q modulo p^n - q^n

Source: https://mathoverflow.net/questions/508497
Credit: Sudharsan Rajendiran

For `gcd(a, b) = 1`, `ord_b(a)` is the least `k ≥ 1` with `a^k ≡ 1 (mod b)`. The asker conjectures:

* Conjecture A. For any primes `p > q`, either there are infinitely many `n ∈ ℕ` with
  `ord_{p^n-q^n}(p) ≠ ord_{p^n-q^n}(q)`, or `ord_{p^n-q^n}(p) = ord_{p^n-q^n}(q)` for all `n ∈ ℕ`.
* Conjecture B. For any primes `p > q`, either there are infinitely many `n ∈ ℕ` with
  `n ∤ ord_{p^n-q^n}(p)`, or `n ∣ ord_{p^n-q^n}(p)` for all `n ∈ ℕ`.

We state both, as a conjunction.

Conventions: `ℕ` here means `n ≥ 1`; `ord_m(a)` is `orderOf (a : ZMod m)`, which is the
multiplicative order since `a` is coprime to `m = p^n - q^n` for `a ∈ {p, q}` (for `m = 1` it is `1`).
-/

namespace OMA.S_mo_508497

/-- `ord_{p^n - q^n}(a)`. -/
noncomputable def ord (p q n a : ℕ) : ℕ := orderOf (a : ZMod (p ^ n - q ^ n))

theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → q < p →
      {n : ℕ | 1 ≤ n ∧ ord p q n p ≠ ord p q n q}.Infinite ∨
        ∀ n : ℕ, 1 ≤ n → ord p q n p = ord p q n q) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → q < p →
      {n : ℕ | 1 ≤ n ∧ ¬ n ∣ ord p q n p}.Infinite ∨
        ∀ n : ℕ, 1 ≤ n → n ∣ ord p q n p) := by
  sorry

end OMA.S_mo_508497

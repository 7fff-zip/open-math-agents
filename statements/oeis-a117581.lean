import Mathlib

/-!
# OEIS A117581: Largest n with n and n-1 both prime(k)-smooth

Source: https://oeis.org/A117581
Credit: Sudharsan Rajendiran

A117581(k), offset 1, is the largest integer `m` such that both `m` and `m - 1` factor into primes
`≤ prime(k)` (finitely many such `m` exist by a theorem of Størmer). Lucas A. Brown (Oct 16 2022)
notes that an effective abc conjecture, `c < rad(abc)^2`, would imply
`a(21) = 2286831727304145`, `a(22) = ... = a(26) = 9591468737351909376`,
`a(27) = ... = a(32) = 19316158377073923834001` and `a(33) = 124225935845233319439174`.
We state this implication.

Conventions: the effective abc conjecture is: for all positive coprime `a, b` with `a + b = c`,
`c < rad(a b c)^2`, where `rad` is the product of the distinct prime factors. `m` is `p`-smooth when
every prime factor of `m` is `≤ p` (so `1` is smooth); `m ≥ 2` so that `m - 1 ≥ 1`. The maximum is an
`sSup` over `ℕ`. `prime(k)` is `Nat.nth Nat.Prime (k - 1)`.
-/

namespace OMA.S_oeis_a117581

/-- The radical: product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The effective abc conjecture with exponent 2. -/
def EffectiveABC : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → c < rad (a * b * c) ^ 2

/-- `m` is `p`-smooth: every prime factor of `m` is at most `p`. -/
def Smooth (p m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p

/-- A117581(k): the largest `m ≥ 2` with `m` and `m - 1` both `prime(k)`-smooth. -/
noncomputable def a (k : ℕ) : ℕ :=
  sSup {m : ℕ | 2 ≤ m ∧ Smooth (Nat.nth Nat.Prime (k - 1)) m ∧
    Smooth (Nat.nth Nat.Prime (k - 1)) (m - 1)}

theorem main :
    EffectiveABC →
      a 21 = 2286831727304145 ∧
      (∀ k : ℕ, 22 ≤ k → k ≤ 26 → a k = 9591468737351909376) ∧
      (∀ k : ℕ, 27 ≤ k → k ≤ 32 → a k = 19316158377073923834001) ∧
      a 33 = 124225935845233319439174 := by
  sorry

end OMA.S_oeis_a117581

import Mathlib

/-!
# A lower bound for a trilinear character sum over subsets of Z_2^n

Source: https://mathoverflow.net/questions/491575
Credit: Sudharsan Rajendiran

For `A ⊆ ℤ_2^n` with `|A| = a` and `2^{n-1} < a < 2^n`, let
`S(A) = ∑_{ε ∈ {0,1}^n} ∑_{x, y, z ∈ A} (-1)^{ε · (x + y + z)}`, where `ε · w` is the mod `2`
dot product (so `S(A) = 2^n · #{(x, y, z) ∈ A³ : x + y = z}`). The post asks to prove
`S(A) ≥ 2^n (2^n - 2^{1 + ⌊log₂(2^n - a)⌋}) (3a - 2^{n+1} + 2^{1 + ⌊log₂(2^n - a)⌋})`.
We state this bound.

Conventions: `ℤ_2^n` is `Fin n → ZMod 2` and `ε` also ranges over `Fin n → ZMod 2` (identified
with `{0,1}^n`); `ε · w = ∑ i, ε i * w i` in `ZMod 2`, and `(-1)^{ε · w}` is `(-1 : ℤ) ^ (ε · w).val`.
`⌊log₂ m⌋` for `m ≥ 1` is `Nat.log 2 m`. The inequality is in `ℤ`.
-/

namespace OMA.S_mo_491575

/-- The mod `2` dot product on `ℤ_2^n`. -/
def dot {n : ℕ} (ε w : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, ε i * w i

/-- `S(A) = ∑_ε ∑_{x,y,z ∈ A} (-1)^{ε · (x + y + z)}`. -/
def S {n : ℕ} (A : Finset (Fin n → ZMod 2)) : ℤ :=
  ∑ ε : Fin n → ZMod 2, ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (-1 : ℤ) ^ (dot ε (x + y + z)).val

/-- The quantity `2^{1 + ⌊log₂(2^n - a)⌋}`. -/
def L (n a : ℕ) : ℕ :=
  2 ^ (1 + Nat.log 2 (2 ^ n - a))

/-- For `2^{n-1} < |A| < 2^n`:
`S(A) ≥ 2^n (2^n - L) (3|A| - 2^{n+1} + L)` with `L = 2^{1 + ⌊log₂(2^n - |A|)⌋}`. -/
theorem main : ∀ (n : ℕ) (A : Finset (Fin n → ZMod 2)), 2 ^ (n - 1) < A.card → A.card < 2 ^ n →
    (2 ^ n : ℤ) * ((2 ^ n : ℤ) - L n A.card) * (3 * (A.card : ℤ) - 2 ^ (n + 1) + L n A.card) ≤
      S A := by
  sorry

end OMA.S_mo_491575

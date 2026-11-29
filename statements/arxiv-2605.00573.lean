import Mathlib

namespace OMA.S_arxiv_2605_00573

def u (a b : ℕ) : ℕ := a ^ 2 - b ^ 2
def v (a b : ℕ) : ℕ := 2 * a * b
def w (a b : ℕ) : ℕ := a ^ 2 + b ^ 2

def IsMasterHit (a b m n : ℕ) : Prop :=
  0 < b ∧ b < a ∧ 0 < n ∧ n < m ∧ a.Coprime b ∧ m.Coprime n ∧
    Odd (a - b) ∧ Odd (m - n) ∧
    ∃ q : ℕ, q ^ 2 = (v a b * u m n) ^ 2 + (u a b * v m n) ^ 2

def spaceDiagonalSquared (a b m n : ℕ) : ℕ :=
  (w a b * u m n) ^ 2 + (u a b * v m n) ^ 2

def canonicalValues (a b m n : ℕ) : List ℕ :=
  [a, b, m, n, a + b, a - b, m + n, m - n,
    w a b, u a b, w m n, u m n,
    a * b, m * n, v a b, v m n,
    w a b * u m n, u a b * v m n, w a b * v m n, v a b * u m n,
    u a b * u m n, v a b * v m n, w a b * w m n,
    u a b, v a b, w a b, u m n, v m n, w m n]

/-- Conjecture 4.1, the exponent-one prime obstruction for every Master-Hit. -/
theorem main :
    ∀ a b m n : ℕ, IsMasterHit a b m n →
      ∃ p : ℕ, p.Prime ∧ p ∣ spaceDiagonalSquared a b m n ∧
        ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n ∧
        ∀ z ∈ canonicalValues a b m n, p.Coprime z := by
  sorry

end OMA.S_arxiv_2605_00573

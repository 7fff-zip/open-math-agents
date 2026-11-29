import Mathlib

namespace OMA.S_arxiv_2601_07750

abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

abbrev NoncommPolynomial (K : Type) [Zero K] (m : ℕ) := FreeMonoid (Fin m) →₀ K

noncomputable def evaluate {K : Type} [Field K] {m n : ℕ}
    (a : Fin m → Mat K n) (p : NoncommPolynomial K m) : Mat K n :=
  p.sum fun w c => c • FreeMonoid.lift a w

def IsCentralPolynomial {K : Type} [Field K] {m n : ℕ}
    (p : NoncommPolynomial K m) : Prop :=
  p 1 = 0 ∧
  (∀ a : Fin m → Mat K n, ∃ c : K, evaluate a p = c • (1 : Mat K n)) ∧
  ∃ a : Fin m → Mat K n, evaluate a p ≠ 0

def centralDegrees (K : Type) [Field K] (n : ℕ) : Set ℕ :=
  {k | ∃ (m : ℕ) (p : NoncommPolynomial K m),
      IsCentralPolynomial (n := n) p ∧ p.support.sup FreeMonoid.length = k}

/-- Formanek's minimum-degree conjecture, Conjecture 1.3. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 0 < n →
      IsLeast (centralDegrees K n) ((n ^ 2 + 3 * n - 2) / 2) := by
  sorry

end OMA.S_arxiv_2601_07750

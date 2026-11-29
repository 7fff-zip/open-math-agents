import Mathlib

/-!
# OEIS A183555: positions of first occurrences of n in A179319

Source: https://oeis.org/A183555
Credit: @max-otc

Claim: let a(n) be the first position k (offset 0) with A179319(k) = n. Conjecture: a(1) = 0, a(2n-1) = A059973(4n+1) - 2 for n ≥ 2, and a(2n) = A059973(4n+2) - 2 for n ≥ 1.
Conventions: A179319(k) is the coefficient of x^k in WL(-x)*WU(x), where WL, WU are the characteristic series of floor(m*phi) and floor(m*phi^2) over m ≥ 0 (m = 0 gives the exponent 0, matching the data a(0)=1).
A059973 has g.f. (x+x^2-2x^3)/(1-4x^2-x^4), so its terms are 0,1,1,2,4,9,17,38,... starting at index 0.
-/

namespace OMA.S_oeis_a183555

open Classical

/-- Membership in the lower Wythoff set, including 0 (floor(m*phi), m ≥ 0). -/
def inL (k : ℕ) : Prop := ∃ m : ℕ, ⌊(m : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ = k

/-- Membership in the upper Wythoff set, including 0 (floor(m*phi^2), m ≥ 0). -/
def inU (k : ℕ) : Prop := ∃ m : ℕ, ⌊(m : ℝ) * ((1 + Real.sqrt 5) / 2) ^ 2⌋₊ = k

/-- A179319(n): coefficient of x^n in WL(-x)*WU(x). -/
noncomputable def A179319 (n : ℕ) : ℤ :=
  ∑ l ∈ Finset.range (n + 1), if inL l ∧ inU (n - l) then (-1 : ℤ) ^ l else 0

/-- A059973 with g.f. (x+x^2-2x^3)/(1-4x^2-x^4). -/
def A059973 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | (n + 4) => 4 * A059973 (n + 2) + A059973 n

/-- First position k with A179319(k) = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | A179319 k = (n : ℤ)}

theorem main :
    a 1 = 0 ∧
    (∀ n : ℕ, 2 ≤ n → (a (2 * n - 1) : ℤ) = A059973 (4 * n + 1) - 2) ∧
    (∀ n : ℕ, 1 ≤ n → (a (2 * n) : ℤ) = A059973 (4 * n + 2) - 2) := by
  sorry

end OMA.S_oeis_a183555

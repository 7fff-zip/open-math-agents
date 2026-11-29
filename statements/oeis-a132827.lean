import Mathlib

/-!
# A132827 is the dispersion of floor(n*phi + n + 1)

Source: https://oeis.org/A132827

Credit: @max-otc

Conjecture (Kimberling): the array A132827 is the dispersion of f(n) = floor(n*phi + n + 1), phi = golden ratio.
Conventions: A132827 is the array A(i,j) = (b(i)+1)*F(2j) + (i-b(i))*F(2j+1), i ≥ 0, j ≥ 1, with b the Hofstadter G-sequence
(b(0)=0, b(n)=n-b(b(n-1))), read by antidiagonals with offset 0 (1; 3,2; 8,6,4; ...).
The dispersion has row i starting at the i-th (0-indexed) positive integer not in the image of f on positive integers, and next terms obtained by iterating f.
The theorem states a(d(d+1)/2 + i) = entry in row i, column j (0-indexed, d = i+j) of the dispersion.
-/

namespace OMA.S_oeis_a132827

/-- Fuel-based Hofstadter G recursion: G(0)=0, G(n)=n-G(G(n-1)). -/
def gf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else n - gf k (gf k (n-1))

/-- Hofstadter G-sequence A005206 (fuel n suffices). -/
def G (n : ℕ) : ℕ := gf n n

/-- The array A(i,j) from the OEIS formula, i ≥ 0, j ≥ 1. -/
def A (i j : ℕ) : ℕ := (G i + 1) * Nat.fib (2 * j) + (i - G i) * Nat.fib (2 * j + 1)

/-- A132827 read by antidiagonals, offset 0. -/
def a (n : ℕ) : ℕ :=
  let d := (Nat.sqrt (8 * n + 1) - 1) / 2
  let k := n - d * (d + 1) / 2
  A k (d - k + 1)

/-- f(n) = floor(n*phi + n + 1). -/
noncomputable def f (n : ℕ) : ℕ := ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) + n + 1⌋₊

/-- Starting value of row i of the dispersion: i-th positive integer not of the form f(n), n ≥ 1. -/
noncomputable def start (i : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) i

/-- Dispersion entry in row i, column j (both 0-indexed). -/
noncomputable def T (i j : ℕ) : ℕ := f^[j] (start i)

theorem main : ∀ i j : ℕ, a ((i + j) * (i + j + 1) / 2 + i) = T i j := by
  sorry

end OMA.S_oeis_a132827

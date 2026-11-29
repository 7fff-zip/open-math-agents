import Mathlib

/-!
# A401899: distinct Laplacian eigenvalues of a Fibonacci-weighted cycle

Source: https://oeis.org/A401899

Credit: @max-otc

Claim: for 3 ≤ n ≤ 400, a(n) < n exactly at n = 12, 20, 32, 33, 52, 53, 84, 106, 136, 220, 356, with deficits n - a(n) = 3, 5, 8, 1, 13, 1, 21, 1, 34, 55, 89, and a(n) = n elsewhere. Also a(4*F(k)) = 3*F(k) for all k ≥ 4.
Conventions: offset 3. Edge i (i = 1..n) joins vertices i and i+1 mod n and has weight 1 + (term i of A003849), where A003849 has offset 0. In the code, vertices and edges are indexed 0..n-1 and edge j has weight 1 + fibWord j. The eigenvalues are the real roots of det(L - r I).
Not stated here: the vague remark that otherwise a(n) = n except for a sparse set (33, 53, 106, ...) with deficit 1.
-/

namespace OMA.S_oeis_a401899

/-- Finite Fibonacci words: S0 = [0], S1 = [0,1], S(k+2) = S(k+1) ++ S(k). -/
def fibStr : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | (k + 2) => fibStr (k + 1) ++ fibStr k

/-- Term i (offset 0) of the infinite Fibonacci word A003849. -/
def fibWord (i : ℕ) : ℕ := (fibStr (i + 2)).getD i 0

/-- Laplacian of the weighted n-cycle: edge j joins j and j+1 (cyclically), with weight 1 + fibWord j. -/
noncomputable def lap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin n, ((1 + fibWord j.val : ℕ) : ℝ) •
    Matrix.vecMulVec ((Pi.single j 1 : Fin n → ℝ) - Pi.single (finRotate n j) 1)
      ((Pi.single j 1 : Fin n → ℝ) - Pi.single (finRotate n j) 1)

/-- Number of distinct real eigenvalues of the Laplacian of the weighted n-cycle. -/
noncomputable def a (n : ℕ) : ℕ :=
  {r : ℝ | (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0}.ncard

/-- Pairs (n, deficit) for the exceptional n up to 400. -/
def exc : List (ℕ × ℕ) :=
  [(12, 3), (20, 5), (32, 8), (33, 1), (52, 13), (53, 1), (84, 21), (106, 1),
   (136, 34), (220, 55), (356, 89)]

theorem main :
    (∀ n : ℕ, 3 ≤ n → n ≤ 400 →
      (∀ p ∈ exc, n = p.1 → a n + p.2 = n) ∧ (n ∉ exc.map Prod.fst → a n = n)) ∧
    (∀ k : ℕ, 4 ≤ k → a (4 * Nat.fib k) = 3 * Nat.fib k) := by
  sorry

end OMA.S_oeis_a401899

import Mathlib

/-!
# Counting balanced words with two prefix bounds

The recurrence counts words with exactly n letters of each kind. It covers both matching conventions discussed in the question. In ordered matching only an L before an R cancels. In symmetric matching opposite letters cancel in either order. The state consists of the remaining length, number of Ls used, and two unmatched counts.

Source: https://mathoverflow.net/questions/396143
Credit: @marcusbuffett
-/

namespace OMA.S_mo_396143

/-- All words of a fixed length, with true denoting L. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (true :: ·) ++ (words k).map (false :: ·)

/-- Update unmatched L and R counts. -/
def step (symmetric : Bool) (s : ℕ × ℕ) (letter : Bool) : ℕ × ℕ :=
  if letter then
    if symmetric && s.2 > 0 then (s.1,s.2-1) else (s.1+1,s.2)
  else if s.1 > 0 then (s.1-1,s.2) else (s.1,s.2+1)

def inside (a b : ℕ) (s : ℕ × ℕ) : Bool := s.1 ≤ a && s.2 ≤ b

/-- The state after every prefix stays inside the rectangle of permitted counts. -/
def valid (sym : Bool) (a b : ℕ) (s : ℕ × ℕ) (w : List Bool) : Bool :=
  (w.scanl (step sym) s).all (inside a b)

/-- Count completions by dynamic programming without storing the words. -/
def paths (sym : Bool) (n a b : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ
  | 0, l, s => if inside a b s && l == n then 1 else 0
  | k+1, l, s => if inside a b s then
      paths sym n a b k (l+1) (step sym s true) + paths sym n a b k l (step sym s false)
    else 0

theorem main : ∀ (sym : Bool) (n a b : ℕ),
    (words (2*n)).countP (fun w => valid sym a b (0,0) w && w.count true == n) =
      paths sym n a b (2*n) 0 (0,0) := by sorry

end OMA.S_mo_396143

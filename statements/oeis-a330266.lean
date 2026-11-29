import Mathlib

/-!
# Shuffles of a deck of 4n cards with no adjacent equal ranks

Sequence A330266: a(n) is the number of ways to shuffle a deck of 4n cards,
with 4 cards in each of n ranks, so that adjacent cards have different ranks.
The cards are distinct; cards 4r, 4r+1, 4r+2, 4r+3 have rank r. A shuffle is
a permutation σ of the 4n positions, and it is good when consecutive positions
receive cards of different ranks, i.e. (σ i).val / 4 ≠ (σ j).val / 4 whenever
j.val = i.val + 1.

Checked against OEIS: a(0) = 1, a(1) = 0, a(2) = 1152, a(3) = 15095808.
The count equals (4!)^n times the number of rank sequences of length 4n with
4 of each rank and no adjacent equal ranks (2 such sequences for n = 2,
1092 for n = 3, verified by brute force).

The conjecture (Kirgizov, 2023) is a(n)/(4n)! → 1/e³. The ratio is
0.0286, 0.0315, 0.0359, 0.0386, 0.0405, 0.0418, 0.0428, 0.0436, 0.0442,
0.0447 for n = 2..11, increasing toward 1/e³ ≈ 0.049787.
Source: https://oeis.org/A330266
-/

namespace OMA.S_oeis_a330266
open Filter Topology Finset

/-- A shuffle is good when no two adjacent positions get cards of the same rank. -/
def good (n : ℕ) (σ : Equiv.Perm (Fin (4 * n))) : Prop :=
  ∀ i j : Fin (4 * n), j.val = i.val + 1 → (σ i).val / 4 ≠ (σ j).val / 4

instance (n : ℕ) : DecidablePred (good n) := fun σ => by
  unfold good
  infer_instance

/-- Number of good shuffles of a deck of 4n cards, 4 in each of n ranks. -/
def a (n : ℕ) : ℕ :=
  (univ.filter (good n)).card

theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.factorial (4 * n) : ℝ)) atTop
      (𝓝 (Real.exp (-3))) := by
  sorry

end OMA.S_oeis_a330266

import Mathlib

/-!
# OEIS A249949: generations to the nearest double-1 ancestor of single 1's in the Kolakoski sequence

Source: https://oeis.org/A249949

Credit: @max-otc

Claim: every integer k ≥ 1 occurs in the sequence A249949, and the limiting frequency of k is 2/3^k.
Conventions: the Kolakoski sequence A000002 is indexed from 1. The parent of position n is the index of the run containing n.
A single 1 is a 1 at a position q ≥ 2 whose two neighbours are both 2. A double 1 is a 1 with an equal neighbour.
a n (n ≥ 1) is the number of parent steps from the n-th single 1 to the first double-1 ancestor.
The frequency is the limit of #{n ≤ N : a n = k} / N as N tends to infinity.
-/

namespace OMA.S_oeis_a249949

/-- Generation state: the prefix list and the index of the next run to write (run indices from 0). -/
def kState : ℕ → List ℕ × ℕ
  | 0 => ([1, 2, 2], 2)
  | n + 1 =>
    let s := kState n
    (s.1 ++ List.replicate (s.1.getD s.2 0) (if s.2 % 2 = 0 then 1 else 2), s.2 + 1)

/-- Kolakoski sequence A000002, 1-indexed. -/
def kol (m : ℕ) : ℕ := (kState m).1.getD (m - 1) 0

/-- Index of the run containing position n (the parent of position n). -/
def parent (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => j = 1 ∨ kol j ≠ kol (j - 1))).card

/-- Position q is a 1 belonging to a run of two 1's. -/
def IsDouble (q : ℕ) : Prop := kol q = 1 ∧ (kol (q - 1) = 1 ∨ kol (q + 1) = 1)

/-- Position q is a single 1 between two 2's (position 1 excluded). -/
def IsSingle (q : ℕ) : Prop := 2 ≤ q ∧ kol q = 1 ∧ kol (q - 1) = 2 ∧ kol (q + 1) = 2

/-- Number of generations from position q to its nearest double-1 ancestor. -/
noncomputable def gens (q : ℕ) : ℕ := sInf {d : ℕ | 1 ≤ d ∧ IsDouble (parent^[d] q)}

/-- A249949 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := gens (Nat.nth IsSingle (n - 1))

theorem main :
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) ∧
    (∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a n = k)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (2 / (3 : ℝ) ^ k))) := by
  sorry

end OMA.S_oeis_a249949

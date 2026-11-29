import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort

/-!
# A350636: Andrews's strict inequality for basis partitions

Source: https://oeis.org/A350636 (Michel Marcus, conjecture by George E. Andrews)
See the final conjecture in https://hrj.episciences.org/8929/pdf.
Credit: @Alienchisel

A basis partition has the smallest size among all partitions with the
same successive rank vector. Its successive ranks are the row lengths
minus the corresponding column lengths, taken along the diagonal of its
Ferrers diagram. Andrews conjectures that, for n > 3, the number of basis
partitions of n is strictly less than the number of partitions of n into
parts indivisible by 3.
-/

namespace OMA.S_oeis_a350636

/-- The successive ranks, in diagonal order, with differences in the integers. -/
def successiveRanks {n : ℕ} (P : Nat.Partition n) : List ℤ :=
  let rows := P.parts.sort.reverse
  let diagonal := (List.range rows.length).filter fun i => i < (rows[i]?).getD 0
  diagonal.map fun i =>
    let rowLength : ℕ := (rows[i]?).getD 0
    let columnLength := (rows.filter fun row => i < row).length
    (rowLength : ℤ) - (columnLength : ℤ)

/-- A basis partition is minimal in size among partitions with the same rank vector. -/
def IsBasis {n : ℕ} (P : Nat.Partition n) : Prop :=
  ∀ m : ℕ, m < n → ∀ Q : Nat.Partition m, successiveRanks Q ≠ successiveRanks P

noncomputable def basisCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun P : Nat.Partition n => IsBasis P).card

noncomputable def threeRegularCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun P : Nat.Partition n => ∀ d ∈ P.parts, ¬ 3 ∣ d).card

theorem main : ∀ n : ℕ, 3 < n → basisCount n < threeRegularCount n := by
  sorry

end OMA.S_oeis_a350636

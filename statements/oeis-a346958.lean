import Mathlib

/-!
# OEIS A346958: minimal number of cubes concealing a void of volume n

Source: https://oeis.org/A346958
Credit: @max-otc

Conjecture (Mohammed Yaseen): a(A001845(m)) = A005899(m+1) for all m ≥ 0, i.e. for the centered octahedral number n = (2m+1)(2m^2+2m+3)/3 we have a(n) = 4(m+1)^2 + 2.
Conventions: a(n) is the minimum, over face-connected n-cell polycubes S in ℤ³, of the number of cells outside S that share a face with S (offset 1). This reading matches a(1)=6, a(2)=10, a(3)=13.
-/

namespace OMA.S_oeis_a346958

/-- Two unit cells of ℤ³ share a face. -/
def Adj (p q : ℤ × ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| = 1

/-- A finite set of cells is a polycube: connected via face adjacency inside the set. -/
def IsPolycube (S : Finset (ℤ × ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) p q

/-- Number of cells outside S that share a face with a cell of S. -/
noncomputable def boundarySize (S : Finset (ℤ × ℤ × ℤ)) : ℕ :=
  ({q : ℤ × ℤ × ℤ | q ∉ S ∧ ∃ p ∈ S, Adj p q}).ncard

/-- a(n): minimal number of concealing cubes over polycubes of volume n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (ℤ × ℤ × ℤ), S.card = n ∧ IsPolycube S ∧ boundarySize S = k}

theorem main : ∀ m : ℕ,
    a ((2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3) = 4 * (m + 1) ^ 2 + 2 := by
  sorry

end OMA.S_oeis_a346958

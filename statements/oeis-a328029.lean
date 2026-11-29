import Mathlib

/-!
# A328029: circulant matrices of the triangle attain the maximum Latin square determinant

Source: https://oeis.org/A328029
Credit: @max-otc

Claim: for every n ≥ 1, some circulant matrix whose first row is a permutation of 1..n has determinant equal to the maximum determinant of an n X n Latin square (A309985(n)).
The OEIS verifies this for n ≤ 9 and conjectures it for n > 9. The statement covers all n ≥ 1.
Conventions: entries are integers in 1..n. A Latin square has every row and every column injective. The circulant has entry (i,j) equal to p(j-i)+1, with subtraction in Fin n.
Not stated here: the lexicographically earliest choice of permutation (it does not affect the claim).
-/

namespace OMA.S_oeis_a328029

/-- Determinants of n X n Latin squares with symbols 1..n. -/
def latinDets (n : ℕ) : Set ℤ :=
  {d | ∃ L : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, L i j ∈ Finset.Icc (1 : ℤ) n) ∧
    (∀ i, Function.Injective (L i)) ∧
    (∀ j, Function.Injective (fun i => L i j)) ∧
    L.det = d}

/-- Circulant matrix with first row the permutation p (values shifted to 1..n). -/
def circ (n : ℕ) (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((p (j - i)).val : ℤ) + 1

theorem main : ∀ n : ℕ, 0 < n →
    ∃ p : Equiv.Perm (Fin n), IsGreatest (latinDets n) (circ n p).det := by
  sorry

end OMA.S_oeis_a328029

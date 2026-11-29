import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Ardonne's Pfaffian identity

A rational-function form of the identity, valid over any characteristic-zero
field on pairwise distinct inputs. The two extra inputs are the last two
coordinates of the tuple. The Pfaffian uses its normalized signed-permutation
formula.

Source: https://mathoverflow.net/questions/467010
-/

open scoped BigOperators

universe u

namespace OMA.S_mo_467010

def firstOfPair {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def secondOfPair {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- Each matching is represented by 2 to the power m times m! signed permutations. -/
noncomputable def pfaffian {K : Type u} [Field K] (m : ℕ)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : K :=
  (∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : K) *
    ∏ i : Fin m, A (σ (firstOfPair i)) (σ (secondOfPair i))) /
      ((2 : K) ^ m * (m.factorial : K))

def oldIndex {m : ℕ} (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  ⟨i.val, by have := i.isLt; omega⟩

def extraLeft (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩

def extraRight (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩

/-- The original skew Cauchy matrix on a tuple of inputs. -/
noncomputable def original {K : Type u} [Field K] {n : ℕ} (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else (x i - x j)⁻¹

/-- The midpoint matrix with the two squared terms. -/
noncomputable def midpoint {K : Type u} [Field K] {n : ℕ} (x : Fin n → K)
    (a b : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else
    ((x i - a) ^ 2 * (x j - b) ^ 2 + (x i - b) ^ 2 * (x j - a) ^ 2) /
      (2 * (x i - x j))

/-- The scaled original matrix on the old inputs. -/
noncomputable def scaled {K : Type u} [Field K] {n : ℕ} (x : Fin n → K)
    (a b : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then 0 else
    ((x i - a) * (x i - b) * (x j - a) * (x j - b)) / (x i - x j)

noncomputable def vandermondeProduct {K : Type u} [Field K] {n : ℕ}
    (x : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)

theorem main : ∀ (K : Type u) [Field K] [CharZero K] (m : ℕ), 0 < m →
    ∀ (z : Fin (2 * (m + 1)) → K), Function.Injective z →
      let x : Fin (2 * m) → K := fun i => z (oldIndex i)
      let a := z (extraLeft m)
      let b := z (extraRight m)
      pfaffian (m + 1) (original z) * vandermondeProduct z =
        (2 * pfaffian m (midpoint x a b) - pfaffian m (scaled x a b)) *
          vandermondeProduct x := by
  sorry

end OMA.S_mo_467010

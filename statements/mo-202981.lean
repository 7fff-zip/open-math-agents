import Mathlib

/-!
# Is the exterior power of a primitive matrix still primitive?

Source: https://mathoverflow.net/questions/202981

The question (title): is the exterior power of a primitive matrix still primitive? Following the
question, a square matrix M is primitive when M^k has all entries positive for some k >= 0.
The k-th exterior power of an n x n matrix M, in the standard basis e_I of the k-th exterior power
indexed by k-element subsets I of {0, ..., n-1} (listed in increasing order), is the k-th compound
matrix: its (I, J) entry is the k x k minor of M with rows I and columns J.

We state the affirmative answer: for all n, k with 1 <= k <= n, every primitive real n x n matrix has
a primitive k-th exterior power.
-/

namespace OMA.S_mo_202981

/-- M is primitive: some power of M has all entries positive. -/
def IsPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  ∃ k : ℕ, ∀ i j, 0 < (M ^ k) i j

/-- The k-th exterior power (k-th compound matrix) of M: the (I, J) entry is the minor of M with
rows I and columns J, both listed in increasing order. -/
noncomputable def extPow {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {s : Finset (Fin n) // s.card = k} {s : Finset (Fin n) // s.card = k} ℝ :=
  fun I J => (M.submatrix (fun a => I.1.orderEmbOfFin I.2 a) (fun b => J.1.orderEmbOfFin J.2 b)).det

theorem main : ∀ (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), 1 ≤ k → k ≤ n →
    IsPrimitive M → IsPrimitive (extPow k M) := by
  sorry

end OMA.S_mo_202981

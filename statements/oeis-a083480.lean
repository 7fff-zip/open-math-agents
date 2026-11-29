import Mathlib

/-!
# A083480: Compress the triangular array A049597 by suppressing zero entries and reversing the order of each row.

Source: https://oeis.org/A083480

Formalizes the conjecture recorded in the COMMENTS section of OEIS A083480 (Franklin T.
Adams-Watters, May 27 2008):
Regarding the first element of the sequence as T(1,0), it appears that this is the number of
partitions of n with k elements not in the first hook; i.e., with
n - (max part size) - (number of parts) + 1 = k.

The same comment adds: If this is correct, we have T(n,0) = n and for k > 0, T(n,k) = ... ;
it also implies the correctness of the conjecture about the row lengths. Those are stated
there as consequences of the conjecture; the conjecture itself is the partition count above.

Formalization notes.
* A049597 (Alford Arnold): triangular array T(n,k), 0 <= k <= n, in which the k-th column gives
  the coefficients of the sum of the Gaussian polynomials [k,m] for m = 0..k. Column k starts
  on the diagonal (the example in that entry: for k = 4 the five polynomials sum to
  5 + 3q + 4q^2 + 3q^3 + q^4, giving column 4, read from row 4 down), so
  A049597 T(n,k) = coefficient of q^(n-k) in Sum_{m=0..k} [k,m]. Its rows are
  1; 0 2; 0 0 3; 0 0 1 4; 0 0 0 2 5; ... as in its data.
* The Gaussian polynomials `gauss k m` = [k,m] are defined by the q-Pascal rule
  [k,0] = 1, [0,m+1] = 0, [k+1,m+1] = [k,m] + q^(m+1) [k,m+1], as polynomials with natural
  coefficients.
* A083480: row n >= 1 (the first element of the sequence being T(1,0), as the conjecture says)
  is row n-1 of A049597, reversed, with its zero entries removed; its rows are
  1; 2; 3; 4 1; 5 2; 6 3 2; ... as in the data. T(n,k) is the k-th entry (k >= 0) of that
  list, and 0 when k is at least the row length (no entry).
* The partition count uses Mathlib's `Nat.Partition n`; the max part size is the supremum of
  the multiset of parts and the number of parts is its cardinality. The quantity
  n - (max part size) - (number of parts) + 1 is computed in the integers (no truncation).
* The conjecture is stated for every n >= 1 and every k >= 0. For k beyond the end of row n both
  sides are 0, which is the row-length part of the claim (as the comment notes, the partition
  description determines the row lengths).
-/

namespace OMA.S_oeis_a083480

open Polynomial

/-- The Gaussian polynomial [k,m], by the q-Pascal rule. -/
noncomputable def gauss : ℕ → ℕ → ℕ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m + 1 => gauss k m + X ^ (m + 1) * gauss k (m + 1)

/-- A049597 T(n,k): the coefficient of q^(n-k) in Sum_{m=0..k} [k,m] (for 0 <= k <= n). -/
noncomputable def A049597 (n k : ℕ) : ℕ :=
  (∑ m ∈ Finset.range (k + 1), gauss k m).coeff (n - k)

/-- Row n of A049597: T(n,0), ..., T(n,n). -/
noncomputable def A049597row (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map (A049597 n)

/-- Row n >= 1 of A083480: row n-1 of A049597 reversed, with zero entries suppressed. -/
noncomputable def row (n : ℕ) : List ℕ :=
  (A049597row (n - 1)).reverse.filter (fun x => x ≠ 0)

/-- A083480 T(n,k): the k-th entry of row n (k >= 0), 0 if there is no such entry. -/
noncomputable def T (n k : ℕ) : ℕ :=
  (row n).getD k 0

/-- Conjecture: for n >= 1, T(n,k) is the number of partitions of n with
n - (max part size) - (number of parts) + 1 = k. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    T n k = (Finset.univ.filter (fun p : Nat.Partition n =>
      (n : ℤ) - (p.parts.sup : ℕ) - (Multiset.card p.parts : ℤ) + 1 = k)).card := by
  sorry

end OMA.S_oeis_a083480

import Mathlib

/-!
# Cycles of length 2^n - 2 in the De Bruijn graph

Source: https://mathoverflow.net/questions/227666 (Timothy Chow, 4 January 2016).

The question quotes the following theorem from Fredricksen's survey (SIAM Review 24 (1982),
Section 2c, attributed to Kibler) and asks for a proof:

Theorem. The number of cycles of length `2^n - 2` in the De Bruijn graph of order `n` is
`(1/3) * 2^(2^n - 2n) * (2^(n-1) + (-1)^n)`.

Formalization:
* The De Bruijn graph of order `n` (binary alphabet) has the `2^n` binary words of length `n`
  as vertices, encoded as `Fin (2^n)` by reading the word in binary, with an edge from
  `a_1 ... a_n` to `a_2 ... a_n b` for each bit `b`; on codes this is `v = (2u + b) mod 2^n`.
  With this convention the number of cycles of length `2^n` is the number of De Bruijn
  sequences, as the question says.
* A cycle of length `L` is a closed walk `c 0 -> c 1 -> ... -> c (L-1) -> c 0` through `L`
  distinct vertices, counted up to cyclic rotation, i.e. a cycle is identified with its set of
  edges. `numCycles n L` is the number of such edge sets.
* The theorem is stated for every `n >= 2` (for `n = 1` the length `2^n - 2` is `0`).
-/

namespace OMA.S_mo_227666

/-- The edge relation of the binary De Bruijn graph of order `n` on word codes. -/
def Adj (n : ℕ) (u v : Fin (2 ^ n)) : Prop :=
  v.val = (2 * u.val) % 2 ^ n ∨ v.val = (2 * u.val + 1) % 2 ^ n

/-- `c` lists the vertices of a cycle of length `L`: distinct vertices, consecutive ones
(cyclically) joined by edges. -/
def IsCycleWalk (n L : ℕ) (c : Fin L → Fin (2 ^ n)) : Prop :=
  Function.Injective c ∧ ∀ i : Fin L, Adj n (c i) (c (finRotate L i))

instance (n : ℕ) : DecidableRel (Adj n) := fun u v => by unfold Adj; infer_instance

instance (n L : ℕ) : DecidablePred (IsCycleWalk n L) := fun c => by
  unfold IsCycleWalk; infer_instance

/-- The set of edges traversed by the closed walk `c`. -/
def edgeSet {n L : ℕ} (c : Fin L → Fin (2 ^ n)) : Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Finset.univ.image fun i => (c i, c (finRotate L i))

/-- The number of cycles of length `L` in the De Bruijn graph of order `n`
(cycles counted up to rotation, i.e. as edge sets). -/
def numCycles (n L : ℕ) : ℕ :=
  ((Finset.univ.filter (IsCycleWalk n L)).image edgeSet).card

/-- The theorem quoted in the question (Kibler, in Fredricksen's survey). -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (numCycles n (2 ^ n - 2) : ℚ) = (1 / 3) * 2 ^ (2 ^ n - 2 * n) * (2 ^ (n - 1) + (-1) ^ n) := by
  sorry

end OMA.S_mo_227666

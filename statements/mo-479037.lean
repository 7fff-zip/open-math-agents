import Mathlib

/-!
# mo-479037: an in-place algorithm for the diagonal of a Schroeder-type table
Source: https://mathoverflow.net/questions/479037 (Sep 17 2024)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question lets T_q(n, k) be an integer table such that

  T_q(n, k) = 1                                            if n = 0 or k = 0,
  T_q(n, k) = q T_q(n-1, n-1) + T_q(n, n-1)                if n = k > 0,
  T_q(n, k) = T_q(n, k-1) + T_q(n-1, k) + T_q(n-1, k-1)    otherwise,

and considers this algorithm: start with a vector nu of fixed length 2m with all entries 1 and a
vector t of fixed length m with entries t_i = [i = 1] (Iverson bracket); for i from 1 to m-1 and
for j from i+1 to 2m-i apply

  nu_j := (1/q) nu_(j + ((j-i) mod 2)) + nu_(j-1),

and, after ending each cycle for j, t_(i+1) := q^i nu_(i+1). It conjectures that after the whole
transform

  t_n = T_q(n-1, n-1).

Reading of the source:
* The parameter q. The question calls T_q an integer table, so q is an integer and `T q n k` is
  an integer. The algorithm divides by q, so q is assumed to be nonzero, and the entries of nu
  and t are rational numbers (the PARI program of the question computes 1/q exactly). In `main`
  the integer T_q(n-1, n-1) is compared with the rational number t_n.
* The table. `T` has the three cases of the question in the same order: `T q 0 k = 1`,
  `T q (n + 1) 0 = 1`, and at `(n + 1, k + 1)` the second case applies exactly when
  n + 1 = k + 1. As in the question the table is defined for all n, k >= 0, also for k > n.
* Positions are numbered from 1, as in the source, and the vectors are modelled as sequences on
  all natural numbers. Position 0 and the positions beyond 2m do not belong to nu: no pass
  changes them, and in the passes 1 <= i <= m-1 no update reads them (pass i only reads
  positions between i and 2m-i).
* The in-place cycle for j. `pass q m i nu` is the vector after the cycle for j of pass i has
  been applied to the vector nu. Since j runs upwards, at the moment nu_j is recomputed the
  entry at position j-1 has already been recomputed in this pass (for j = i+1 it is the entry at
  position i, which pass i does not change), while the entries at positions j and j+1 still
  hold their values from before the pass. So the new entry at j is 1/q times the old entry at
  j + ((j-i) mod 2) plus the new entry at j-1, a recursion on j. The index is read as in the
  PARI program of the question, `v1[j+(j-i)%2]`, that is j + ((j-i) mod 2). The upper end 2m-i
  of the window depends on m, so m is a parameter of `pass`. In every pass that the algorithm
  runs i <= m-1, and inside the window j >= i+1, so the natural number subtractions `2 * m - i`
  and `j + 1 - i` are exact.
* `run q m i` is nu after the passes 1, ..., i, and `tvec q m i` is t after the passes
  1, ..., i: before the first pass t_n = [n = 1], and pass i+1 ends by writing
  q^(i+1) nu_(i+2) into t_(i+2), where nu is the vector after that pass. The words
  after the whole transform mean after the passes 1, ..., m-1, that is `tvec q m (m - 1)`.
* Ranges. m is the length parameter of the question (for m = 1 no pass is run and t = (1)), and
  n runs over all positions 1 <= n <= m of t. For m = 0 there is no such n.
* The question also asks whether a similar integer table R_q exists when nu has length 3m, j runs
  from i+1 to 3m-2i and the index is taken mod 3. That part asks for an object and states no
  claim; it is left out.
-/

namespace OMA.S_mo_479037

/-- The table `T_q(n, k)` of the question: `1` if `n = 0` or `k = 0`;
`q T_q(n-1, n-1) + T_q(n, n-1)` if `n = k > 0`;
`T_q(n, k-1) + T_q(n-1, k) + T_q(n-1, k-1)` otherwise. -/
def T (q : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
    if n = k then q * T q n n + T q (n + 1) k
    else T q (n + 1) k + T q n (k + 1) + T q n k

/-- The vector after pass `i` of the algorithm has been applied to the vector `nu` of length
`2 m`: for `j` from `i + 1` to `2 m - i`, in increasing order,
`nu_j := (1/q) nu_(j + ((j - i) mod 2)) + nu_(j-1)`. When position `j` is recomputed, position
`j - 1` already holds its value after the pass (`pass q m i nu (j - 1)`), and positions `j` and
`j + 1` still hold their values from before the pass (`nu`). Positions outside the window are
left unchanged. -/
def pass (q : ℤ) (m i : ℕ) (nu : ℕ → ℚ) : ℕ → ℚ
  | 0 => nu 0
  | j + 1 =>
    if i + 1 ≤ j + 1 ∧ j + 1 ≤ 2 * m - i then
      1 / (q : ℚ) * nu (j + 1 + (j + 1 - i) % 2) + pass q m i nu j
    else nu (j + 1)

/-- The vector `nu` (of length `2 m`) after the passes `1, ..., i`, starting from the vector of
ones. -/
def run (q : ℤ) (m : ℕ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | i + 1 => pass q m (i + 1) (run q m i)

/-- The vector `t` after the passes `1, ..., i`: at the start `t_n = [n = 1]`, and pass `i + 1`
ends with `t_(i+2) := q^(i+1) nu_(i+2)`, where `nu` is the vector after that pass. -/
def tvec (q : ℤ) (m : ℕ) : ℕ → ℕ → ℚ
  | 0, n => if n = 1 then 1 else 0
  | i + 1, n => if n = i + 2 then (q : ℚ) ^ (i + 1) * run q m (i + 1) (i + 2) else tvec q m i n

theorem main :
    ∀ q : ℤ, q ≠ 0 → ∀ m n : ℕ, 1 ≤ n → n ≤ m →
      tvec q m (m - 1) n = (T q (n - 1) (n - 1) : ℚ) := by
  sorry

end OMA.S_mo_479037

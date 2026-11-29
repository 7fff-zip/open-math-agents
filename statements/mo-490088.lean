import Mathlib

/-!
# mo-490088: an in-place algorithm for OEIS A103239
Source: https://mathoverflow.net/questions/490088 (Mar 26 2025)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question lets a(n) be OEIS A103239, defined by

  1 = Sum_{n>=0} a(n) x^n / (1-x)^n Product_{j=0..n} (1 - (j+2) x),

and considers this algorithm: start with a vector nu of fixed length m with all entries 1; for
i from 1 to m-1 set A := 0 and then, for j from i+1 to m in this order, apply

  A := A + i nu_(j-1),   nu_j := nu_j + A.

It conjectures that after the whole transform nu_n = a(n-1).

Reading of the source:
* Positions are numbered from 1, as in the source. `acc i nu j` is the value of A in pass i
  right after position j has been processed, and 0 at the positions j <= i, which pass i does
  not touch. The update A := A + i nu_(j-1) reads the entry at position j-1 as it stands at that
  moment, that is `nu (j-1) + acc i nu (j-1)`. `pass i nu` is the vector after pass i, and
  `run i` is the vector after the passes 1, ..., i, starting from the vector of ones.
* An entry never depends on later entries, so `run` computes the entries at all positions at
  once: for a vector of length m the final entries are `run (m - 1) n` for 1 <= n <= m.
* The defining identity of a(n) is an identity of formal power series. Its n-th term is
  divisible by x^n, so the coefficient of x^N only involves the terms with n <= N; `IsA103239`
  states the identity coefficient by coefficient in this way.
* `main` says that every rational sequence satisfying the defining identity agrees with the
  output of the algorithm, and (so that this is not vacuous) that the output of the algorithm
  satisfies the defining identity.
-/

namespace OMA.S_mo_490088

/-- The accumulator `A` of pass `i` after position `j` has been processed. -/
def acc (i : ℕ) (nu : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if j + 1 ≤ i then 0 else acc i nu j + i * (nu j + acc i nu j)

/-- The vector after pass `i`. -/
def pass (i : ℕ) (nu : ℕ → ℕ) : ℕ → ℕ := fun j => nu j + acc i nu j

/-- The vector after the passes `1, ..., i`, starting from the vector of ones. -/
def run : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | i + 1 => pass (i + 1) (run i)

/-- The `n`-th term of the defining identity without its coefficient:
`x^n / (1-x)^n * Product_{j=0..n} (1 - (j+2) x)`. -/
noncomputable def term (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ n * ((1 - PowerSeries.X)⁻¹) ^ n *
    ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C ((j : ℚ) + 2) * PowerSeries.X)

/-- `a` satisfies `1 = Sum_{n>=0} a(n) x^n / (1-x)^n Product_{j=0..n} (1 - (j+2) x)`. -/
def IsA103239 (a : ℕ → ℚ) : Prop :=
  ∀ N : ℕ, PowerSeries.coeff N (∑ n ∈ Finset.range (N + 1), PowerSeries.C (a n) * term n) =
    if N = 0 then 1 else 0

theorem main :
    (∀ a : ℕ → ℚ, IsA103239 a →
      ∀ m n : ℕ, 1 ≤ n → n ≤ m → (run (m - 1) n : ℚ) = a (n - 1)) ∧
    IsA103239 (fun n => (run n (n + 1) : ℚ)) := by
  sorry

end OMA.S_mo_490088

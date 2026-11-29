import Mathlib

/-!
# OEIS A338577: primes p with (q - p)(r - p) > p, q and r the next two primes

Source: https://oeis.org/A338577
Credit: Sudharsan Rajendiran

A338577 lists the primes `p` such that `A013632(p) * A105161(p) > p`, i.e. `(q - p)(r - p) > p` where
`q` and `r` are the next two primes after `p` (terms 2, 3, 5, 7, 11, 13, 19, 23, 31, 47, 83, 89,
113, 199, 1327). Chai Wah Wu remarked (Nov 03 2020) that the sequence is finite if Cramér's
conjecture is true. We state this implication, with Cramér's conjecture in the form
`prime(n+1) - prime(n) = O((log prime(n))^2)`.

Conventions: `P k = Nat.nth Nat.Prime k` is the `k`-th prime counted from `P 0 = 2`, so the primes
after `P k` are `P (k+1)` and `P (k+2)`. Finiteness of the sequence is stated as finiteness of the set
of indices `k` with `P k` in the sequence (equivalent, since `P` is injective). The hypothesis is
`Asymptotics.IsBigO` along `Filter.atTop`, in `ℝ`.
-/

namespace OMA.S_oeis_a338577

/-- The `k`-th prime, `P 0 = 2`. -/
noncomputable def P (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- Cramér's conjecture: `P (n+1) - P n = O((log P n)^2)`. -/
def CramerConjecture : Prop :=
  Asymptotics.IsBigO Filter.atTop (fun n : ℕ => ((P (n + 1) : ℝ) - P n))
    (fun n : ℕ => Real.log (P n) ^ 2)

/-- `P k` belongs to A338577: `(P (k+1) - P k) * (P (k+2) - P k) > P k`. -/
def InSeq (k : ℕ) : Prop := P k < (P (k + 1) - P k) * (P (k + 2) - P k)

theorem main : CramerConjecture → Set.Finite {k : ℕ | InSeq k} := by
  sorry

end OMA.S_oeis_a338577

import Mathlib

/-!
# OEIS A358978: Numbers coprime to the number of terms in their Zeckendorf representation

Source: https://oeis.org/A358978
Credit: Sudharsan Rajendiran

A358978 lists the positive integers `k` with `gcd(k, A007895(k)) = 1`, where A007895(k) is the number
of terms in the Zeckendorf representation of `k`. Amiram Eldar conjectured (Dec 2022) that the
asymptotic density of this sequence exists and equals `6 / π^2`. We state this as the limit of
`#{1 ≤ k ≤ N : k in the sequence} / N`.

Conventions: the number of terms of the Zeckendorf representation of `k` is the length of
Mathlib's `Nat.zeckendorf k` (the list of indices of the Fibonacci numbers used). `k = 0` is never
counted, since `gcd(0, 0) = 0`.
-/

namespace OMA.S_oeis_a358978

/-- `k` is a term of A358978: `k` is coprime to the number of terms of its Zeckendorf representation. -/
def IsTerm (k : ℕ) : Prop := Nat.Coprime k (Nat.zeckendorf k).length

/-- The number of terms of A358978 not exceeding `N`. -/
def count (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun k => Nat.Coprime k (Nat.zeckendorf k).length)).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / N) Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a358978

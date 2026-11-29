import FormalConjectures.ErdosProblems.«377»

-- Reduction Erdos377.erdos_377.R1 of Erdős Problem 377
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Primorial Reduction of Erdős Problem 377

Reduces Erdős Problem 377 (`∃ C > (0 : ℝ), ∀ n : ℕ, sumInvPrimesNotDvdCentralBinom n ≤ C`) into
two exact, lossless components:
1. `H1`: **Filter-Simplification & Cleared-Denominator Primorial Bridge** — simplifies the
   conditional sum `∑ p ∈ Icc 1 n with p.Prime, if p ∣ n.centralBinom then 0 else 1 / p` to the
   filtered prime set `S n = (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)`,
   proves positivity of `P n = ∏ p ∈ S n, p` and `p ∣ P n` for every `p ∈ S n`, and divides the
   pure-`ℕ` inequality `∑ p ∈ S n, (P n / p) ≤ K * P n` by `P n` to obtain a uniform positive real
   bound `C = max K 1`.
2. `H2`: **Pure-`ℕ` Cleared-Denominator Non-Dividing Prime-Sum Core** — eliminates `ℝ`, division,
   conditional `if-then-else`, and `sumInvPrimesNotDvdCentralBinom` completely: there exists
   `K : ℕ` such that for every `n : ℕ`, with `S = (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)`
   and `P = ∏ p ∈ S, p`, we have `∑ p ∈ S, (P / p) ≤ K * P`.
-/

namespace OMA.R_Erdos377_erdos_377_R1

/-- Filter-simplification and cleared-denominator primorial bridge: a uniform pure-`ℕ` cleared-denominator
bound on primes `p ≤ n` not dividing `n.centralBinom` implies `Erdos377.erdos_377`. -/
def H1 : Prop :=
  (∃ K : ℕ, ∀ n : ℕ,
    let S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
    let P := ∏ p ∈ S, p
    ∑ p ∈ S, (P / p) ≤ K * P) →
  ∃ C > (0 : ℝ), ∀ n : ℕ, Erdos377.sumInvPrimesNotDvdCentralBinom n ≤ C

/-- Pure-`ℕ` cleared-denominator non-dividing prime-sum core: there exists `K : ℕ` such that for
every `n : ℕ`, letting `S = {p ∈ [2, n] | p.Prime ∧ ¬ p ∣ n.centralBinom}` and `P = ∏ p ∈ S, p`,
we have `∑ p ∈ S, (P / p) ≤ K * P`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    let S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
    let P := ∏ p ∈ S, p
    ∑ p ∈ S, (P / p) ≤ K * P

theorem main : H1 → H2 → type_of% @Erdos377.erdos_377 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos377_erdos_377_R1

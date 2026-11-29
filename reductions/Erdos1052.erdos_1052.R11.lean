import FormalConjectures.ErdosProblems.«1052»

/-!
# Erdős 1052: Modular & 2-adic structure of unitary perfect numbers coprime to 5 (`R11`)

Every known unitary perfect number greater than `6` (`60`, `90`, `87360`, and Wall's 24-digit
example) is divisible by `5`. For any unitary perfect number `n` with `5 ∤ n`:
* If `padicValNat 2 n ≤ 3`, then by Subbarao–Warren (1966) `n ∈ {6, 60, 90}`, forcing `n = 6`.
* Otherwise `4 ≤ padicValNat 2 n`, and since `1 + 2 ^ a ∣ 2 * n` and `1 + p ^ e ∣ 2 * n` for
  every odd prime power `p ^ e ∥ n`, we must have `padicValNat 2 n % 4 ≠ 2` (as `5 ∣ 2^(4k+2)+1`)
  and `p ^ e % 5 ≠ 4` for every odd prime factor `p` of `n`.

We split `Erdos1052.erdos_1052` into:
1. `H1`: Complete modular and 2-adic characterization of unitary perfect numbers coprime to `5`.
2. `H2` (core): Only finitely many unitary perfect numbers are either divisible by `5` or satisfy
   the rigid `5`-free congruence conditions with `4 ≤ padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R11

/-- Every unitary perfect number not divisible by `5` is either `6` or has `4 ≤ padicValNat 2 n`,
`padicValNat 2 n % 4 ≠ 2`, and every odd prime power `≢ 4 (mod 5)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 5 ∣ n →
    n = 6 ∨ (4 ≤ padicValNat 2 n ∧ padicValNat 2 n % 4 ≠ 2 ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4)

/-- Core: finitely many unitary perfect numbers are either divisible by `5` or lie in the
restricted `5`-free family with `4 ≤ padicValNat 2 n`. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    (5 ∣ n ∨ (4 ≤ padicValNat 2 n ∧ padicValNat 2 n % 4 ≠ 2 ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4))}.Finite

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2
  refine ((Set.finite_singleton 6).union h2).subset ?_
  intro n hn
  by_cases h5 : 5 ∣ n
  · exact Or.inr ⟨hn, Or.inl h5⟩
  · rcases h1 n hn h5 with rfl | hstruct
    · exact Or.inl rfl
    · exact Or.inr ⟨hn, Or.inr hstruct⟩

end OMA.R_Erdos1052_erdos_1052_R11

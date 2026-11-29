import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @ChristFollower873461

/-!
# The exponent of two is at least fourteen

The step is a bound for unitary perfect numbers `n` whose odd part is not squarefree, with at
least four simple odd primes and `12 ≤ v₂(n)`.

* `H1` (the next rung of the classification by the exponent of two): a unitary perfect number
  with `v₂(n) ≤ 13` is `6`, `60`, `90` or `87360`. The cases `v₂(n) = 12` and `v₂(n) = 13` are
  new compared with the previous rung (`v₂(n) ≤ 11`).
* `H2` (the open core): the same bound when `2 ^ 14` divides `n`.

None of `6`, `60`, `90`, `87360` is divisible by `2 ^ 12`, so `H1` moves the step from
`12 ≤ v₂(n)` to `14 ≤ v₂(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-- Classification by the exponent of two: a unitary perfect number with `v₂(n) ≤ 13` is one of
the four smallest unitary perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ 13 →
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360

/-- The bound of the step once `2 ^ 14` divides `n`. -/
def H2 : Prop :=
  ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p + 1)
    let A := T.filter (fun p => ∃ q ∈ R, q ∣ p + 1)
    let w := fun p : ℕ => ∏ q ∈ R, q ^ (p + 1).factorization q
    4 ≤ S.card → R.Nonempty → 14 ≤ n.factorization 2 →
      (A.filter (fun p => M * w p < p + 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro h1 ⟨M, L, h2⟩
  refine ⟨M, L, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha
  by_cases h14 : 14 ≤ n.factorization 2
  · exact h2 n hn hS hR h14
  · exfalso
    have h4096 : 2 ^ 12 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr ha
    rcases h1 n hn (by omega) with rfl | rfl | rfl | rfl <;> norm_num at h4096

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R2

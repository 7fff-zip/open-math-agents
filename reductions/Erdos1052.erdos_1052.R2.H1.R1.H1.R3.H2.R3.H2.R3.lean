import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`.
- `H2`: Three-adic valuation lower bound over any finite set `P` of bases.
- `H3`: Evenness `1 ≤ n.factorization 2` and seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H2_R3

/-- Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`. -/
def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Three-adic valuation lower bound over any finite set `P` of bases. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Evenness `1 ≤ n.factorization 2` and seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
  (
    by
      classical
      exact
        ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
          let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
          let a := n.factorization 2
          let z := 2^a+1
          let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
          let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
          let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
          4 ≤ S.card → 0 < a →
          (∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n) →
          (∀ p ∈ U.filter (fun p => ¬ L p), ∃ r ∈ n.primeFactors.erase 2,
            r ≠ p ∧ 2 ≤ n.factorization r ∧ p ∣ 1+r^n.factorization r ∧
            ¬ p ∣ 1+r ∧ 1 < Nat.gcd (n.factorization r) (p-1)) →
          (∏ p ∈ U.filter (fun p => ¬ L p), p) ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H2_R3

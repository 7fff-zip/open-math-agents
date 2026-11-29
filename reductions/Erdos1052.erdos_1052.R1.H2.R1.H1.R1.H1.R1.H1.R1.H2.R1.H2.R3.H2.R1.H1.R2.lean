import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1`

H1 is the target with one substantive extra premise, `12 ≤ padicValNat 2 n`: the
high-2-adic case of the step. Deleting that premise recovers the target verbatim.
H2 is the proved complementary bridge: when `padicValNat 2 n % 8 = 4` and the valuation
is below 12, it is exactly 4, so the bound 4 works. This is the low-2-adic branch that
the imported parent's own main theorem isolates before applying its kernel argument.
The main theorem takes the maximum of the two bounds; both hypotheses are load-bearing.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2

/-- The hard part: the valuation bound when a = padicValNat 2 n is at least 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    12 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

/-- Proved bridge: the low-2-adic complement has valuation exactly 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ¬ 12 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

lemma low_valuation_bound : H2 := by
  refine ⟨4, ?_⟩
  intro n hn hs h3 hmod h5 h7 h13 hsmall
  have hval : padicValNat 2 n = 4 := by omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hs h3 hmod h5 h7 h13
  by_cases hbig : 12 ≤ padicValNat 2 n
  · exact (h1 n hn hs h3 hmod h5 h7 h13 hbig).trans (Nat.le_max_left _ _)
  · exact (h2 n hn hs h3 hmod h5 h7 h13 hbig).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2

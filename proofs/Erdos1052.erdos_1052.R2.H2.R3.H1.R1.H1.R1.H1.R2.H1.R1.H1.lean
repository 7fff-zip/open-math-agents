import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1

/-! The Fermat number at level `27 + c` bounds every divisor at levels up to `27`.
Using this symbolic bound avoids numerical evaluation during kernel checking. -/

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1
-- Credit: @asieke
-- H1 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → 1 ≤ a.factorization 2 → a.factorization 2 ≤ 27 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →       (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧         ∃ m : ℕ, q = 2^29*m+1 ∧ max 29 (max c M) < m ∧           (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧           ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m)).card ≤ K

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  classical
  intro c _ _
  let M : ℕ := 2 ^ (2 ^ (27 + c) : ℕ) + 1
  refine ⟨M, 0, ?_⟩
  intro a S b u _ _ ht _ _ _ _
  apply Nat.le_of_eq
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro q _ ⟨hdvd, m, hq, hlarge, _, _⟩
  have hlevel : 2 ^ a.factorization 2 ≤ (2 : ℕ) ^ (27 + c) :=
    Nat.pow_le_pow_right (by decide) (ht.trans (Nat.le_add_right _ _))
  have hbound : q ≤ M :=
    (Nat.le_of_dvd (Nat.succ_pos _) hdvd).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hlevel) 1)
  have hMm : M < m :=
    lt_of_le_of_lt ((le_max_right c M).trans (le_max_right 29 _)) hlarge
  have hmq : m ≤ q := by
    rw [hq]
    exact (Nat.le_mul_of_pos_left m (by positivity)).trans (Nat.le_succ _)
  exact (Nat.not_lt_of_ge (hmq.trans hbound)) hMm


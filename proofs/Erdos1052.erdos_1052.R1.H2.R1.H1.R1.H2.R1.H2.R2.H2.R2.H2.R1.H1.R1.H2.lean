import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

-- Full proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R2.H2.R1.H1.R1.H2
-- Choosing B = max 5 q and V = 0: any prime factor p > max 5 q of n with p % 24 = 23
-- satisfies p ≠ 2, p ≠ 5, and 3 ∣ p + 1. Since q ∣ n also lies in P with 3 ∣ q + 1,
-- unique odd-prime supply at 3 (from facts.3 on the kernel balance) forces p = q,
-- contradicting max 5 q < p.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54)

private theorem not_mem_five {x : ℕ} (hx : x ≠ 5) : x ∉ ({5} : Finset ℕ) := by
  simpa using hx

private theorem unique_three_contra {q n p : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeat : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 5)
    (he : n.factorization 5 = 4) (hqn : q ∣ n)
    (hpf : p ∈ n.primeFactors) (hBp : max 5 q < p) (hp24 : p % 24 = 23) : False := by
  obtain ⟨hP, _, E⟩ := setup hn hrepeat
  rw [he] at E
  obtain ⟨_, _, s3, _⟩ := facts hP hK54 E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have h5lt : 5 < p := lt_of_le_of_lt (le_max_left 5 q) hBp
  have hqlt : q < p := lt_of_le_of_lt (le_max_right 5 q) hBp
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have hp3 : 3 ∣ p + 1 := by omega
  have hqP : q ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩, not_mem_five hq5⟩
  have hpP : p ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hp2, hpf⟩, not_mem_five hp5⟩
  have hpq : p = q := s3 3 Nat.prime_three (by decide) (not_mem_five (by decide)) p hpP q hqP hp3 hq3
  omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro q hq hq2 hq5 hq3 _ _ _ _ _ _
  refine ⟨max 5 q, 0, le_max_left 5 q, ?_⟩
  rintro n ⟨hn, hrepeat, he, _, _, _, hqn⟩ _ p hpf hBp hp24
  exact (unique_three_contra hq hq2 hq5 hq3 hn hrepeat he hqn hpf hBp hp24).elim

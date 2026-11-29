import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2.R2.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p X hp
  haveI := Fact.mk hp
  have hcb : (Nat.centralBinom X).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * X) + 1)).filter fun i => p ^ i ≤ X % p ^ i + X % p ^ i).card := by
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
      padicValNat_choose (by omega : X ≤ 2 * X) (Nat.lt_add_one (Nat.log p (2 * X))),
      show 2 * X - X = X by omega]
  have hterm : ∀ j : ℕ, (2 * X) / p ^ j - 2 * (X / p ^ j) =
      if p ^ j ≤ 2 * (X % p ^ j) then 1 else 0 := by
    intro j
    have hq : 0 < p ^ j := pow_pos hp.pos j
    have hmod : X % p ^ j < p ^ j := Nat.mod_lt _ hq
    have h1 : (2 * X) / p ^ j = 2 * (X / p ^ j) + (2 * (X % p ^ j)) / p ^ j := by
      have e : 2 * X = 2 * (X % p ^ j) + p ^ j * (2 * (X / p ^ j)) := by
        have := Nat.mod_add_div X (p ^ j)
        calc 2 * X = 2 * (X % p ^ j + p ^ j * (X / p ^ j)) := by rw [this]
          _ = 2 * (X % p ^ j) + p ^ j * (2 * (X / p ^ j)) := by ring
      rw [e, Nat.add_mul_div_left _ _ hq]
      ring
    rw [h1]
    split_ifs with hc
    · have : (2 * (X % p ^ j)) / p ^ j = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    · push_neg at hc
      have : (2 * (X % p ^ j)) / p ^ j = 0 := Nat.div_eq_of_lt hc
      omega
  show _ ≤ _
  have hsum : ∑ j ∈ Finset.Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Finset.Ico 1 (2 * X + 1)).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    simp only [hterm]
    rw [Finset.card_filter]
  rw [hcb, hsum]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  have hjp : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have hm := Nat.mod_le X (p ^ j)
  exact ⟨⟨hj.1.1, by omega⟩, by omega⟩

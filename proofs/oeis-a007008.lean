import OMAStatements.S_oeis_a007008

open OMA.S_oeis_a007008

theorem a007008_choose_mid (k : ℕ) : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
  have h1 : Nat.choose (2 * k + 2) (k + 1) = Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ]
  have h2 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at this
    exact this
  rw [h1, h2]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a007008.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [a, a000346]
  have e1 : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
  have e2 : (2 * k + 2) / 2 = k + 1 := by omega
  have e3 : k + 1 - 1 = k := by omega
  have e4 : 2 ^ (2 * (k + 1) + 1) / 4 = 2 ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
    norm_num
  rw [e1, e2, e3, e4, a007008_choose_mid]
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

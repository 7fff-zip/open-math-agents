import OMAStatements.S_oeis_a237275
import Mathlib.Tactic

open OMA.S_oeis_a237275

private lemma witness (n : ℕ) : ∃ w : ℕ, 0 < w ∧ w ≤ 4 * 2 ^ n ∧
    w % 10 = 2 ∧ 2 ^ n ∣ w := by
  cases n with
  | zero => exact ⟨2, by decide, by decide, by decide, by decide⟩
  | succ n =>
    let v := 2 ^ (n + 1)
    have h2 : 2 ∣ v := dvd_pow_self 2 (Nat.succ_ne_zero _)
    have h5 : ¬ 5 ∣ v := fun h => (by decide : ¬ 5 ∣ 2)
      ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h)
    have residues : v % 10 = 2 ∨ v % 10 = 4 ∨ v % 10 = 6 ∨ v % 10 = 8 := by omega
    obtain ⟨t, ht, ht4, hmod⟩ : ∃ t : ℕ, 0 < t ∧ t ≤ 4 ∧ t * (v % 10) % 10 = 2 := by
      rcases residues with h | h | h | h <;> rw [h]
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨4, by decide, by decide, by decide⟩
    refine ⟨t * v, Nat.mul_pos ht (by positivity), Nat.mul_le_mul_right v ht4, ?_, dvd_mul_left _ _⟩
    simpa only [Nat.mul_mod_mod] using hmod

private lemma gap (n : ℕ) (hn : 4 ≤ n) : 4 * 2 ^ n < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k _ ih => simp only [pow_succ]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a237275.main := by
  intro n
  let S : Set ℕ := {k | 0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k}
  obtain ⟨w, hw, hw4, hwmod, hwd⟩ := witness n
  have hwS : w ∈ S := ⟨hw, by omega, by rwa [hwmod]⟩
  obtain ⟨ha, hd, hdiv⟩ : a n ∈ S := Nat.sInf_mem ⟨w, hwS⟩
  have hpow := Nat.le_of_dvd ha hdiv
  by_cases hn : 4 ≤ n
  · have hmin : a n ≤ w := Nat.sInf_le hwS
    by_contra hne
    have hlarge := Nat.pow_le_pow_left (show 3 ≤ a n % 10 by omega) n
    have hgap := gap n hn
    omega
  · by_contra hne
    have db : 3 ≤ a n % 10 := by omega
    have dm : a n % 10 < 10 := Nat.mod_lt _ (by decide)
    interval_cases n
    · have hmin : a 0 ≤ 2 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      omega
    · have hmin : a 1 ≤ 2 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      omega
    · have hmin : a 2 ≤ 12 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      interval_cases h : a 2 % 10 <;> norm_num at hdiv hpow <;> omega
    · have hmin : a 3 ≤ 32 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      interval_cases h : a 3 % 10 <;> norm_num at hdiv hpow <;> omega

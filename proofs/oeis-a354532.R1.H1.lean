import OMAReductions.R_oeis_a354532_R1
import Mathlib

/-!
Step oeis-a354532.R1.H1. For odd `k` divisible by `3`, write `x = k + 1`, so `x % 6 = 4`.
Then `2^x + 5` is odd, prime to `5`, and congruent to `3` modulo `9`; if it is `7`-smooth it
equals `3 * 7^b`. For `x >= 16`, reduction modulo `2^11` forces `b % 256 = 131`, and then
modulo `257` the value `3 * 7^131 - 5` is not a power of `2` (the orders of `7` and `2`
modulo `257` are `256` and `16`). The remaining `k < 15` give `k = 3` or `k = 9`.
-/

namespace OMAa354532R1H1

/-- Reduce an exponent modulo a period of the base. -/
theorem pow_mod_period (a P m n : ℕ) (h : a ^ P % m = 1) :
    a ^ n % m = a ^ (n % P) % m := by
  conv_lhs => rw [← Nat.div_add_mod n P, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, h, one_pow]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp_all
    · have := Nat.mod_one (a ^ P)
      omega
  · rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

/-- Modulo `2^11`, the only exponent class mod `256` with `3 * 7^r = 5` is `131`. -/
theorem mod2048 : ∀ r < 256, 3 * (7 ^ r % 2048) % 2048 = 5 → r = 131 := by
  decide +kernel

/-- Modulo `257`, no power of two equals `3 * 7^131 - 5`. -/
theorem mod257 : ∀ t < 16, (2 ^ t % 257 + 5) % 257 ≠ 3 * (7 ^ 131 % 257) % 257 := by
  decide +kernel

/-- `2^x + 5 = 3 * 7^b` has no solution with `x ≥ 16`. -/
theorem no_large (x b : ℕ) (hx : 16 ≤ x) (h : 2 ^ x + 5 = 3 * 7 ^ b) : False := by
  have h2048 : 2 ^ x % 2048 = 0 := by
    rw [show x = 11 + (x - 11) by omega, pow_add]
    exact Nat.mul_mod_right _ _
  have e1 : 3 * (7 ^ b % 2048) % 2048 = 5 := by omega
  rw [pow_mod_period 7 256 2048 b (by norm_num)] at e1
  have hb := mod2048 (b % 256) (Nat.mod_lt _ (by norm_num)) e1
  have e2 : (2 ^ x % 257 + 5) % 257 = 3 * (7 ^ b % 257) % 257 := by omega
  rw [pow_mod_period 7 256 257 b (by norm_num), hb,
    pow_mod_period 2 16 257 x (by norm_num)] at e2
  exact mod257 (x % 16) (Nat.mod_lt _ (by norm_num)) e2

end OMAa354532R1H1

theorem OMA.solution : OMA.R_oeis_a354532_R1.H1 := by
  intro k hk h3 hs
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  by_cases hsmall : k < 15
  · obtain ⟨t, rfl⟩ := h3
    omega
  have hx6 : (k + 1) % 6 = 4 := by
    obtain ⟨t, rfl⟩ := h3
    omega
  have h9 : 2 ^ (k + 1) % 9 = 7 := by
    rw [OMAa354532R1H1.pow_mod_period 2 6 9 (k + 1) (by norm_num), hx6]
    norm_num
  have h5 : 2 ^ (k + 1) % 5 ≠ 0 := by
    rw [OMAa354532R1H1.pow_mod_period 2 4 5 (k + 1) (by norm_num)]
    have := Nat.mod_lt (k + 1) (show 4 > 0 by norm_num)
    interval_cases (k + 1) % 4 <;> norm_num
  have h2 : 2 ^ (k + 1) % 2 = 0 := by
    rw [pow_succ]
    exact Nat.mul_mod_left _ _
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (k + 1) + 5 = 3 * M := ⟨(2 ^ (k + 1) + 5) / 3, by omega⟩
  have hM0 : M ≠ 0 := by omega
  have hMp : ∀ {d : ℕ}, d.Prime → d ∣ M → d = 7 := by
    intro d hd hdM
    have hdN : d ∣ 2 ^ (k + 1) + 5 := hM ▸ Dvd.dvd.mul_left hdM 3
    have hle := hs d hd hdN
    have hd2 := hd.two_le
    interval_cases d
    · omega
    · omega
    · norm_num at hd
    · omega
    · norm_num at hd
    · rfl
  have hM7 := Nat.eq_prime_pow_of_unique_prime_dvd hM0 hMp
  rw [hM7] at hM
  exact (OMAa354532R1H1.no_large (k + 1) _ (by omega) hM).elim

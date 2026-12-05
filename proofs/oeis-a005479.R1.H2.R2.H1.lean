import OMAReductions.R_oeis_a005479_R1_H2_R2
import Mathlib

/-!
# Step `oeis-a005479.R1.H2.R2.H1`: `L (2 ^ a)` is composite for `5 ≤ a ≤ 9`

By the addition identity of the reduction (with `n = 0`), `L (2 m) + 2 = L m ^ 2` for even `m`,
so `L (2 ^ (j + 1)) = s j` where `s 0 = 3` and `s (j + 1) = s j ^ 2 - 2` (OEIS A001566).
The factors `1087, 127, 119809, 34303, 21503` of `L 32, L 64, L 128, L 256, L 512` are then
checked by kernel evaluation of `s`.
-/

namespace OMA.R_oeis_a005479_R1_H2_R2.StepH1

open OMA.S_oeis_a005479 OMA.R_oeis_a005479_R1_H2_R2

/-- `s j = L (2 ^ (j + 1))`: the iteration `x ↦ x ^ 2 - 2` from 3. -/
def s : ℕ → ℕ
  | 0 => 3
  | j + 1 => s j ^ 2 - 2

/-- Doubling at an even index: `L (2 m) + 2 = L m ^ 2`. -/
theorem lucas_double_even (m : ℕ) (hm : Even m) : lucas (2 * m) + 2 = lucas m ^ 2 := by
  have key := lucas_add_two_mul 0 m
  rw [zero_add, zero_add, hm.neg_one_pow] at key
  have h0 : lucas 0 = 2 := rfl
  rw [h0] at key
  have key2 : ((lucas (2 * m) + 2 : ℕ) : ℤ) = ((lucas m ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [key]
    ring
  exact_mod_cast key2

theorem lucas_two_pow_succ (j : ℕ) : lucas (2 ^ (j + 1)) = s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he : Even (2 ^ (j + 1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have hd := lucas_double_even (2 ^ (j + 1)) he
    rw [← pow_succ'] at hd
    show lucas (2 ^ (j + 1 + 1)) = s j ^ 2 - 2
    rw [← ih]
    omega

end OMA.R_oeis_a005479_R1_H2_R2.StepH1

open OMA.S_oeis_a005479 OMA.R_oeis_a005479_R1_H2_R2.StepH1 in
theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2.H1 := by
  intro a ha5 ha9
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [lucas_two_pow_succ]
  have hj4 : 4 ≤ j := by omega
  have hj8 : j ≤ 8 := by omega
  interval_cases j
  · exact Nat.not_prime_of_dvd_of_lt (show 1087 ∣ s 4 by decide +kernel) (by norm_num)
      (show 1087 < s 4 by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (show 127 ∣ s 5 by decide +kernel) (by norm_num)
      (show 127 < s 5 by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (show 119809 ∣ s 6 by decide +kernel) (by norm_num)
      (show 119809 < s 6 by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (show 34303 ∣ s 7 by decide +kernel) (by norm_num)
      (show 34303 < s 7 by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (show 21503 ∣ s 8 by decide +kernel) (by norm_num)
      (show 21503 < s 8 by decide +kernel)

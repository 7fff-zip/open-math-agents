import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
import Mathlib

-- Step H1 of reduction wp-uniqueness-conjecture-for-markov-numbers.R1.H3.R1:
-- Zhang's `3c + 2` case of the Markov uniqueness conjecture.
-- Credit: @7fff-zip

/-!
# Markov uniqueness for odd `c` with `3c + 2` a prime power

The statement is the odd `3c + 2` case of the theorem of Y. Zhang, Congruence and uniqueness of
certain Markoff numbers, Acta Arith. 128 (2007). The proof below is self-contained.

Let `(a, b, c)` and `(a', b', c)` be normalized Markov triples, `c` odd, `3c + 2 = q^k`.

1. `c = 1` gives `a = b = a' = b' = 1`. Otherwise `c >= 3` and `b < c`.
2. `a + b <= c`: from `3abc = a^2 + b^2 + c^2 <= 3c^2` we get `ab <= c`; if `a >= 2` then
   `a + b <= ab`, and if `a = 1` then `a + b = b + 1 <= c`.
3. With `s = a + b`, the identity `s^2 + c^2 = ab (3c + 2)` (from the reduction file) shows that
   `q^k` divides `s^2 + c^2` and `s'^2 + c^2`. The prime `q` is odd and prime to `c`, so `q^k`
   divides `s - s'` or `s + s'` (the reduction's `prime_pow_dvd_sub_or_add`). Since
   `2 <= s, s' <= c` and `q^k = 3c + 2 > 2c`, we get `s = s'`, then `ab = a'b'`.
4. Equal sums and products give `(a - a')(b - a') = 0`, hence `a = a'` and `b = b'`.
-/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1.StepH1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1

/-- In a normalized Markov triple with `c >= 3`, `a + b <= c`. -/
theorem add_le_of_three_le {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hc : 3 ≤ c) :
    a + b ≤ c := by
  have hbc : b < c :=
    OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_lt_of_gt_two (by omega) ht
  obtain ⟨ha, hab, -, heq⟩ := ht
  have hmul : a * b ≤ c := by
    by_contra hlt0
    have hlt : c < a * b := Nat.lt_of_not_le hlt0
    have h1 : a ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (c + 1) * c ≤ a * b * c := Nat.mul_le_mul_right c hlt
    nlinarith
  rcases (show a = 1 ∨ 2 ≤ a by omega) with h | h
  · subst h; omega
  · have : a + b ≤ a * b := by nlinarith
    omega

/-- Equal sums and equal products of two ordered pairs of naturals give equal pairs. -/
theorem eq_of_add_eq_of_mul_eq {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hs : a + b = a' + b') (hm : a * b = a' * b') : a = a' ∧ b = b' := by
  have hfac : ((a : ℤ) - a') * ((b : ℤ) - a') = 0 := by
    have hs' : (b' : ℤ) = (a : ℤ) + b - a' := by
      have : ((a + b : ℕ) : ℤ) = ((a' + b' : ℕ) : ℤ) := by rw [hs]
      push_cast at this; linarith
    have hm' : ((a : ℤ)) * b = (a' : ℤ) * b' := by exact_mod_cast hm
    rw [hs'] at hm'
    linear_combination hm'
  rcases mul_eq_zero.mp hfac with h | h
  · have h1 : a = a' := by
      have : (a : ℤ) = a' := by linarith
      exact_mod_cast this
    exact ⟨h1, by omega⟩
  · have h1 : b = a' := by
      have : (b : ℤ) = a' := by linarith
      exact_mod_cast this
    omega

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1.StepH1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1.StepH1

theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1.H1 := by
  intro a b c a' b' ht ht' hodd hpp
  have hc1 : 1 ≤ c := le_trans ht.1 (le_trans ht.2.1 ht.2.2.1)
  rcases (show c = 1 ∨ 3 ≤ c by obtain ⟨m, hm⟩ := hodd; omega) with h1 | hc3
  · subst h1
    obtain ⟨ha, hab, hbc, -⟩ := ht
    obtain ⟨ha', hab', hbc', -⟩ := ht'
    omega
  have hs := add_le_of_three_le ht hc3
  have hs' := add_le_of_three_le ht' hc3
  obtain ⟨ha, hab, hbc, heq⟩ := ht
  obtain ⟨ha', hab', hbc', heq'⟩ := ht'
  obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff _).mp hpp
  have hN : (q : ℤ) ^ k = 3 * (c : ℤ) + 2 := by
    have : ((q ^ k : ℕ) : ℤ) = ((3 * c + 2 : ℕ) : ℤ) := by rw [hqk]
    push_cast at this
    exact this
  obtain ⟨hq2, hqc⟩ := prime_facts hq hk hodd _ hN (Or.inr rfl)
  have e1 := markov_add_identity heq
  have e2 := markov_add_identity heq'
  have hx : (q : ℤ) ^ k ∣ ((a : ℤ) + b) ^ 2 + (c : ℤ) ^ 2 := by
    rw [e1, hN]; exact dvd_mul_left _ _
  have hy : (q : ℤ) ^ k ∣ ((a' : ℤ) + b') ^ 2 + (c : ℤ) ^ 2 := by
    rw [e2, hN]; exact dvd_mul_left _ _
  have hsZ : (a : ℤ) + b ≤ c := by exact_mod_cast hs
  have hsZ' : (a' : ℤ) + b' ≤ c := by exact_mod_cast hs'
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have ha1' : (1 : ℤ) ≤ a' := by exact_mod_cast ha'
  have hab1 : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hab1' : (a' : ℤ) ≤ b' := by exact_mod_cast hab'
  have hss : (a : ℤ) + b = (a' : ℤ) + b' := by
    rcases prime_pow_dvd_sub_or_add hq hq2 hk hx hy hqc with h | h
    · have h0 : ((a : ℤ) + b) - ((a' : ℤ) + b') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [hN, abs_lt]
        constructor <;> linarith
      linarith
    · have h0 : ((a : ℤ) + b) + ((a' : ℤ) + b') = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h
        rw [hN, abs_lt]
        constructor <;> linarith
      linarith
  have hmul : (a : ℤ) * b = (a' : ℤ) * b' := by
    have hNpos : (0 : ℤ) < 3 * (c : ℤ) + 2 := by positivity
    have : (a : ℤ) * b * (3 * c + 2) = (a' : ℤ) * b' * (3 * c + 2) := by
      rw [← e1, ← e2, hss]
    exact mul_right_cancel₀ hNpos.ne' this
  have hsN : a + b = a' + b' := by exact_mod_cast hss
  have hmN : a * b = a' * b' := by exact_mod_cast hmul
  exact eq_of_add_eq_of_mul_eq hab hab' hsN hmN

import OMAStatements.S_oeis_a172487
import Mathlib

/-!
# A172487: for a(n) > 3 the first differences are divisible by 6

Every term p is prime with p + 2 prime. If p > 3 then p is divisible by neither 2 nor 3, and
p + 2 is not divisible by 3 (else p + 2 = 3), so p % 6 = 5. If a(n) > 3 and a(n+1) is a term,
then a(n) is a term too (it is not the junk value 0), a(n+1) > a(n) > 3 because `Nat.nth` is
strictly increasing on the indices of actual terms, so both terms are 5 modulo 6 and their
difference is divisible by 6.
-/

open OMA.S_oeis_a172487

/-- A term larger than 3 is congruent to 5 modulo 6. -/
lemma mod_six {p : ℕ} (hp : InA172487 p) (h3 : 3 < p) : p % 6 = 5 := by
  have : ¬ 2 ∣ p := fun d => by have := hp.2.1.eq_one_or_self_of_dvd 2 d; omega
  have : ¬ 3 ∣ p := fun d => by have := hp.2.1.eq_one_or_self_of_dvd 3 d; omega
  have : ¬ 3 ∣ p + 2 := fun d => by have := hp.2.2.eq_one_or_self_of_dvd 3 d; omega
  obtain ⟨r, hr⟩ : ∃ r, p % 6 = r := ⟨_, rfl⟩
  have : r < 6 := by omega
  interval_cases r <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a172487.main := by
  intro n hn h3 hnext
  have hne : Nat.nth InA172487 n ≠ 0 := fun h => Nat.not_prime_zero (by rw [← h]; exact hnext.2.1)
  have hlt : a n < a (n + 1) :=
    Nat.nth_lt_nth' (by omega) fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf
  have := mod_six (p := a n) (Nat.nth_mem_of_ne_zero (show a n ≠ 0 by omega)) h3
  have := mod_six hnext (by omega)
  omega

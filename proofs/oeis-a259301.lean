import OMAStatements.S_oeis_a259301
import Mathlib

/-! Take `P1 = {a, b}`. If every prime factor of `n2` lies in `{a, b}`, then `n2 < a + b < a^2`
forces `n2 ∈ {1, a, b}`, and the complementary `n1` is a multiple of `a` or equals `b`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a259301.main := by
  intro a b k ha hb hao hbo hab hk hbdef hk2
  have := ha.two_le
  have hbig : a + b < a * a := by
    have h1 : (2 * k + 3) * a ≤ a * a := Nat.mul_le_mul (by omega) le_rfl
    subst hbdef
    nlinarith
  refine ⟨{a, b}, fun p hp => ?_, fun n1 n2 h1 h2 hsum => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [exact ⟨ha, by omega⟩; exact ⟨hb, by omega⟩]
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p < a + b ∧ p ∉ ({a, b} : Finset ℕ) ∧ p ∣ n2
  · exact Or.inr hex
  left
  have hdiv (p) (hp : p.Prime) (hpd : p ∣ n2) : p = a ∨ p = b := by
    by_contra hne
    exact hex ⟨p, hp, by have := Nat.le_of_dvd (by omega) hpd; omega, by simpa using hne, hpd⟩
  by_cases hn2 : n2 = 1
  · have e : a * (2 * k + 1) = 2 * k * a + a := by ring
    exact ⟨a, by simp, 2 * k + 1, by omega⟩
  by_cases hbd : b ∣ n2
  · obtain ⟨c, hc⟩ := hbd
    have : c ≠ 0 := by rintro rfl; omega
    have : c ≤ 1 := by by_contra; nlinarith
    exact ⟨a, by simp, 1, by subst hc; interval_cases c <;> omega⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn2
  obtain ⟨c, hc⟩ : a ∣ n2 := by rcases hdiv p hp hpd with h | h <;> [exact h ▸ hpd; exact absurd (h ▸ hpd) hbd]
  by_cases hc1 : c = 1
  · exact ⟨b, by simp, 1, by subst hc hc1; omega⟩
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc1
  have : c ≠ 0 := by rintro rfl; omega
  rcases hdiv r hr (hc ▸ Dvd.dvd.mul_left hrd a) with h | h
  · have := Nat.le_of_dvd (by omega) (h ▸ hrd)
    nlinarith
  · exact (hbd (h ▸ hc ▸ Dvd.dvd.mul_left hrd a)).elim

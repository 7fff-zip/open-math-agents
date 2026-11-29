import OMAReductions.R_oeis_a376337_R1

/-!
# oeis-a376337.R1.H1: prime terms are Mersenne primes

Let `k` be a prime with `phi(k) / 2 + 1 = phi(k + 1)` (in `ℚ`). Since `phi(k) = k - 1`, this says
`k + 1 = 2 * phi(k + 1)`. Write `k + 1 = 2 ^ a * r` with `r` odd. If `a = 0` then `k + 1` is odd,
contradicting `k + 1 = 2 * phi(k + 1)`. Otherwise `phi(k + 1) = 2 ^ (a - 1) * phi(r)` by
multiplicativity, so `phi(r) = r`, which forces `r = 1` (as `phi(r) < r` for `r > 1`).
Hence `k = 2 ^ a - 1`.
-/

namespace OMAProof.A376337H1

lemma pow_of_totient (m : ℕ) (hm : 0 < m) (h : m = 2 * Nat.totient m) : ∃ a, m = 2 ^ a := by
  obtain ⟨a, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hcop : Nat.Coprime (2 ^ a) r := Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hr)
  rw [Nat.totient_mul hcop] at h
  rcases a with _ | a
  · obtain ⟨t, rfl⟩ := hr
    rw [pow_zero, Nat.totient_one, one_mul] at h
    omega
  · rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
    have hr1 : Nat.totient r = r := by
      have h2 : 2 ^ (a + 1) * r = 2 ^ (a + 1) * Nat.totient r := by
        rw [h]
        ring
      exact (Nat.eq_of_mul_eq_mul_left (by positivity) h2).symm
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact absurd hr (by decide)
    have hr2 : r = 1 := by
      by_contra hne
      have := Nat.totient_lt r (by omega)
      omega
    exact ⟨a + 1, by rw [hr2, mul_one]⟩

end OMAProof.A376337H1

theorem OMA.solution : OMA.R_oeis_a376337_R1.H1 := by
  intro k hk hp
  obtain ⟨_, h⟩ := hk
  rw [Nat.totient_prime hp] at h
  have hk1 : 1 ≤ k := hp.one_le
  have hnat : k + 1 = 2 * Nat.totient (k + 1) := by
    have e : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [e] at h
    have h2 : ((k + 1 : ℕ) : ℚ) = ((2 * Nat.totient (k + 1) : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  obtain ⟨a, ha⟩ := OMAProof.A376337H1.pow_of_totient (k + 1) (by omega) hnat
  exact ⟨hp, a, by omega⟩

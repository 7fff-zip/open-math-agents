import OMAStatements.S_oeis_a089268

open OMA.S_oeis_a089268

private theorem prime_sub_two_of_odd_prime_sum {m : ℕ} (hOdd : Odd m)
    (hSum : IsPrimeSum m) : Nat.Prime (m - 2) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hSum
  rcases hp.eq_two_or_odd' with rfl | hpOdd
  · simpa using hq
  rcases hq.eq_two_or_odd' with rfl | hqOdd
  · simpa using hp
  exact False.elim (Nat.not_odd_iff_even.mpr (hpOdd.add_odd hqOdd) hOdd)

theorem OMA.solution : type_of% @OMA.S_oeis_a089268.main := by
  intro goldbach m
  constructor
  · rintro ⟨hOdd, hSemiprime, _, hNotPrime⟩
    exact ⟨hSemiprime, fun hSum => hNotPrime (prime_sub_two_of_odd_prime_sum hOdd hSum)⟩
  · rintro ⟨⟨p, q, hp, hq, rfl⟩, hNoSum⟩
    have hBound : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have hNotEven : ¬ Even (p * q) := fun hEven => hNoSum (goldbach _ hEven (by omega))
    refine ⟨Nat.not_even_iff_odd.mp hNotEven, ⟨p, q, hp, hq, rfl⟩, by omega, ?_⟩
    intro hPrime
    exact hNoSum ⟨2, p * q - 2, Nat.prime_two, hPrime, by omega⟩

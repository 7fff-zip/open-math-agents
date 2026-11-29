import OMAStatements.S_oeis_a218621

-- n = 81: d = 9 is admissible with minimal value (all divisors are powers of 3), but condition 2 would make d prime.
open OMA.S_oeis_a218621 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a218621.main) := fun H => by
  have hmin : ∀ e, Adm 81 e → val 81 9 ≤ val 81 e := fun e ⟨h, _⟩ => by
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (show e ∣ 3^4 from h)
    interval_cases k <;> norm_num [val]
  exact absurd ((H 81 9 (by norm_num) ⟨⟨by norm_num, 13, by norm_num [val]⟩, hmin⟩).2.1 ⟨⟨40, rfl⟩, by norm_num, by norm_num⟩).1 (by norm_num)

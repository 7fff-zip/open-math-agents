import OMAReductions.R_oeis_a214873_R1

-- Step oeis-a214873.R1.H1: hypothesis H1 of reduction oeis-a214873.R1
-- Credit: @7fff-zip

/-!
Every highly composite number `m ≥ 60` is divisible by `60` (a consequence of Ramanujan's
1915 structure theorem for highly composite numbers).

The exchange argument. If a prime `l` does not divide `m` but a larger prime `r` divides it, write
`m = r^(f+1) M` with `r ∤ M`; then `k = l r^f M < m` and `d(k) = 2 (f+1) d(M) ≥ (f+2) d(M) = d(m)`,
so `m` is not highly composite.
* `5 ∣ m`: otherwise every prime factor of `m` is `2` or `3` (a prime `r > 5` would lose to `5`),
  so `m = 2^a 3^b ≥ 60`; then `b ≥ 3` loses to `5m/9`, `a ≥ 5` loses to `5m/8`, and the remaining
  values `72` and `144` lose to `60` and `120`.
* `3 ∣ m` and `2 ∣ m` by the exchange argument (with `r = 5`, then `r = 3`).
* `4 ∣ m`: if `m = 2 M'` with `M'` odd, write `M' = 5^(f+1) N` (`5 ∤ N`); then
  `k = 2^3 5^f N < m` has `d(k) = 4 (f+1) d(N) ≥ 2 (f+2) d(N) = d(m)`.
-/

namespace OMA.Step_oeis_a214873_R1_H1

open OMA.S_oeis_a214873

theorem dpp {p : ℕ} (hp : p.Prime) (e : ℕ) : (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- The exchange argument. -/
theorem exchange {m l r : ℕ} (hm : IsHighlyComposite m) (hl : l.Prime) (hr : r.Prime)
    (hlr : l < r) (hlm : ¬ l ∣ m) (hrm : r ∣ m) : False := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  obtain ⟨e, M, hrM, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 r hr.ne_one
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := by
    rcases e with _ | f
    · rw [pow_zero, one_mul] at hmeq
      exact absurd (hmeq ▸ hrm) hrM
    · exact ⟨f, rfl⟩
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hmeq; exact absurd hmeq hm0
    · exact h
  have hlM : ¬ l ∣ M := fun h => hlm (hmeq ▸ dvd_mul_of_dvd_right h _)
  have crM : Nat.Coprime r M := (Nat.Prime.coprime_iff_not_dvd hr).2 hrM
  have clM : Nat.Coprime l M := (Nat.Prime.coprime_iff_not_dvd hl).2 hlM
  have clr : Nat.Coprime l r := (Nat.coprime_primes hl hr).2 (ne_of_lt hlr)
  have dl : l.divisors.card = 2 := by simpa using dpp hl 1
  have hdm : m.divisors.card = (f + 2) * M.divisors.card := by
    rw [hmeq, Nat.Coprime.card_divisors_mul (crM.pow_left _), dpp hr]
  have hdk : (l * r ^ f * M).divisors.card = 2 * (f + 1) * M.divisors.card := by
    rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.mul_left clM (crM.pow_left _)),
      Nat.Coprime.card_divisors_mul (clr.pow_right _), dpp hr, dl]
  have hk1 : 1 ≤ l * r ^ f * M := Nat.mul_pos (Nat.mul_pos hl.pos (pow_pos hr.pos f)) hM0
  have hkm : l * r ^ f * M < m := by
    have hpos : 0 < r ^ f * M := Nat.mul_pos (pow_pos hr.pos f) hM0
    calc l * r ^ f * M = l * (r ^ f * M) := by ring
      _ < r * (r ^ f * M) := Nat.mul_lt_mul_of_pos_right hlr hpos
      _ = m := by rw [hmeq]; ring
  have hlt := hm.2 _ hk1 hkm
  rw [hdk, hdm] at hlt
  have hle : (f + 2) * M.divisors.card ≤ 2 * (f + 1) * M.divisors.card :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem d235 (x y z : ℕ) :
    (2 ^ x * 3 ^ y * 5 ^ z).divisors.card = (x + 1) * (y + 1) * (z + 1) := by
  have c23 : Nat.Coprime (2 ^ x) (3 ^ y) := Nat.Coprime.pow _ _ (by norm_num)
  have c235 : Nat.Coprime (2 ^ x * 3 ^ y) (5 ^ z) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  rw [Nat.Coprime.card_divisors_mul c235, Nat.Coprime.card_divisors_mul c23,
    dpp Nat.prime_two, dpp Nat.prime_three, dpp (by norm_num : Nat.Prime 5)]

/-- A highly composite number `m ≥ 60` is divisible by `5`. -/
theorem five_dvd {m : ℕ} (hm : IsHighlyComposite m) (h60 : 60 ≤ m) : 5 ∣ m := by
  by_contra h5
  have hm0 : m ≠ 0 := by omega
  have hpf : ∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r = 3 := by
    intro r hr hrm
    by_contra hne
    simp only [not_or] at hne
    have h5r : 5 < r := by
      have := hr.two_le
      rcases (show r = 4 ∨ r = 5 ∨ 5 < r by omega) with h | h | h
      · rw [h] at hr; norm_num at hr
      · rw [h] at hrm; exact absurd hrm h5
      · exact h
    exact exchange hm (by norm_num) hr h5r h5 hrm
  obtain ⟨a, M1, h2M1, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 2 (by norm_num)
  have hM10 : M1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hm1; exact hm0 hm1
  obtain ⟨b, N, h3N, hM1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM10 3 (by norm_num)
  have hN1 : N = 1 := by
    by_contra hN
    have hNm : N ∣ m := by
      rw [hm1, hM1]; exact dvd_mul_of_dvd_right (dvd_mul_left N _) _
    have hmf := Nat.minFac_prime hN
    have hfN := Nat.minFac_dvd N
    rcases hpf _ hmf (dvd_trans hfN hNm) with h | h
    · rw [h] at hfN
      exact h2M1 (hM1 ▸ dvd_mul_of_dvd_right hfN _)
    · rw [h] at hfN
      exact h3N hfN
  rw [hN1, mul_one] at hM1
  rw [hM1] at hm1
  subst hm1
  have key : ∀ k : ℕ, 1 ≤ k → k < 2 ^ a * 3 ^ b →
      (2 ^ a * 3 ^ b).divisors.card ≤ k.divisors.card → False :=
    fun k hk1 hk hle => absurd (hm.2 k hk1 hk) (not_lt.2 hle)
  have hdm : (2 ^ a * 3 ^ b).divisors.card = (a + 1) * (b + 1) := by
    simpa using d235 a b 0
  by_cases hb : 3 ≤ b
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
    apply key (2 ^ a * 3 ^ (c + 1) * 5 ^ 1)
    · show 0 < _; positivity
    · have : 0 < 2 ^ a * 3 ^ (c + 1) := by positivity
      calc 2 ^ a * 3 ^ (c + 1) * 5 ^ 1 < 2 ^ a * 3 ^ (c + 1) * 9 := by omega
        _ = 2 ^ a * 3 ^ (c + 3) := by ring
    · rw [hdm, d235]
      nlinarith
  by_cases ha : 5 ≤ a
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 5 := ⟨a - 5, by omega⟩
    apply key (2 ^ (c + 2) * 3 ^ b * 5 ^ 1)
    · show 0 < _; positivity
    · have : 0 < 2 ^ (c + 2) * 3 ^ b := by positivity
      calc 2 ^ (c + 2) * 3 ^ b * 5 ^ 1 < 2 ^ (c + 2) * 3 ^ b * 8 := by omega
        _ = 2 ^ (c + 5) * 3 ^ b := by ring
    · rw [hdm, d235]
      nlinarith
  simp only [not_le] at hb ha
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at h60; done)
    | (apply key 60 <;> decide)
    | (apply key 120 <;> decide)

/-- A highly composite number divisible by `2` and `5` is divisible by `4`. -/
theorem four_dvd {m : ℕ} (hm : IsHighlyComposite m) (h2 : 2 ∣ m) (h5 : 5 ∣ m) : 4 ∣ m := by
  by_contra h4
  obtain ⟨M', rfl⟩ := h2
  have hodd : ¬ 2 ∣ M' := by
    rintro ⟨t, rfl⟩; exact h4 ⟨t, by ring⟩
  have h5M : 5 ∣ M' := by
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).1 h5 with h | h
    · norm_num at h
    · exact h
  have hM0 : M' ≠ 0 := by
    rintro rfl; exact hodd (dvd_zero 2)
  obtain ⟨e, N, h5N, hMeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 5 (by norm_num)
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := by
    rcases e with _ | f
    · rw [pow_zero, one_mul] at hMeq
      exact absurd (hMeq ▸ h5M) h5N
    · exact ⟨f, rfl⟩
  have h2N : ¬ 2 ∣ N := fun h => hodd (hMeq ▸ dvd_mul_of_dvd_right h _)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at h2N; exact absurd (dvd_zero 2) h2N
    · exact h
  have c2N : Nat.Coprime 2 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2N
  have c5N : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5N
  have hd : ∀ x y : ℕ, (2 ^ x * 5 ^ y * N).divisors.card =
      (x + 1) * (y + 1) * N.divisors.card := by
    intro x y
    have c25 : Nat.Coprime (2 ^ x) (5 ^ y) := Nat.Coprime.pow _ _ (by norm_num)
    rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.mul_left (c2N.pow_left x) (c5N.pow_left y)),
      Nat.Coprime.card_divisors_mul c25, dpp Nat.prime_two, dpp (by norm_num : Nat.Prime 5)]
  have hm' : 2 * M' = 2 ^ 1 * 5 ^ (f + 1) * N := by rw [hMeq]; ring
  have hk1 : 1 ≤ 2 ^ 3 * 5 ^ f * N := Nat.mul_pos (by positivity) hN0
  have hkm : 2 ^ 3 * 5 ^ f * N < 2 * M' := by
    rw [hm']
    have : 0 < 5 ^ f * N := Nat.mul_pos (by positivity) hN0
    calc 2 ^ 3 * 5 ^ f * N = 8 * (5 ^ f * N) := by ring
      _ < 10 * (5 ^ f * N) := by omega
      _ = 2 ^ 1 * 5 ^ (f + 1) * N := by ring
  have hlt := hm.2 _ hk1 hkm
  rw [hm', hd, hd] at hlt
  have hle : (1 + 1) * (f + 1 + 1) * N.divisors.card ≤ (3 + 1) * (f + 1) * N.divisors.card :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end OMA.Step_oeis_a214873_R1_H1

open OMA.Step_oeis_a214873_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a214873_R1.H1 := by
  intro m hm h60
  have h5 := five_dvd hm h60
  have h3 : 3 ∣ m := by
    by_contra h
    exact exchange hm Nat.prime_three (by norm_num) (by norm_num) h h5
  have h2 : 2 ∣ m := by
    by_contra h
    exact exchange hm Nat.prime_two Nat.prime_three (by norm_num) h h3
  have h4 := four_dvd hm h2 h5
  omega

import OMAStatements.S_oeis_a174341

/-!
# Reduction of A174341 (numerator identity and the prime denominators)

The statement has two parts. The numerator identity `num(q(n)) = A174341(n)` is `H1`.
For the denominator part, the prime direction is proved here from von Staudt-Clausen:
for an odd prime `p = 2k + 1`, with `Q` the product of the other primes `q` with
`q - 1 ∣ 2k`, `B_{2k} p Q = U := p Q I - Q - p M`; then `p ∤ Q`, `p ∤ U`, the reduced
denominator of `B_{2k}` is `p d'` with `p ∤ d'`, and `p ∣ num + d'`, so
`q(2k) = (num + d')/p` is an integer. The cases `n = 0, 1` are direct, and for even
composite `n + 1` the number `B'_n` vanishes, so `q(n) = 1/(n+1)^2`. The odd composite
case is split by whether `n + 1` is squarefree.
-/

namespace OMA.R_oeis_a174341_R1

open OMA.S_oeis_a174341 Finset

/-- The numerator identity. -/
def H1 : Prop := ∀ n : ℕ, (q n).num = a n

/-- Odd squarefree composite `n + 1` give a non-integer `q(n)`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd (n + 1) → ¬ (n + 1).Prime → Squarefree (n + 1) →
    (q n).den ≠ 1

/-- Odd non-squarefree `n + 1` give a non-integer `q(n)`. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → Odd (n + 1) → ¬ Squarefree (n + 1) → (q n).den ≠ 1

theorem int_of_prime (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) :
    ∃ c : ℤ, ((bernoulli (2 * k)).num : ℚ) / ((2 * k + 1 : ℕ) : ℚ) +
      ((bernoulli (2 * k)).den : ℚ) / ((2 * k + 1 : ℕ) : ℚ) ^ 2 = c := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : 2 * k + 1 ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    simp
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase (2 * k + 1) with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ 2 * k + 1 := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := bernoulli (2 * k) with hx
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  set P : ℕ := 2 * k + 1 with hPdef
  have hpQ : ¬ P ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (P : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  set U : ℤ := P * Q * I - Q - P * M with hU
  have hxU : x * ((P : ℚ) * Q) = (U : ℚ) := by
    have hB : x = I - 1 / (P : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hx, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  set m : ℤ := x.num
  set d : ℤ := (x.den : ℤ) with hd
  have heq : m * ((P : ℤ) * Q) = U * d := by
    have h1 : (m : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have : (m : ℚ) * ((P : ℚ) * Q) = (U : ℚ) * x.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  have hpPZ : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpU : ¬ (P : ℤ) ∣ U := by
    intro h
    apply hpQZ
    have : (Q : ℤ) = P * (Q * I - M) - U := by rw [hU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) h
  have hpd : (P : ℤ) ∣ d := by
    have : (P : ℤ) ∣ U * d := heq ▸ (Dvd.dvd.mul_left (dvd_mul_right _ _) m)
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpU
    · exact h
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hd, Int.gcd] using x.reduced
  have hdPQ : d ∣ (P : ℤ) * Q := by
    have : d ∣ ((P : ℤ) * Q) * m := ⟨U, by rw [mul_comm _ m, heq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨d', hd'⟩ := hpd
  have hP0Z : (P : ℤ) ≠ 0 := by positivity
  have hpd' : ¬ (P : ℤ) ∣ d' := by
    rintro ⟨e, he⟩
    apply hpQZ
    rw [hd', he] at hdPQ
    have : (P : ℤ) * (P * e) ∣ P * Q := hdPQ
    have h2 := (mul_dvd_mul_iff_left hP0Z).mp this
    exact (dvd_mul_right _ _).trans h2
  have heq2 : m * Q = U * d' := by
    have : (P : ℤ) * (m * Q) = P * (U * d') := by
      rw [hd'] at heq; linear_combination heq
    exact mul_left_cancel₀ hP0Z this
  have hdiv : (P : ℤ) ∣ m + d' := by
    have : (Q : ℤ) * (m + d') = P * ((Q * I - M) * d') := by
      rw [hU] at heq2; linear_combination heq2
    have h3 : (P : ℤ) ∣ (Q : ℤ) * (m + d') := ⟨_, this⟩
    rcases hpPZ.dvd_or_dvd h3 with h | h
    · exact absurd h hpQZ
    · exact h
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨c, ?_⟩
  have hdQ : ((x.den : ℕ) : ℚ) = (P : ℚ) * d' := by
    have : ((x.den : ℤ) : ℚ) = ((P * d' : ℤ) : ℚ) := by rw [← hd, hd']
    push_cast at this; exact this
  have hcQ : ((m : ℤ) : ℚ) + (d' : ℚ) = (P : ℚ) * c := by exact_mod_cast hc
  have hP0 : (P : ℚ) ≠ 0 := by positivity
  rw [hdQ]
  field_simp
  linear_combination hcQ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a174341.main := by
  intro h1 h2 h3 n
  refine ⟨h1 n, ?_⟩
  constructor
  · intro hq
    by_contra hc
    push Not at hc
    obtain ⟨hnp, hn1⟩ := hc
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have h4 : 3 ≤ n := by
        obtain ⟨j, hj⟩ := he
        by_contra h
        have : n + 1 = 2 := by omega
        exact hnp (this ▸ Nat.prime_two)
      have hodd : Odd n := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
      have hF : q n = (((n + 1) ^ 2 : ℕ) : ℚ)⁻¹ := by
        unfold q
        rw [bernoulli'_eq_zero_of_odd hodd (by omega)]
        push_cast
        simp
      rw [hF, Rat.inv_natCast_den] at hq
      have : (n + 1) ^ 2 ≠ 0 := by positivity
      rw [if_neg this] at hq
      have : 16 ≤ (n + 1) ^ 2 := by nlinarith
      omega
    · by_cases hsq : Squarefree (n + 1)
      · exact h2 n (by omega) ho hnp hsq hq
      · exact h3 n (by omega) ho hsq hq
  · rintro (hp | h0)
    · by_cases h2n : n = 1
      · subst h2n
        unfold q
        norm_num [bernoulli'_one]
      · obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
        have hnk : n = 2 * k := by omega
        subst hnk
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; norm_num at hp
          · exact h
        obtain ⟨c, hc⟩ := int_of_prime k hk1 hp
        have hq : q (2 * k) = c := by
          unfold q
          rw [← bernoulli_eq_bernoulli'_of_ne_one (n := 2 * k) (by omega)]
          rw [← hc]
          push_cast
          ring
        rw [hq]
        exact Rat.den_intCast c
    · have : n = 0 := by omega
      subst this
      unfold q
      norm_num [bernoulli'_zero]

end OMA.R_oeis_a174341_R1

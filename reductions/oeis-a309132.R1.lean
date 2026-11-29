import OMAStatements.S_oeis_a309132

/-!
# Reduction of A309132 (the denominator of `num(B_{n-1})/n + den(B_{n-1})/n^2`)

Prime direction. For `p = 2`, `F(2) = -1/2 + 2/4 = 0`. For an odd prime `p = 2k + 1`, von
Staudt-Clausen gives `B_{2k} (p Q) = U := p Q I - Q - p M`, where `Q` is the product of the
other primes `q` with `q - 1 ∣ 2k` and `M = Q ∑ 1/q`. Then `p ∤ Q`, `p ∤ U`, so the reduced
denominator `d` of `B_{2k}` divides `p Q` and is divisible by `p` exactly once, `d = p d'`.
From `num · Q = U d'` and `U ≡ -Q (mod p)` we get `p ∣ num + d'`, and
`F(p) = (num + d')/p` is an integer.
Even composite `n`: `B_{n-1} = 0`, so `F(n) = 1/n^2` has denominator `n^2 ≠ 1`.
The odd composite case is split by whether `n` is squarefree.
-/

namespace OMA.R_oeis_a309132_R1

open OMA.S_oeis_a309132 Finset

/-- Odd non-squarefree `n > 1` have `a(n) ≠ 1`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ Squarefree n → a n ≠ 1

/-- Odd squarefree `n > 1` with `a(n) = 1` are prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → a n = 1 → n.Prime

theorem prime_dir (k : ℕ) (hk : 1 ≤ k) (hp : (2 * k + 1).Prime) : a (2 * k + 1) = 1 := by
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
  have hF : F (2 * k + 1) = (c : ℚ) := by
    unfold F
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    rw [← hx]
    have hdQ : ((x.den : ℕ) : ℚ) = (P : ℚ) * d' := by
      have : ((x.den : ℤ) : ℚ) = ((P * d' : ℤ) : ℚ) := by rw [← hd, hd']
      push_cast at this; exact this
    have hcQ : ((m : ℤ) : ℚ) + (d' : ℚ) = (P : ℚ) * c := by exact_mod_cast hc
    have hP0 : (P : ℚ) ≠ 0 := by positivity
    have hPc : ((2 * k + 1 : ℕ) : ℚ) = (P : ℚ) := rfl
    rw [hPc, hdQ]
    field_simp
    linear_combination hcQ
  unfold a
  rw [hF]
  exact Rat.den_intCast c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309132.main := by
  intro h1 h2 n hn
  constructor
  · intro ha
    by_contra hnp
    rcases Nat.even_or_odd n with he | ho
    · have h4 : 4 ≤ n := by
        obtain ⟨j, hj⟩ := he
        by_contra h
        have : n = 2 := by omega
        exact hnp (this ▸ Nat.prime_two)
      have hodd1 : Odd (n - 1) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
      have hF : F n = ((n ^ 2 : ℕ) : ℚ)⁻¹ := by
        unfold F
        rw [bernoulli_eq_zero_of_odd hodd1 (by omega)]
        push_cast
        simp
      unfold a at ha
      rw [hF, Rat.inv_natCast_den] at ha
      have : n ^ 2 ≠ 0 := by positivity
      rw [if_neg this] at ha
      have : 16 ≤ n ^ 2 := by nlinarith
      omega
    · by_cases hsq : Squarefree n
      · exact hnp (h2 n hn ho hsq ha)
      · exact h1 n hn ho hsq ha
  · intro hp
    by_cases h2n : n = 2
    · subst h2n
      unfold a F
      norm_num [bernoulli_one]
    · obtain ⟨k, rfl⟩ := hp.odd_of_ne_two h2n
      exact prime_dir k (by omega) hp

end OMA.R_oeis_a309132_R1

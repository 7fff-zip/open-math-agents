import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9

-- Reduction Erdos1052.erdos_1052.R2.H2.R9.H2.R3 of step Erdos1052.erdos_1052.R2.H2.R9.H2
-- Credit: @bennybuoy

/-!
Split the odd binary exponents by whether 3 divides the odd powerful core c.
For odd a we have 3 ∣ 2^a+1, and 2^a+1 divides the unitary divisor sum u of 2^a*c.
The balance u * prod (1+p) = 2 * 2^a * c * prod p then forces 3 to divide c * prod p.
So when 3 does not divide c, the prime 3 must lie in S (H2).
H1 keeps the cores divisible by 3 together with the 3^7*139^2 exponent restriction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3

/-- Odd exponents for odd powerful cores divisible by 3. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 3 ∣ c →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      (Odd a ∧ (c = 3^7*139^2 → ∀ p ∈ a.primeFactors, 43 < p)) ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S,(1+p)) = (2*b)*∏ p ∈ S,p}.Finite

/-- Odd exponents for odd powerful cores prime to 3, where 3 is forced into S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ¬ 3 ∣ c →
    {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      Odd a ∧ 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ 3 ∈ S ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S,(1+p)) = (2*b)*∏ p ∈ S,p}.Finite

lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2^a+1 := by
  obtain ⟨k, rfl⟩ := ha
  have h : (2:ℕ)^(2*k+1) = 2*4^k := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [h, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma three_mem_of_balance {a c : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c) (h3 : ¬ 3 ∣ c)
    (hS : ∀ p ∈ S, p.Prime)
    (heq : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*(∏ p ∈ S,(1+p))
      = (2*(2^a*c))*∏ p ∈ S,p) : 3 ∈ S := by
  have hc0 : c ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hc)
  have ha0 : 0 < a := by obtain ⟨k, rfl⟩ := ha; omega
  rw [Core42255027.sigma_power_two_times ha0 hc hc0] at heq
  have hdvd : 3 ∣ (2*(2^a*c))*∏ p ∈ S,p := by
    rw [← heq]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (three_dvd_two_pow_odd_add_one ha) _) _
  have p3 : Nat.Prime 3 := by norm_num
  rcases (Nat.Prime.dvd_mul p3).1 hdvd with h | h
  · exfalso
    rcases (Nat.Prime.dvd_mul p3).1 h with h | h
    · omega
    · rcases (Nat.Prime.dvd_mul p3).1 h with h | h
      · have := Nat.Prime.dvd_of_dvd_pow p3 h; omega
      · exact h3 h
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff p3.prime _).1 h
    have : 3 = p := (Nat.prime_dvd_prime_iff_eq p3 (hS p hp)).1 h3p
    rw [this]; exact hp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9.H2 := by
  intro h1 h2 c hc hpow
  by_cases h3 : 3 ∣ c
  · exact h1 c hc hpow h3
  · refine (h2 c hc hpow h3).subset ?_
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨⟨hodd, -⟩, h5, S, hcard, hsub, hprime, heq⟩ := ha
    exact ⟨hodd, h5, S, hcard,
      three_mem_of_balance hodd hc h3 (fun p hp => (hprime p hp).1) heq, hsub, hprime, heq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3

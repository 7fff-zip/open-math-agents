import OMAStatements.S_oeis_a132794

-- Reduction oeis-a132794.R1 of A132794: Numbers n such that sigma(phi(n)) -phi(n) -1 = phi(sigma(n) -n -1).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * Every number 2^(p+1) with 2^p - 1 prime is a term (one inclusion of the set equality).
-- * Among powers of two the terms are exactly these: for n = 2^(p+1) with t = 2^p one has
--   sigma(n) = 4t - 1, phi(n) = t, sigma(t) = 2t - 1 and sigma(n) - n - 1 = 2(t - 1), and
--   phi(2(t - 1)) = phi(t - 1) because t - 1 is odd, so the equation says phi(t - 1) = t - 2,
--   which holds exactly when t - 1 is prime; n = 1 and n = 2 fail the condition n + 1 < sigma(n).
-- * n = 0 is not a term.
-- * No square q^2 of a prime is a term: sigma(q^2) - q^2 - 1 = q, phi(q^2) = q(q - 1), and
--   sigma(q(q - 1)) = (q + 1) sigma(q - 1), so the equation reads (q + 1) sigma(q - 1) = q^2,
--   impossible since q^2 = (q + 1)(q - 1) + 1 leaves remainder 1 on division by q + 1.
-- Left open: no odd number other than a prime square is a term (H1), and no 2^a * m with
-- a ≥ 1 and m odd, m > 1, is a term (H2).

namespace OMA.R_oeis_a132794_R1

/-- No odd number other than the square of a prime is a term of A132794. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → (¬ ∃ q : ℕ, q.Prime ∧ n = q ^ 2) → ¬ OMA.S_oeis_a132794.T n

/-- No even number that is not a power of two is a term of A132794. -/
def H2 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m → ¬ OMA.S_oeis_a132794.T (2 ^ a * m)

lemma sig_eq (m : ℕ) : OMA.S_oeis_a132794.sig m = ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  rfl

lemma geo2 (j : ℕ) : (∑ i ∈ Finset.range j, 2 ^ i) + 1 = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

lemma sig2 (k : ℕ) : OMA.S_oeis_a132794.sig (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  exact geo2 (k + 1)

lemma phi2 (p : ℕ) : Nat.totient (2 ^ (p + 1)) = 2 ^ p := by
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  simp

lemma phi_double (m : ℕ) (hm : Odd m) : Nat.totient (2 * m) = Nat.totient m := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm)]
  simp

lemma pow2_case (p : ℕ) (hT : OMA.S_oeis_a132794.T (2 ^ (p + 1))) : (2 ^ p - 1).Prime := by
  obtain ⟨h1, h2⟩ := hT
  have hs1 := sig2 (p + 1)
  have hs0 := sig2 p
  rw [phi2] at h2
  generalize OMA.S_oeis_a132794.sig (2 ^ (p + 1)) = S at hs1 h1 h2
  generalize OMA.S_oeis_a132794.sig (2 ^ p) = R at hs0 h2
  have e1 : (2 : ℕ) ^ (p + 1 + 1) = 4 * 2 ^ p := by ring
  have e2 : (2 : ℕ) ^ (p + 1) = 2 * 2 ^ p := by ring
  rw [e1] at hs1
  rw [e2] at hs0 h1 h2
  have ht1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      rw [pow_zero] at hs1 h1
      omega
    · exact h
  have hev : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  generalize ht : 2 ^ p = t at hs1 hs0 h1 h2 ht1 hev
  have hS : S - 2 * t - 1 = 2 * (t - 1) := by omega
  rw [hS] at h2
  have hodd : Odd (t - 1) := ⟨t / 2 - 1, by omega⟩
  rw [phi_double _ hodd] at h2
  have hphi : Nat.totient (t - 1) = (t - 1) - 1 := by omega
  rw [Nat.totient_eq_iff_prime (by omega)] at hphi
  subst ht
  exact hphi

lemma not_T_zero : ¬ OMA.S_oeis_a132794.T 0 := by
  rintro ⟨h1, _⟩
  simp [OMA.S_oeis_a132794.sig] at h1

lemma not_T_one : ¬ OMA.S_oeis_a132794.T 1 := by
  rintro ⟨h1, _⟩
  simp [OMA.S_oeis_a132794.sig] at h1

lemma not_T_prime_sq (q : ℕ) (hq : q.Prime) : ¬ OMA.S_oeis_a132794.T (q ^ 2) := by
  rintro ⟨_, h2⟩
  have hq2 := hq.two_le
  have hs : OMA.S_oeis_a132794.sig (q ^ 2) = 1 + q + q ^ 2 := by
    rw [sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ]
  have hphi : Nat.totient (q ^ 2) = q * (q - 1) := by
    rw [Nat.totient_prime_pow hq (by norm_num)]
    norm_num
  have hcop : Nat.Coprime q (q - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega)
  have hsq : ArithmeticFunction.sigma 1 q = q + 1 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq
    rw [pow_one] at h
    rw [h]
    simp [Finset.sum_range_succ]
    omega
  have hsub : 1 + q + q ^ 2 - q ^ 2 - 1 = q := by omega
  rw [hphi, hs, hsub, Nat.totient_prime hq, sig_eq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsq] at h2
  generalize ArithmeticFunction.sigma 1 (q - 1) = X at h2
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  have e : (k + 1) * k + 1 + k = (k + 1 + 1) * k + 1 := by ring
  rw [e] at h2
  have hd : k + 1 + 1 ∣ (k + 1 + 1) * k + 1 := ⟨X, h2.symm⟩
  have h1d : k + 1 + 1 ∣ 1 := (Nat.dvd_add_right (Dvd.intro k rfl)).mp hd
  have := Nat.le_of_dvd (by norm_num) h1d
  omega

lemma mersenne_term (p : ℕ) (hp : (2 ^ p - 1).Prime) : OMA.S_oeis_a132794.T (2 ^ (p + 1)) := by
  have h2le : 2 ≤ 2 ^ p - 1 := hp.two_le
  have hs1 := sig2 (p + 1)
  have hs0 := sig2 p
  have hphi := (Nat.totient_eq_iff_prime (by omega)).mpr hp
  have hev : 2 ∣ 2 ^ p := dvd_pow_self 2 (by
    rintro rfl
    simp at h2le)
  refine ⟨?_, ?_⟩
  · generalize OMA.S_oeis_a132794.sig (2 ^ (p + 1)) = S at hs1 ⊢
    have e1 : (2 : ℕ) ^ (p + 1 + 1) = 4 * 2 ^ p := by ring
    have e2 : (2 : ℕ) ^ (p + 1) = 2 * 2 ^ p := by ring
    rw [e1] at hs1
    rw [e2]
    generalize 2 ^ p = t at hs1 h2le ⊢
    omega
  · rw [phi2]
    generalize OMA.S_oeis_a132794.sig (2 ^ (p + 1)) = S at hs1 ⊢
    generalize OMA.S_oeis_a132794.sig (2 ^ p) = R at hs0 ⊢
    have e1 : (2 : ℕ) ^ (p + 1 + 1) = 4 * 2 ^ p := by ring
    have e2 : (2 : ℕ) ^ (p + 1) = 2 * 2 ^ p := by ring
    rw [e1] at hs1
    rw [e2] at hs0 ⊢
    generalize ht : 2 ^ p = t at hs1 hs0 hphi hev h2le ⊢
    have hS : S - 2 * t - 1 = 2 * (t - 1) := by omega
    rw [hS]
    have hodd : Odd (t - 1) := ⟨t / 2 - 1, by omega⟩
    rw [phi_double _ hodd]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132794.main := by
  intro hA hB
  unfold H1 at hA
  unfold H2 at hB
  ext n
  show OMA.S_oeis_a132794.T n ↔ ∃ p : ℕ, (2 ^ p - 1).Prime ∧ n = 2 ^ (p + 1)
  constructor
  · intro hT
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact not_T_zero hT
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    by_cases hm1 : m = 1
    · subst hm1
      rw [mul_one] at hT
      rcases a with _ | p
      · rw [pow_zero] at hT
        exact absurd hT not_T_one
      · exact ⟨p, pow2_case p hT, by rw [mul_one]⟩
    · have hm2 : 1 < m := by
        obtain ⟨k, hk⟩ := hm
        omega
      rcases a with _ | a
      · rw [pow_zero, one_mul] at hT
        by_cases hsq : ∃ q : ℕ, q.Prime ∧ m = q ^ 2
        · obtain ⟨q, hq, rfl⟩ := hsq
          exact absurd hT (not_T_prime_sq q hq)
        · exact absurd hT (hA m hm hsq)
      · exact absurd hT (hB (a + 1) m (by omega) hm hm2)
  · rintro ⟨p, hp, rfl⟩
    exact mersenne_term p hp

end OMA.R_oeis_a132794_R1

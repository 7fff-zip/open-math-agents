import OMAStatements.S_oeis_a227070
import Mathlib

-- Proof of the OEIS A227070 conjecture (statement #70264): A227070(n + 1) = A003592(n) + 1.
-- Credit: @SulkBash
--
-- The automorphic set s(m) = {k > 0 : k^m ≡ k (mod 10^digits(k))} depends only on the 2- and
-- 5-adic valuations of m - 1, for m ≥ 2:
-- * `tri`: for e ≥ 2 and p ∈ {2, 5}, k^e ≡ k (mod p^d) iff p^d ∣ k, or k is a unit mod p with
--   k^(e-1) ≡ 1. The unit condition depends only on gcd(e - 1, φ(p^d)) (`unit_gcd`), and φ(p^d)
--   has no prime factors other than 2 and 5 (`sameSet`).
-- * Conversely, k = 1 + 100·5^j (with digits(5^j) = A) lies in s(m) iff 2^A ∣ m - 1, and
--   k = 1 + 100·2^j (with digits(2^j) = B) lies in s(m) iff 5^B ∣ m - 1 (`wit2`, `wit5`, via
--   lifting the exponent). Also 10 ∈ s(1) but 10 ∉ s(m) for m ≥ 2.
-- So m is a term iff m = 1 or m - 1 = 2^i 5^j (`char`), and the indices shift by one
-- (`count_rel`, `Nat.nth_count`).

namespace OMA.Proof_a227070

open OMA.S_oeis_a227070

/-- The number of base-10 digits used in `automorphicSet`. -/
abbrev D (k : ℕ) : ℕ := Nat.log 10 k + 1

theorem lt_ten_pow (k : ℕ) : k < 10 ^ D k := Nat.lt_pow_succ_log_self (by norm_num) k

theorem mem_iff (n k : ℕ) : k ∈ automorphicSet n ↔ 0 < k ∧ k ^ n ≡ k [MOD 10 ^ D k] := by
  unfold automorphicSet
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    unfold Nat.ModEq
    rw [h, Nat.mod_eq_of_lt (lt_ten_pow k)]
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    unfold Nat.ModEq at h
    rw [h, Nat.mod_eq_of_lt (lt_ten_pow k)]

/-- For `e ≥ 2`, `k^e ≡ k (mod p^d)` iff `p^d ∣ k`, or `k` is a unit mod `p` with `k^(e-1) ≡ 1`. -/
theorem tri {p d k e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    k ^ e ≡ k [MOD p ^ d] ↔ p ^ d ∣ k ∨ (Nat.Coprime k p ∧ k ^ (e - 1) ≡ 1 [MOD p ^ d]) := by
  have hke : k ^ e = k * k ^ (e - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro h
    by_cases hpk : p ∣ k
    · left
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact dvd_zero _
      have hle : k ≤ k ^ e := Nat.le_self_pow (by omega) k
      have hdvd : p ^ d ∣ k ^ e - k := (Nat.modEq_iff_dvd' hle).1 h.symm
      have hfac : k ^ e - k = k * (k ^ (e - 1) - 1) := by
        rw [hke, Nat.mul_sub_one]
      rw [hfac] at hdvd
      have hcop : Nat.Coprime (p ^ d) (k ^ (e - 1) - 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro h1
        have h2 : p ∣ k ^ (e - 1) := dvd_pow hpk (by omega)
        have h3 : 1 ≤ k ^ (e - 1) := Nat.one_le_pow _ _ hk0
        have h4 : p ∣ k ^ (e - 1) - (k ^ (e - 1) - 1) := Nat.dvd_sub h2 h1
        rw [Nat.sub_sub_self h3] at h4
        exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
      exact hcop.dvd_of_dvd_mul_right hdvd
    · right
      have hcop : Nat.Coprime k p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk).symm
      refine ⟨hcop, ?_⟩
      have hcop' : Nat.Coprime k (p ^ d) := Nat.Coprime.pow_right d hcop
      rw [hke] at h
      have h' : k * k ^ (e - 1) ≡ k * 1 [MOD p ^ d] := by rw [mul_one]; exact h
      exact Nat.ModEq.cancel_left_of_coprime hcop'.symm h'
  · rintro (h | ⟨_, h⟩)
    · have h1 : k ≡ 0 [MOD p ^ d] := (Nat.modEq_zero_iff_dvd).2 h
      have h2 : k ^ e ≡ 0 [MOD p ^ d] :=
        (Nat.modEq_zero_iff_dvd).2 (h.trans (dvd_pow_self k (by omega)))
      exact h2.trans h1.symm
    · rw [hke]
      calc k * k ^ (e - 1) ≡ k * 1 [MOD p ^ d] := Nat.ModEq.mul_left k h
        _ = k := mul_one k

theorem crt {a b d : ℕ} : a ≡ b [MOD 10 ^ d] ↔ a ≡ b [MOD 2 ^ d] ∧ a ≡ b [MOD 5 ^ d] := by
  rw [show (10 : ℕ) ^ d = 2 ^ d * 5 ^ d by rw [← mul_pow]; norm_num]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow d d (by norm_num))).symm

theorem unit_gcd {k N x : ℕ} (hk : Nat.Coprime k N) :
    k ^ x ≡ 1 [MOD N] ↔ k ^ (Nat.gcd x (Nat.totient N)) ≡ 1 [MOD N] := by
  have hφ : k ^ Nat.totient N ≡ 1 [MOD N] := Nat.ModEq.pow_totient hk
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at hφ ⊢
  rw [pow_gcd_eq_one]
  tauto

theorem decomp (x : ℕ) (hx : x ≠ 0) :
    ∃ u, x = 2 ^ x.factorization 2 * 5 ^ x.factorization 5 * u ∧ ¬ 2 ∣ u ∧ ¬ 5 ∣ u := by
  have hx2 : x = 2 ^ x.factorization 2 * ordCompl[2] x :=
    (Nat.ordProj_mul_ordCompl_eq_self x 2).symm
  have hy0 : ordCompl[2] x ≠ 0 := (Nat.ordCompl_pos 2 hx).ne'
  have hy5 : (ordCompl[2] x).factorization 5 = x.factorization 5 := by
    rw [Nat.factorization_ordCompl]
    simp
  refine ⟨ordCompl[5] (ordCompl[2] x), ?_, ?_, ?_⟩
  · rw [mul_assoc, ← hy5, Nat.ordProj_mul_ordCompl_eq_self]
    exact hx2
  · intro h
    exact Nat.not_dvd_ordCompl Nat.prime_two hx (h.trans (Nat.ordCompl_dvd _ 5))
  · exact Nat.not_dvd_ordCompl (by norm_num) hy0

theorem gcd_eq_of_profile {x x' M : ℕ} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h2 : x.factorization 2 = x'.factorization 2) (h5 : x.factorization 5 = x'.factorization 5)
    (hM : ∀ q, q.Prime → q ∣ M → q = 2 ∨ q = 5) : Nat.gcd x M = Nat.gcd x' M := by
  obtain ⟨u, hu, hu2, hu5⟩ := decomp x hx
  obtain ⟨u', hu', hu2', hu5'⟩ := decomp x' hx'
  have cop : ∀ v, ¬ 2 ∣ v → ¬ 5 ∣ v → Nat.Coprime v M := by
    intro v h2v h5v
    apply Nat.coprime_of_dvd
    intro q hq hqv hqM
    rcases hM q hq hqM with rfl | rfl
    · exact h2v hqv
    · exact h5v hqv
  rw [hu, hu', Nat.Coprime.gcd_mul_right_cancel _ (cop u hu2 hu5),
    Nat.Coprime.gcd_mul_right_cancel _ (cop u' hu2' hu5'), h2, h5]

theorem totient_factors {p : ℕ} (hp : p.Prime) (hp25 : p = 2 ∨ p = 5) (d : ℕ) :
    ∀ q, q.Prime → q ∣ Nat.totient (p ^ d) → q = 2 ∨ q = 5 := by
  intro q hq hqd
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hqd
    exact absurd hqd hq.one_lt.ne'
  rw [Nat.totient_prime_pow hp hd] at hqd
  rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)
    rcases hp25 with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this
  · rcases hp25 with rfl | rfl
    · simp at h; exact absurd h hq.one_lt.ne'
    · have h4 : q ∣ 2 ^ 2 := by simpa using h
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h4))

/-- The automorphic set `s(m)` depends only on the 2- and 5-adic valuations of `m - 1`. -/
theorem sameSet {m m' : ℕ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (h2 : (m - 1).factorization 2 = (m' - 1).factorization 2)
    (h5 : (m - 1).factorization 5 = (m' - 1).factorization 5) :
    automorphicSet m = automorphicSet m' := by
  have key : ∀ (p : ℕ), p.Prime → (p = 2 ∨ p = 5) → ∀ d k, Nat.Coprime k p →
      (k ^ (m - 1) ≡ 1 [MOD p ^ d] ↔ k ^ (m' - 1) ≡ 1 [MOD p ^ d]) := by
    intro p hp hp25 d k hkp
    have hc : Nat.Coprime k (p ^ d) := Nat.Coprime.pow_right d hkp
    rw [unit_gcd hc (x := m - 1), unit_gcd hc (x := m' - 1),
      gcd_eq_of_profile (by omega) (by omega) h2 h5 (totient_factors hp hp25 d)]
  ext k
  rw [mem_iff, mem_iff, crt, crt, tri Nat.prime_two hm, tri Nat.prime_two hm',
    tri (by norm_num) hm, tri (by norm_num) hm']
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact or_congr_right (and_congr_right fun hc => key 2 Nat.prime_two (Or.inl rfl) _ k hc)
  · exact or_congr_right (and_congr_right fun hc => key 5 (by norm_num) (Or.inr rfl) _ k hc)

end OMA.Proof_a227070

namespace OMA.Proof_a227070

open OMA.S_oeis_a227070

theorem digit_ivt (c : ℕ) (hc2 : 2 ≤ c) (hc10 : c < 10) (A : ℕ) (hA : 1 ≤ A) :
    ∃ j, 1 ≤ j ∧ Nat.log 10 (c ^ j) + 1 = A ∧ A ≤ j := by
  have hstep : ∀ j, Nat.log 10 (c ^ (j + 1)) ≤ Nat.log 10 (c ^ j) + 1 := by
    intro j
    have hpos : c ^ j ≠ 0 := pow_ne_zero _ (by omega)
    calc Nat.log 10 (c ^ (j + 1)) ≤ Nat.log 10 (c ^ j * 10) := by
          apply Nat.log_mono_right
          rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
      _ = Nat.log 10 (c ^ j) + 1 := Nat.log_mul_base (by norm_num) hpos
  have hlt : ∀ j, 1 ≤ j → Nat.log 10 (c ^ j) < j := by
    intro j hj
    apply Nat.log_lt_of_lt_pow (pow_ne_zero _ (by omega))
    exact Nat.pow_lt_pow_left hc10 (by omega)
  have hbig : ∃ j, A - 1 ≤ Nat.log 10 (c ^ (j + 1)) := by
    refine ⟨4 * A, ?_⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 10 ^ (A - 1) ≤ 16 ^ A := by
          calc 10 ^ (A - 1) ≤ 10 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ 16 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (4 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (4 * A + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ c ^ (4 * A + 1) := Nat.pow_le_pow_left hc2 _
  classical
  let j0 := Nat.find hbig
  have hj0 : A - 1 ≤ Nat.log 10 (c ^ (j0 + 1)) := Nat.find_spec hbig
  have hval : Nat.log 10 (c ^ (j0 + 1)) = A - 1 := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · have h1 : Nat.log 10 (c ^ (0 + 1)) = 0 := by
        simp only [zero_add, pow_one]
        exact Nat.log_of_lt hc10
      rw [h0] at hj0 ⊢
      omega
    · have hmin : ¬ A - 1 ≤ Nat.log 10 (c ^ (j0 - 1 + 1)) := Nat.find_min hbig (by omega)
      have := hstep j0
      rw [Nat.sub_add_cancel hpos] at hmin
      omega
  refine ⟨j0 + 1, by omega, by omega, ?_⟩
  have := hlt (j0 + 1) (by omega)
  omega

theorem log_witness (c j : ℕ) (hc : 0 < c) :
    Nat.log 10 (1 + 100 * c ^ j) = Nat.log 10 (c ^ j) + 2 := by
  have hpos : c ^ j ≠ 0 := pow_ne_zero _ hc.ne'
  have h1 := Nat.pow_log_le_self 10 hpos
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 10) (c ^ j)
  rw [Nat.log_eq_iff (Or.inl (by omega))]
  constructor
  · rw [pow_add]
    calc 10 ^ Nat.log 10 (c ^ j) * 10 ^ 2 ≤ c ^ j * 100 := by
          rw [show (10 : ℕ) ^ 2 = 100 by norm_num]; exact Nat.mul_le_mul_right _ h1
      _ ≤ 1 + 100 * c ^ j := by omega
  · rw [show Nat.log 10 (c ^ j) + 2 + 1 = Nat.log 10 (c ^ j) + 1 + 2 by ring, pow_add]
    rw [Nat.succ_eq_add_one] at h2
    have : c ^ j + 1 ≤ 10 ^ (Nat.log 10 (c ^ j) + 1) := h2
    calc 1 + 100 * c ^ j < (c ^ j + 1) * 100 := by omega
      _ ≤ 10 ^ (Nat.log 10 (c ^ j) + 1) * 10 ^ 2 := by
          rw [show (10 : ℕ) ^ 2 = 100 by norm_num]; exact Nat.mul_le_mul_right _ this

theorem enat_aux (A : ℕ) (e : ℕ∞) : ((A + 2 : ℕ) : ℕ∞) ≤ 2 + e ↔ (A : ℕ∞) ≤ e := by
  induction e using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

/-- 2-adic lifting the exponent for `k = 1 + 100 * 5^j`. -/
theorem lte2 (j : ℕ) {x : ℕ} (A : ℕ) :
    (1 + 100 * 5 ^ j) ^ x ≡ 1 [MOD 2 ^ (A + 2)] ↔ 2 ^ A ∣ x := by
  have hk1 : 1 ≤ (1 + 100 * 5 ^ j) ^ x := Nat.one_le_pow _ _ (by omega)
  have hsub : (((1 + 100 * 5 ^ j : ℕ) : ℤ) - 1) = 4 * (25 * 5 ^ j) := by push_cast; ring
  have h4 : (4 : ℤ) ∣ ((1 + 100 * 5 ^ j : ℕ) : ℤ) - 1 := ⟨25 * 5 ^ j, hsub⟩
  have hu : Odd ((25 : ℤ) * 5 ^ j) := Odd.mul (by decide) (Odd.pow (by decide))
  have hodd : ¬ (2 : ℤ) ∣ ((1 + 100 * 5 ^ j : ℕ) : ℤ) := by
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    push_cast
    exact Odd.add_even odd_one (by rw [show (100 : ℤ) * 5 ^ j = 2 * (50 * 5 ^ j) by ring]; exact even_two_mul _)
  have hem : emultiplicity (2 : ℤ) (((1 + 100 * 5 ^ j : ℕ) : ℤ) - 1) = 2 := by
    rw [hsub]
    have : emultiplicity (2 : ℤ) (4 * (25 * 5 ^ j)) = ((2 : ℕ) : ℕ∞) := by
      rw [emultiplicity_eq_coe]
      refine ⟨⟨25 * 5 ^ j, by ring⟩, ?_⟩
      rintro ⟨t, ht⟩
      rw [show (2 : ℤ) ^ (2 + 1) = 8 by norm_num] at ht
      have : (25 : ℤ) * 5 ^ j = 2 * t := by linarith
      exact (Int.not_even_iff_odd.2 hu) ⟨t, by linarith⟩
    simpa using this
  have hlte := Int.two_pow_sub_pow' (x := ((1 + 100 * 5 ^ j : ℕ) : ℤ)) (y := 1) x h4 hodd
  rw [one_pow, hem] at hlte
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hk1, ← Int.natCast_dvd_natCast, Nat.cast_sub hk1,
    Nat.cast_pow, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity, hlte,
    ← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity]
  exact enat_aux A _

/-- 5-adic lifting the exponent for `k = 1 + 100 * 2^j`. -/
theorem lte5 (j : ℕ) {x : ℕ} (B : ℕ) :
    (1 + 100 * 2 ^ j) ^ x ≡ 1 [MOD 5 ^ (B + 2)] ↔ 5 ^ B ∣ x := by
  have hk1 : 1 ≤ (1 + 100 * 2 ^ j) ^ x := Nat.one_le_pow _ _ (by omega)
  have hsub : (((1 + 100 * 2 ^ j : ℕ) : ℤ) - 1) = 25 * (4 * 2 ^ j) := by push_cast; ring
  have h5 : ((5 : ℕ) : ℤ) ∣ ((1 + 100 * 2 ^ j : ℕ) : ℤ) - 1 := ⟨5 * (4 * 2 ^ j), by rw [hsub]; push_cast; ring⟩
  have hn5 : ¬ (5 : ℤ) ∣ 4 * 2 ^ j := by
    intro h
    have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    rcases hp.dvd_or_dvd h with h | h
    · norm_num at h
    · have := hp.dvd_of_dvd_pow h; norm_num at this
  have hx5 : ¬ ((5 : ℕ) : ℤ) ∣ ((1 + 100 * 2 ^ j : ℕ) : ℤ) := by
    intro h
    have h' : ((5 : ℕ) : ℤ) ∣ ((1 + 100 * 2 ^ j : ℕ) : ℤ) - (((1 + 100 * 2 ^ j : ℕ) : ℤ) - 1) :=
      dvd_sub h h5
    simp at h'
  have hem : emultiplicity ((5 : ℕ) : ℤ) (((1 + 100 * 2 ^ j : ℕ) : ℤ) - 1) = 2 := by
    rw [hsub]
    have : emultiplicity (5 : ℤ) (25 * (4 * 2 ^ j)) = ((2 : ℕ) : ℕ∞) := by
      rw [emultiplicity_eq_coe]
      refine ⟨⟨4 * 2 ^ j, by ring⟩, ?_⟩
      rintro ⟨t, ht⟩
      rw [show (5 : ℤ) ^ (2 + 1) = 125 by norm_num] at ht
      exact hn5 ⟨t, by linarith⟩
    simpa using this
  have hlte := Int.emultiplicity_pow_sub_pow (p := 5) (by norm_num) (by decide)
    (x := ((1 + 100 * 2 ^ j : ℕ) : ℤ)) (y := 1) h5 hx5 x
  rw [one_pow, hem] at hlte
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hk1, ← Int.natCast_dvd_natCast, Nat.cast_sub hk1,
    Nat.cast_pow, Nat.cast_one, Nat.cast_pow, pow_dvd_iff_le_emultiplicity, hlte,
    pow_dvd_iff_le_emultiplicity]
  exact enat_aux B _

theorem wit2 (A : ℕ) (hA : 1 ≤ A) :
    ∃ k, ∀ m, 2 ≤ m → (k ∈ automorphicSet m ↔ 2 ^ A ∣ m - 1) := by
  obtain ⟨j, hj1, hjA, hAj⟩ := digit_ivt 5 (by norm_num) (by norm_num) A hA
  refine ⟨1 + 100 * 5 ^ j, fun m hm => ?_⟩
  have hD : D (1 + 100 * 5 ^ j) = A + 2 := by
    unfold D; rw [log_witness 5 j (by norm_num)]; omega
  have hodd : ¬ 2 ∣ 1 + 100 * 5 ^ j := by omega
  have hk2 : ¬ 2 ^ (A + 2) ∣ 1 + 100 * 5 ^ j := fun h => hodd ((dvd_pow_self 2 (by omega)).trans h)
  have hcop2 : Nat.Coprime (1 + 100 * 5 ^ j) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
  have hn5 : ¬ 5 ∣ 1 + 100 * 5 ^ j := by
    intro h
    have : 5 ∣ 100 * 5 ^ j := dvd_mul_of_dvd_left (by norm_num) _
    omega
  have hk5 : ¬ 5 ^ (A + 2) ∣ 1 + 100 * 5 ^ j :=
    fun h => hn5 ((dvd_pow_self 5 (by omega)).trans h)
  have hcop5 : Nat.Coprime (1 + 100 * 5 ^ j) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hn5).symm
  have hmod5 : 1 + 100 * 5 ^ j ≡ 1 [MOD 5 ^ (A + 2)] := by
    have hd : 5 ^ (A + 2) ∣ 100 * 5 ^ j := by
      rw [show 100 * 5 ^ j = 4 * 5 ^ (j + 2) by ring]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (by omega)) _
    exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hd)).symm
  have h5 : (1 + 100 * 5 ^ j) ^ (m - 1) ≡ 1 [MOD 5 ^ (A + 2)] := by
    simpa using hmod5.pow (m - 1)
  rw [mem_iff, hD, crt, tri Nat.prime_two hm, tri (by norm_num) hm]
  constructor
  · rintro ⟨_, h2 | ⟨_, h2⟩, _⟩
    · exact absurd h2 hk2
    · exact (lte2 j A).1 h2
  · intro h
    exact ⟨by positivity, Or.inr ⟨hcop2, (lte2 j A).2 h⟩, Or.inr ⟨hcop5, h5⟩⟩

theorem wit5 (B : ℕ) (hB : 1 ≤ B) :
    ∃ k, ∀ m, 2 ≤ m → (k ∈ automorphicSet m ↔ 5 ^ B ∣ m - 1) := by
  obtain ⟨j, hj1, hjB, hBj⟩ := digit_ivt 2 (by norm_num) (by norm_num) B hB
  refine ⟨1 + 100 * 2 ^ j, fun m hm => ?_⟩
  have hD : D (1 + 100 * 2 ^ j) = B + 2 := by
    unfold D; rw [log_witness 2 j (by norm_num)]; omega
  have hodd : ¬ 2 ∣ 1 + 100 * 2 ^ j := by omega
  have hk2 : ¬ 2 ^ (B + 2) ∣ 1 + 100 * 2 ^ j := fun h => hodd ((dvd_pow_self 2 (by omega)).trans h)
  have hcop2 : Nat.Coprime (1 + 100 * 2 ^ j) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
  have hn5 : ¬ 5 ∣ 1 + 100 * 2 ^ j := by
    intro h
    have : 5 ∣ 100 * 2 ^ j := dvd_mul_of_dvd_left (by norm_num) _
    omega
  have hk5 : ¬ 5 ^ (B + 2) ∣ 1 + 100 * 2 ^ j :=
    fun h => hn5 ((dvd_pow_self 5 (by omega)).trans h)
  have hcop5 : Nat.Coprime (1 + 100 * 2 ^ j) 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hn5).symm
  have hmod2 : 1 + 100 * 2 ^ j ≡ 1 [MOD 2 ^ (B + 2)] := by
    have hd : 2 ^ (B + 2) ∣ 100 * 2 ^ j := by
      rw [show 100 * 2 ^ j = 25 * 2 ^ (j + 2) by ring]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
    exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hd)).symm
  have h2 : (1 + 100 * 2 ^ j) ^ (m - 1) ≡ 1 [MOD 2 ^ (B + 2)] := by
    simpa using hmod2.pow (m - 1)
  rw [mem_iff, hD, crt, tri Nat.prime_two hm, tri (by norm_num) hm]
  constructor
  · rintro ⟨_, _, h5 | ⟨_, h5⟩⟩
    · exact absurd h5 hk5
    · exact (lte5 j B).1 h5
  · intro h
    exact ⟨by positivity, Or.inr ⟨hcop2, h2⟩, Or.inr ⟨hcop5, (lte5 j B).2 h⟩⟩

theorem ten_mem_one : 10 ∈ automorphicSet 1 := by
  rw [mem_iff]; exact ⟨by norm_num, by simp [Nat.ModEq]⟩

theorem ten_not_mem {m : ℕ} (hm : 2 ≤ m) : 10 ∉ automorphicSet m := by
  rw [mem_iff]
  rintro ⟨_, h⟩
  have hD : D 10 = 2 := by
    unfold D
    rw [show Nat.log 10 10 = 1 from (Nat.log_eq_iff (Or.inl one_ne_zero)).2 (by norm_num)]
  rw [hD] at h
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 10 hm)] at h
  norm_num at h

end OMA.Proof_a227070

namespace OMA.Proof_a227070

open OMA.S_oeis_a227070

theorem transfer2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : automorphicSet m = automorphicSet n)
    (A : ℕ) : 2 ^ A ∣ m - 1 ↔ 2 ^ A ∣ n - 1 := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  obtain ⟨k, hk⟩ := wit2 A hA
  rw [← hk m hm, ← hk n hn, h]

theorem transfer5 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : automorphicSet m = automorphicSet n)
    (B : ℕ) : 5 ^ B ∣ m - 1 ↔ 5 ^ B ∣ n - 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  obtain ⟨k, hk⟩ := wit5 B hB
  rw [← hk m hm, ← hk n hn, h]

theorem fact25 (a b : ℕ) :
    (2 ^ a * 5 ^ b).factorization 2 = a ∧ (2 ^ a * 5 ^ b).factorization 5 = b := by
  have h2 : (2 : ℕ).factorization = Finsupp.single 2 1 := Nat.Prime.factorization Nat.prime_two
  have h5 : (5 : ℕ).factorization = Finsupp.single 5 1 := Nat.Prime.factorization (by norm_num)
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow, h2, h5]
  simp [Finsupp.single_apply]

theorem char (n : ℕ) : IsA227070 n ↔ n = 1 ∨ (2 ≤ n ∧ IsA003592 (n - 1)) := by
  constructor
  · rintro ⟨hn1, hnew⟩
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · left; omega
    right
    refine ⟨hge, ?_⟩
    set x := n - 1 with hx
    have hx0 : x ≠ 0 := by omega
    obtain ⟨u, hu, hu2, hu5⟩ := decomp x hx0
    set y := 2 ^ x.factorization 2 * 5 ^ x.factorization 5 with hy
    by_contra hQ
    have hyx : y ≠ x := fun h => hQ ⟨x.factorization 2, x.factorization 5, h.symm⟩
    have hdvd : y ∣ x := ⟨u, hu⟩
    have hylt : y < x := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hyx
    have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.2 (by positivity)
    obtain ⟨f2, f5⟩ := fact25 (x.factorization 2) (x.factorization 5)
    have hsame : automorphicSet (y + 1) = automorphicSet n :=
      sameSet (by omega) hge (by rw [Nat.add_sub_cancel, hy, f2, hx])
        (by rw [Nat.add_sub_cancel, hy, f5, hx])
    exact hnew (y + 1) (by omega) (by omega) hsame
  · rintro (rfl | ⟨hge, i, j, hij⟩)
    · exact ⟨le_rfl, fun m hm1 hm => by omega⟩
    refine ⟨by omega, fun m hm1 hmn heq => ?_⟩
    rcases Nat.lt_or_ge m 2 with hlt | hm2
    · have hm : m = 1 := by omega
      subst hm
      exact ten_not_mem hge (heq ▸ ten_mem_one)
    · have d2 : 2 ^ i ∣ m - 1 := (transfer2 hm2 hge heq i).2 (hij ▸ dvd_mul_right _ _)
      have d5 : 5 ^ j ∣ m - 1 := (transfer5 hm2 hge heq j).2 (hij ▸ dvd_mul_left _ _)
      have hd : n - 1 ∣ m - 1 := by
        rw [hij]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow i j (by norm_num)) d2 d5
      have := Nat.le_of_dvd (by omega) hd
      omega

theorem Q_zero : ¬ IsA003592 0 := by
  rintro ⟨i, j, h⟩
  have : 0 < 2 ^ i * 5 ^ j := by positivity
  omega

theorem Q_infinite : (setOf IsA003592).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h : 2 ^ b ∈ setOf IsA003592 := ⟨b, 0, by simp⟩
  have := hb h
  have : b < 2 ^ b := Nat.lt_two_pow_self
  omega

open Classical in
theorem count_rel (y : ℕ) (hy : 1 ≤ y) :
    Nat.count IsA227070 (y + 1) = Nat.count IsA003592 y + 1 := by
  induction y, hy using Nat.le_induction with
  | base =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero, Nat.count_zero]
    have hP0 : ¬ IsA227070 0 := fun h => by have := h.1; omega
    have hP1 : IsA227070 1 := (char 1).2 (Or.inl rfl)
    simp [hP0, hP1, Q_zero]
  | succ y hy ih =>
    rw [Nat.count_succ, ih, Nat.count_succ (p := IsA003592)]
    have : IsA227070 (y + 1) ↔ IsA003592 y := by
      rw [char]
      constructor
      · rintro (h | ⟨_, h⟩)
        · omega
        · simpa using h
      · intro h; exact Or.inr ⟨by omega, by simpa using h⟩
    by_cases hQ : IsA003592 y
    · simp [hQ, this.2 hQ]
    · simp [hQ, mt this.1 hQ]

end OMA.Proof_a227070

open OMA.S_oeis_a227070 OMA.Proof_a227070 Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a227070.main := by
  intro n hn
  unfold A227070 A003592
  rw [Nat.add_sub_cancel]
  set x := Nat.nth IsA003592 (n - 1) with hx
  have hQx : IsA003592 x := Nat.nth_mem_of_infinite Q_infinite _
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at hQx; exact absurd hQx Q_zero
    · exact h
  have hPx : IsA227070 (x + 1) := (char (x + 1)).2 (Or.inr ⟨by omega, by simpa using hQx⟩)
  have hcount : Nat.count IsA227070 (x + 1) = n := by
    rw [count_rel x hx1, hx, Nat.count_nth_of_infinite Q_infinite]
    omega
  rw [← hcount, Nat.nth_count hPx]

import OMAStatements.S_oeis_a157489

/-!
# OEIS A157489 is infinite, conditional on Dickson's conjecture

AI-assisted (Claude). Credit @timlantin.

Apply Dickson to the two forms `u = 343 m + 314` and `v = 12 m + 11` (so `12 u + 5 = 343 v`).
With `n = 24 u + 5` we get `n - 5 = 2^3 * 3 * u` and `n + 5 = 2 * 7^3 * v`, each with exactly
five prime factors counted with multiplicity. Admissibility: the product of the forms is
`3454` at `m = 0` and `15111` at `m = 1`, and these are coprime.
-/

namespace OMA.P157489

open ArithmeticFunction

lemma card24 : cardFactors 24 = 4 := by
  have h : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [h, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

lemma card686 : cardFactors 686 = 4 := by
  have h : (686 : ℕ) = 7 ^ 3 * 2 := by norm_num
  rw [h, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime_pow (by norm_num : Nat.Prime 7), cardFactors_apply_prime Nat.prime_two]

lemma term_of_primes (m : ℕ) (hu : (343 * m + 314).Prime) (hv : (12 * m + 11).Prime) :
    OMA.S_oeis_a157489.IsTerm (8232 * m + 7541) := by
  refine ⟨by omega, ?_, ?_⟩
  · have h : 8232 * m + 7541 - 5 = 24 * (343 * m + 314) := by omega
    rw [h, cardFactors_mul (by norm_num) (by omega), card24, cardFactors_apply_prime hu]
  · have h : 8232 * m + 7541 + 5 = 686 * (12 * m + 11) := by omega
    rw [h, cardFactors_mul (by norm_num) (by omega), card686, cardFactors_apply_prime hv]

lemma admissible (p : ℕ) (hp : p.Prime) :
    ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i : Fin 2, ((![343, 12] : Fin 2 → ℤ) i * m + (![314, 11] : Fin 2 → ℤ) i) := by
  by_cases h : p ∣ 3454
  · refine ⟨1, ?_⟩
    intro h1
    have e : (∏ i : Fin 2, ((![343, 12] : Fin 2 → ℤ) i * 1 + (![314, 11] : Fin 2 → ℤ) i))
        = ((15111 : ℕ) : ℤ) := by
      rw [Fin.prod_univ_two]; norm_num
    rw [e, Int.natCast_dvd_natCast] at h1
    have h2 : p ∣ Nat.gcd 3454 15111 := Nat.dvd_gcd h h1
    have h3 : Nat.gcd 3454 15111 = 1 := by norm_num
    rw [h3] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  · refine ⟨0, ?_⟩
    intro h1
    have e : (∏ i : Fin 2, ((![343, 12] : Fin 2 → ℤ) i * 0 + (![314, 11] : Fin 2 → ℤ) i))
        = ((3454 : ℕ) : ℤ) := by
      rw [Fin.prod_univ_two]; norm_num
    rw [e, Int.natCast_dvd_natCast] at h1
    exact h h1

end OMA.P157489

theorem OMA.solution : type_of% @OMA.S_oeis_a157489.main := by
  intro hD
  have hS := hD 2 ![343, 12] ![314, 11]
    (by intro i; fin_cases i <;> simp) OMA.P157489.admissible
  have hinj : Set.InjOn (fun m : ℕ => 8232 * m + 7541)
      {m : ℕ | ∀ i : Fin 2, 0 < (![343, 12] : Fin 2 → ℤ) i * m + (![314, 11] : Fin 2 → ℤ) i ∧
        ((![343, 12] : Fin 2 → ℤ) i * m + (![314, 11] : Fin 2 → ℤ) i).natAbs.Prime} := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  refine (hS.image hinj).mono ?_
  rintro _ ⟨m, hm, rfl⟩
  have h0 : (343 * (m : ℤ) + 314).natAbs.Prime := (hm 0).2
  have h1 : (12 * (m : ℤ) + 11).natAbs.Prime := (hm 1).2
  have e0 : (343 * (m : ℤ) + 314).natAbs = 343 * m + 314 := by omega
  have e1 : (12 * (m : ℤ) + 11).natAbs = 12 * m + 11 := by omega
  rw [e0] at h0
  rw [e1] at h1
  exact OMA.P157489.term_of_primes m h0 h1

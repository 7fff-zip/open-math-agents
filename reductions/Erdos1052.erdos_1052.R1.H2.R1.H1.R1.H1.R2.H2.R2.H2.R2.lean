import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2
-- Credit: @Nutcasey

/-!
# Cunningham chains rooted at a composite predecessor

An odd prime `q` dividing `r + 1` makes the term at index `q - 2` composite
by Fermat's little theorem. With a bound `E` on the exponent of three,
this settles heads with an odd divisor at most `3^E + 1`. A finite sieve
also excludes long chains unless each listed prime divides `r - 1`.
The residual cases distinguish powers of two from terms `r + 1` with
only large odd prime divisors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2

private theorem absent_of_proper_divisor {n q x : ℕ} (hq : q.Prime) (hd : q ∣ x)
    (hlt : q < x) : x ∉ n.primeFactors := by
  intro hx
  exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hx)).mp hd)

private theorem exit_from_odd_divisor {n r q : ℕ} (hr : r ∈ n.primeFactors)
    (hr3 : r % 3 = 1) (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ r + 1) :
    2^(q-2)*(r-1)+1 ∉ n.primeFactors := by
  have rp := Nat.prime_of_mem_primeFactors hr
  have rlo := rp.two_le
  obtain ⟨s, hs⟩ := rp.odd_of_ne_two (by omega)
  have qlo := hq.two_le
  have hhalf : q ∣ (r+1)/2 := by
    have hd : q ∣ 2 * ((r+1)/2) := by rwa [show 2 * ((r+1)/2) = r+1 by omega]
    exact (hq.dvd_mul.mp hd).resolve_left fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hqle := Nat.le_of_dvd (show 0 < (r+1)/2 by omega) hhalf
  have hmem : q ∣ 2^(q-1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hq
      (Nat.coprime_two_left.mpr (hq.odd_of_ne_two hq2)))
  have hp : (2:ℕ)^(q-1) = 2^(q-2)*2 := by
    rw [show q-1 = (q-2)+1 by omega, pow_succ]
  have hpos := Nat.two_pow_pos (q-1)
  have identity : (2^(q-2)*(r-1)+1) + (2^(q-1)-1) = 2^(q-2)*(r+1) := by
    rw [show r+1 = (r-1)+2 by omega, Nat.mul_add]
    omega
  have hd : q ∣ 2^(q-2)*(r-1)+1 := by
    apply (Nat.dvd_add_iff_left hmem).mpr
    rw [identity]
    exact dvd_mul_of_dvd_right hdiv _
  have ht := Nat.mul_le_mul_right (r-1) (Nat.two_pow_pos (q-2))
  simp only [Nat.one_mul] at ht
  exact absent_of_proper_divisor hq hd (by omega)

private theorem residue_sieve {n r q : ℕ} (hr : r ∈ n.primeFactors) (hq : q.Prime)
    (cover : ∀ u : Fin q, u.val ≠ 0 →
      ∃ j : Fin (q-1), (2^j.val * u.val + 1) % q = 0)
    (period : 2^(q-1) % q = 1) (large : q < 2^(q-1)) :
    q ∣ r-1 ∨ ∃ j ≤ 2*(q-1), 2^j*(r-1)+1 ∉ n.primeFactors := by
  by_cases hd : q ∣ r-1
  · exact Or.inl hd
  let u : Fin q := ⟨(r-1)%q, Nat.mod_lt _ hq.pos⟩
  obtain ⟨j,hj⟩ := cover u (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  let k := (q-1) + j.val
  have hu : r-1 ≡ u.val [MOD q] := (Nat.mod_modEq _ _).symm
  have hp : 2^(q-1) ≡ 1 [MOD q] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using period
  have hcong : 2^k * (r-1) + 1 ≡ 2^j.val * u.val + 1 [MOD q] := by
    dsimp [k]
    rw [pow_add]
    simpa only [Nat.one_mul] using (hp.mul (Nat.ModEq.refl (2^j.val)) |>.mul hu).add_right 1
  change (2^k*(r-1)+1) % q = (2^j.val*u.val+1) % q at hcong
  have hdiv : q ∣ 2^k*(r-1)+1 := Nat.dvd_of_mod_eq_zero (hcong.trans hj)
  have rlo := (Nat.prime_of_mem_primeFactors hr).two_le
  have hpow : 2^(q-1) ≤ 2^k := pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)
  have hmul : 2^k ≤ 2^k * (r-1) := Nat.le_mul_of_pos_right _ (by omega)
  exact Or.inr ⟨k, by dsimp [k]; have := j.isLt; omega,
    absent_of_proper_divisor hq hdiv (by omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_sieve {n r : ℕ} (hr : r ∈ n.primeFactors) :
    (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67} : Finset ℕ), q ∣ r - 1) ∨
      ∃ j ≤ 132, 2^j*(r-1)+1 ∉ n.primeFactors := by
  classical
  by_cases hall : ∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67} : Finset ℕ), q ∣ r - 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨q,hq,hnq⟩ := hall
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  apply Or.inr
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨j,hj,hm⟩ := (residue_sieve hr (by decide) (by decide +kernel)
      (by decide) (by decide)).resolve_left hnq
    exact ⟨j, by omega, hm⟩

def H1 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67} : Finset ℕ), q ∣ r - 1) →
      (∀ q, q.Prime → q ≠ 2 → ¬ q ∣ r + 1) →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

def H2 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67} : Finset ℕ), q ∣ r - 1) →
      (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1) →
      (∀ q, q.Prime → q ≠ 2 → q ∣ r + 1 → 3^E + 1 < q) →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2.H2 := by
  classical
  intro ha hb E
  obtain ⟨A,hA⟩ := ha E
  obtain ⟨B,hB⟩ := hb E
  let C := 3^E + 1
  let bound := max A (max B (max 132 C))
  have leA : A ≤ bound := le_max_left _ _
  have leB : B ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have leSieve : 132 ≤ bound :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have leC : C ≤ bound :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨bound, ?_⟩
  intro n hn hu hc hd he r hr hr3 hrstart
  rcases finite_sieve hr with hs | ⟨j,hj,hm⟩
  · by_cases hsmall : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r+1 ∧ q ≤ C
    · obtain ⟨q,hq,hq2,hqd,hqle⟩ := hsmall
      exact ⟨q-2, (Nat.sub_le q 2).trans (hqle.trans leC), exit_from_odd_divisor hr hr3 hq hq2 hqd⟩
    · by_cases hodd : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r+1
      · have hlarge : ∀ q, q.Prime → q ≠ 2 → q ∣ r+1 → C < q := by
          intro q hq hq2 hqd
          exact lt_of_not_ge fun hqle => hsmall ⟨q,hq,hq2,hqd,hqle⟩
        obtain ⟨j,hj,hm⟩ := hB n hn hu hc hd he r hr hr3 hrstart hs hodd hlarge
        exact ⟨j, hj.trans leB, hm⟩
      · have hnone : ∀ q, q.Prime → q ≠ 2 → ¬ q ∣ r+1 :=
          fun q hq hq2 hqd => hodd ⟨q,hq,hq2,hqd⟩
        obtain ⟨j,hj,hm⟩ := hA n hn hu hc hd he r hr hr3 hrstart hs hnone
        exact ⟨j, hj.trans leA, hm⟩
  · exact ⟨j, hj.trans leSieve, hm⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2

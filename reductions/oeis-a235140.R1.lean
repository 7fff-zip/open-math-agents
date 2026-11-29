import OMAStatements.S_oeis_a235140

/-!
# Reduction of A235140 (the Agoh-Giuga congruence)

For a prime `p = 2k + 1`, von Staudt-Clausen gives `B_{2k} = I - 1/p - S` with `I` an integer
and `S` a sum of reciprocals of primes other than `p`. Hence `p B_{2k} + 1 = p (I - S)`, and
multiplying by the product `D` of those other primes gives `(p B_{2k} + 1) D = p M` with `M`
an integer. Since `p ∤ D`, `p` divides the numerator of `p B_{2k} + 1`. The case `n = 0` is
trivial. The converse (the Agoh-Giuga conjecture) is split by whether `2n + 1` is squarefree.
-/

namespace OMA.R_oeis_a235140_R1

open Finset

/-- No non-squarefree `2n + 1` satisfies the Agoh-Giuga congruence. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ Squarefree (2 * n + 1) →
    ((2 * (n : ℚ) + 1) * bernoulli (2 * n) + 1).num % (2 * (n : ℤ) + 1) ≠ 0

/-- A squarefree `2n + 1 > 1` satisfying the Agoh-Giuga congruence is prime. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Squarefree (2 * n + 1) →
    ((2 * (n : ℚ) + 1) * bernoulli (2 * n) + 1).num % (2 * (n : ℤ) + 1) = 0 →
      (2 * n + 1).Prime

theorem prime_dir (k : ℕ) (hp : (2 * k + 1).Prime) :
    ((2 * (k : ℚ) + 1) * bernoulli (2 * k) + 1).num % (2 * (k : ℤ) + 1) = 0 := by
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
  set x : ℚ := (2 * (k : ℚ) + 1) * bernoulli (2 * k) + 1 with hx
  set N : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set D : ℕ := ∏ q ∈ t, q with hDdef
  have hp0 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hxD : x * (D : ℚ) = (2 * (k : ℚ) + 1) * ((I : ℚ) * D - N) := by
    have hB : bernoulli (2 * k) = I - 1 / (2 * (k : ℚ) + 1) - ∑ q ∈ t, (1 : ℚ) / q := by
      have e : ((2 * k + 1 : ℕ) : ℚ) = 2 * (k : ℚ) + 1 := by push_cast; ring
      rw [hI, e]; ring
    have hDc : (D : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hDdef]; push_cast; rfl
    rw [hx, hB, ← hD, hDc]
    field_simp
    ring
  have hnum : (x.num : ℚ) * D = (2 * (k : ℚ) + 1) * ((I * D - N : ℤ) * x.den) := by
    have h1 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    rw [h1]
    push_cast
    linear_combination (x.den : ℚ) * hxD
  have hnumZ : x.num * D = (2 * (k : ℤ) + 1) * ((I * D - N) * x.den) := by exact_mod_cast hnum
  have hpZ : Prime (2 * (k : ℤ) + 1) := by
    have := Nat.prime_iff_prime_int.mp hp
    push_cast at this; exact this
  have hdvd : (2 * (k : ℤ) + 1) ∣ x.num * D := ⟨_, hnumZ⟩
  rcases hpZ.dvd_or_dvd hdvd with h | h
  · exact Int.emod_eq_zero_of_dvd h
  · exfalso
    have h' : (2 * k + 1) ∣ D := by
      have : ((2 * k + 1 : ℕ) : ℤ) ∣ (D : ℤ) := by push_cast; exact h
      exact Int.natCast_dvd_natCast.mp this
    rw [hDdef] at h'
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h'
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235140.main := by
  intro h1 h2 n
  constructor
  · intro h
    by_cases hn : n = 0
    · left; omega
    right
    by_cases hsq : Squarefree (2 * n + 1)
    · exact h2 n (by omega) hsq h
    · exact absurd h (h1 n (by omega) hsq)
  · rintro (h | hp)
    · have : n = 0 := by omega
      subst this
      simp
    · exact prime_dir n hp

end OMA.R_oeis_a235140_R1

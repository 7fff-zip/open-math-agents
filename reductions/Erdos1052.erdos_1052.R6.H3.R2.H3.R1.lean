import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2

/-! The unitary divisor product expresses the exponent of two, plus one, as a sum
of local valuations. A term above one must come from an odd exponent at a prime
congruent to seven modulo twelve. Grouping the terms by valuation lets the
bound on the size of each group depend on its valuation. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1

/-- Bound the powers of two dividing successors of primes in the class 7 modulo 12
that occur to odd exponent in a unitary perfect number prime to 15. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ p ∈ n.primeFactors, p % 12 = 7 → Odd (n.factorization p) →
      padicValNat 2 (p + 1) ≤ D

/-- At each fixed valuation, bound the number of exact prime powers whose
successors have that valuation. The bound may vary with the valuation. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (n.primeFactors.filter (fun p => padicValNat 2 (1 + p ^ n.factorization p) = j)).card ≤ B

lemma odd_cofactor {p : ℕ} (hp : Odd p) (k : ℕ) :
    ∃ c : ℕ, Odd c ∧ p ^ (2 * k + 1) + 1 = (p + 1) * c := by
  obtain ⟨s, hs⟩ := hp
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨c, ⟨t, ht⟩, hc⟩ := ih
    refine ⟨c + 2 * s * p ^ (2 * k + 1), ⟨t + s * p ^ (2 * k + 1), by rw [ht]; ring⟩, ?_⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    calc p ^ (2 * k + 1) * p ^ 2 + 1 =
        (p ^ (2 * k + 1) + 1) + (p + 1) * (2 * s * p ^ (2 * k + 1)) := by rw [hs]; ring
      _ = _ := by rw [hc]; ring

lemma square_mod_four (x : ℕ) : x * x % 4 ≠ 3 := by
  rw [Nat.mul_mod]
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases x % 4 <;> decide

lemma deep_component {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hm : ∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1)
    (h : 2 ≤ padicValNat 2 (1 + p ^ n.factorization p)) :
    p % 12 = 7 ∧ Odd (n.factorization p) ∧
      padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 (p + 1) := by
  have h4 : 4 ∣ 1 + p ^ n.factorization p :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (n := 1 + p ^ n.factorization p) (by omega)).mpr
      (by rwa [Nat.factorization_def _ Nat.prime_two])
  have he : Odd (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with ⟨k, hk⟩ | ho
    · rw [hk, pow_add] at h4
      have := square_mod_four (p ^ k)
      omega
    · exact ho
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := he
    rw [hk, pow_succ] at h4
    omega
  have hop := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have hv : padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 (p + 1) := by
    obtain ⟨k, hk⟩ := he
    obtain ⟨c, hco, hc⟩ := odd_cofactor hop k
    have hcm := Nat.odd_iff.mp hco
    rw [add_comm, hk, hc, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ c), add_zero]
  have hp4 : 4 ∣ p + 1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (n := p + 1) (by omega)).mpr
      (by rw [Nat.factorization_def _ Nat.prime_two, ← hv]; exact h)
  have hm3 := hm p hp hp2
  have hp3 : p % 3 = 1 := by
    by_contra hn
    by_cases hz : p % 3 = 0
    · obtain ⟨k, hk⟩ := he
      rw [hk, pow_succ, Nat.mul_mod, hz] at hm3
      simp at hm3
    · have ev := OMA.R_Erdos1052_erdos_1052_R6_H3_R2.even_exp_of_mod3_eq_two
          (by omega : p % 3 = 2) hm3
      exact (Nat.not_even_iff_odd.mpr he) ev
  exact ⟨by omega, he, hv⟩

lemma valuation_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) = 1 + padicValNat 2 n := by
  have he := congrArg (fun x : ℕ => x.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun p hp => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at he
  simpa only [Nat.factorization_def _ Nat.prime_two, padicValNat.self (by decide : 1 < 2)] using he

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2.H3 := by
  rintro ⟨D, hd⟩ hb
  choose B hB using hb
  let levels := Finset.range (max 1 D + 1)
  refine ⟨∑ j ∈ levels, B j * j, ?_⟩
  intro n hn _ _ hm hn5 _
  have hn3 : ¬ 3 ∣ n := by
    intro h3
    have hp : Nat.Prime 3 := by decide
    have hm3 := hm 3 (Nat.mem_primeFactors.mpr ⟨hp, h3, hn.2.ne'⟩) (by decide)
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' h3
    have hpow : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 hpos.ne'
    omega
  let v := fun p : ℕ => padicValNat 2 (1 + p ^ n.factorization p)
  have hlevels (p : ℕ) (hp : p ∈ n.primeFactors) : v p ∈ levels := by
    apply Finset.mem_range.mpr
    by_cases h : 2 ≤ v p
    · obtain ⟨hr, ho, hv⟩ := deep_component hp hm h
      have := hd n hn hn3 hn5 p hp hr ho
      change padicValNat 2 (1 + p ^ n.factorization p) < max 1 D + 1
      omega
    · omega
  have hsum : ∑ p ∈ n.primeFactors, v p ≤ ∑ j ∈ levels, B j * j := by
    rw [← Finset.sum_fiberwise_of_maps_to hlevels v]
    refine Finset.sum_le_sum fun j hj => ?_
    calc ∑ p ∈ n.primeFactors.filter (fun p => v p = j), v p =
        ∑ _p ∈ n.primeFactors.filter (fun p => v p = j), j :=
          Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ B j * j := by
        simpa only [v, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right j (hB j n hn hn3 hn5)
  have he : ∑ p ∈ n.primeFactors, v p = 1 + padicValNat 2 n := valuation_sum hn
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1

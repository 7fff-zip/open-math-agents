import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-! Finiteness from the distribution of binary valuations of the shifted simple primes. -/
-- Reduction Erdos1052.erdos_1052.R2.H2.R10.H2.R3 of step Erdos1052.erdos_1052.R2.H2.R10.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3

/-- At some fixed cutoff, the primes with small shift valuation account for
at least half of the binary valuation supplied by all simple primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ k : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S,p →
      (∑ p ∈ S, (1+p).factorization 2) ≤
        2 * ∑ p ∈ S.filter (fun p => (1+p).factorization 2 ≤ k), (1+p).factorization 2

/-- For each fixed modulus, bound the number of simple primes outside
the residue class of minus one modulo two to the power k+1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∀ k : ℕ, ∃ N : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S,p →
      (S.filter (fun p => (1+p).factorization 2 ≤ k)).card ≤ N

lemma binary_budget {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (h : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
       (∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S,p) :
    a+1 = (∏ q ∈ c.primeFactors, (1+q^c.factorization q)).factorization 2 +
      ∑ p ∈ S, (1+p).factorization 2 := by
  have hc0 : c ≠ 0 := by obtain ⟨i,hi⟩ := hc; omega
  have hc2 : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have hd : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 ha.ne'
  have ho : ¬2 ∣ (2:ℕ)^a+1 := by omega
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have dpos : 0 < D := Finset.prod_pos fun _ _ => by positivity
  have Qpos : 0 < ∏ p ∈ S, (1+p) := Finset.prod_pos fun _ _ => by omega
  have Ppos : 0 < ∏ p ∈ S,p := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have vS (p : ℕ) (hp : p ∈ S) : p.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2
    exact (hS p hp).2 (eq ▸ hd.mul_right c)
  rw [Core42255027.sigma_power_two_times ha hc hc0] at h
  change (2^a+1)*D*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S,p at h
  rw [← Nat.mul_assoc 2, ← pow_succ'] at h
  have v := congrArg (fun n : ℕ => n.factorization 2) h
  rw [Nat.factorization_mul (by positivity) Qpos.ne',
    Nat.factorization_mul (by positivity) dpos.ne',
    Nat.factorization_mul (by positivity) Ppos.ne',
    Nat.factorization_mul (by positivity) hc0] at v
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ho,
    Nat.factorization_eq_zero_of_not_dvd hc2, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply (g := fun p : ℕ => 1+p) (fun _ _ => by omega),
    Nat.factorization_prod_apply (g := fun p : ℕ => p) (fun p hp => (hS p hp).1.ne_zero),
    Finset.sum_congr rfl vS, Finset.sum_const_zero, add_zero, zero_add] using v.symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H2 := by
  intro tail count c hc powerful other
  obtain ⟨k, hk⟩ := tail c hc powerful other
  obtain ⟨N, hN⟩ := count c hc powerful other k
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  apply (Set.finite_Iic (D.factorization 2 + 2*(N*k))).subset
  rintro a ⟨ha,S,hcard,hsub,hS,bal⟩
  have mass := hk a S ha hcard hsub hS bal
  have size := hN a S ha hcard hsub hS bal
  let T := S.filter (fun p => (1+p).factorization 2 ≤ k)
  have bound : (∑ p ∈ T, (1+p).factorization 2) ≤ N*k := calc
    _ ≤ ∑ _p ∈ T, k := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    _ = T.card*k := by simp
    _ ≤ N*k := Nat.mul_le_mul_right k size
  change (∑ p ∈ S, (1+p).factorization 2) ≤ 2*(∑ p ∈ T, (1+p).factorization 2) at mass
  have budget := binary_budget (by omega : 0 < a) hc hS bal
  change a+1 = D.factorization 2 + _ at budget
  change a ≤ D.factorization 2 + 2*(N*k)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3

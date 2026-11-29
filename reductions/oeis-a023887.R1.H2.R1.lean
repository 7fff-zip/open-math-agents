import OMAReductions.R_oeis_a023887_R1

open scoped BigOperators

/-!
# Reduce A023887's prime-power case to prime geometric length

Credit: @Dolcruz

For n = q^e, sigma_n(n) is the geometric sum with base q^(q^e)
and length e+1. A prime geometric sum must have prime length: if
its length factors, the sum factors into two factors greater than one.
This removes every composite value of e+1.

H1 is the case of distinct primes q and e+1. H2 isolates e+1=q,
where the remaining expression is the cyclotomic value Phi_(q^q)(q).
-/

namespace OMA.R_oeis_a023887_R1_H2_R1


theorem length_le_geom {b n : ℕ} (hb : 1 ≤ b) : n ≤ (∑ i ∈ Finset.range n, b ^ i) := by
  calc
    n = ∑ _i ∈ Finset.range n, (1 : ℕ) := by simp
    _ ≤ (∑ i ∈ Finset.range n, b ^ i) := Finset.sum_le_sum fun i _ => Nat.one_le_pow i b hb

theorem geom_mul (b m n : ℕ) (hb : 1 < b) :
    (∑ i ∈ Finset.range (m * n), b ^ i) = (∑ i ∈ Finset.range m, b ^ i) * (∑ i ∈ Finset.range n, (b ^ m) ^ i) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < b - 1 by omega)
  calc
    (∑ i ∈ Finset.range (m*n), b ^ i) * (b-1) = b^(m*n)-1 := geom_sum_mul_of_one_le (by omega) _
    _ = (b^m)^n-1 := by rw [pow_mul]
    _ = (∑ i ∈ Finset.range n, (b^m) ^ i) * (b^m-1) := (geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by omega)) _).symm
    _ = (∑ i ∈ Finset.range n, (b^m) ^ i) * ((∑ i ∈ Finset.range m, b ^ i) * (b-1)) := by
      rw [show (∑ i ∈ Finset.range m, b ^ i) * (b-1) = b^m-1 from geom_sum_mul_of_one_le (by omega) m]
    _ = ((∑ i ∈ Finset.range m, b ^ i) * (∑ i ∈ Finset.range n, (b^m) ^ i)) * (b-1) := by ring

theorem prime_length {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n)
    (hprime : ((∑ i ∈ Finset.range n, b ^ i)).Prime) : n.Prime := by
  by_contra hnp
  obtain ⟨a, c, ha, hc, heq⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hnp
  have ha2 : 2 ≤ a := by
    by_contra h
    have hsmall : a=0 ∨ a=1 := by omega
    rcases hsmall with rfl | rfl <;> simp_all
  have hc2 : 2 ≤ c := by
    by_contra h
    have hsmall : c=0 ∨ c=1 := by omega
    rcases hsmall with rfl | rfl <;> simp_all
  have hga : 2 ≤ (∑ i ∈ Finset.range a, b ^ i) := ha2.trans (length_le_geom (by omega))
  have hgc : 2 ≤ (∑ i ∈ Finset.range c, (b^a) ^ i) := hc2.trans (length_le_geom (Nat.one_le_pow _ _ (by omega)))
  rw [← heq, geom_mul b a c hb] at hprime
  rcases Nat.prime_mul_iff.mp hprime with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem sigma_eq_geom (q e : ℕ) (hq : q.Prime) :
    ArithmeticFunction.sigma (q^e) (q^e) = (∑ i ∈ Finset.range (e+1), (q^(q^e)) ^ i) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hq]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm]

def H1 : Prop := ∀ q e : ℕ, q.Prime → 2 ≤ e → (e+1).Prime → q ≠ e+1 →
    ¬ (ArithmeticFunction.sigma (q^e) (q^e)).Prime

def H2 : Prop := ∀ q : ℕ, q.Prime → 3 ≤ q →
    ¬ (ArithmeticFunction.sigma (q^(q-1)) (q^(q-1))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a023887_R1.H2 := by
  intro h1 h2 q e hq he hprime
  have hlen : (e+1).Prime := by
    have hbase : 1 < q^(q^e) :=
      lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (Nat.pow_pos hq.pos).ne' q)
    exact prime_length hbase (by omega) (by rwa [← sigma_eq_geom q e hq])
  by_cases hne : q ≠ e+1
  · exact h1 q e hq he hlen hne hprime
  · have hqeq : q=e+1 := by omega
    have heq : e=q-1 := by omega
    rw [heq] at hprime
    exact h2 q hq (by omega) hprime

end OMA.R_oeis_a023887_R1_H2_R1

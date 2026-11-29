import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4

/-!
For a unitary perfect number with two-adic valuation a, the prime divisors of
1 + 2 ^ a each contribute at most two to the valuation of the unitary Euler
product. Their number is at most (a + 25) / 3. Thus a bound on the count of
the remaining primes and on their exceptional individual contributions suffices.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1

open Finset

private lemma fermat_prime_residue {a p : ℕ} (hp : p.Prime) (hd : p ∣ 1 + 2 ^ a) :
    p % 8 ≠ 7 := by
  intro h7
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have heq : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hns := hs.pow a
  rw [heq] at hns
  have := ZMod.exists_sq_eq_neg_one_iff.mp hns
  omega

/-- A power congruent to seven modulo eight must have base congruent to seven. -/
private lemma valuation_le_two {p e : ℕ} (hp : p % 8 ≠ 7) :
    (1 + p ^ e).factorization 2 ≤ 2 := by
  by_contra! h
  have hd : 8 ∣ 1 + p ^ e :=
    (Nat.pow_dvd_pow 2 (show 3 ≤ (1 + p ^ e).factorization 2 by omega)).trans
      (Nat.ordProj_dvd _ _)
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have heq : (p : ZMod 8) ^ e = -1 := by linear_combination hz
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [pow_add] at heq
    exact (by decide : ∀ x : ZMod 8, x * x ≠ -1) _ heq
  · rw [pow_succ, pow_mul] at heq
    have hbase : (p : ZMod 8) = -1 := by
      apply (by decide : ∀ x y : ZMod 8, y ^ 2 * x = -1 → x = -1) (p : ZMod 8)
        ((p : ZMod 8) ^ k)
      simpa only [← pow_mul, mul_comm k 2] using heq
    have := congrArg ZMod.val hbase
    change p % 8 = 7 at this
    exact hp this

/-- Each prime at least eight costs at least three binary digits in the radical. -/
private lemma fermat_prime_count (a : ℕ) :
    3 * (1 + 2 ^ a).primeFactors.card ≤ a + 25 := by
  let F := 1 + 2 ^ a
  let large := F.primeFactors.filter (fun p => 8 ≤ p)
  have hsub : large ⊆ F.primeFactors := filter_subset _ _
  have hprod : (∏ p ∈ large, p) ∣ F :=
    (prod_dvd_prod_of_subset large F.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd F)
  have hlower : (8 : ℕ) ^ large.card ≤ ∏ p ∈ large, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (mem_filter.mp hp).2
  have hexp : (2 : ℕ) ^ (3 * large.card) ≤ 2 ^ (a + 1) := calc
    _ = 8 ^ large.card := by rw [pow_mul]; rfl
    _ ≤ ∏ p ∈ large, p := hlower
    _ ≤ F := Nat.le_of_dvd (by dsimp [F]; positivity) hprod
    _ ≤ 2 ^ (a + 1) := by dsimp [F]; rw [pow_succ]; have := Nat.two_pow_pos a; omega
  have hlarge := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hexp
  have hsmall : F.primeFactors \ large ⊆ range 8 := by
    intro p hp
    obtain ⟨hF, hn⟩ := mem_sdiff.mp hp
    exact mem_range.mpr (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hF, h⟩))
  have hc := card_le_card hsmall
  rw [card_range, card_sdiff_of_subset hsub] at hc
  change 3 * F.primeFactors.card ≤ a + 25
  omega

/-- Bound the number of prime divisors outside the support of the forced divisor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors).card ≤ K

/-- Bound the individual Euler-factor valuations in the exceptional residue class. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 7 → (1 + p ^ n.factorization p).factorization 2 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4.H2 := by
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨3 * (K * max 2 D) + 50, ?_⟩
  intro n hn a _ _ hprimes
  let S := (1 + 2 ^ a).primeFactors
  let T := n.primeFactors \ S
  let v := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hsub : S ⊆ n.primeFactors := fun p hp => (hprimes p hp).1
  have hs : ∑ p ∈ S, v p ≤ S.card * 2 := by
    calc
      _ ≤ ∑ _p ∈ S, 2 := sum_le_sum fun p hp =>
        valuation_le_two (fermat_prime_residue (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp))
      _ = _ := by simp
  have ht : ∑ p ∈ T, v p ≤ K * max 2 D := by
    calc
      _ ≤ ∑ _p ∈ T, max 2 D := by
        apply sum_le_sum
        intro p hp
        by_cases h7 : p % 8 = 7
        · exact (hD n hn p (mem_sdiff.mp hp).1 h7).trans (le_max_right _ _)
        · exact (valuation_le_two h7).trans (le_max_left _ _)
      _ = T.card * max 2 D := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hK n hn)
  have hsum := congrArg (fun m : ℕ => m.factorization 2)
    (R_Erdos1052_erdos_1052_R3_H2_R4.unitary_perfect_balance hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two] at hsum
  change ∑ p ∈ n.primeFactors, v p = 1 + a at hsum
  have hsplit : (∑ p ∈ T, v p) + ∑ p ∈ S, v p = ∑ p ∈ n.primeFactors, v p :=
    sum_sdiff hsub
  have hc : 3 * S.card ≤ a + 25 := fermat_prime_count a
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1

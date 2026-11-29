import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1

/-!
For each odd prime power with even exponent, take the least prime divisor of
its successor divided by two. This prime is one modulo four. If it occurs for
two or more components, its square divides the unitary perfect number by the
balance equation. Thus a bound on the number of distinct such primes and a
bound on the number of components divisible by a fixed prime after adding one
give a uniform bound on the number of components.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2

/-- Bound the number of distinct least prime divisors of the odd cofactors. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    (S.image (fun q => ((1 + q ^ n.factorization q) / 2).minFac)).card ≤ K

/-- Bound the number of even-power components feeding one repeated prime
    divisor of n that is congruent to one modulo four. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → p ^ 2 ∣ n →
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q) ∧
        p ∣ 1 + q ^ n.factorization q)).card ≤ L

lemma least_cofactor_prime {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : 2 ≤ e) (hev : Even e) (hv : (1 + q ^ e).factorization 2 = 1) :
    let p := ((1 + q ^ e) / 2).minFac
    p.Prime ∧ p % 4 = 1 ∧ p ∣ 1 + q ^ e := by
  let m := (1 + q ^ e) / 2
  change m.minFac.Prime ∧ m.minFac % 4 = 1 ∧ m.minFac ∣ 1 + q ^ e
  have hpow := Nat.pow_le_pow_right hq.pos he
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hm : m ≠ 1 := by
    have : 9 ≤ q ^ 2 := by nlinarith
    dsimp [m]
    omega
  have hp := Nat.minFac_prime hm
  have htwo : 2 ∣ 1 + q ^ e := by
    obtain ⟨k, hk⟩ := (hq.odd_of_ne_two hq2).pow (n := e)
    exact ⟨k + 1, by omega⟩
  have hd : m ∣ 1 + q ^ e := ⟨2, (Nat.div_mul_cancel htwo).symm⟩
  have hpd := (Nat.minFac_dvd m).trans hd
  have hp2 : m.minFac ≠ 2 := by
    intro h
    have hmd := Nat.minFac_dvd m
    rw [h] at hmd
    have hfour : 2 ^ 2 ∣ 1 + q ^ e := by
      change 2 ∣ (1 + q ^ e) / 2 at hmd
      omega
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hfour
    omega
  refine ⟨hp, ?_, hpd⟩
  let : Fact m.minFac.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hev
  have hz := (ZMod.natCast_eq_zero_iff (1 + q ^ e) m.minFac).mpr hpd
  rw [hk, pow_add] at hz
  push_cast at hz
  have hs : ((q : ZMod m.minFac) ^ k) ^ 2 = -1 := by
    rw [sq]
    linear_combination hz
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
  omega

/-- Every component hit by p consumes at least one copy of p in the balance
    equation. For odd p these copies all divide n. -/
lemma pow_card_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (T : Finset ℕ) (hT : T ⊆ n.primeFactors)
    (hd : ∀ q ∈ T, p ∣ 1 + q ^ n.factorization q) : p ^ T.card ∣ n := by
  apply (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left _).dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
  calc
    p ^ T.card = ∏ _q ∈ T, p := by simp
    _ ∣ ∏ q ∈ T, (1 + q ^ n.factorization q) := Finset.prod_dvd_prod_of_dvd _ _ hd
    _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ hT

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨max 1 L * K, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
    Even (n.factorization q) ∧ (1 + q ^ n.factorization q).factorization 2 = 1 ∧
    ¬ 3 ∣ 1 + q ^ n.factorization q)
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / 2).minFac
  change S.card ≤ _
  have hproperties : ∀ q ∈ S, (f q).Prime ∧ f q % 4 = 1 ∧ f q ∣ 1 + q ^ n.factorization q := by
    intro q hq
    obtain ⟨hqmem, hq2, he, hev, hv, _⟩ := Finset.mem_filter.mp hq
    exact least_cofactor_prime (Nat.prime_of_mem_primeFactors hqmem) hq2 he hev hv
  apply (Finset.card_le_mul_card_image (f := f) S (max 1 L) ?_).trans
  · apply Nat.mul_le_mul_left
    apply le_trans _ (hK n hn)
    apply Finset.card_le_card
    apply Finset.image_subset_image
    intro q hq
    obtain ⟨hqmem, hq2, _, hev, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqmem, hq2, hev⟩
  · intro p hp
    obtain ⟨q₀, h₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hprime, hmod, _⟩ := hproperties q₀ h₀
    let T := S.filter (fun q => f q = f q₀)
    change T.card ≤ max 1 L
    by_cases hsmall : T.card ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    have hd : ∀ q ∈ T, f q₀ ∣ 1 + q ^ n.factorization q := by
      intro q hq
      obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hq
      exact hf ▸ (hproperties q hs).2.2
    have hpow := pow_card_dvd hn hprime (by omega) T
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hd
    have hsq := (pow_dvd_pow (f q₀) (by omega : 2 ≤ T.card)).trans hpow
    apply le_trans _ ((hL n hn (f q₀) hprime hmod hsq).trans (le_max_right _ _))
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hs, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqm, hq2, _, hev, _⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hqm, hq2, hev, hd q hq⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4
import Mathlib.FieldTheory.Finite.Basic

/-!
Prime divisors of the exponent and their witnesses among the factors of the seed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1

/-- Bound the primes shared by the exponent and a predecessor r-1 of a
non-core seed prime r. The bound depends only on the powerful core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      5 ≤ a → (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) →
      (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p →
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → ∀ l : ℕ, l.Prime → l ∣ a → l ∣ r - 1 → l ≤ B

/-- For each fixed odd prime l, bound the number of non-core seed primes
congruent to one modulo l when l divides the exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → ∀ l : ℕ, ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      l.Prime → l ≠ 2 → l ∣ a → 5 ≤ a → (∃ q ∈ c.primeFactors, q ∣ 2 ^ a + 1) →
      4 ≤ S.card → (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) →
      (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p →
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ l ∣ r - 1)).card ≤ K

/-- Write a = 2^t m with m odd. For each j from one
through v_l(a), a primitive divisor of 2^(2^(t+1) l^j) - 1 has order
2^(t+1) l^j, so it divides the seed and is one modulo l. These orders
are distinct. The Bang-Zsigmondy exception at order six costs one for l = 3. -/
def H3 : Prop :=
  ∀ a l : ℕ, 0 < a → l.Prime → l ≠ 2 →
    a.factorization l ≤ (if l = 3 then 1 else 0) +
      ((2 ^ a + 1).primeFactors.filter (fun r => l ∣ r - 1)).card

lemma two_valuation_lt {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ a + 1) :
    a.factorization 2 < (q - 1).factorization 2 := by
  have hgt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨hgt⟩
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact (Nat.le_of_dvd (by decide) hd2).not_gt hgt
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  let m := ordCompl[2] (q - 1)
  have hm : Odd m := by
    have h := Nat.not_dvd_ordCompl (n := q - 1) Nat.prime_two (by omega)
    change ¬ 2 ∣ m at h
    rw [Nat.odd_iff]
    omega
  by_contra! hle
  have hdvd : ordProj[2] (q - 1) ∣ a :=
    (pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd a 2)
  obtain ⟨u, hu⟩ := hdvd
  have heq : a * m = (q - 1) * u := by
    calc
      a * m = (ordProj[2] (q - 1) * m) * u := by rw [hu]; ac_rfl
      _ = (q - 1) * u := by rw [Nat.ordProj_mul_ordCompl_eq_self]
  apply ZMod.neg_one_ne_one (n := q)
  calc
    (-1 : ZMod q) = ((2 : ZMod q) ^ a) ^ m := by rw [hneg, hm.neg_one_pow]
    _ = ((2 : ZMod q) ^ (q - 1)) ^ u := by rw [← pow_mul, heq, pow_mul]
    _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one hn, one_pow]

lemma seed_prime_location {a c σ r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : c ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (bal : (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hr : r ∈ (2 ^ a + 1).primeFactors) : r ∈ c.primeFactors ∨ r ∈ S := by
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hr
  have h2 : r ≠ 2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_pow_self 2 ha.ne')).mpr hd)
  have htotal : r ∣ 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
    rw [← bal]
    exact (hd.mul_right _).mul_right _
  rcases hp.dvd_mul.mp htotal with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h)))
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp, h, hc⟩)
  · obtain ⟨p, hpS, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (hS p hpS)).mp hdiv ▸ hpS)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4.H1 := by
  classical
  intro hsize hcount hlayers c hodd hpow hcard σ _
  have hc : c ≠ 0 := by rintro rfl; exact hodd.not_two_dvd_nat (dvd_zero _)
  obtain ⟨B, hB⟩ := hsize c hodd hpow hcard
  choose K hK using hcount c hodd hpow hcard
  let M := max 3 (max c B)
  let E := fun l => c + c.primeFactors.card + 1 + K l
  let U := ∏ l ∈ Finset.range (M + 1), (l + 1) ^ E l
  apply (Set.finite_Iic U).subset
  intro a ha
  obtain ⟨ha5, hcoupled, S, hSc, hS, -, -, bal⟩ := ha
  have ha0 : 0 < a := by omega
  let F := (2 ^ a + 1).primeFactors
  have loc (r : ℕ) (hr : r ∈ F) := seed_prime_location ha0 hc (fun p hp => (hS p hp).1) bal hr
  have bounds (l : ℕ) (hl : l ∈ a.primeFactors) : l ≤ M ∧ a.factorization l ≤ E l := by
    obtain ⟨hlp, hla, -⟩ := Nat.mem_primeFactors.mp hl
    by_cases hl2 : l = 2
    · subst l
      obtain ⟨q, hqc, hq⟩ := hcoupled
      have hqd := Nat.dvd_of_mem_primeFactors hqc
      have hq2 : q ≠ 2 := fun e => hodd.not_two_dvd_nat (e ▸ hqd)
      have hv := two_valuation_lt (Nat.prime_of_mem_primeFactors hqc) hq2 hq
      have hqgt := (Nat.prime_of_mem_primeFactors hqc).two_le
      have hlt := Nat.factorization_lt 2 (n := q-1) (by omega)
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hqd
      dsimp [M, E]
      omega
    let T := F.filter (fun r => l ∣ r - 1)
    let V := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ l ∣ r - 1)
    have hT : T ⊆ c.primeFactors ∪ V := by
      intro r hr
      obtain ⟨hrF, hrl⟩ := Finset.mem_filter.mp hr
      rcases loc r hrF with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨h, Nat.dvd_of_mem_primeFactors hrF, hrl⟩)
    have hV : V.card ≤ K l := hK l a S hlp hl2 hla ha5 hcoupled hSc hS bal
    have hval : a.factorization l ≤ (if l = 3 then 1 else 0) + T.card :=
      hlayers a l ha0 hlp hl2
    have hcardT := (Finset.card_le_card hT).trans (Finset.card_union_le _ _)
    refine ⟨?_, by dsimp [E]; split_ifs at hval <;> omega⟩
    by_cases hl3 : l = 3
    · simp [hl3, M]
    rw [if_neg hl3, zero_add] at hval
    have hpos := (hlp.dvd_iff_one_le_factorization ha0.ne').mp hla
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hrF, hlr⟩ := Finset.mem_filter.mp hr
    rcases loc r hrF with h | h
    · have hrc := Nat.le_of_dvd (Nat.pos_of_ne_zero hc) (Nat.dvd_of_mem_primeFactors h)
      have hr2 := (Nat.prime_of_mem_primeFactors h).two_le
      have := Nat.le_of_dvd (show 0 < r - 1 by omega) hlr
      dsimp [M]
      omega
    · have := hB a S ha5 hcoupled hSc hS bal r h (Nat.dvd_of_mem_primeFactors hrF) l hlp hla hlr
      dsimp [M]
      omega
  change a ≤ U
  calc
    a = ∏ l ∈ a.primeFactors, l ^ a.factorization l := Nat.prod_primeFactors_pow_factorization ha0.ne'
    _ ≤ ∏ l ∈ a.primeFactors, (l + 1) ^ E l := by
      apply Finset.prod_le_prod' (fun l hl => ?_)
      exact (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (by omega) (bounds l hl).2)
    _ ≤ U := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · exact fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (bounds l hl).1)
      · intro l _ _
        exact Nat.one_le_pow _ _ (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1

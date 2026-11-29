import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1

/-! Follow a Mersenne prime above the fixed core sum through larger primes
whose shifts supply it. Stop at a prime dividing the binary seed or at
the first prime congruent to two modulo three. The latter endpoints
consume distinct copies of three in the balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1

open scoped Classical

/-- Count the seed divisors in residue class one reached by a path
from a large Mersenne prime through primes in residue class one. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      let edge := fun p r : ℕ => p % 3 = 1 ∧ r ∈ S ∧ p < r ∧ p ∣ r + 1
      let leaves := fun r => S.filter (fun p => U + 3 < p ∧
        p + 1 = 2 ^ (p + 1).log2 ∧ Relation.TransGen edge p r)
      (S.filter (fun r => r % 3 = 1 ∧ r ∣ 2 ^ a + 1 ∧ (leaves r).Nonempty)).card ≤ K

/-- Bound the number of large Mersenne primes reaching any single endpoint
along paths whose vertices before the endpoint are all one modulo three. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      let edge := fun p r : ℕ => p % 3 = 1 ∧ r ∈ S ∧ p < r ∧ p ∣ r + 1
      let leaves := fun r => S.filter (fun p => U + 3 < p ∧
        p + 1 = 2 ^ (p + 1).log2 ∧ Relation.TransGen edge p r)
      ∀ r ∈ S, U + 3 < r → (r % 3 = 2 ∨ r ∣ 2 ^ a + 1) → (leaves r).card ≤ K

/- The modular argument excluding Mersenne divisors of the binary seed
follows witeg4, as recorded in the merged reduction R2.H2.R3.H1.R2. -/
theorem mersenne_not_dvd_seed {q k a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hk : q + 1 = 2 ^ k) : ¬ q ∣ 2 ^ a + 1 := by
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hko := hkp.odd_of_ne_two hk2
  intro hd
  have hqz := ZMod.natCast_self q
  have he : (2 : ZMod q) ^ k = 1 := by
    simpa [hqz] using congrArg (fun t : ℕ => (t : ZMod q)) hk.symm
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hn : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have bad : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ k) ^ a := by simp [he]
    _ = ((2 : ZMod q) ^ a) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hko.neg_one_pow]
  have two : (2 : ZMod q) = 0 := by linear_combination bad
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

private lemma larger_supplier {a c U p : ℕ} {S : Finset ℕ}
    (hU : 0 < U) (hpU : U < p) (hS : ∀ q ∈ S, q.Prime ∧ Odd q)
    (hp : p ∈ S) (hseed : ¬ p ∣ 2 ^ a + 1)
    (E : ((2 ^ a + 1) * U) * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    ∃ q ∈ S, p < q ∧ p ∣ q + 1 := by
  have hpr := (hS p hp).1
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) (2 * (2 ^ a * c))
  change p ∣ 2 * (2 ^ a * c) * ∏ q ∈ S, q at hd
  rw [← E] at hd
  have hleft : ¬ p ∣ (2 ^ a + 1) * U := fun h =>
    (hpr.dvd_mul.mp h).elim hseed (fun d => (not_le_of_gt hpU) (Nat.le_of_dvd hU d))
  obtain ⟨q, hq, hdiv⟩ := (hpr.prime.dvd_finsetProd_iff _).mp ((hpr.dvd_mul.mp hd).resolve_left hleft)
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + q) hdiv
  have hne : p ≠ q := by
    rintro rfl
    exact hpr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hdiv)
  obtain ⟨i, hi⟩ := (hS p hp).2
  obtain ⟨j, hj⟩ := (hS q hq).2
  exact ⟨q, hq, by omega, by simpa only [Nat.add_comm] using hdiv⟩

private lemma endpoint {a c U x : ℕ} {S : Finset ℕ}
    (hU : 0 < U) (hS : ∀ q ∈ S, q.Prime ∧ Odd q)
    (E : ((2 ^ a + 1) * U) * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q)
    (hx : x ∈ S) (hlarge : U + 3 < x) (hmod : x % 3 = 1)
    (hpow : x + 1 = 2 ^ (x + 1).log2) :
    let edge := fun p r : ℕ => p % 3 = 1 ∧ r ∈ S ∧ p < r ∧ p ∣ r + 1
    ∃ r ∈ S, x < r ∧ (r % 3 = 2 ∨ r ∣ 2 ^ a + 1) ∧ Relation.TransGen edge x r := by
  classical
  intro edge
  let T := S.filter (fun r => x < r ∧ Relation.TransGen edge x r)
  obtain ⟨y, hy, hxy, hd⟩ := larger_supplier hU (by omega : U < x) hS hx
    (mersenne_not_dvd_seed (hS x hx).1 (by omega) hpow) E
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hy, hxy, .single ⟨hmod, hy, hxy, hd⟩⟩
  let r := T.max' ⟨y, hyT⟩
  have hrT : r ∈ T := T.max'_mem _
  obtain ⟨hr, hxr, hpath⟩ := Finset.mem_filter.mp hrT
  refine ⟨r, hr, hxr, ?_, hpath⟩
  by_contra! hn
  have h3 : ¬ 3 ∣ r := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS r hr).1).mp d
    omega
  have hrmod : r % 3 = 1 := by omega
  obtain ⟨z, hz, hrz, hdz⟩ := larger_supplier hU (by omega : U < r) hS hr hn.2 E
  have hzT : z ∈ T := Finset.mem_filter.mpr
    ⟨hz, lt_trans hxr hrz, hpath.tail ⟨hrmod, hz, hrz, hdz⟩⟩
  exact (not_le_of_gt hrz) (T.le_max' _ hzT)

private lemma exceptional_count {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hU : 3 ∣ U) (hS : ∀ p ∈ S, p.Prime)
    (E : ((2 ^ a + 1) * U) * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    (S.filter (fun r => r % 3 = 2)).card ≤ c.factorization 3 := by
  let B := S.filter (fun r => r % 3 = 2)
  have hB : 3 ^ B.card ∣ ∏ q ∈ S, (1 + q) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun q (h : q ∈ B) => by
      have := (Finset.mem_filter.mp h).2
      omega)).trans (Finset.prod_dvd_prod_of_subset B S (fun q => 1 + q) (Finset.filter_subset _ _))
  have hd := mul_dvd_mul (hU.mul_left (2 ^ a + 1)) hB
  rw [← pow_succ', E, show 2 * (2 ^ a * c) * (∏ q ∈ S, q) =
    2 ^ (a + 1) * (c * ∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hd
  have hP := Finset.prod_ne_zero_iff.mpr (fun q (h : q ∈ S) => (hS q h).ne_zero)
  have hv := (Nat.prime_three.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.two_pow_pos _).ne' (mul_ne_zero hc hP))).mp hd
  have h2 : ¬ 3 ∣ 2 ^ (a+1) := fun d =>
    (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' (mul_ne_zero hc hP), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add, Nat.factorization_mul hc hP,
    Finsupp.add_apply, Nat.factorization_prod (fun p h => (hS p h).ne_zero),
    Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p h => by
      rw [(hS p h).factorization, Finsupp.single_apply]), Finset.sum_ite_eq'] at hv
  change B.card ≤ _
  split_ifs at hv <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.H1 := by
  classical
  intro roots width c hc powerful U hthree hmass
  obtain ⟨K, hK⟩ := roots c hc powerful hthree hmass
  obtain ⟨W, hW⟩ := width c hc powerful hthree hmass
  refine ⟨U + 4 + (K + c.factorization 3) * W, ?_⟩
  intro a S ha hcard hp E
  let edge := fun p r : ℕ => p % 3 = 1 ∧ r ∈ S ∧ p < r ∧ p ∣ r + 1
  let leaves := fun r => S.filter (fun p => U + 3 < p ∧
    p + 1 = 2 ^ (p + 1).log2 ∧ Relation.TransGen edge p r)
  let A := S.filter (fun r => r % 3 = 1 ∧ r ∣ 2 ^ a + 1 ∧ (leaves r).Nonempty)
  let B := S.filter (fun r => r % 3 = 2)
  let R := (A ∪ B).filter (fun r => U + 3 < r)
  have hA : A.card ≤ K := hK a S ha hcard hp E
  have hB : B.card ≤ c.factorization 3 := exceptional_count hc.pos.ne' hthree (fun p h => (hp p h).1) E
  have hR : R.card ≤ K + c.factorization 3 :=
    (Finset.card_filter_le _ _).trans ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB))
  have hwidth (r : ℕ) (hr : r ∈ R) : (leaves r).card ≤ W := by
    obtain ⟨h, hl⟩ := Finset.mem_filter.mp hr
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨hs, _, hd, _⟩ := Finset.mem_filter.mp h
      exact hW a S ha hcard hp E r hs hl (Or.inr hd)
    · obtain ⟨hs, hm⟩ := Finset.mem_filter.mp h
      exact hW a S ha hcard hp E r hs hl (Or.inl hm)
  have hU : 0 < U := Finset.prod_pos fun _ _ => by omega
  have hs (q : ℕ) (hq : q ∈ S) : q.Prime ∧ Odd q := by
    refine ⟨(hp q hq).1, (hp q hq).1.odd_of_ne_two ?_⟩
    rintro rfl
    exact (hp 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have cover : S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2) ⊆
      Finset.range (U + 4) ∪ R.biUnion leaves := by
    intro p h
    obtain ⟨hpS, hm, hpow⟩ := Finset.mem_filter.mp h
    by_cases hl : U + 3 < p
    · obtain ⟨r, hr, hpr, hstop, path⟩ := endpoint hU hs E hpS hl hm hpow
      have hleaf : p ∈ leaves r := Finset.mem_filter.mpr ⟨hpS, hl, hpow, path⟩
      apply Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, ?_, hleaf⟩)
      apply Finset.mem_filter.mpr
      refine ⟨?_, lt_trans hl hpr⟩
      by_cases h2 : r % 3 = 2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h2⟩)
      · have h3 : ¬ 3 ∣ r := fun d => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hs r hr).1).mp d
          omega
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hr, by omega, hstop.resolve_left h2, ⟨p, hleaf⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (by simp) ((Finset.card_biUnion_le_card_mul R leaves W hwidth).trans
      (Nat.mul_le_mul_right W hR))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1

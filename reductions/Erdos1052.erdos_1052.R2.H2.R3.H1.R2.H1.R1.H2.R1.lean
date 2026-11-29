import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1

/-!
# Direct seed suppliers of Mersenne primes

The sum of the odd core's prime valuations bounds how many simple primes
can contribute to the core via their successors. Every remaining direct
seed supplier has an odd successor part made of distinct simple primes.
If that part is a single Mersenne prime above three, the successor has
odd two-adic valuation. The two steps count single and multiple factors.

Credit: @Payday1sNTtomorr0wX
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1

open scoped BigOperators

private theorem factorization_prod_distinct_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply fun p hp => (hS p hp).ne_zero]
  calc
    _ = ∑ p ∈ S, if r = p then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).factorization, Finsupp.single_apply]
      simp only [eq_comm]
    _ = _ := Finset.sum_ite_eq S r (fun _ => 1)

private theorem odd_prime_supply_balance {b u s : ℕ} {S : Finset ℕ}
    (hb : b ≠ 0) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime) (hs2 : s ≠ 2)
    (E : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p) :
    u.factorization s + (∑ p ∈ S, (p + 1).factorization s) =
      b.factorization s + if s ∈ S then 1 else 0 := by
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hval := congrArg (fun n : ℕ => n.factorization s) E
  rw [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (mul_ne_zero two_ne_zero hb) hprod_ne,
    Nat.factorization_mul two_ne_zero hb, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply fun _ _ => Nat.succ_ne_zero _,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hs2, zero_add,
    factorization_prod_distinct_primes hS] at hval
  exact hval

private theorem simple_sources_to_core_le_core_valuation_sum {b u : ℕ} {S T : Finset ℕ}
    (hb : b ≠ 0) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) (hT : T ⊆ S)
    (hsource : ∀ r ∈ T, ∃ s ∈ b.primeFactors.erase 2, s ∣ r + 1)
    (E : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p) :
    T.card ≤ ∑ s ∈ b.primeFactors.erase 2, b.factorization s := by
  classical
  let C := b.primeFactors.erase 2
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs := mul_ne_zero (mul_ne_zero two_ne_zero hb) hprod_ne
  have hu : u ≠ 0 := fun h => hrhs (by simpa [h] using E.symm)
  have hcapacity (s : ℕ) (hs : s ∈ C) : (∑ p ∈ S, (p + 1).factorization s) ≤ b.factorization s := by
    obtain ⟨hs2, hs_mem⟩ := Finset.mem_erase.mp hs
    have hs_not_simple : s ∉ S := fun h => (hS s h).2 (Nat.dvd_of_mem_primeFactors hs_mem)
    have hbal := odd_prime_supply_balance hb hu (fun p hp => (hS p hp).1) hs2 E
    rw [if_neg hs_not_simple, add_zero] at hbal
    omega
  calc
    T.card = ∑ _r ∈ T, 1 := by simp
    _ ≤ ∑ r ∈ T, ∑ s ∈ C, (r + 1).factorization s := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨s, hs, hd⟩ := hsource r hr
      have hs_prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs)
      exact ((hs_prime.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp hd).trans
        (Finset.single_le_sum (f := fun s => (r + 1).factorization s) (fun _ _ => Nat.zero_le _) hs)
    _ = ∑ s ∈ C, ∑ r ∈ T, (r + 1).factorization s := Finset.sum_comm
    _ ≤ ∑ s ∈ C, b.factorization s := by
      refine Finset.sum_le_sum fun s hs => ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _)).trans
        (hcapacity s hs)

private theorem simple_sources_to_fixed_odd_core_le_total_valuation {a c u : ℕ} {S T : Finset ℕ}
    (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (hT : T ⊆ S)
    (hsource : ∀ r ∈ T, ∃ s ∈ c.primeFactors, s ∣ r + 1)
    (E : u * (∏ p ∈ S, (p + 1)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    T.card ≤ ∑ s ∈ c.primeFactors, c.factorization s := by
  have hc_ne : c ≠ 0 := by
    obtain ⟨m, hm⟩ := hc
    omega
  have htwo_pow_ne : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne2 (s : ℕ) (hs : s ∈ c.primeFactors) : s ≠ 2 := by
    intro heq
    exact Nat.not_even_iff_odd.mpr hc (even_iff_two_dvd.mpr (heq ▸ Nat.dvd_of_mem_primeFactors hs))
  have hcore : ((2 ^ a * c).primeFactors.erase 2) = c.primeFactors := by
    rw [Nat.primeFactors_mul htwo_pow_ne hc_ne]
    ext s
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hs2, hs | hs⟩
      · have hp := Nat.prime_of_mem_primeFactors hs
        have hd := hp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hs)
        exact (hs2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)).elim
      · exact hs
    · exact fun hs => ⟨hne2 s hs, Or.inr hs⟩
  have hcapacity := simple_sources_to_core_le_core_valuation_sum
    (mul_ne_zero htwo_pow_ne hc_ne) hS hT (fun r hr => by simpa only [hcore] using hsource r hr) E
  rw [hcore] at hcapacity
  refine hcapacity.trans_eq (Finset.sum_congr rfl fun s hs => ?_)
  rw [Nat.factorization_mul htwo_pow_ne hc_ne, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (hne2 s hs), zero_add]

/-- A Mersenne prime beyond three is one modulo three. -/
private lemma mersenne_prime_eq_one_mod_three {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hm : ordCompl[2] (1 + q) = 1) : (q : ZMod 3) = 1 := by
  let t := (1 + q).factorization 2
  have hqt : 2 ^ t = 1 + q := by
    simpa only [hm, mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have ht : Odd t := by
    by_contra hnot
    obtain ⟨m, hm⟩ := Nat.even_or_odd t |>.resolve_right hnot
    have hm2 : 2 ≤ m := by
      by_contra! hsmall
      interval_cases m <;> simp_all
      omega
    have hbig : 4 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right two_pos hm2
    have hd : (2 : ℕ) ^ m - 1 ∣ q := by
      have h := Nat.pow_sub_one_dvd_pow_sub_one 2 (show m ∣ t from ⟨2, by omega⟩)
      simpa only [hqt, Nat.add_sub_cancel_left] using h
    have hlt : (2 : ℕ) ^ m - 1 < q := by
      have hsq : ((2 : ℕ) ^ m) ^ 2 = 1 + q := by
        rw [← pow_mul, show m * 2 = t by omega, hqt]
      have hlt := lt_self_pow₀ (by omega : 1 < (2 : ℕ) ^ m) (m := 2) (by decide)
      rw [hsq] at hlt
      omega
    exact (Nat.prime_def_lt'.mp hq).2 _ (by omega) hlt hd
  have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) hqt
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
  have hpow : (2 : ZMod 3) ^ t = 1 + 1 := by
    rw [show (2 : ZMod 3) = -1 by decide, ht.neg_one_pow]
    decide
  exact add_left_cancel (hcast.symm.trans hpow)

/-- With a single odd factor that is a Mersenne prime, the supplier has
odd two-adic valuation in its successor. -/
private lemma single_mersenne_supplier_odd_valuation {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : 3 < q)
    (hm : ordCompl[2] (1 + q) = 1) (hcompl : ordCompl[2] (1 + p) = q) :
    Odd ((1 + p).factorization 2) := by
  let j := (1 + p).factorization 2
  have hshape : 2 ^ j * q = 1 + p := by
    simpa only [hcompl] using Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  by_contra hn
  have hje := (Nat.even_or_odd j).resolve_right hn
  have h2pow : (2 : ZMod 3) ^ j = 1 := by
    rw [show (2 : ZMod 3) = -1 by decide, hje.neg_one_pow]
  have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) hshape
  have hpz : (p : ZMod 3) = 0 := by
    apply add_left_cancel (a := 1)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, h2pow,
      mersenne_prime_eq_one_mod_three hq hq3 hm, one_mul, add_zero] using hcast.symm
  have hp_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    ((ZMod.natCast_eq_zero_iff p 3).mp hpz)
  have hp_shape : 4 = 2 ^ j * q := by simpa only [← hp_eq] using hshape.symm
  have hdiv : q ∣ 4 := by rw [hp_shape]; exact dvd_mul_left q (2 ^ j)
  have hq_two := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (hq.dvd_of_dvd_pow (by simpa using hdiv : q ∣ (2 : ℕ) ^ 2))
  omega

/-- For a supplier whose successor has no core factor, any second odd
factor of the successor is a distinct simple prime. -/
private lemma successor_complement_or_two_simple_children {a c u p q : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hp : p ∈ S) (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ 1 + p)
    (hS : ∀ r ∈ S, r.Prime)
    (hdisj : ∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p)
    (E : u * (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * ∏ r ∈ S, r) :
    ordCompl[2] (1 + p) = q ∨ ∃ r ∈ S, r ≠ q ∧ q * r ∣ 1 + p := by
  classical
  let b := 2 ^ a * c
  have E' : u * (∏ r ∈ S, (r + 1)) = (2 * b) * ∏ r ∈ S, r := by
    simpa only [Nat.add_comm 1] using E
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun r hr => (hS r hr).ne_zero
  have hrhs := mul_ne_zero (mul_ne_zero two_ne_zero hb) hprod_ne
  have hu : u ≠ 0 := fun h => hrhs (by simpa only [h, zero_mul] using E'.symm)
  have hcap (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ 1 + p) :
      r ∈ S ∧ (1 + p).factorization r ≤ 1 := by
    have hrb : ¬ r ∣ b := by
      intro hd
      rcases hr.dvd_mul.mp hd with hd | hd
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd))
      · exact hdisj r (Nat.mem_primeFactors.mpr ⟨hr, hd, hc⟩) hrd
    have hval := odd_prime_supply_balance hb hu hS hr2 E'
    rw [Nat.factorization_eq_zero_of_not_dvd hrb, zero_add] at hval
    have hpos : 0 < (1 + p).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hrd
    have hle : (1 + p).factorization r ≤ ∑ s ∈ S, (s + 1).factorization r := by
      simpa only [Nat.add_comm] using
        (Finset.single_le_sum (f := fun s : ℕ => (s + 1).factorization r)
          (fun _ _ => Nat.zero_le _) hp)
    have hmem : r ∈ S := by
      by_contra! hn
      rw [if_neg hn] at hval
      omega
    rw [if_pos hmem] at hval
    exact ⟨hmem, by omega⟩
  by_cases h : ordCompl[2] (1 + p) = q
  · exact Or.inl h
  · right
    have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have hdiv : q ∣ ordCompl[2] (1 + p) := by
      apply (hcop.pow_right ((1 + p).factorization 2)).dvd_of_dvd_mul_left
      rwa [Nat.ordProj_mul_ordCompl_eq_self]
    obtain ⟨m, hm⟩ := hdiv
    have hm1 : m ≠ 1 := by intro heq; exact h (by rw [hm, heq, mul_one])
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hm1
    have hqr_odd : q * r ∣ ordCompl[2] (1 + p) := hm ▸ Nat.mul_dvd_mul_left q hrd
    have hqr : q * r ∣ 1 + p := hqr_odd.trans (Nat.ordCompl_dvd _ _)
    have hr_odd : r ∣ ordCompl[2] (1 + p) := (dvd_mul_left r q).trans hqr_odd
    have hrd' : r ∣ 1 + p := hr_odd.trans (Nat.ordCompl_dvd _ _)
    have hr2 : r ≠ 2 := by
      intro heq
      exact (Nat.not_dvd_ordCompl Nat.prime_two (by positivity : 1 + p ≠ 0)) (heq ▸ hr_odd)
    have hne : r ≠ q := by
      intro heq
      have hsq : q ^ 2 ∣ 1 + p := by simpa only [heq, pow_two] using hqr
      have hval := (hq.pow_dvd_iff_le_factorization (by positivity)).mp hsq
      have hle := (hcap q hq hq2 hqd).2
      omega
    exact ⟨r, (hcap r hr hr2 hrd').1, hne, hqr⟩

/-- Count seed suppliers with just one odd prime factor in their successor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        Odd ((1 + p).factorization 2) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ ordCompl[2] (1 + p) = q)).card ≤ B

/-- Count seed suppliers with a second distinct simple prime factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          ∃ r ∈ S, r ≠ q ∧ q * r ∣ 1 + p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H2 := by
  classical
  intro hone hmany c hc hpower
  obtain ⟨K, hK⟩ := hone c hc hpower
  obtain ⟨L, hL⟩ := hmany c hc hpower
  let W := ∑ r ∈ c.primeFactors, c.factorization r
  refine ⟨∅, W + K + L, by simp, ?_⟩
  intro a S b u ha hsize hinterval hp hbalance
  have hc_pos : 0 < c := by
    obtain ⟨m, hm⟩ := hc
    omega
  let occupied (p : ℕ) :=
    (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty
  let avoided (p : ℕ) := ∀ r ∈ c.primeFactors, ¬ r ∣ 1 + p
  let all := S.filter (fun p => occupied p ∧ p ∣ 2 ^ a + 1)
  let feeders := S.filter (fun p => ∃ r ∈ c.primeFactors, r ∣ 1 + p)
  let single := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ avoided p ∧
    Odd ((1 + p).factorization 2) ∧
    ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ ordCompl[2] (1 + p) = q)
  let branches := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ avoided p ∧
    ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
      ∃ r ∈ S, r ≠ q ∧ q * r ∣ 1 + p)
  have hfeeders : feeders.card ≤ W :=
    simple_sources_to_fixed_odd_core_le_total_valuation hc hp (Finset.filter_subset _ _)
      (fun p hp => by simpa only [Nat.add_comm 1] using (Finset.mem_filter.mp hp).2)
      (by simpa only [Nat.add_comm 1] using hbalance)
  have hsingle : single.card ≤ K := hK a S ha hsize hinterval hp hbalance
  have hbranches : branches.card ≤ L := hL a S ha hsize hinterval hp hbalance
  have hcover : all ⊆ (feeders ∪ single) ∪ branches := by
    intro p h
    obtain ⟨hpmem, hocc, hseed⟩ := Finset.mem_filter.mp h
    by_cases hfeeder : ∃ r ∈ c.primeFactors, r ∣ 1 + p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpmem, hfeeder⟩))
    have havoid : avoided p := fun r hr hd => hfeeder ⟨r, hr, hd⟩
    obtain ⟨q, hq⟩ := hocc
    obtain ⟨hqmem, hq3, hM, hqd⟩ := Finset.mem_filter.mp hq
    have hq_prime := (hp q hqmem).1
    rcases successor_complement_or_two_simple_children (a := a) hc_pos.ne' hpmem hq_prime
        (by omega) hqd (fun r hr => (hp r hr).1) havoid hbalance with heq | hchildren
    · have hodd := single_mersenne_supplier_odd_valuation (hp p hpmem).1 hq_prime hq3 hM heq
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpmem, hseed, havoid, hodd, q, hqmem, hq3, hM, heq⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpmem, hseed, havoid, q, hqmem, hq3, hM, hchildren⟩)
  have hcount : all.card ≤ W + K + L := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hfeeders hsingle)) hbranches))
  simpa only [all, occupied, Finset.notMem_empty, false_implies, implies_true, and_true] using hcount

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R1

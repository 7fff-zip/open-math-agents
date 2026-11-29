import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1

/-!
Bound the second prime by the prime-power abundancy product, then bound the
small primes and the exponent of three in each surviving case. Primitive
abundance further restricts the case where five, seven and nine divide n.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1

open scoped BigOperators

private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  unfold ceiling
  exact div_nonneg (by positivity) (sub_nonneg.mpr h)

private theorem ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have ppos : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have qpos : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have pq : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr qpos) (sub_pos.mpr ppos)]
  nlinarith only [pq]

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have ppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos ppos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem tailIndex_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private theorem tailBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (tailIndex_nonneg n ps) (ceiling_nonneg hb.1)

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      ((n.primeFactors.sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have castProduct : (n : ℚ) =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]
  rw [← castProduct]

private theorem exceedsTailBound {n : ℕ} (ha : n.Abundant) {ps bs : List ℕ}
    (hs : n.primeFactors.sort = 3 :: ps)
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) {a : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a) :
    2 < a * (bs.map ceiling).prod := by
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_cons, List.prod_cons] at hi
  exact hi.trans_le (mul_le_mul h3 (tailBound n h)
    (tailIndex_nonneg n ps) ((powerIndex_nonneg 3 _).trans h3))

private theorem oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem prime_ge_17 {p : ℕ} (hp : p.Prime) (h : 15 ≤ p) : 17 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_23 {p : ℕ} (hp : p.Prime) (h : 21 ≤ p) : 23 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_29 {p : ℕ} (hp : p.Prime) (h : 25 ≤ p) : 29 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_37 {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) : 37 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_41 {p : ℕ} (hp : p.Prime) (h : 39 ≤ p) : 41 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem sixBounds {a b c d e f q r s t u v : ℕ}
    (hq : 2 ≤ a ∧ a ≤ q) (hr : 2 ≤ b ∧ b ≤ r) (hs : 2 ≤ c ∧ c ≤ s)
    (ht : 2 ≤ d ∧ d ≤ t) (hu : 2 ≤ e ∧ e ≤ u) (hv : 2 ≤ f ∧ f ≤ v) :
    List.Forall₂ (fun lower p => 2 ≤ lower ∧ lower ≤ p) [a, b, c, d, e, f] [q, r, s, t, u, v] :=
  .cons hq (.cons hr (.cons hs (.cons ht (.cons hu (.cons hv .nil)))))

private theorem supportCases {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7) :
    (5 ∣ n ∧ (n.factorization 3 = 1 → ∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n)) ∨
    (¬ 5 ∣ n ∧ 7 ∣ n ∧
      (∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n) ∧
      (n.factorization 3 = 1 → 11 ∣ n ∨ 13 ∣ n)) ∨
    (¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧ 11 ∣ n ∧ 2 ≤ n.factorization 3 ∧
      (∃ p ∈ ({13, 17, 19} : Finset ℕ), p ∣ n) ∧
      (n.factorization 3 = 2 → 13 ∣ n)) ∨
    (¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧ ¬ 11 ∣ n ∧ 13 ∣ n ∧ 3 ≤ n.factorization 3 ∧
      17 ∣ n ∧ 19 ∣ n ∧ (23 ∣ n ∨ 29 ∣ n)) := by
  have mem {p : ℕ} (hp : p ∈ n.primeFactors.sort) : p.Prime ∧ p ∣ n ∧ Odd p := by
    have hmem : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hmem
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hd, ho.of_dvd_nat hd⟩
  have inSort {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩)
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hc
  obtain ⟨p, ps, hpList, hpLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨q, qs, hqList, hqLen⟩ := List.length_eq_succ_iff.mp hpLen
  obtain ⟨r, rs, hrList, hrLen⟩ := List.length_eq_succ_iff.mp hqLen
  obtain ⟨s, ss, hsList, hsLen⟩ := List.length_eq_succ_iff.mp hrLen
  obtain ⟨t, ts, htList, htLen⟩ := List.length_eq_succ_iff.mp hsLen
  obtain ⟨u, us, huList, huLen⟩ := List.length_eq_succ_iff.mp htLen
  obtain ⟨v, vs, hvList, hvLen⟩ := List.length_eq_succ_iff.mp huLen
  have hs : n.primeFactors.sort = [p, q, r, s, t, u, v] := by
    rw [← hpList, ← hqList, ← hrList, ← hsList, ← htList, ← huList, ← hvList,
      List.length_eq_zero_iff.mp hvLen]
  have hp := mem (p := p) (by simp [hs])
  have hq := mem (p := q) (by simp [hs])
  have hr := mem (p := r) (by simp [hs])
  have hsp := mem (p := s) (by simp [hs])
  have ht := mem (p := t) (by simp [hs])
  have hu := mem (p := u) (by simp [hs])
  have hv := mem (p := v) (by simp [hs])
  have hsort := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at hsort
  have pmin : 3 ≤ p := by
    have := hp.1.two_le
    obtain ⟨a, ha⟩ := hp.2.2
    omega
  have hhead : p = 3 := by
    have hmem := inSort Nat.prime_three h3
    by_contra hne
    have htail : 3 ∈ [q, r, s, t, u, v] := by simpa [hs, Ne.symm hne] using hmem
    exact (not_lt_of_ge pmin) ((List.pairwise_cons.mp hsort).1 3 htail)
  subst p
  have hq5 := oddGap (by decide : Odd 3) hq.2.2 ((List.pairwise_cons.mp hsort).1 q (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hqr := oddGap hq.2.2 hr.2.2 ((List.pairwise_cons.mp hsort).1 r (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hrs := oddGap hr.2.2 hsp.2.2 ((List.pairwise_cons.mp hsort).1 s (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hst := oddGap hsp.2.2 ht.2.2 ((List.pairwise_cons.mp hsort).1 t (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have htu := oddGap ht.2.2 hu.2.2 ((List.pairwise_cons.mp hsort).1 u (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have huv := oddGap hu.2.2 hv.2.2 ((List.pairwise_cons.mp hsort).1 v (by simp))
  have hval : 0 < n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3
  have oneIndex (h : n.factorization 3 = 1) : powerIndex 3 (n.factorization 3) ≤ 4 / 3 := by
    norm_num [h, powerIndex, Finset.sum_range_succ]
  have twoIndex (h : n.factorization 3 = 2) : powerIndex 3 (n.factorization 3) ≤ 13 / 9 := by
    norm_num [h, powerIndex, Finset.sum_range_succ]
  have fullIndex : powerIndex 3 (n.factorization 3) ≤ 3 / 2 := by
    have h := powerIndex_le_ceiling (show 2 ≤ 3 by decide) (n.factorization 3)
    norm_num [ceiling] at h
    exact h
  have noSmallerPrime {a : ℕ} (hap : a.Prime) (ha3 : 3 < a) (haq : a < q) : ¬ a ∣ n := by
    intro hd
    have hm := inSort hap hd
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have qPrime := hq.1
  have rPrime := hr.1
  have sPrime := hsp.1
  have tPrime := ht.1
  by_cases he5 : q = 5
  · subst q
    left
    refine ⟨hq.2.1, fun he => ⟨r, ?_, hr.2.1⟩⟩
    have hr7 : 7 ≤ r := by omega
    have hr23 : r < 23 := by
      by_contra! hlarge
      have hs29 := prime_ge_29 sPrime (by omega)
      have h := exceedsTailBound ha hs (bs := [5, 23, 29, 31, 33, 35])
        (by apply sixBounds <;> constructor <;> omega) (oneIndex he)
      norm_num [ceiling] at h
    interval_cases r <;> first | decide | (norm_num at rPrime)
  have hno5 := noSmallerPrime (show Nat.Prime 5 by decide) (by decide) (by omega)
  right
  by_cases he7 : q = 7
  · subst q
    left
    have hr11 : 11 ≤ r := by
      have hr9 : 9 ≤ r := by omega
      by_contra! h'
      interval_cases r <;> norm_num at rPrime
    have hr31 : r < 31 := by
      by_contra! h'
      have hs37 := prime_ge_37 sPrime (by omega)
      have ht41 := prime_ge_41 tPrime (by omega)
      have h := exceedsTailBound ha hs (bs := [7, 31, 37, 41, 43, 45])
        (by apply sixBounds <;> constructor <;> omega) fullIndex
      norm_num [ceiling] at h
    refine ⟨hno5, hq.2.1, ⟨r, ?_, hr.2.1⟩, fun he => ?_⟩
    · interval_cases r <;> first | decide | (norm_num at rPrime)
    · have hr17 : r < 17 := by
        by_contra! h'
        have ht23 := prime_ge_23 tPrime (by omega)
        have h := exceedsTailBound ha hs (bs := [7, 17, 19, 23, 25, 27])
          (by apply sixBounds <;> constructor <;> omega) (oneIndex he)
        norm_num [ceiling] at h
      have hrCases : r = 11 ∨ r = 13 := by
        interval_cases r <;> first | decide | (norm_num at rPrime)
      rcases hrCases with heq | heq
      · exact Or.inl (heq ▸ hr.2.1)
      · exact Or.inr (heq ▸ hr.2.1)
  have hq11 : 11 ≤ q := by
    obtain ⟨a, ha⟩ := hq.2.2
    have h9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ qPrime)
    omega
  have hno7 := noSmallerPrime (show Nat.Prime 7 by decide) (by decide) (by omega)
  right
  by_cases he11 : q = 11
  · subst q
    left
    have hr23 : r < 23 := by
      by_contra! h'
      have h := exceedsTailBound ha hs (bs := [11, 23, 25, 27, 29, 31])
        (by apply sixBounds <;> constructor <;> omega) fullIndex
      norm_num [ceiling] at h
    have hr13 : 13 ≤ r := by omega
    have he2 : 2 ≤ n.factorization 3 := by
      by_contra! h'
      have he : n.factorization 3 = 1 := by omega
      have hs17 := prime_ge_17 sPrime (by omega)
      have h := exceedsTailBound ha hs (bs := [11, 13, 17, 19, 21, 23])
        (by apply sixBounds <;> constructor <;> omega) (oneIndex he)
      norm_num [ceiling] at h
    refine ⟨hno5, hno7, hq.2.1, he2, ⟨r, ?_, hr.2.1⟩, fun he => ?_⟩
    · interval_cases r <;> first | decide | (norm_num at rPrime)
    · have heq : r = 13 := by
        by_contra hne
        have hr15 : 15 ≤ r := by
          obtain ⟨a, ha⟩ := hr.2.2
          omega
        have hr17 := prime_ge_17 rPrime hr15
        have ht23 := prime_ge_23 tPrime (by omega)
        have hu29 := prime_ge_29 hu.1 (by omega)
        have h := exceedsTailBound ha hs (bs := [11, 17, 19, 23, 29, 31])
          (by apply sixBounds <;> constructor <;> omega) (twoIndex he)
        norm_num [ceiling] at h
      exact heq ▸ hr.2.1
  have hq13 : 13 ≤ q := by
    obtain ⟨a, ha⟩ := hq.2.2
    omega
  have hq17 : q < 17 := by
    by_contra! h'
    have h := exceedsTailBound ha hs (bs := [17, 19, 21, 23, 25, 27])
      (by apply sixBounds <;> constructor <;> omega) fullIndex
    norm_num [ceiling] at h
  have hqe : q = 13 := by
    by_contra hne
    have : 15 ≤ q := by
      obtain ⟨a, ha⟩ := hq.2.2
      omega
    exact (not_le_of_gt hq17) (prime_ge_17 qPrime this)
  subst q
  have hno11 := noSmallerPrime (show Nat.Prime 11 by decide) (by decide) (by decide)
  have hr17 := prime_ge_17 rPrime (by omega)
  have hs19 : 19 ≤ s := by omega
  have ht23 := prime_ge_23 tPrime (by omega)
  have he3 : 3 ≤ n.factorization 3 := by
    by_contra! h'
    have h3bound : powerIndex 3 (n.factorization 3) ≤ 13 / 9 := by
      rcases (show n.factorization 3 = 1 ∨ n.factorization 3 = 2 by omega) with he | he
      · exact (oneIndex he).trans (by norm_num)
      · exact twoIndex he
    have h := exceedsTailBound ha hs (bs := [13, 17, 19, 23, 25, 27])
      (by apply sixBounds <;> constructor <;> omega) h3bound
    norm_num [ceiling] at h
  have hre : r = 17 := by
    by_contra hne
    have hr19 : 19 ≤ r := by
      obtain ⟨a, ha⟩ := hr.2.2
      omega
    have hs23 := prime_ge_23 sPrime (by omega)
    have hu29 := prime_ge_29 hu.1 (by omega)
    have h := exceedsTailBound ha hs (bs := [13, 19, 23, 25, 29, 31])
      (by apply sixBounds <;> constructor <;> omega) fullIndex
    norm_num [ceiling] at h
  have hse : s = 19 := by
    by_contra hne
    have hs21 : 21 ≤ s := by
      obtain ⟨a, ha⟩ := hsp.2.2
      omega
    have hs23 := prime_ge_23 sPrime hs21
    have ht29 := prime_ge_29 tPrime (by omega)
    have h := exceedsTailBound ha hs (bs := [13, 17, 23, 29, 31, 33])
      (by apply sixBounds <;> constructor <;> omega) fullIndex
    norm_num [ceiling] at h
  have ht31 : t < 31 := by
    by_contra! h'
    have h := exceedsTailBound ha hs (bs := [13, 17, 19, 31, 33, 35])
      (by apply sixBounds <;> constructor <;> omega) fullIndex
    norm_num [ceiling] at h
  have htCases : t = 23 ∨ t = 29 := by
    interval_cases t <;> first | decide | (norm_num at tPrime)
  right
  refine ⟨hno5, hno7, hno11, hq.2.1, he3, hre ▸ hr.2.1, hse ▸ hsp.2.1, ?_⟩
  rcases htCases with heq | heq
  · exact Or.inl (heq ▸ ht.2.1)
  · exact Or.inr (heq ▸ ht.2.1)

private theorem sevenRestrictions {n : ℕ} (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 7)
    (h3 : 2 ≤ n.factorization 3) (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    n.factorization 3 = 2 ∧ ¬ 11 ∣ n := by
  have reject {d : ℕ} (hd : d ∣ n) (hda : d.Abundant) (hdc : d.primeFactors.card ≠ 7) :
      False := by
    have hne : d ≠ n := fun h => hdc (h.symm ▸ hc)
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
    have hdef := hp d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
    exact ((Nat.deficient_iff_not_abundant_and_not_perfect hda.pos.ne').mp hdef).1 hda
  have h35 : 35 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5 h7
  constructor
  · by_contra h
    have h27 : 27 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) ha.pos.ne').mpr (by omega)
    have h945 : 945 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 27 35) h27 h35
    exact reject h945 (by decide +kernel) (by decide +kernel)
  · intro h11
    have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) ha.pos.ne').mpr h3
    have h315 : 315 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 9 35) h9 h35
    have h3465 : 3465 ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 315 11) h315 h11
    exact reject h3465 (by decide +kernel) (by decide +kernel)

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 3 ∣ n → 5 ∣ n →
    (n.factorization 3 = 1 → ∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n) →
    (2 ≤ n.factorization 3 → 7 ∣ n → n.factorization 3 = 2 ∧ ¬ 11 ∣ n) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
    (∃ p ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), p ∣ n) →
    (n.factorization 3 = 1 → 11 ∣ n ∨ 13 ∣ n) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    (∃ p ∈ ({13, 17, 19} : Finset ℕ), p ∣ n) →
    (n.factorization 3 = 2 → 13 ∣ n) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 3 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n → ¬ 11 ∣ n →
    13 ∣ n → 17 ∣ n → 19 ∣ n → (23 ∣ n ∨ 29 ∣ n) → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hsize ho ha hp hthree hc
  rcases supportCases ho ha hthree hc with
    ⟨h5, hsmall⟩ | ⟨hn5, h7, hsmall, hexp⟩ | ⟨hn5, hn7, h11, he, hsmall, hexp⟩ |
      ⟨hn5, hn7, hn11, h13, he, h17, h19, hlast⟩
  · exact h1 n hsize ho ha hp hc hthree h5 hsmall (fun he => sevenRestrictions ha hp hc he h5)
  · exact h2 n hsize ho ha hp hc hthree hn5 h7 hsmall hexp
  · exact h3 n hsize ho ha hp hc he hn5 hn7 h11 hsmall hexp
  · exact h4 n hsize ho ha hp hc he hn5 hn7 hn11 h13 h17 h19 hlast

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1

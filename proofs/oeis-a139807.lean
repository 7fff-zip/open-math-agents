import OMAStatements.S_oeis_a139807

namespace OMA.P_oeis_a139807

open OMA.S_oeis_a139807
open PowerSeries

/-- Weight of the prime factorization of `u`: sum of `p + 1` over prime factors with multiplicity. -/
def oddWeight (u : ℕ) : ℕ :=
  (u.primeFactorsList.map (· + 1)).sum

lemma oddWeight_one : oddWeight 1 = 0 := by
  simp [oddWeight]

lemma oddWeight_prime {p : ℕ} (hp : p.Prime) : oddWeight p = p + 1 := by
  simp [oddWeight, Nat.primeFactorsList_prime hp]

lemma oddWeight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddWeight (a * b) = oddWeight a + oddWeight b := by
  unfold oddWeight
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [(hperm.map (· + 1)).sum_eq, List.map_append, List.sum_append]

lemma oddWeight_pow {p e : ℕ} (hp : p.Prime) :
    oddWeight (p ^ e) = e * (p + 1) := by
  induction e with
  | zero => simp [oddWeight_one]
  | succ e ih =>
    rw [pow_succ, oddWeight_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero, ih, oddWeight_prime hp]
    ring

lemma oddWeight_prod_multiset {M : Multiset ℕ} (hpos : ∀ q ∈ M, 0 < q) :
    oddWeight M.prod = (M.map oddWeight).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [oddWeight_one]
  | @cons q M ih =>
    have hq : 0 < q := hpos q (Multiset.mem_cons_self q M)
    have hM : ∀ x ∈ M, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hprod_pos : 0 < M.prod := Multiset.prod_pos hM
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      oddWeight_mul hq.ne' hprod_pos.ne', ih hM]

lemma even_oddWeight_of_odd {u : ℕ} (hu : Odd u) : Even (oddWeight u) := by
  unfold oddWeight
  have heven : ∀ x ∈ u.primeFactorsList.map (· + 1), Even x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hp_prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd : p ∣ u := Nat.dvd_of_mem_primeFactorsList hp
    have hp_odd : Odd p := hu.of_dvd_nat hp_dvd
    exact hp_odd.add_one
  have aux : ∀ L : List ℕ, (∀ x ∈ L, Even x) → Even L.sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hm
      rw [List.sum_cons]
      exact (hm a (by simp)).add (ih fun x hx => hm x (by simp [hx]))
  exact aux (u.primeFactorsList.map (· + 1)) heven

lemma oddWeight_le_succ_of_odd : ∀ u : ℕ, 1 ≤ u → Odd u → oddWeight u ≤ u + 1 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu1 hu_odd
    by_cases h1 : u = 1
    · subst h1
      simp [oddWeight_one]
    · by_cases hp : u.Prime
      · rw [oddWeight_prime hp]
      · have hu2 : 2 ≤ u := by omega
        let p := u.minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ u := Nat.minFac_dvd u
        have hp_odd : Odd p := hu_odd.of_dvd_nat hp_dvd
        have hp3 : 3 ≤ p := by
          have := hp_prime.two_le
          rcases hp_odd with ⟨t, ht⟩
          omega
        have hp_lt : p < u :=
          lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => hp (heq ▸ hp_prime)
        let q := u / p
        have hmul : p * q = u := Nat.mul_div_cancel' hp_dvd
        have hq_odd : Odd q := by
          rw [← hmul] at hu_odd
          exact (Nat.odd_mul.mp hu_odd).2
        have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
        have hq_ne1 : q ≠ 1 := by
          intro hq
          rw [hq, mul_one] at hmul
          omega
        have hq3 : 3 ≤ q := by
          rcases hq_odd with ⟨t, ht⟩
          omega
        have hq_lt : q < u := by nlinarith
        have ihq := ih q hq_lt hq1 hq_odd
        rw [← hmul, oddWeight_mul (by omega) (by omega), oddWeight_prime hp_prime]
        nlinarith

lemma self_le_two_pow_succ (p : ℕ) : p ≤ 2 ^ (p + 1) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega

lemma le_two_pow_oddWeight {u : ℕ} (hu : 1 ≤ u) : u ≤ 2 ^ oddWeight u := by
  unfold oddWeight
  have hprod := Nat.prod_primeFactorsList (by omega : u ≠ 0)
  conv_lhs => rw [← hprod]
  clear hprod hu
  induction u.primeFactorsList with
  | nil => simp
  | cons p t ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (self_le_two_pow_succ p) ih

lemma three_mul_le_two_pow_sub_one_mul {c d : ℕ} (hc : 1 ≤ c) (hd : 3 ≤ d) :
    3 * c ≤ (2 ^ c - 1) * d := by
  have h1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have h2 : 3 * c ≤ (2 ^ c - 1) * 3 := by omega
  exact le_trans h2 (Nat.mul_le_mul_left _ hd)

lemma three_mul_le_two_pow_add_one {c : ℕ} (hc : 3 ≤ c) :
    3 * c ≤ 2 ^ c + 1 := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    rw [pow_succ]
    omega

lemma oddPartBound {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hd_odd : Odd d) :
    oddWeight d + 3 * c - (if c = 2 ∧ d = 1 then 1 else 0) ≤ 2 ^ c * d + 1 := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [oddWeight_one, zero_add, mul_one]
    rcases c with _ | _ | _ | c'
    · omega
    · norm_num
    · norm_num
    · have h3 := three_mul_le_two_pow_add_one (c := c' + 3) (by omega)
      split_ifs <;> omega
  · have hd3 : 3 ≤ d := by
      rcases hd_odd with ⟨t, ht⟩
      omega
    have hw := oddWeight_le_succ_of_odd d hd hd_odd
    have hmul := three_mul_le_two_pow_sub_one_mul hc hd3
    have hexp : (2 ^ c - 1) * d = 2 ^ c * d - d := by
      rw [Nat.sub_mul, one_mul]
    have hpos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    have hle : d ≤ 2 ^ c * d := Nat.le_mul_of_pos_left d hpos
    omega

/-- Core representability condition for `m = 2^a * u` with `u` odd. -/
def CanRepCore (n a u : ℕ) : Prop :=
  (n % 2 = a % 2 ∧ oddWeight u + 3 * a - 2 * (a / 4) ≤ n) ∨
  (2 ≤ a ∧ n % 2 = (a + 1) % 2 ∧ oddWeight u + 3 * a - (2 * ((a - 2) / 4) + 1) ≤ n)

/-- Representability of positive `m` as `∏ (p - 1)` in a partition of `n`. -/
def CanRep (n m : ℕ) : Prop :=
  1 ≤ m ∧ CanRepCore n (m.factorization 2) (m / 2 ^ (m.factorization 2))

instance (n a u : ℕ) : Decidable (CanRepCore n a u) := by
  unfold CanRepCore
  infer_instance

instance (n m : ℕ) : Decidable (CanRep n m) := by
  unfold CanRep
  infer_instance

/-- Set of positive product values realizable from partitions of `n`. -/
def Spos (n : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).image fun P =>
    (P.parts.map fun p => p - 1).prod).filter (0 < ·)

lemma zero_mem_S {n : ℕ} (hn : 1 ≤ n) :
    0 ∈ (Finset.univ : Finset (Nat.Partition n)).image fun P =>
      (P.parts.map fun p => p - 1).prod := by
  refine Finset.mem_image.mpr ⟨⟨Multiset.replicate n 1, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
  · intro p hp
    rw [Multiset.mem_replicate] at hp
    exact hp.2 ▸ Nat.one_pos
  · simp
  · have hmem : 0 ∈ (Multiset.replicate n 1).map (· - 1) := by
      refine Multiset.mem_map.mpr ⟨1, ?_, by simp⟩
      exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    exact Multiset.prod_eq_zero hmem

lemma a_eq_one_add_card_Spos {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 + (Spos n).card := by
  unfold a Spos
  set S := (Finset.univ : Finset (Nat.Partition n)).image fun P =>
    (P.parts.map fun p => p - 1).prod
  have h0 : 0 ∈ S := zero_mem_S hn
  have hins : S = insert 0 (S.filter (0 < ·)) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hne
    · simp [h0]
    · simp [Finset.mem_insert, Finset.mem_filter, hne, Nat.pos_iff_ne_zero]
  have hnot : 0 ∉ S.filter (0 < ·) := by simp
  conv_lhs => rw [hins, Finset.card_insert_of_notMem hnot, add_comm]

lemma exists_partition_of_xy {n a u x y : ℕ} (hu : 1 ≤ u) (hu_odd : Odd u)
    (hxy : x + 2 * y = a) (hpar : (x + y) % 2 = n % 2)
    (hle : oddWeight u + 3 * x + 5 * y ≤ n) :
    2 ^ a * u ∈ Spos n := by
  have hmem_odd : ∀ p ∈ u.primeFactorsList, 0 < p + 1 ∧ Even (p + 1) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd := Nat.dvd_of_mem_primeFactorsList hp
    exact ⟨Nat.succ_pos p, (hu_odd.of_dvd_nat hp_dvd).add_one⟩
  let partsOdd : Multiset ℕ := ↑(u.primeFactorsList.map (· + 1))
  have hpartsOdd_sum : partsOdd.sum = oddWeight u := by
    simp [partsOdd, oddWeight]
  have hpartsOdd_prod : (partsOdd.map (· - 1)).prod = u := by
    simp only [partsOdd, Multiset.map_coe, List.map_map, Function.comp_def, Nat.add_sub_cancel,
      List.map_id', Multiset.prod_coe]
    exact Nat.prod_primeFactorsList (Nat.pos_iff_ne_zero.mp hu)
  let base : Multiset ℕ := partsOdd + Multiset.replicate x 3 + Multiset.replicate y 5
  have hbase_sum : base.sum = oddWeight u + 3 * x + 5 * y := by
    simp [base, hpartsOdd_sum, mul_comm, add_assoc]
  have heven_u : Even (oddWeight u) := even_oddWeight_of_odd hu_odd
  have hrem_even : (n - base.sum) % 2 = 0 := by
    rw [hbase_sum]
    rcases heven_u with ⟨t, ht⟩
    omega
  let c := (n - base.sum) / 2
  have hc_sum : base.sum + 2 * c = n := by
    have hle' : base.sum ≤ n := by rw [hbase_sum]; exact hle
    omega
  let parts := base + Multiset.replicate c 2
  have hparts_pos : ∀ {p}, p ∈ parts → 0 < p := by
    intro p hp
    simp only [parts, base, Multiset.mem_add, Multiset.mem_replicate] at hp
    rcases hp with ((hp | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · simp only [partsOdd, Multiset.mem_coe, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact (hmem_odd q hq).1
    · omega
    · omega
    · omega
  have hparts_sum : parts.sum = n := by
    simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega
  have hparts_prod : (parts.map (· - 1)).prod = 2 ^ a * u := by
    simp only [parts, base, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, hpartsOdd_prod]
    norm_num
    rw [← hxy, pow_add, pow_mul]
    norm_num
    ring
  have hm_pos : 0 < 2 ^ a * u := Nat.mul_pos Nat.one_le_two_pow hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨parts, hparts_pos, hparts_sum⟩,
    Finset.mem_univ _, hparts_prod⟩, hm_pos⟩

lemma canRep_imp_mem_Spos {n m : ℕ} (h : CanRep n m) : m ∈ Spos n := by
  rcases h with ⟨hm_pos, hcore⟩
  set a := m.factorization 2
  set u := m / 2 ^ a
  have hdvd : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have hm_eq : 2 ^ a * u = m := Nat.mul_div_cancel' hdvd
  have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) Nat.one_le_two_pow
  have hu_odd : Odd u := by
    have hnot : ¬ (2 ∣ u) := Nat.not_dvd_ordCompl (by decide) (by omega : m ≠ 0)
    rcases Nat.even_or_odd u with ⟨t, ht⟩ | hod
    · exfalso; exact hnot ⟨t, by omega⟩
    · exact hod
  rw [← hm_eq]
  unfold CanRepCore at hcore
  rcases hcore with ⟨hpar, hle⟩ | ⟨ha2, hpar, hle⟩
  · let y := 2 * (a / 4)
    let x := a - 2 * y
    have hy : 2 * y ≤ a := by omega
    have hxy : x + 2 * y = a := by omega
    have hpar' : (x + y) % 2 = n % 2 := by omega
    have hle' : oddWeight u + 3 * x + 5 * y ≤ n := by omega
    exact exists_partition_of_xy hu_pos hu_odd hxy hpar' hle'
  · let y := 2 * ((a - 2) / 4) + 1
    let x := a - 2 * y
    have hy : 2 * y ≤ a := by omega
    have hxy : x + 2 * y = a := by omega
    have hpar' : (x + y) % 2 = n % 2 := by omega
    have hle' : oddWeight u + 3 * x + 5 * y ≤ n := by omega
    exact exists_partition_of_xy hu_pos hu_odd hxy hpar' hle'

lemma mem_Spos_imp_canRep {n m : ℕ} (hm : m ∈ Spos n) : CanRep n m := by
  rcases Finset.mem_filter.mp hm with ⟨him, hm_pos⟩
  rcases Finset.mem_image.mp him with ⟨P, _, hprod⟩
  let Q := P.parts.map (· - 1)
  have hQ_pos : ∀ q ∈ Q, 1 ≤ q := by
    intro q hq
    by_contra hq0
    have hq' : q = 0 := by omega
    have hzero : Q.prod = 0 := Multiset.prod_eq_zero (hq' ▸ hq)
    rw [hprod] at hzero
    omega
  have hQ_sum : (Q.map (· + 1)).sum = n := by
    have hsum : (Q.map (· + 1)) = P.parts := by
      simp only [Q, Multiset.map_map, Function.comp_def]
      conv_rhs => rw [← Multiset.map_id P.parts]
      refine Multiset.map_congr rfl fun p hp => ?_
      have hp0 : 0 < p := P.parts_pos hp
      change p - 1 + 1 = p
      omega
    rw [hsum, P.parts_sum]
  let Q1 := Q.filter (· = 1)
  let Q2 := Q.filter (2 ≤ ·)
  have hQ_split : Q = Q1 + Q2 := by
    rw [← Multiset.filter_add_not (· = 1) Q]
    congr 1
    refine Multiset.filter_congr fun q hq => ?_
    have hq1 := hQ_pos q hq
    omega
  let Qeven := Q2.filter Even
  let Qodd := Q2.filter (fun q => ¬ Even q)
  have hQ2_split : Q2 = Qeven + Qodd := (Multiset.filter_add_not Even Q2).symm
  have hQeven_mem : ∀ q ∈ Qeven, 2 ≤ q ∧ Even q := fun q hq => by
    have h := Multiset.mem_filter.mp hq
    exact ⟨(Multiset.mem_filter.mp h.1).2, h.2⟩
  have hQodd_mem : ∀ q ∈ Qodd, 2 ≤ q ∧ Odd q := fun q hq => by
    have h := Multiset.mem_filter.mp hq
    exact ⟨(Multiset.mem_filter.mp h.1).2, Nat.not_even_iff_odd.mp h.2⟩
  have hQ1_prod : Q1.prod = 1 := by
    refine Multiset.prod_eq_one fun q hq => (Multiset.mem_filter.mp hq).2
  have hm_split : m = Qeven.prod * Qodd.prod := by
    rw [← hprod]
    change Q.prod = Qeven.prod * Qodd.prod
    rw [hQ_split, Multiset.prod_add, hQ1_prod, one_mul, hQ2_split, Multiset.prod_add]
  have hn_split : n = (Q1.map (· + 1)).sum + (Qeven.map (· + 1)).sum + (Qodd.map (· + 1)).sum := by
    rw [← hQ_sum, hQ_split, Multiset.map_add, Multiset.sum_add, hQ2_split, Multiset.map_add,
      Multiset.sum_add, add_assoc]
  have hQ1_even : Even (Q1.map (· + 1)).sum := by
    have h : Q1.map (· + 1) = Multiset.replicate Q1.card 2 := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx => ?_⟩
      rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hq1 : q = 1 := (Multiset.mem_filter.mp hq).2
      omega
    rw [h, Multiset.sum_replicate, smul_eq_mul]
    exact ⟨Q1.card, by ring⟩
  have hQodd_sum_even : Even (Qodd.map (· + 1)).sum := by
    have hev : ∀ x ∈ Qodd.map (· + 1), Even x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact (hQodd_mem q hq).2.add_one
    have aux : ∀ M : Multiset ℕ, (∀ x ∈ M, Even x) → Even M.sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons x M ih =>
        intro hm
        rw [Multiset.sum_cons]
        exact (hm x (Multiset.mem_cons_self x M)).add
          (ih fun y hy => hm y (Multiset.mem_cons_of_mem hy))
    exact aux (Qodd.map (· + 1)) hev
  have hQeven_sum_mod : (Qeven.map (· + 1)).sum % 2 = Qeven.card % 2 := by
    have hmod : ∀ q ∈ Qeven, (q + 1) % 2 = 1 := fun q hq => by
      rcases (hQeven_mem q hq).2 with ⟨t, ht⟩
      omega
    have aux : ∀ M : Multiset ℕ, (∀ q ∈ M, (q + 1) % 2 = 1) →
        (M.map (· + 1)).sum % 2 = M.card % 2 := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons q M ih =>
        intro hm
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        have h1 := hm q (Multiset.mem_cons_self q M)
        have h2 := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        omega
    exact aux Qeven hmod
  have hn_mod : n % 2 = Qeven.card % 2 := by
    rcases hQ1_even with ⟨t1, ht1⟩
    rcases hQodd_sum_even with ⟨t2, ht2⟩
    omega
  have hQodd_pos : ∀ q ∈ Qodd, 0 < q := fun q hq => by have := (hQodd_mem q hq).1; omega
  have hQodd_prod_odd : Odd Qodd.prod := by
    have aux : ∀ M : Multiset ℕ, (∀ q ∈ M, 2 ≤ q ∧ Odd q) → Odd M.prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons q M ih =>
        intro hm
        rw [Multiset.prod_cons]
        exact (hm q (Multiset.mem_cons_self q M)).2.mul
          (ih fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    exact aux Qodd hQodd_mem
  have hQodd_prod_pos : 0 < Qodd.prod := Multiset.prod_pos hQodd_pos
  have hQodd_lb : oddWeight Qodd.prod ≤ (Qodd.map (· + 1)).sum := by
    rw [oddWeight_prod_multiset hQodd_pos]
    have aux : ∀ M : Multiset ℕ, (∀ q ∈ M, 2 ≤ q ∧ Odd q) →
        (M.map oddWeight).sum ≤ (M.map (· + 1)).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons q M ih =>
        intro hm
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
        have hq := hm q (Multiset.mem_cons_self q M)
        have h1 := oddWeight_le_succ_of_odd q (by omega) hq.2
        have h2 := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        omega
    exact aux Qodd hQodd_mem
  let cOf : ℕ → ℕ := fun q => q.factorization 2
  let dOf : ℕ → ℕ := fun q => q / 2 ^ (cOf q)
  let r := (Qeven.filter (· = 4)).card
  have hc4_two : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  have hQeven_pos : ∀ q ∈ Qeven, 0 < q := fun q hq => by have := (hQeven_mem q hq).1; omega
  have hQeven_c_pos : ∀ q ∈ Qeven, 1 ≤ cOf q := fun q hq => by
    have hq2 := hQeven_mem q hq
    rcases hq2.2 with ⟨t, ht⟩
    have hdvd : 2 ∣ q := ⟨t, by omega⟩
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (hQeven_pos q hq).ne' hdvd
  have hQeven_d_odd : ∀ q ∈ Qeven, Odd (dOf q) := fun q hq => by
    have hq_pos := hQeven_pos q hq
    have hnot : ¬ (2 ∣ dOf q) := Nat.not_dvd_ordCompl (by decide) hq_pos.ne'
    rcases Nat.even_or_odd (dOf q) with ⟨t, ht⟩ | hod
    · exfalso; exact hnot ⟨t, by omega⟩
    · exact hod
  have hQeven_d_pos : ∀ q ∈ Qeven, 1 ≤ dOf q := fun q hq => by
    have hq_pos := hQeven_pos q hq
    have hdvd : 2 ^ cOf q ∣ q := Nat.ordProj_dvd q 2
    have hmul : 2 ^ cOf q * dOf q = q := Nat.mul_div_cancel' hdvd
    by_contra hd0
    have : dOf q = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  have hQeven_prod_split :
      Qeven.prod = 2 ^ (Qeven.map cOf).sum * (Qeven.map dOf).prod := by
    have aux : ∀ M : Multiset ℕ,
        M.prod = 2 ^ (M.map cOf).sum * (M.map dOf).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | @cons q M ih =>
        rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
          Multiset.prod_cons, pow_add, ih]
        have hdvd : 2 ^ cOf q ∣ q := Nat.ordProj_dvd q 2
        have hmul : 2 ^ cOf q * dOf q = q := Nat.mul_div_cancel' hdvd
        conv_lhs => rw [← hmul]
        ring
    exact aux Qeven
  have hQeven_d_prod_odd : Odd (Qeven.map dOf).prod := by
    have aux : ∀ M : Multiset ℕ, (∀ q ∈ M, Odd (dOf q)) → Odd (M.map dOf).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons q M ih =>
        intro hm
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact (hm q (Multiset.mem_cons_self q M)).mul
          (ih fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    exact aux Qeven hQeven_d_odd
  let aVal := (Qeven.map cOf).sum
  let uVal := (Qeven.map dOf).prod * Qodd.prod
  have hm_eq_au : m = 2 ^ aVal * uVal := by
    rw [hm_split, hQeven_prod_split, mul_assoc]
  have huVal_odd : Odd uVal := hQeven_d_prod_odd.mul hQodd_prod_odd
  have ha_eq : m.factorization 2 = aVal := by
    have ha_pos : 2 ^ aVal ≠ 0 := pow_ne_zero aVal (by norm_num)
    have hu_pos : uVal ≠ 0 := huVal_odd.pos.ne'
    rw [hm_eq_au, Nat.factorization_mul ha_pos hu_pos, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h2 : uVal.factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hdvd
      rcases huVal_odd with ⟨t, ht⟩
      rcases hdvd with ⟨s, hs⟩
      omega
    omega
  have hu_eq : m / 2 ^ (m.factorization 2) = uVal := by
    rw [ha_eq, hm_eq_au, Nat.mul_div_cancel_left _ Nat.one_le_two_pow]
  have hQeven_lb :
      oddWeight (Qeven.map dOf).prod + 3 * aVal ≤ (Qeven.map (· + 1)).sum + r := by
    rw [oddWeight_prod_multiset (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact hQeven_d_pos q hq)]
    simp only [aVal, r]
    have aux : ∀ M : Multiset ℕ, (∀ q ∈ M, 1 ≤ cOf q ∧ 1 ≤ dOf q ∧ Odd (dOf q)) →
        ((M.map dOf).map oddWeight).sum + 3 * (M.map cOf).sum ≤
          (M.map (· + 1)).sum + (M.filter (· = 4)).card := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons q M ih =>
        intro hm
        rcases hm q (Multiset.mem_cons_self q M) with ⟨hc, hd, hdo⟩
        have hih := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_cons, Multiset.sum_cons,
          Multiset.filter_cons]
        have hb := oddPartBound hc hd hdo
        have hmul : 2 ^ cOf q * dOf q = q := Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)
        rw [hmul] at hb
        have h4iff : q = 4 ↔ cOf q = 2 ∧ dOf q = 1 := by
          constructor
          · rintro rfl
            simp [cOf, dOf, hc4_two]
          · rintro ⟨hc2, hd1⟩
            rw [← hmul, hc2, hd1]
            norm_num
        by_cases hq4 : q = 4
        · rw [if_pos (h4iff.mp hq4)] at hb
          rw [if_pos hq4]
          simp only [Multiset.card_add, Multiset.card_singleton]
          omega
        · rw [if_neg (mt h4iff.mpr hq4)] at hb
          rw [if_neg hq4]
          simp only [zero_add]
          omega
    exact aux Qeven fun q hq => ⟨hQeven_c_pos q hq, hQeven_d_pos q hq, hQeven_d_odd q hq⟩
  have hw_u : oddWeight uVal = oddWeight (Qeven.map dOf).prod + oddWeight Qodd.prod := by
    apply oddWeight_mul
    · exact (Multiset.prod_pos fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact hQeven_d_pos q hq).ne'
    · exact hQodd_prod_pos.ne'
  have htotal_lb : oddWeight uVal + 3 * aVal ≤ n + r := by
    omega
  have hr_le_k : r ≤ Qeven.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hkr_le_a : Qeven.card + r ≤ aVal := by
    have hc_val : ∀ q ∈ Qeven, (if q = 4 then 2 else 1) ≤ cOf q := by
      intro q hq
      split_ifs with hq4
      · subst hq4
        simp [cOf, hc4_two]
      · exact hQeven_c_pos q hq
    have hsum_ge : (Qeven.map fun q => if q = 4 then 2 else 1).sum ≤ aVal := by
      simp only [aVal]
      have aux : ∀ M : Multiset ℕ, (∀ q ∈ M, (if q = 4 then 2 else 1) ≤ cOf q) →
          (M.map fun q => if q = 4 then 2 else 1).sum ≤ (M.map cOf).sum := by
        intro M
        induction M using Multiset.induction_on with
        | empty => intro _; simp
        | @cons q M ih =>
          intro hm
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
          have h1 := hm q (Multiset.mem_cons_self q M)
          have h2 := ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
          omega
      exact aux Qeven hc_val
    have hsum_eq : (Qeven.map fun q => if q = 4 then 2 else 1).sum = Qeven.card + r := by
      simp only [r]
      have aux : ∀ M : Multiset ℕ,
          (M.map fun q => if q = 4 then 2 else 1).sum = M.card + (M.filter (· = 4)).card := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | @cons q M ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons]
          split_ifs <;> simp [Multiset.card_cons] <;> omega
      exact aux Qeven
    omega
  have hreq : r = Qeven.card → aVal = 2 * Qeven.card := by
    intro hreq'
    have hfilt : Qeven.filter (· = 4) = Qeven :=
      Multiset.filter_eq_self.mpr (fun q hq => by
        by_contra hne
        have hlt : (Qeven.filter (· = 4)).card < Qeven.card := by
          have hsub : Qeven.filter (· = 4) ≤ Qeven := Multiset.filter_le _ _
          have hnot : q ∉ Qeven.filter (· = 4) := by simp [hne]
          have hcard : (Qeven.filter (· = 4) + {q}).card ≤ Qeven.card := by
            have : Qeven.filter (· = 4) + {q} ≤ Qeven := by
              rw [Multiset.le_iff_count]
              intro x
              by_cases hx : x = q
              · subst hx
                simp [hne]
                exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hq)
              · simp [Multiset.count_filter, hx]
                split_ifs <;> simp
            exact Multiset.card_le_card this
          simp at hcard
          omega
        omega)
    have hmap : Qeven.map cOf = Multiset.replicate Qeven.card 2 := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx => ?_⟩
      rcases Multiset.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hq' : q ∈ Qeven.filter (· = 4) := hfilt.symm ▸ hq
      have hq4 : q = 4 := (Multiset.mem_filter.mp hq').2
      subst hq4
      simp [cOf, hc4_two]
    simp [aVal, hmap, mul_comm]
  refine ⟨hm_pos, ?_⟩
  rw [hu_eq, ha_eq]
  unfold CanRepCore
  by_cases hpar_a : Qeven.card % 2 = aVal % 2
  · left
    refine ⟨by omega, ?_⟩
    have ha4 : aVal % 4 < 4 := Nat.mod_lt aVal (by omega)
    have hr_bound : r ≤ 2 * (aVal / 4) := by
      by_cases hreq' : r = Qeven.card
      · have := hreq hreq'
        omega
      · omega
    omega
  · right
    have ha2 : 2 ≤ aVal := by
      by_contra ha_lt
      have : aVal = 0 ∨ aVal = 1 := by omega
      rcases this with h0 | h1
      · have : Qeven.card = 0 := by omega
        omega
      · have : Qeven.card = 0 ∨ Qeven.card = 1 := by omega
        rcases this with hk0 | hk1
        · have heq0 : Qeven = 0 := Multiset.card_eq_zero.mp hk0
          simp [aVal, heq0] at h1
        · omega
    have hpar_opp : Qeven.card % 2 = (aVal + 1) % 2 := by omega
    have hr_bound : r ≤ 2 * ((aVal - 2) / 4) + 1 := by
      have ha4 : (aVal - 2) % 4 < 4 := Nat.mod_lt (aVal - 2) (by omega)
      by_cases hreq' : r = Qeven.card
      · have := hreq hreq'
        omega
      · omega
    refine ⟨ha2, by omega, ?_⟩
    omega

lemma mem_Spos_iff {n m : ℕ} (_hn : 1 ≤ n) : m ∈ Spos n ↔ CanRep n m :=
  ⟨mem_Spos_imp_canRep, canRep_imp_mem_Spos⟩

lemma pred_le_two_pow {p : ℕ} (hp : 1 ≤ p) : p - 1 ≤ 2 ^ p := by
  have := self_le_two_pow_succ (p - 1)
  rw [show p - 1 + 1 = p by omega] at this
  omega

lemma mem_Spos_bound {n m : ℕ} (hm : m ∈ Spos n) : m ≤ 2 ^ n := by
  rcases Finset.mem_filter.mp hm with ⟨him, _⟩
  rcases Finset.mem_image.mp him with ⟨P, _, rfl⟩
  have hsum := P.parts_sum
  have hpos : ∀ p ∈ P.parts, 0 < p := fun _ hp => P.parts_pos hp
  clear him hm
  calc
    (P.parts.map fun p => p - 1).prod ≤ (P.parts.map fun p => 2 ^ p).prod := by
      have aux : ∀ M : Multiset ℕ, (∀ p ∈ M, 0 < p) →
          (M.map fun p => p - 1).prod ≤ (M.map fun p => 2 ^ p).prod := by
        intro M
        induction M using Multiset.induction_on with
        | empty => intro _; simp
        | @cons p M ih =>
          intro hm
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
          exact Nat.mul_le_mul (pred_le_two_pow (hm p (Multiset.mem_cons_self p M)))
            (ih fun x hx => hm x (Multiset.mem_cons_of_mem hx))
      exact aux P.parts hpos
    _ = 2 ^ P.parts.sum := by
      clear hsum hpos
      induction P.parts using Multiset.induction_on with
      | empty => simp
      | @cons p M ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add, ih]
    _ = 2 ^ n := by rw [hsum]

lemma two_pow_mul_le_of_canRepCore {n a u : ℕ} (hu : 1 ≤ u) (hc : CanRepCore n a u) :
    2 ^ a * u ≤ 2 ^ n := by
  have ha_le : 2 * a + oddWeight u ≤ n := by
    rcases hc with ⟨_, hle⟩ | ⟨ha2, _, hle⟩ <;> omega
  have h1 : 2 ^ a ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : u ≤ 2 ^ oddWeight u := le_two_pow_oddWeight hu
  calc
    2 ^ a * u ≤ 2 ^ (2 * a) * 2 ^ oddWeight u := Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * a + oddWeight u) := (pow_add 2 (2 * a) (oddWeight u)).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) ha_le

/-- Count of valid `a` values for residual sum `d`. -/
def countA (d : ℕ) : ℕ :=
  ((Finset.range (d + 1)).filter fun a =>
    (d % 2 = a % 2 ∧ 3 * a - 2 * (a / 4) ≤ d) ∨
    (2 ≤ a ∧ d % 2 = (a + 1) % 2 ∧ 3 * a - (2 * ((a - 2) / 4) + 1) ≤ d)).card

/-- Indicator of starting exponents for `countA`. -/
def isStartExp (e : ℕ) : Bool :=
  if e < 10 then decide (e = 0 ∨ e = 3 ∨ e = 5 ∨ e = 6 ∨ e = 8 ∨ e = 9)
  else decide (e % 10 ≠ 2 ∧ e % 10 ≠ 7)

lemma countA_eq_card_startExp (d : ℕ) :
    countA d =
      ((Finset.range (d + 1)).filter fun e => isStartExp e && decide (e % 2 = d % 2)).card := by
  unfold countA
  let f : ℕ → ℕ := fun a =>
    if d % 2 = a % 2 then 3 * a - 2 * (a / 4) else 3 * a - (2 * ((a - 2) / 4) + 1)
  let A := (Finset.range (d + 1)).filter fun a =>
    (d % 2 = a % 2 ∧ 3 * a - 2 * (a / 4) ≤ d) ∨
    (2 ≤ a ∧ d % 2 = (a + 1) % 2 ∧ 3 * a - (2 * ((a - 2) / 4) + 1) ≤ d)
  let B := (Finset.range (d + 1)).filter fun e => isStartExp e && decide (e % 2 = d % 2)
  change A.card = B.card
  refine Finset.card_bij' (fun a _ => f a)
    (fun e _ =>
      let q := e / 10
      let r := e % 10
      if r = 0 then 4 * q
      else if r = 1 then 4 * q
      else if r = 3 then 4 * q + 1
      else if r = 4 then 4 * q + 1
      else if r = 5 then 4 * q + 2
      else if r = 6 then 4 * q + 2
      else if r = 8 then 4 * q + 3
      else 4 * q + 3) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_filter, Finset.mem_range]
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha.2 with ⟨hpar, hle⟩ | ⟨ha2, hpar, hle⟩
    · have hfe : f a = 3 * a - 2 * (a / 4) := by simp [f, hpar]
      rw [hfe]
      have hpar_e : (3 * a - 2 * (a / 4)) % 2 = d % 2 := by omega
      refine ⟨by omega, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hpar_e⟩
      unfold isStartExp
      rcases ha4 with h4 | h4 | h4 | h4
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
    · have hne : d % 2 ≠ a % 2 := by omega
      have hfe : f a = 3 * a - (2 * ((a - 2) / 4) + 1) := by simp [f, hne]
      rw [hfe]
      have hpar_e : (3 * a - (2 * ((a - 2) / 4) + 1)) % 2 = d % 2 := by omega
      refine ⟨by omega, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hpar_e⟩
      unfold isStartExp
      rcases ha4 with h4 | h4 | h4 | h4
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega
  · intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨he_lt, hst, hpar⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hr_lt : e % 10 < 10 := Nat.mod_lt e (by omega)
    interval_cases hr : e % 10
    · simp only [↓reduceIte]; refine ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · have h10 : 10 ≤ e := by
        by_contra hlt
        simp [isStartExp, show e < 10 by omega] at hst
        omega
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · simp only [isStartExp] at hst
      split_ifs at hst <;> simp at hst <;> omega
    · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · have h10 : 10 ≤ e := by
        by_contra hlt
        simp [isStartExp, show e < 10 by omega] at hst
        omega
      simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · simp only [show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
        show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · simp only [show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 1 by omega,
        show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega,
        show (6 : ℕ) ≠ 5 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · simp only [isStartExp] at hst
      split_ifs at hst <;> simp at hst <;> omega
    · simp only [show (8 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 1 by omega,
        show (8 : ℕ) ≠ 3 by omega, show (8 : ℕ) ≠ 4 by omega,
        show (8 : ℕ) ≠ 5 by omega, show (8 : ℕ) ≠ 6 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    · simp only [show (9 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 1 by omega,
        show (9 : ℕ) ≠ 3 by omega, show (9 : ℕ) ≠ 4 by omega,
        show (9 : ℕ) ≠ 5 by omega, show (9 : ℕ) ≠ 6 by omega,
        show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]
      refine ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases ha.2 with ⟨hpar, hle⟩ | ⟨ha2, hpar, hle⟩
    · simp only [f, if_pos hpar]
      rcases ha4 with h4 | h4 | h4 | h4
      · have hq : (3 * a - 2 * (a / 4)) / 10 = a / 4 := by omega
        have hr : (3 * a - 2 * (a / 4)) % 10 = 0 := by omega
        simp [hq, hr]; omega
      · have hq : (3 * a - 2 * (a / 4)) / 10 = a / 4 := by omega
        have hr : (3 * a - 2 * (a / 4)) % 10 = 3 := by omega
        simp [hq, hr]; omega
      · have hq : (3 * a - 2 * (a / 4)) / 10 = a / 4 := by omega
        have hr : (3 * a - 2 * (a / 4)) % 10 = 6 := by omega
        simp [hq, hr]; omega
      · have hq : (3 * a - 2 * (a / 4)) / 10 = a / 4 := by omega
        have hr : (3 * a - 2 * (a / 4)) % 10 = 9 := by omega
        simp [hq, hr]; omega
    · have hne : ¬ (d % 2 = a % 2) := by omega
      simp only [f, if_neg hne]
      rcases ha4 with h4 | h4 | h4 | h4
      · have hq : (3 * a - (2 * ((a - 2) / 4) + 1)) / 10 = a / 4 := by omega
        have hr : (3 * a - (2 * ((a - 2) / 4) + 1)) % 10 = 1 := by omega
        simp [hq, hr]; omega
      · have hq : (3 * a - (2 * ((a - 2) / 4) + 1)) / 10 = a / 4 := by omega
        have hr : (3 * a - (2 * ((a - 2) / 4) + 1)) % 10 = 4 := by omega
        simp [hq, hr]; omega
      · have hq : (3 * a - (2 * ((a - 2) / 4) + 1)) / 10 = a / 4 := by omega
        have hr : (3 * a - (2 * ((a - 2) / 4) + 1)) % 10 = 5 := by omega
        simp [hq, hr]; omega
      · have hq : (3 * a - (2 * ((a - 2) / 4) + 1)) / 10 = a / 4 := by omega
        have hr : (3 * a - (2 * ((a - 2) / 4) + 1)) % 10 = 8 := by omega
        simp [hq, hr]; omega
  · intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨_, hst, hpar⟩
    have hr_lt : e % 10 < 10 := Nat.mod_lt e (by omega)
    interval_cases hr : e % 10
    · simp only [↓reduceIte, f]; split_ifs <;> omega
    · have h10 : 10 ≤ e := by
        by_contra hlt
        simp [isStartExp, show e < 10 by omega] at hst
        omega
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, f]; split_ifs <;> omega
    · simp only [isStartExp] at hst
      split_ifs at hst <;> simp at hst <;> omega
    · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte, f]
      split_ifs <;> omega
    · have h10 : 10 ≤ e := by
        by_contra hlt
        simp [isStartExp, show e < 10 by omega] at hst
        omega
      simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, f]
      split_ifs <;> omega
    · simp only [show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
        show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte, f]
      split_ifs <;> omega
    · simp only [show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 1 by omega,
        show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega,
        show (6 : ℕ) ≠ 5 by omega, ↓reduceIte, f]
      split_ifs <;> omega
    · simp only [isStartExp] at hst
      split_ifs at hst <;> simp at hst <;> omega
    · simp only [show (8 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 1 by omega,
        show (8 : ℕ) ≠ 3 by omega, show (8 : ℕ) ≠ 4 by omega,
        show (8 : ℕ) ≠ 5 by omega, show (8 : ℕ) ≠ 6 by omega, ↓reduceIte, f]
      split_ifs <;> omega
    · simp only [show (9 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 1 by omega,
        show (9 : ℕ) ≠ 3 by omega, show (9 : ℕ) ≠ 4 by omega,
        show (9 : ℕ) ≠ 5 by omega, show (9 : ℕ) ≠ 6 by omega,
        show (9 : ℕ) ≠ 8 by omega, ↓reduceIte, f]
      split_ifs <;> omega

lemma countA_zero : countA 0 = 1 := by
  rw [countA_eq_card_startExp 0]
  simp [zero_add, Finset.range_one, Finset.filter_singleton, isStartExp]

lemma countA_one : countA 1 = 0 := by
  rw [countA_eq_card_startExp 1]
  rw [Finset.range_add_one, Finset.range_one, Finset.filter_insert, Finset.filter_singleton]
  simp [isStartExp]

lemma countA_add_two (d : ℕ) :
    countA (d + 2) = countA d + if isStartExp (d + 2) then 1 else 0 := by
  rw [countA_eq_card_startExp (d + 2), countA_eq_card_startExp d]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hsub :
      (Finset.range (d + 2)).filter (fun e => isStartExp e && decide (e % 2 = (d + 2) % 2)) =
        (Finset.range (d + 1)).filter (fun e => isStartExp e && decide (e % 2 = d % 2)) := by
    rw [Finset.range_add_one, Finset.filter_insert]
    have hpar : ¬ ((d + 1) % 2 = (d + 2) % 2) := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [if_neg (by rintro ⟨_, h⟩; exact hpar h)]
    refine Finset.filter_congr fun e _ => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  by_cases hs : isStartExp (d + 2) = true
  · have hmem : (isStartExp (d + 2) && decide ((d + 2) % 2 = (d + 2) % 2)) = true := by
      simp [hs]
    rw [if_pos hs, if_pos hmem, hsub]
    have hnot' : d + 2 ∉ (Finset.range (d + 1)).filter
        fun e => isStartExp e && decide (e % 2 = d % 2) := by
      simp [Finset.mem_range]
    rw [Finset.card_insert_of_notMem hnot', add_comm]
  · have hfalse : isStartExp (d + 2) = false := Bool.eq_false_iff.mpr hs
    have hmem : ¬ ((isStartExp (d + 2) && decide ((d + 2) % 2 = (d + 2) % 2)) = true) := by
      simp [hfalse]
    rw [if_neg hs, if_neg hmem, hsub, add_zero]

noncomputable def Gspec : PowerSeries ℚ :=
  PowerSeries.mk fun d => (countA d : ℚ)

noncomputable def Hspec : PowerSeries ℚ :=
  PowerSeries.mk fun d => if isStartExp d then (1 : ℚ) else 0

lemma Gspec_mul_one_sub_X2 : Gspec * (1 - X ^ 2) = Hspec := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [Gspec, Hspec, PowerSeries.coeff_mk]
  rcases d with _ | _ | d
  · simp [countA_zero, isStartExp]
  · simp [countA_one, isStartExp]
  · simp only [show 2 ≤ d + 2 by omega, ↓reduceIte]
    rw [show d + 2 - 2 = d by omega, countA_add_two d]
    push_cast
    split_ifs <;> ring

lemma Hspec_mul_one_sub_X5 :
    Hspec * (1 - X ^ 5) = 1 + X ^ 3 + X ^ 6 + X ^ 9 := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [Hspec, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  by_cases hd : d < 15
  · interval_cases d <;> norm_num [isStartExp]
  · have hd15 : 15 ≤ d := by omega
    rw [if_pos (by omega : 5 ≤ d)]
    have h1 : isStartExp d = decide (d % 10 ≠ 2 ∧ d % 10 ≠ 7) := by
      simp [isStartExp, show ¬ (d < 10) by omega]
    have h2 : isStartExp (d - 5) = decide ((d - 5) % 10 ≠ 2 ∧ (d - 5) % 10 ≠ 7) := by
      simp [isStartExp, show ¬ (d - 5 < 10) by omega]
    have heq : (d % 10 ≠ 2 ∧ d % 10 ≠ 7) ↔ ((d - 5) % 10 ≠ 2 ∧ (d - 5) % 10 ≠ 7) := by
      omega
    rw [h1, h2]
    have hb : decide (d % 10 ≠ 2 ∧ d % 10 ≠ 7) = decide ((d - 5) % 10 ≠ 2 ∧ (d - 5) % 10 ≠ 7) :=
      Bool.eq_iff_iff.mpr (by simpa using heq)
    rw [hb]
    have hne0 : d ≠ 0 := by omega
    have hne3 : d ≠ 3 := by omega
    have hne6 : d ≠ 6 := by omega
    have hne9 : d ≠ 9 := by omega
    simp [hne0, hne3, hne6, hne9]

lemma inv_mul_ps {a b : PowerSeries ℚ} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : constantCoeff (a * b) ≠ 0 := by simp [ha, hb]
  refine (PowerSeries.inv_eq_iff_mul_eq_one hab).mpr ?_
  calc
    a⁻¹ * b⁻¹ * (a * b) = (a⁻¹ * a) * (b⁻¹ * b) := by ring
    _ = 1 * 1 := by rw [PowerSeries.inv_mul_cancel _ ha, PowerSeries.inv_mul_cancel _ hb]
    _ = 1 := one_mul 1

lemma Gspec_eq :
    Gspec = (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ * (1 - X ^ 3)⁻¹ := by
  have hc2 : constantCoeff (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
  have hc3 : constantCoeff (1 - X ^ 3 : PowerSeries ℚ) ≠ 0 := by simp
  have hc5 : constantCoeff (1 - X ^ 5 : PowerSeries ℚ) ≠ 0 := by simp
  have hc25 : constantCoeff ((1 - X ^ 2) * (1 - X ^ 5) : PowerSeries ℚ) ≠ 0 := by simp
  have hpoly : (1 + X ^ 3 + X ^ 6 + X ^ 9 : PowerSeries ℚ) * (1 - X ^ 3) = 1 - X ^ 12 := by
    ring
  have hmul : Gspec * (((1 - X ^ 2) * (1 - X ^ 5)) * (1 - X ^ 3)) = 1 - X ^ 12 := by
    calc
      Gspec * (((1 - X ^ 2) * (1 - X ^ 5)) * (1 - X ^ 3))
        = (Gspec * (1 - X ^ 2)) * (1 - X ^ 5) * (1 - X ^ 3) := by ring
      _ = Hspec * (1 - X ^ 5) * (1 - X ^ 3) := by rw [Gspec_mul_one_sub_X2]
      _ = (1 + X ^ 3 + X ^ 6 + X ^ 9) * (1 - X ^ 3) := by rw [Hspec_mul_one_sub_X5]
      _ = 1 - X ^ 12 := hpoly
  have h1 : Gspec * ((1 - X ^ 2) * (1 - X ^ 5)) = (1 - X ^ 12) * (1 - X ^ 3)⁻¹ := by
    calc
      Gspec * ((1 - X ^ 2) * (1 - X ^ 5))
        = (Gspec * ((1 - X ^ 2) * (1 - X ^ 5))) * ((1 - X ^ 3) * (1 - X ^ 3)⁻¹) := by
          rw [PowerSeries.mul_inv_cancel _ hc3, mul_one]
      _ = (Gspec * (((1 - X ^ 2) * (1 - X ^ 5)) * (1 - X ^ 3))) * (1 - X ^ 3)⁻¹ := by ring
      _ = (1 - X ^ 12) * (1 - X ^ 3)⁻¹ := by rw [hmul]
  calc
    Gspec
      = (Gspec * ((1 - X ^ 2) * (1 - X ^ 5))) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc25, mul_one]
    _ = (1 - X ^ 12) * (1 - X ^ 3)⁻¹ * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ := by rw [h1]
    _ = (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ * (1 - X ^ 3)⁻¹ := by ring

lemma inv_one_sub_X_pow_coeff {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    PowerSeries.coeff j (1 - X ^ d : PowerSeries ℚ)⁻¹ = if d ∣ j then 1 else 0 := by
  let invS : PowerSeries ℚ := PowerSeries.mk fun j => if d ∣ j then 1 else 0
  have hmul : invS * (1 - X ^ d) = 1 := by
    ext k
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
    simp only [invS, PowerSeries.coeff_mk]
    by_cases hk0 : k = 0
    · subst hk0
      simp [show d ≠ 0 by omega]
    · rw [if_neg hk0]
      by_cases hk_lt : k < d
      · rw [if_neg (by omega : ¬ d ≤ k), sub_zero]
        have hndvd : ¬ (d ∣ k) := Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
        simp [hndvd]
      · rw [if_pos (by omega : d ≤ k)]
        have hle : d ≤ k := by omega
        have hdvd_iff : d ∣ k ↔ d ∣ k - d :=
          ⟨fun h => Nat.dvd_sub h (dvd_refl d),
           fun h => by have := Nat.dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hle] at this⟩
        split_ifs with h1 h2 h2
        · ring
        · exact absurd (hdvd_iff.mp h1) h2
        · exact absurd (hdvd_iff.mpr h2) h1
        · ring
  have hc : constantCoeff (1 - X ^ d : PowerSeries ℚ) ≠ 0 := by
    simp [show d ≠ 0 by omega]
  have heq : (1 - X ^ d : PowerSeries ℚ)⁻¹ = invS :=
    (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr hmul
  rw [heq]
  simp [invS]

lemma coeff_prod_inv_eq_card (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (k : ℕ) :
    PowerSeries.coeff k (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
      (((Finset.Icc 1 (2 ^ k)).filter fun u =>
        (∀ p ∈ u.primeFactors, p ∈ Q) ∧ oddWeight u = k).card : ℚ) := by
  induction Q using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, inv_one, PowerSeries.coeff_one, Finset.notMem_empty]
    by_cases hk : k = 0
    · subst hk
      have hset :
          (Finset.Icc 1 (2 ^ 0)).filter
              (fun u => (∀ p ∈ u.primeFactors, False) ∧ oddWeight u = 0) = {1} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc, pow_zero, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩
          omega
        · rintro rfl
          simp [oddWeight_one]
      rw [hset]
      simp
    · have hset :
          (Finset.Icc 1 (2 ^ k)).filter
              (fun u => (∀ p ∈ u.primeFactors, False) ∧ oddWeight u = k) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and,
          and_imp]
        intro hu1 _ hpf hw
        have hu_pf : u.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hpf
        have hu1' : u = 1 := by
          by_contra hne
          have := Nat.exists_prime_and_dvd hne
          rcases this with ⟨p, hp, hdvd⟩
          have hmem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
          rw [hu_pf] at hmem
          simp at hmem
        subst hu1'
        rw [oddWeight_one] at hw
        exact hk hw.symm
      rw [hset]
      simp [hk]
  | @insert p₀ Q hp₀ ih =>
    have hp₀_prime : p₀.Prime := hQ p₀ (Finset.mem_insert_self p₀ Q)
    have hQ_sub : ∀ p ∈ Q, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hcp0 : constantCoeff (1 - X ^ (p₀ + 1) : PowerSeries ℚ) ≠ 0 := by simp
    have hcQ : constantCoeff (∏ x ∈ Q, (1 - X ^ (x + 1) : PowerSeries ℚ)) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => by simp
    rw [Finset.prod_insert hp₀, inv_mul_ps hcp0 hcQ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        PowerSeries.coeff x (1 - X ^ (p₀ + 1) : PowerSeries ℚ)⁻¹ *
          PowerSeries.coeff y (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹) k]
    have hLHS :
        ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff j (1 - X ^ (p₀ + 1) : PowerSeries ℚ)⁻¹ *
              PowerSeries.coeff (k - j) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
          ∑ e ∈ Finset.range (k / (p₀ + 1) + 1),
            (((Finset.Icc 1 (2 ^ (k - e * (p₀ + 1)))).filter fun u =>
              (∀ p ∈ u.primeFactors, p ∈ Q) ∧ oddWeight u = k - e * (p₀ + 1)).card : ℚ) := by
      have hant :
          ∑ j ∈ Finset.range (k + 1),
              PowerSeries.coeff j (1 - X ^ (p₀ + 1) : PowerSeries ℚ)⁻¹ *
                PowerSeries.coeff (k - j) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
            ∑ j ∈ Finset.range (k + 1),
              (if p₀ + 1 ∣ j then (1 : ℚ) else 0) *
                PowerSeries.coeff (k - j) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inv_one_sub_X_pow_coeff (Nat.succ_pos p₀)]
      rw [hant]
      have hcard :
          ∑ j ∈ Finset.range (k + 1),
              (if p₀ + 1 ∣ j then (1 : ℚ) else 0) *
                PowerSeries.coeff (k - j) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
            ∑ e ∈ Finset.range (k / (p₀ + 1) + 1),
              PowerSeries.coeff (k - e * (p₀ + 1)) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ := by
        simp_rw [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter (p := fun j => p₀ + 1 ∣ j)
          (f := fun j => PowerSeries.coeff (k - j) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹)]
        refine Finset.sum_bij (fun j _ => j / (p₀ + 1)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hj.1))
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_filter] at hj1 hj2
          rw [← Nat.div_mul_cancel hj1.2, ← Nat.div_mul_cancel hj2.2, heq]
        · intro e he
          rw [Finset.mem_range] at he
          refine ⟨e * (p₀ + 1), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            have hle : e * (p₀ + 1) ≤ k := by
              have := Nat.le_of_lt_succ he
              calc
                e * (p₀ + 1) ≤ (k / (p₀ + 1)) * (p₀ + 1) := Nat.mul_le_mul_right _ this
                _ ≤ k := Nat.div_mul_le_self k (p₀ + 1)
            exact ⟨Nat.lt_succ_of_le hle, dvd_mul_left (p₀ + 1) e⟩
          · exact Nat.mul_div_cancel e (Nat.succ_pos p₀)
        · intro j hj
          rw [Finset.mem_filter] at hj
          rw [Nat.div_mul_cancel hj.2]
      rw [hcard]
      refine Finset.sum_congr rfl fun e _ => ih hQ_sub (k - e * (p₀ + 1))
    rw [hLHS]
    norm_cast
    rw [← Finset.card_sigma]
    let S := (Finset.Icc 1 (2 ^ k)).filter fun u =>
      (∀ p ∈ u.primeFactors, p ∈ insert p₀ Q) ∧ oddWeight u = k
    let T := (Finset.range (k / (p₀ + 1) + 1)).sigma fun e =>
      (Finset.Icc 1 (2 ^ (k - e * (p₀ + 1)))).filter fun u =>
        (∀ p ∈ u.primeFactors, p ∈ Q) ∧ oddWeight u = k - e * (p₀ + 1)
    change T.card = S.card
    refine Finset.card_bij'
      (fun x _ => p₀ ^ x.1 * x.2)
      (fun u _ => ⟨u.factorization p₀, u / p₀ ^ (u.factorization p₀)⟩) ?_ ?_ ?_ ?_
    · rintro ⟨e, u⟩ hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hx
      dsimp only at hx
      rcases hx with ⟨he, ⟨hu1, _⟩, hpf, hw⟩
      have he_le : e * (p₀ + 1) ≤ k := by
        have := Nat.le_of_lt_succ he
        calc
          e * (p₀ + 1) ≤ (k / (p₀ + 1)) * (p₀ + 1) := Nat.mul_le_mul_right _ this
          _ ≤ k := Nat.div_mul_le_self k (p₀ + 1)
      have hprod_pos : 1 ≤ p₀ ^ e * u :=
        Nat.mul_pos (pow_pos hp₀_prime.pos e) hu1
      have hw_mul : oddWeight (p₀ ^ e * u) = k := by
        rw [oddWeight_mul (pow_ne_zero e hp₀_prime.ne_zero) (by omega),
          oddWeight_pow hp₀_prime, hw]
        omega
      have hbound : p₀ ^ e * u ≤ 2 ^ k := by
        rw [← hw_mul]
        exact le_two_pow_oddWeight hprod_pos
      have hpf_mul : ∀ p ∈ (p₀ ^ e * u).primeFactors, p ∈ insert p₀ Q := by
        intro p hp
        rw [Nat.primeFactors_mul (pow_ne_zero e hp₀_prime.ne_zero) (by omega),
          Finset.mem_union] at hp
        rcases hp with hp | hp
        · have : p = p₀ := by
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hdvd := Nat.dvd_of_mem_primeFactors hp
            exact ((hp₀_prime.dvd_iff_eq hpp.ne_one).mp (hpp.dvd_of_dvd_pow hdvd)).symm
          exact this ▸ Finset.mem_insert_self p₀ Q
        · exact Finset.mem_insert_of_mem (hpf p hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hbound⟩, hpf_mul, hw_mul⟩
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      rcases hu with ⟨⟨hu1, _⟩, hpf, hw⟩
      let e := u.factorization p₀
      let v := u / p₀ ^ e
      have hdvd : p₀ ^ e ∣ u := Nat.ordProj_dvd u p₀
      have hmul : p₀ ^ e * v = u := Nat.mul_div_cancel' hdvd
      have hv1 : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp₀_prime.pos e)
      have hv_not_dvd : ¬ (p₀ ∣ v) := Nat.not_dvd_ordCompl hp₀_prime (by omega)
      have hpf_v : ∀ p ∈ v.primeFactors, p ∈ Q := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ v := Nat.dvd_of_mem_primeFactors hp
        have hp_dvd_u : p ∣ u := dvd_trans hp_dvd (by rw [← hmul]; exact dvd_mul_left v (p₀ ^ e))
        have hp_mem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_u, by omega⟩
        rcases Finset.mem_insert.mp (hpf p hp_mem) with rfl | hq
        · exact absurd hp_dvd hv_not_dvd
        · exact hq
      have hw_v : oddWeight v = k - e * (p₀ + 1) := by
        have hw' := hw
        conv_lhs at hw' => rw [← hmul, oddWeight_mul (pow_ne_zero e hp₀_prime.ne_zero) (by omega),
          oddWeight_pow hp₀_prime]
        omega
      have he_le : e * (p₀ + 1) ≤ k := by
        have hw' := hw
        conv_lhs at hw' => rw [← hmul, oddWeight_mul (pow_ne_zero e hp₀_prime.ne_zero) (by omega),
          oddWeight_pow hp₀_prime]
        omega
      have he_lt : e < k / (p₀ + 1) + 1 := by
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le (Nat.succ_pos p₀) |>.mpr he_le)
      have hv_bound : v ≤ 2 ^ (k - e * (p₀ + 1)) := by
        rw [← hw_v]
        exact le_two_pow_oddWeight hv1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr he_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv1, hv_bound⟩, hpf_v, hw_v⟩⟩
    · rintro ⟨e, u⟩ hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hx
      dsimp only at hx
      rcases hx with ⟨_, ⟨hu1, _⟩, hpf, _⟩
      have hu_not_dvd : ¬ (p₀ ∣ u) := by
        intro hdvd
        have hmem : p₀ ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hdvd, by omega⟩
        exact hp₀ (hpf p₀ hmem)
      have hfac0 : u.factorization p₀ = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hu_not_dvd
      have hfac : (p₀ ^ e * u).factorization p₀ = e := by
        rw [Nat.factorization_mul (pow_ne_zero e hp₀_prime.ne_zero) (by omega),
          Finsupp.add_apply, Nat.Prime.factorization_pow hp₀_prime, Finsupp.single_eq_same, hfac0,
          add_zero]
      dsimp only
      refine Sigma.ext hfac (heq_of_eq ?_)
      rw [hfac, Nat.mul_div_cancel_left _ (pow_pos hp₀_prime.pos e)]
    · intro u _
      exact Nat.mul_div_cancel' (Nat.ordProj_dvd u p₀)

theorem solution_main :
    ∀ n : ℕ, 1 ≤ n →
      ((a n : ℚ) = PowerSeries.coeff n
        (X * (1 - X)⁻¹ + (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ *
          (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹)) := by
  intro n hn
  have ha : (a n : ℚ) = 1 + ((Spos n).card : ℚ) := by
    rw [a_eq_one_add_card_Spos hn]
    push_cast
    rfl
  have hX : PowerSeries.coeff n (X * (1 - X)⁻¹ : PowerSeries ℚ) = 1 := by
    have hinv : PowerSeries.coeff (n - 1) (1 - X : PowerSeries ℚ)⁻¹ = 1 := by
      simpa using inv_one_sub_X_pow_coeff (d := 1) (by omega) (n - 1)
    cases n with
    | zero => omega
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      simpa using hinv
  rw [ha, map_add, hX]
  congr 1
  by_cases hn1 : n = 1
  · subst hn1
    have hS0 : Spos 1 = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨him, hm_pos⟩
      rcases Finset.mem_image.mp him with ⟨P, _, rfl⟩
      have hne : P.parts ≠ 0 := by
        intro h0
        have hs := P.parts_sum
        rw [h0, Multiset.sum_zero] at hs
        omega
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨p, hp⟩
      have hp1 : p = 1 := by
        have hpos := P.parts_pos hp
        have hle := Multiset.le_sum_of_mem hp
        rw [P.parts_sum] at hle
        omega
      have h0mem : 0 ∈ P.parts.map (· - 1) :=
        Multiset.mem_map.mpr ⟨p, hp, by omega⟩
      rw [Multiset.prod_eq_zero h0mem] at hm_pos
      omega
    rw [hS0]
    have hp1 : (Finset.range (1 + 1)).filter Nat.Prime = ∅ := by decide
    rw [hp1, Finset.prod_empty, inv_one, mul_one]
    have hc25 : constantCoeff ((1 - X ^ 2) * (1 - X ^ 5) : PowerSeries ℚ) ≠ 0 := by simp
    have hcoeff1 : PowerSeries.coeff 1 ((1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ : PowerSeries ℚ) = 0 := by
      have h0 : PowerSeries.coeff 0 ((1 - X ^ 2) * (1 - X ^ 5) : PowerSeries ℚ)⁻¹ = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
        simp
      have h1 : PowerSeries.coeff 1 ((1 - X ^ 2) * (1 - X ^ 5) : PowerSeries ℚ)⁻¹ = 0 := by
        have hmul1 :
            PowerSeries.coeff 1 (((1 - X ^ 2) * (1 - X ^ 5)) *
              ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ : PowerSeries ℚ) = 0 := by
          rw [PowerSeries.mul_inv_cancel _ hc25, PowerSeries.coeff_one]
          simp
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hmul1
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hmul1
        have hc0 : PowerSeries.coeff 0 ((1 - X ^ 2) * (1 - X ^ 5) : PowerSeries ℚ) = 1 := by simp
        have hc1 : PowerSeries.coeff 1 ((1 - X ^ 2) * (1 - X ^ 5) : PowerSeries ℚ) = 0 := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
          simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        rw [hc0, hc1, zero_mul, add_zero, one_mul] at hmul1
        exact hmul1
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have ha0 : PowerSeries.coeff 0 (1 - X ^ 12 : PowerSeries ℚ) = 1 := by simp
      have ha1 : PowerSeries.coeff 1 (1 - X ^ 12 : PowerSeries ℚ) = 0 := by
        simp [PowerSeries.coeff_X_pow]
      rw [ha0, ha1, h1, h0]
      ring
    rw [hcoeff1]
    simp
  · have hn2 : 2 ≤ n := by omega
    let P := (Finset.range (n + 1)).filter Nat.Prime
    have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    let Q := P.erase 2
    have hPQ : P = insert 2 Q := (Finset.insert_erase h2mem).symm
    have h2not : 2 ∉ Q := Finset.notMem_erase 2 P
    have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hprod_eq :
        (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ *
            (∏ p ∈ P, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
          Gspec * (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ := by
      have hcp2 : constantCoeff (1 - X ^ (2 + 1) : PowerSeries ℚ) ≠ 0 := by simp
      have hcQ : constantCoeff (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ)) ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun p _ => by simp
      rw [hPQ, Finset.prod_insert h2not, inv_mul_ps hcp2 hcQ, Gspec_eq]
      ring
    rw [hprod_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => PowerSeries.coeff x Gspec *
        PowerSeries.coeff y (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹) n]
    have hcoeff_prod :
        ∀ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
            (((Finset.Icc 1 (2 ^ k)).filter fun u => Odd u ∧ oddWeight u = k).card : ℚ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_prod_inv_eq_card Q hQ_prime k]
      refine congrArg (Nat.cast : ℕ → ℚ) (congrArg Finset.card ?_)
      refine Finset.filter_congr fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      constructor
      · rintro ⟨hpf, hw⟩
        refine ⟨?_, hw⟩
        have hnot2 : ¬ (2 ∣ u) := by
          intro hdvd
          have hmem2 : 2 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, by omega⟩
          exact h2not (hpf 2 hmem2)
        rcases Nat.even_or_odd u with ⟨t, ht⟩ | hod
        · exfalso; exact hnot2 ⟨t, by omega⟩
        · exact hod
      · rintro ⟨hu_odd, hw⟩
        refine ⟨fun p hp => ?_, hw⟩
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_ne2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr hp_dvd)
        have hp_mem_list : p ∈ u.primeFactorsList :=
          Nat.mem_primeFactorsList'.mpr ⟨hp_prime, hp_dvd, by omega⟩
        have hp_le : p + 1 ≤ oddWeight u := by
          unfold oddWeight
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp_mem_list, rfl⟩)
        have hp_mem_P : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
        exact Finset.mem_erase.mpr ⟨hp_ne2, hp_mem_P⟩
    have hsum_eq :
        ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k Gspec *
              PowerSeries.coeff (n - k) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ =
          ∑ k ∈ Finset.range (n + 1),
            ((countA (n - k) *
              ((Finset.Icc 1 (2 ^ k)).filter fun u => Odd u ∧ oddWeight u = k).card : ℕ) : ℚ) := by
      rw [← Finset.sum_range_reflect (fun k =>
        PowerSeries.coeff k Gspec *
          PowerSeries.coeff (n - k) (∏ p ∈ Q, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - 1 - k = n - k by omega,
        show n - (n - k) = k by omega,
        hcoeff_prod k (Finset.mem_range.mpr hk)]
      simp only [Gspec, PowerSeries.coeff_mk]
      push_cast
      ring
    have hsum_nat :
        (Spos n).card =
          ∑ k ∈ Finset.range (n + 1),
            countA (n - k) *
              ((Finset.Icc 1 (2 ^ k)).filter fun u => Odd u ∧ oddWeight u = k).card := by
      have hS_eq :
          (Spos n).card =
            ((Finset.Icc 1 (2 ^ n)).filter (CanRep n)).card := by
        congr 1
        ext m
        rw [Finset.mem_filter, Finset.mem_Icc, mem_Spos_iff hn]
        constructor
        · intro hc
          have hm := canRep_imp_mem_Spos hc
          exact ⟨⟨hc.1, mem_Spos_bound hm⟩, hc⟩
        · exact fun h => h.2
      rw [hS_eq]
      let U := (Finset.Icc 1 (2 ^ n)).filter fun u => Odd u ∧ oddWeight u ≤ n
      have hbij1 :
          ((Finset.Icc 1 (2 ^ n)).filter (CanRep n)).card =
            (U.sigma fun u =>
              (Finset.range (n - oddWeight u + 1)).filter fun a =>
                ((n - oddWeight u) % 2 = a % 2 ∧ 3 * a - 2 * (a / 4) ≤ n - oddWeight u) ∨
                (2 ≤ a ∧ (n - oddWeight u) % 2 = (a + 1) % 2 ∧
                  3 * a - (2 * ((a - 2) / 4) + 1) ≤ n - oddWeight u)).card := by
        refine Finset.card_bij'
          (fun m _ => ⟨m / 2 ^ (m.factorization 2), m.factorization 2⟩)
          (fun x _ => 2 ^ x.2 * x.1) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rcases hm with ⟨⟨hm1, hm2n⟩, hm_pos, hcore⟩
          set a := m.factorization 2
          set u := m / 2 ^ a
          have hdvd : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
          have hmul : 2 ^ a * u = m := Nat.mul_div_cancel' hdvd
          have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) Nat.one_le_two_pow
          have hu_odd : Odd u := by
            have hnot : ¬ (2 ∣ u) := Nat.not_dvd_ordCompl (by decide) (by omega : m ≠ 0)
            rcases Nat.even_or_odd u with ⟨t, ht⟩ | hod
            · exfalso; exact hnot ⟨t, by omega⟩
            · exact hod
          have hu_le : u ≤ 2 ^ n := by
            have : u ≤ m := by
              rw [← hmul]
              exact Nat.le_mul_of_pos_left u Nat.one_le_two_pow
            omega
          have heven_w := even_oddWeight_of_odd hu_odd
          unfold CanRepCore at hcore
          have hw_le : oddWeight u ≤ n := by
            rcases hcore with ⟨_, hle⟩ | ⟨ha2, _, hle⟩ <;> omega
          have ha_le : a ≤ n - oddWeight u := by
            rcases hcore with ⟨_, hle⟩ | ⟨ha2, _, hle⟩ <;> omega
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
          dsimp only
          refine ⟨⟨⟨hu1, hu_le⟩, hu_odd, hw_le⟩, Nat.lt_succ_of_le ha_le, ?_⟩
          rcases heven_w with ⟨t, ht⟩
          rcases hcore with ⟨hpar, hle⟩ | ⟨ha2, hpar, hle⟩
          · left; exact ⟨by omega, by omega⟩
          · right; exact ⟨ha2, by omega, by omega⟩
        · rintro ⟨u, a⟩ hx
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hx
          dsimp only at hx
          rcases hx with ⟨⟨⟨hu1, _⟩, hu_odd, hw_le⟩, _, hcond⟩
          have heven_w := even_oddWeight_of_odd hu_odd
          have hcore : CanRepCore n a u := by
            rcases heven_w with ⟨t, ht⟩
            rcases hcond with ⟨hpar, hle⟩ | ⟨ha2, hpar, hle⟩
            · left; exact ⟨by omega, by omega⟩
            · right; exact ⟨ha2, by omega, by omega⟩
          have hm_pos : 1 ≤ 2 ^ a * u := Nat.mul_pos Nat.one_le_two_pow hu1
          have hm_le : 2 ^ a * u ≤ 2 ^ n := two_pow_mul_le_of_canRepCore hu1 hcore
          have ha_eq : (2 ^ a * u).factorization 2 = a := by
            rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) (by omega),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
            have h2 : u.factorization 2 = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              right; left
              intro hdvd
              rcases hu_odd with ⟨t, ht⟩
              rcases hdvd with ⟨s, hs⟩
              omega
            omega
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hm_pos, hm_le⟩, hm_pos, ?_⟩
          dsimp only
          rw [ha_eq, Nat.mul_div_cancel_left _ Nat.one_le_two_pow]
          exact hcore
        · intro m _
          exact Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
        · rintro ⟨u, a⟩ hx
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
          dsimp only at hx
          rcases hx with ⟨⟨⟨hu1, _⟩, hu_odd, _⟩, _⟩
          have ha_eq : (2 ^ a * u).factorization 2 = a := by
            rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) (by omega),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
            have h2 : u.factorization 2 = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              right; left
              intro hdvd
              rcases hu_odd with ⟨t, ht⟩
              rcases hdvd with ⟨s, hs⟩
              omega
            omega
          dsimp only
          refine Sigma.ext ?_ (heq_of_eq ha_eq)
          rw [ha_eq, Nat.mul_div_cancel_left _ Nat.one_le_two_pow]
      rw [hbij1, Finset.card_sigma]
      have hsum_u :
          ∑ u ∈ U,
              ((Finset.range (n - oddWeight u + 1)).filter fun a =>
                ((n - oddWeight u) % 2 = a % 2 ∧ 3 * a - 2 * (a / 4) ≤ n - oddWeight u) ∨
                (2 ≤ a ∧ (n - oddWeight u) % 2 = (a + 1) % 2 ∧
                  3 * a - (2 * ((a - 2) / 4) + 1) ≤ n - oddWeight u)).card =
            ∑ u ∈ U, countA (n - oddWeight u) := rfl
      rw [hsum_u]
      have hfiber :
          ∑ u ∈ U, countA (n - oddWeight u) =
            ∑ k ∈ Finset.range (n + 1),
              ∑ u ∈ U.filter (fun u => oddWeight u = k), countA (n - k) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := oddWeight) (t := Finset.range (n + 1))
          (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2.2))]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
      rw [hfiber]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      refine congrArg (countA (n - k) * ·) (congrArg Finset.card ?_)
      ext u
      simp only [U, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hu1, _⟩, hu_odd, _⟩, hwk⟩
        refine ⟨⟨hu1, ?_⟩, hu_odd, hwk⟩
        rw [← hwk]
        exact le_two_pow_oddWeight hu1
      · rintro ⟨⟨hu1, hle_k⟩, hu_odd, hwk⟩
        have hle_n : u ≤ 2 ^ n :=
          le_trans hle_k (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ hk))
        exact ⟨⟨⟨hu1, hle_n⟩, hu_odd, by omega⟩, hwk⟩
    rw [hsum_eq]
    exact_mod_cast hsum_nat

end OMA.P_oeis_a139807

theorem OMA.solution : type_of% @OMA.S_oeis_a139807.main := by
  exact OMA.P_oeis_a139807.solution_main

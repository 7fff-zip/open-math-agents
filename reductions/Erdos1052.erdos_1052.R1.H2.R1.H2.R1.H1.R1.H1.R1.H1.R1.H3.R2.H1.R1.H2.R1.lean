import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-! Prime-supplier constraints for the two-prime kernel, split by the exponent of w. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

open OMA.Erdos1052HighSupplier
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem no_even_power_source {q p e : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (he : Even e) : ¬ q ∣ p ^ e + 1 := by
  intro hd
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp he
  have hd' : q ∣ (p ^ k) ^ (2 ^ 1) + 1 := by
    rwa [← pow_mul, pow_one, mul_comm k 2, ← hk]
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq (by omega) hd'
  norm_num at hj
  omega

private theorem simple_suppliers {n z w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ ({z,w} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (ha : Even (padicValNat 2 n))
    (hz : Even (n.factorization z)) (hw : Even (n.factorization w))
    {q : ℕ} (hq : q = 31 ∨ q = 223 ∨ q = 607) (hqn : q ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2100 ≤ p ∧ n.factorization p = 1 ∧ q ∣ p + 1 := by
  have hqP : q.Prime := by rcases hq with rfl | rfl | rfl <;> norm_num
  have hq4 : q % 4 = 3 := by rcases hq with rfl | rfl | rfl <;> decide
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul h]
    exact dvd_mul_of_dvd_right hqn 2
  obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hqP.prime _).mp hd
  rw [add_comm] at hpd
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at hpd
    exact no_even_power_source hqP hq4 ha hpd
  have hpz : p ≠ z := by
    rintro rfl
    exact no_even_power_source hqP hq4 hz hpd
  have hpw : p ≠ w := by
    rintro rfl
    exact no_even_power_source hqP hq4 hw hpd
  obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have hpe := simple_of_not_kernel h hS hpP hp2 hpn hpz hpw
  rw [hpe, pow_one] at hpd
  refine ⟨p, hpP, hpn, ?_, hpe, hpd⟩
  by_contra! hpmin
  rcases hsmall p hpP hpn hpmin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp2 rfl
  all_goals rcases hq with rfl | rfl | rfl <;> norm_num at hpd

private theorem lower_valuation {n q p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors) :
    (p ^ n.factorization p + 1).factorization q ≤ n.factorization q := by
  rw [odd_valuation_balance h hq hq2]
  exact Finset.single_le_sum (f := fun i => (i ^ n.factorization i + 1).factorization q)
    (fun _ _ => Nat.zero_le _) hp

private theorem distinct_sources {n q p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hpq : q ∣ p ^ n.factorization p + 1) (hrq : q ∣ r ^ n.factorization r + 1) : False := by
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by simp [Finset.insert_subset, hp, hr]
  have hle := Finset.sum_le_sum_of_subset (f := fun i => (i ^ n.factorization i + 1).factorization q) hsub
  rw [Finset.sum_pair hne, ← odd_valuation_balance h hq hq2, he] at hle
  have h1 : 1 ≤ (p ^ n.factorization p + 1).factorization q :=
    hq.factorization_pos_of_dvd (Nat.succ_ne_zero _) hpq
  have h2 : 1 ≤ (r ^ n.factorization r + 1).factorization q :=
    hq.factorization_pos_of_dvd (Nat.succ_ne_zero _) hrq
  exact (by decide : ¬ (1 + 1 : ℕ) ≤ 1) ((Nat.add_le_add h1 h2).trans hle)

private theorem odd_successor_sieve {n z w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ ({z,w} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : 54525953 ≤ z) (hwlo : 2100 ≤ w) (hwhi : w ≤ 24989)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hodd : Odd (n.factorization w)) :
    ∀ q, q.Prime → q ≠ 2 → q ∣ w + 1 →
      (q = 31 ∨ q = 223 ∨ q = 607 ∨ 2100 ≤ q) ∧ ¬ q^2 ∣ w + 1 := by
  obtain ⟨hwP, hw2, hwSq⟩ := (hS w).mp (by simp)
  have hwn := (dvd_pow_self w (by decide : 2 ≠ 0)).trans hwSq
  have hwm : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwP, hwn, h.2.ne'⟩
  have hwd : w + 1 ∣ w ^ n.factorization w + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow w 1
  intro q hq hq2 hqw
  have hqz : q ≠ z := by
    intro he
    have := Nat.le_of_dvd (Nat.succ_pos w) hqw
    omega
  have hqnw : q ≠ w := by
    rintro rfl
    exact hwP.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp hqw)
  have hqn := component_odd_prime_dvd h hwP hwn hq hq2 (hqw.trans hwd)
  have hqe := simple_of_not_kernel h hS hq hq2 hqn hqz hqnw
  have hno : ∀ {r : ℕ}, r.Prime → r ∣ n → r < 2100 → r ≠ 2 → q ∣ r + 1 → False := by
    intro r hr hrn hrlt hr2 hqr
    have hrz : r ≠ z := by omega
    have hrw : r ≠ w := by omega
    have hre := simple_of_not_kernel h hS hr hr2 hrn hrz hrw
    have hrm := Nat.mem_primeFactors.mpr ⟨hr, hrn, h.2.ne'⟩
    apply distinct_sources h hq hq2 hqe hwm hrm (Ne.symm hrw) (hqw.trans hwd)
    rwa [hre, pow_one]
  refine ⟨?_, ?_⟩
  · by_cases hqhi : 2100 ≤ q
    · exact Or.inr (Or.inr (Or.inr hqhi))
    rcases hsmall q hq hqn (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hq2 rfl).elim
    · exact (hno (r := 5) (by decide) h5 (by decide) (by decide) (by decide)).elim
    · exact (hno (r := 19) (by decide) h19 (by decide) (by decide) (by decide)).elim
    · exact (hno (r := 223) (by norm_num) h223 (by decide) (by decide) (by decide)).elim
    · exact (hno (r := 607) (by norm_num) h607 (by decide) (by decide) (by decide)).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro hqSq
    have hl := lower_valuation h hq hq2 hwm
    have h2 : 2 ≤ (w ^ n.factorization w + 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp (hqSq.trans hwd)
    exact (by decide : ¬ (2 : ℕ) ≤ 1) ((h2.trans hl).trans_eq hqe)

-- Odd exponents force a restricted squarefree odd part of w + 1.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w →
    Odd (n.factorization w) → w % 3 = 1 →
    (∀ q, q.Prime → q ≠ 2 → q ∣ w + 1 →
      (q = 31 ∨ q = 223 ∨ q = 607 ∨ 2100 ≤ q) ∧ ¬ q^2 ∣ w + 1) → a ≤ A

-- Even exponents force simple donors for all three outstanding small primes.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w →
    Even (n.factorization w) →
    (∀ q : ℕ, q = 31 ∨ q = 223 ∨ q = 607 →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2100 ≤ p ∧ n.factorization p = 1 ∧ q ∣ p + 1) → a ≤ A

section

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n z w t b
  dsimp only
  intro h hsq hS hmin hprod h3 h5 h7 h19 h31 h223 h607 hsmall hN
    hthick ht hb hab h25 h30 h36 h77 hF hz3 hzmin hwmin hwmax hwn hwz hsum
  let S : Finset ℕ := {z,w}
  have hzS : z ∈ S := by simp [S]
  have hwS : w ∈ S := by simp [S]
  have hparity := (hN S (Finset.Subset.rfl)
    (fun p hp => ⟨((hS p).mp hp).1, hmin p hp⟩) hprod).2
  rcases Nat.even_or_odd (n.factorization w) with he | ho
  · have ha : Even (padicValNat 2 n) := by
      rw [hab]
      exact even_iff_two_dvd.mpr ((dvd_pow_self 2 (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 20) ht))).trans
        (dvd_mul_right (2 ^ t) b))
    have hdonor : ∀ q : ℕ, q = 31 ∨ q = 223 ∨ q = 607 →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2100 ≤ p ∧ n.factorization p = 1 ∧ q ∣ p + 1 := by
      intro q hq
      apply simple_suppliers h hS hsmall ha (hparity z hzS hz3) he hq
      rcases hq with rfl | rfl | rfl <;> assumption
    exact (hC n z w t b h hsq hS hmin hprod h3 h5 h7 h19 h31 h223 h607
      hsmall hN hthick ht hb hab h25 h30 h36 h77 hF hz3 hzmin hwmin hwmax
      hwn hwz hsum he hdonor).trans (le_max_right B C)
  · have hw3 : w % 3 = 1 := by
      have hne2 : w % 3 ≠ 2 := fun hmod =>
        (Nat.not_even_iff_odd.mpr ho) (hparity w hwS hmod)
      have hne0 : w % 3 ≠ 0 := by
        intro hm
        have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ((hS w).mp hwS).1).mp
          (Nat.dvd_of_mod_eq_zero hm)
        exact (ne_of_lt (lt_of_lt_of_le (by decide : 3 < 2100) hwmin)) heq
      exact (by omega : ∀ m : ℕ, m < 3 → m ≠ 0 → m ≠ 2 → m = 1)
        _ (Nat.mod_lt _ (by decide)) hne0 hne2
    have hsieve := odd_successor_sieve h hS hzmin hwmin hwmax h5 h19 h223 h607 hsmall ho
    exact (hB n z w t b h hsq hS hmin hprod h3 h5 h7 h19 h31 h223 h607
      hsmall hN hthick ht hb hab h25 h30 h36 h77 hF hz3 hzmin hwmin hwmax
      hwn hwz hsum ho hw3 hsieve).trans (le_max_left B C)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

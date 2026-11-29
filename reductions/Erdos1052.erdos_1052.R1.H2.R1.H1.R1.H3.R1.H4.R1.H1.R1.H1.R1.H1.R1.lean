import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-! Parity balance at 821 and forced prime divisors in the 410 mod 820 branch. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1
-- Credit: @agentcarlosian

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem component {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ 1 + q ^ n.factorization q) : r ∣ n :=
  dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn qm hd)

private theorem repeated_member {n q r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (par : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (qm : q ∈ n.primeFactors) (rp : r.Prime) (r2 : r ≠ 2) (r3 : r % 3 = 2)
    (hd : r ∣ 1 + q ^ n.factorization q) : r ∈ S := by
  have rd := component hn qm rp r2 hd
  have rm := Nat.mem_primeFactors.mpr ⟨rp, rd, hn.2.ne'⟩
  have ep := fact_pos rm
  have he := par r rm r3
  exact (hS _).mpr ⟨rp, r2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private theorem dvd_one_add_pow_of_zmod {r b e : ℕ} (h : (1 : ZMod r) + (b : ZMod r) ^ e = 0) :
    r ∣ 1 + b ^ e := by
  apply (ZMod.natCast_eq_zero_iff (1 + b ^ e) r).mp
  push_cast
  exact h

private theorem not_dvd_one_add_pow_of_zmod {r b e : ℕ} (h : (1 : ZMod r) + (b : ZMod r) ^ e ≠ 0) :
    ¬ r ∣ 1 + b ^ e := by
  intro hd
  apply h
  have hz := (ZMod.natCast_eq_zero_iff (1 + b ^ e) r).mpr hd
  push_cast at hz
  exact hz

private theorem cert_16421 : 16421 ∣ 1 + 2 ^ 8210 :=
  dvd_one_add_pow_of_zmod (by reduce_mod_char)

private theorem cert_37 : 37 ∣ 1 + 10169 ^ 410 :=
  dvd_one_add_pow_of_zmod (by reduce_mod_char)

private theorem cert_101 : 101 ∣ 1 + 10169 ^ 410 :=
  dvd_one_add_pow_of_zmod (by reduce_mod_char)

private theorem cert_281 : 281 ∣ 1 + 10169 ^ 410 :=
  dvd_one_add_pow_of_zmod (by reduce_mod_char)

private theorem cert_4973 : 4973 ∣ 1 + 10169 ^ 410 :=
  dvd_one_add_pow_of_zmod (by reduce_mod_char)

private theorem cert_13121 : 13121 ∣ 1 + 10169 ^ 410 :=
  dvd_one_add_pow_of_zmod (by reduce_mod_char)

private theorem prime_16421 : Nat.Prime 16421 := by norm_num

private theorem prime_4973 : Nat.Prime 4973 := by norm_num

private theorem prime_13121 : Nat.Prime 13121 := by norm_num

private theorem simple_bound_821 {q : ℕ} (qp : q.Prime) (hqOdd : q % 2 = 1)
    (hq3 : q % 3 = 1) (hd1 : 821 ∣ 1 + q) : q % 4926 = 3283 ∧ 8209 ≤ q := by
  have hqMod : q % 4926 = 3283 := by
    obtain ⟨k, hk⟩ := hd1
    omega
  have hqNe : q ≠ 3283 := by
    rintro rfl
    exact (by norm_num : ¬ Nat.Prime 3283) qp
  exact ⟨hqMod, by omega⟩

private theorem dvd_181549_of_410 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h820 : padicValNat 2 n % 820 = 410) : 181549 ∣ n := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hBlock : 1 + 2 ^ 410 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq]
    exact one_add_pow_dvd_of_odd_mul h820
  have hd : 181549 ∣ 1 + 2 ^ 410 :=
    dvd_one_add_pow_of_zmod (by reduce_mod_char)
  exact component hn h2 (by norm_num) (by decide) (hd.trans hBlock)

private theorem other_source_821 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ev : n.factorization 821 % 2 = 0)
    (h820 : padicValNat 2 n % 820 = 410)
    (hnd : ¬ 821 ∣ padicValNat 2 n) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 821 ∧
      Odd ((1 + q ^ n.factorization q).factorization 821) ∧ 821 ∣ 1 + q ^ n.factorization q := by
  have rp : Nat.Prime 821 := by norm_num
  have : Fact (Nat.Prime 821) := ⟨rp⟩
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  let m := padicValNat 2 n / 410
  have em : padicValNat 2 n = 410 * m := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have ml : ¬ 821 ∣ m := fun h => hnd (em ▸ dvd_mul_of_dvd_right h 410)
  have h821_dvd : 821 ∣ 2 ^ 410 + 1 := by
    rw [add_comm]
    exact dvd_one_add_pow_of_zmod (by reduce_mod_char)
  have h821_sq : ¬ 821 ^ 2 ∣ 2 ^ 410 + 1 := by
    rw [add_comm]
    exact not_dvd_one_add_pow_of_zmod (r := 821 ^ 2) (by reduce_mod_char; decide)
  have vb : padicValNat 821 (2 ^ 410 + 1) = 1 := by
    have nz : (2 : ℕ) ^ 410 + 1 ≠ 0 := Nat.succ_ne_zero _
    have lo : 1 ≤ padicValNat 821 (2 ^ 410 + 1) :=
      (padicValNat_dvd_iff_le nz).mp (by rw [pow_one]; exact h821_dvd)
    have hi := mt (padicValNat_dvd_iff_le (n := 2) nz).mpr h821_sq
    omega
  have hnd2 : ¬ (821 : ℕ) ∣ 2 ^ 410 := fun h =>
    (by decide : ¬ (821 : ℕ) ∣ 2) (rp.dvd_of_dvd_pow h)
  have lte := padicValNat.pow_add_pow (p := 821) (x := 2 ^ 410) (y := 1)
    (by decide) h821_dvd hnd2 mo
  rw [one_pow, vb, padicValNat.eq_zero_of_not_dvd ml, add_zero] at lte
  let f := fun q => (1 + q ^ n.factorization q).factorization 821
  have two_val : f 2 = 1 := by
    change (1 + 2 ^ n.factorization 2).factorization 821 = 1
    rw [Nat.factorization_def _ rp, fact2_eq, em, pow_mul, add_comm]
    exact lte
  have bal : n.factorization 821 = 1 + ∑ q ∈ n.primeFactors.erase 2, f q := by
    have eqn : n.factorization 821 = (2 * n).factorization 821 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (821 : ℕ) ∣ 2), zero_add]
    rw [eqn, ← prod_eq_two_mul hn,
      Nat.factorization_prod (g := fun q => 1 + q ^ n.factorization q) (S := n.primeFactors)
        (fun q _ => Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)),
      Finsupp.finsetSum_apply]
    change ∑ q ∈ n.primeFactors, f q = _
    rw [← Finset.add_sum_erase _ _ h2, two_val]
  have odd : Odd (∑ q ∈ n.primeFactors.erase 2, f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨hmem, ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨q2, qm⟩ := Finset.mem_erase.mp hmem
  have hd : 821 ∣ 1 + q ^ n.factorization q := by
    by_contra h
    exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  refine ⟨q, qm, q2, ?_, ho, hd⟩
  rintro rfl
  have ep := fact_pos qm
  exact rp.not_dvd_one
    ((Nat.dvd_add_iff_left (dvd_pow_self _ (show n.factorization 821 ≠ 0 by omega))).mpr hd)

private theorem no_even_supply_821 {q e : ℕ} (hq : q = 5 ∨ q = 41)
    (he : e % 2 = 0) (hd : 821 ∣ 1 + q ^ e) : False := by
  have hz := (ZMod.natCast_eq_zero_iff (1 + q ^ e) 821).mpr hd
  push_cast at hz
  have hneg : (q : ZMod 821) ^ e = -1 := by linear_combination hz
  have h410 : (q : ZMod 821) ^ 410 = 1 := by
    rcases hq with rfl | rfl <;> push_cast <;> reduce_mod_char
  have hpow : ((q : ZMod 821) ^ e) ^ 205 = 1 := by
    have hk : e = 2 * (e / 2) := by omega
    rw [hk, ← pow_mul, show 2 * (e / 2) * 205 = 410 * (e / 2) by omega,
      pow_mul, h410, one_pow]
  rw [hneg] at hpow
  have hne : ((-1 : ZMod 821) ^ 205) ≠ 1 := by reduce_mod_char; decide
  exact hne hpow

private theorem period_10169_821 {e : ℕ} (hd : 821 ∣ 1 + 10169 ^ e) : e % 820 = 410 := by
  have : Fact (Nat.Prime 821) := ⟨by norm_num⟩
  have half : (10169 : ZMod 821) ^ 410 = -1 := by reduce_mod_char
  have ord : orderOf (10169 : ZMod 821) = 820 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show 820 = 410 * 2 by decide, pow_mul, half]; norm_num
    · intro p pp pd
      have fac : p ∈ ([2, 2, 5, 41] : List ℕ) := by
        have d : p ∣ ([2, 2, 5, 41] : List ℕ).prod := pd
        obtain ⟨r, rm, rd⟩ := (Prime.dvd_prod_iff pp.prime).mp d
        have rp : r.Prime := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at rm
          rcases rm with rfl | rfl | rfl | rfl <;> norm_num
        exact ((Nat.prime_dvd_prime_iff_eq pp rp).mp rd).symm ▸ rm
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at fac
      rcases fac with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have both : (10169 : ZMod 821) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, show (10169 : ZMod 821) ^ e = -1 by linear_combination he]
    norm_num
  have d := orderOf_dvd_of_pow_eq_one both
  rw [ord] at d
  have nd : ¬ 820 ∣ e := by
    intro h
    rw [← ord, orderOf_dvd_iff_pow_eq_one] at h
    rw [h] at he
    exact (by reduce_mod_char; decide : (1 : ZMod 821) + 1 ≠ 0) he
  omega

private theorem repeated_class_821 {q e : ℕ} (hq : ¬ 821 ∣ q) (hd : 821 ∣ 1 + q ^ e) :
    (e % 2 = 1 ∧ 821 ∣ 1 + q ^ 205) ∨ (e % 4 = 2 ∧ 821 ∣ 1 + q ^ 410) := by
  have : Fact (Nat.Prime 821) := ⟨by norm_num⟩
  have hqZ : (q : ZMod 821) ≠ 0 := fun hz => hq ((ZMod.natCast_eq_zero_iff q 821).mp hz)
  have h820 : (q : ZMod 821) ^ 820 = 1 := ZMod.pow_card_sub_one_eq_one hqZ
  have heZ := (ZMod.natCast_eq_zero_iff (1 + q ^ e) 821).mpr hd
  push_cast at heZ
  have hneg : (q : ZMod 821) ^ e = -1 := by linear_combination heZ
  have h2e : (q : ZMod 821) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]; norm_num
  set d := orderOf (q : ZMod 821)
  have hd820 : d ∣ 820 := orderOf_dvd_of_pow_eq_one h820
  have hd2e : d ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hnde : ¬ d ∣ e := by
    intro h
    have h1 : (q : ZMod 821) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h1] at hneg
    exact (by reduce_mod_char; decide : (1 : ZMod 821) ≠ -1) hneg
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd820 (by decide)
  have hdeven : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    exact hnde (hcop.dvd_of_dvd_mul_left hd2e)
  obtain ⟨s, hs⟩ := hdeven
  have hspos : 0 < s := by omega
  have hs410 : s ∣ 410 := by
    obtain ⟨t, ht⟩ := hd820
    rw [hs, mul_assoc] at ht
    exact ⟨t, by omega⟩
  have hse : s ∣ e := by
    obtain ⟨k, hk⟩ := hd2e
    rw [hs, mul_assoc] at hk
    exact ⟨k, by omega⟩
  obtain ⟨k, hk⟩ := hse
  have hkodd : k % 2 = 1 := by
    by_contra hke
    have h2k : 2 ∣ k := by omega
    obtain ⟨m, rfl⟩ := h2k
    exact hnde ⟨m, by rw [hk, hs]; ring⟩
  have hsq : ((q : ZMod 821) ^ s) ^ 2 = 1 := by
    rw [← pow_mul, show s * 2 = d by omega]
    exact pow_orderOf_eq_one _
  have hsne1 : (q : ZMod 821) ^ s ≠ 1 := by
    intro h1
    have hds : d ∣ s := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd hspos hds
    omega
  have hsneg : (q : ZMod 821) ^ s = -1 := (sq_eq_one_iff.mp hsq).resolve_left hsne1
  by_cases hsodd : s % 2 = 1
  · left
    have hcop2 : Nat.Coprime s 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
    have hs205 : s ∣ 205 := hcop2.dvd_of_dvd_mul_left (show s ∣ 2 * 205 from hs410)
    obtain ⟨m, hm⟩ := hs205
    have hmodd : Odd m := Nat.odd_iff.mpr (by
      have h2 := congrArg (· % 2) hm
      rw [Nat.mul_mod, hsodd] at h2
      omega)
    have h205 : (1 : ZMod 821) + (q : ZMod 821) ^ 205 = 0 := by
      rw [hm, pow_mul, hsneg, hmodd.neg_one_pow]
      ring
    have heodd : e % 2 = 1 := by
      rw [hk, Nat.mul_mod, hsodd, hkodd]
    exact ⟨heodd, dvd_one_add_pow_of_zmod h205⟩
  · right
    obtain ⟨m, hm⟩ := hs410
    have hs4 : s % 4 = 2 := by
      have h4 := congrArg (· % 4) hm
      rw [Nat.mul_mod] at h4
      have h02 : s % 4 = 0 ∨ s % 4 = 2 := by omega
      rcases h02 with h0 | h2
      · rw [h0, zero_mul, Nat.zero_mod] at h4; omega
      · exact h2
    have hmodd : Odd m := Nat.odd_iff.mpr (by
      have h4 := congrArg (· % 4) hm
      rw [Nat.mul_mod, hs4] at h4
      have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hm4 with h0 | h1 | h2 | h3
      · rw [h0] at h4; omega
      · omega
      · rw [h2] at h4; omega
      · omega)
    have h410 : (1 : ZMod 821) + (q : ZMod 821) ^ 410 = 0 := by
      rw [hm, pow_mul, hsneg, hmodd.neg_one_pow]
      ring
    have he4 : e % 4 = 2 := by
      rw [hk, Nat.mul_mod, hs4]
      have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
      rcases hk4 with h1 | h3
      · rw [h1]
      · rw [h3]
    exact ⟨he4, dvd_one_add_pow_of_zmod h410⟩

/-- A multiple of 821 in the 2-adic exponent forces 16421 into S and 181549 into n. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → a % 673220 = 336610 → 16421 ∈ S →
    a ≤ A

/-- The 10169-component supplies 821 and forces 37 into n and four new primes into S. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    v 10169 % 820 = 410 → Odd ((1 + 10169 ^ v 10169).factorization 821) →
    37 ∣ n → 101 ∈ S → 281 ∈ S → 4973 ∈ S → 13121 ∈ S →
    a ≤ A

/-- A simple odd prime supplies 821 from residue class 3283 mod 4926 with q at least 8209. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ v q = 1 ∧ q % 4926 = 3283 ∧ 8209 ≤ q ∧
      Odd ((1 + q).factorization 821) ∧ 821 ∣ 1 + q) →
    a ≤ A

/-- Another repeated prime supplies 821 with 2-adic valuation 0 or 1 in its exponent. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S → a % 820 = 410 → 821 ∈ S → 10169 ∈ S →
    181549 ∣ n → ¬ 821 ∣ a →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ q ≠ 821 ∧ q ≠ 10169 ∧
      Odd ((1 + q ^ v q).factorization 821) ∧ 821 ∣ 1 + q ^ v q ∧
      ((v q % 2 = 1 ∧ 821 ∣ 1 + q ^ 205) ∨ (v q % 4 = 2 ∧ 821 ∣ 1 + q ^ 410))) →
    a ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSupp ha20 h5 h41 h820 h821 h10169
  have h181549 : 181549 ∣ n := dvd_181549_of_410 hn h820
  by_cases h821a : 821 ∣ padicValNat 2 n
  · have hmod : padicValNat 2 n % 673220 = 336610 := by
      obtain ⟨k, hk⟩ := h821a
      omega
    have hmod16420 : padicValNat 2 n % 16420 = 8210 := by omega
    have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
    have hBlock : 1 + 2 ^ 8210 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [fact2_eq]
      exact one_add_pow_dvd_of_odd_mul hmod16420
    have h16421 : 16421 ∈ S :=
      repeated_member hn hS hEven h2 prime_16421 (by decide) (by decide)
        (cert_16421.trans hBlock)
    exact (h1 n hn S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSupp
      ha20 h5 h41 h820 h821 h10169 h181549 hmod h16421).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have h821m : 821 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨((hS 821).mp h821).1,
      (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS 821).mp h821).2.2, hn.2.ne'⟩
  have hev821 : n.factorization 821 % 2 = 0 := hEven 821 h821m (by decide)
  obtain ⟨q, qm, q2, q821, ho, hd⟩ := other_source_821 hn hev821 h820 h821a
  have qp : q.Prime := Nat.prime_of_mem_primeFactors qm
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact no_even_supply_821 (Or.inl rfl) (hEven 5 qm (by decide)) hd
  have hq41 : q ≠ 41 := by
    rintro rfl
    exact no_even_supply_821 (Or.inr rfl) (hEven 41 qm (by decide)) hd
  by_cases hq10169 : q = 10169
  · subst q
    have hv : n.factorization 10169 % 820 = 410 := period_10169_821 hd
    have hBlock : 1 + 10169 ^ 410 ∣ 1 + 10169 ^ n.factorization 10169 :=
      one_add_pow_dvd_of_odd_mul hv
    have h37 : 37 ∣ n :=
      component hn qm (by norm_num) (by decide) (cert_37.trans hBlock)
    have h101 : 101 ∈ S :=
      repeated_member hn hS hEven qm (by norm_num) (by decide) (by decide) (cert_101.trans hBlock)
    have h281 : 281 ∈ S :=
      repeated_member hn hS hEven qm (by norm_num) (by decide) (by decide) (cert_281.trans hBlock)
    have h4973 : 4973 ∈ S :=
      repeated_member hn hS hEven qm prime_4973 (by decide) (by decide) (cert_4973.trans hBlock)
    have h13121 : 13121 ∈ S :=
      repeated_member hn hS hEven qm prime_13121 (by decide) (by decide) (cert_13121.trans hBlock)
    exact (h2 n hn S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSupp
      ha20 h5 h41 h820 h821 h10169 h181549 h821a hv ho h37 h101 h281 h4973 h13121).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  by_cases hqS : q ∈ S
  · have hqNotDiv : ¬ 821 ∣ q := fun hdiv =>
      q821 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 821) qp).mp hdiv).symm
    have hClass := repeated_class_821 hqNotDiv hd
    exact (h4 n hn S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSupp
      ha20 h5 h41 h820 h821 h10169 h181549 h821a
      ⟨q, hqS, hq5, hq41, q821, hq10169, ho, hd, hClass⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hqSq : ¬ q ^ 2 ∣ n := fun hdiv => hqS ((hS q).mpr ⟨qp, q2, hdiv⟩)
  have hqNotGe : ¬ 2 ≤ n.factorization q :=
    fun he => hqSq ((qp.pow_dvd_iff_le_factorization hn.2.ne').mpr he)
  have hqPos := fact_pos qm
  have he1 : n.factorization q = 1 := by omega
  have hd1 : 821 ∣ 1 + q := by simpa only [he1, pow_one] using hd
  have ho1 : Odd ((1 + q).factorization 821) := by simpa only [he1, pow_one] using ho
  have hqOdd := qp.eq_two_or_odd.resolve_left q2
  have hq3 := hSimple q qm q2 he1
  obtain ⟨hqMod, hqLo⟩ := simple_bound_821 qp hqOdd hq3 hd1
  exact (h3 n hn S hS hCard hBad h3n ha hSimple hEven hSeed hOdd hSupp
    ha20 h5 h41 h820 h821 h10169 h181549 h821a
    ⟨q, qm, hqS, he1, hqMod, hqLo, ho1, hd1⟩).trans
    ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

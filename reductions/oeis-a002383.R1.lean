import OMAStatements.S_oeis_a002383
import Mathlib

/-!
Primes `k^2 + k + 1` other than 3 are Brazilian of length 3 and of the form
`(c^3 + 1)/(c + 1)`. Equal lengths at least 4 are impossible. A prime with both
shapes and both exponents prime and at least 5 is left as two comparisons.
-/

namespace OMA.R_oeis_a002383_R1

open scoped BigOperators
open Finset

def H1 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 2 ≤ b → 2 ≤ c → Nat.Prime q → Nat.Prime r →
    5 ≤ q → 5 ≤ r → q < r →
    (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H2 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 2 ≤ b → 2 ≤ c → Nat.Prime q → Nat.Prime r →
    5 ≤ q → 5 ≤ r → r < q →
    (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

lemma cube_gap (b : ℕ) (hb : 2 ≤ b) : b ^ 4 < 4 * (b - 1) * (b + 1) ^ 3 := by
  have hb1 : 1 ≤ b := by omega
  zify [hb1]
  have hpoly :
      4 * ((b : ℤ) - 1) * ((b : ℤ) + 1) ^ 3 - (b : ℤ) ^ 4 =
        3 * ((b : ℤ) - 2) ^ 4 + 32 * ((b : ℤ) - 2) ^ 3 + 120 * ((b : ℤ) - 2) ^ 2 +
          184 * ((b : ℤ) - 2) + 92 := by
    ring
  have hpos :
      0 < 3 * ((b : ℤ) - 2) ^ 4 + 32 * ((b : ℤ) - 2) ^ 3 + 120 * ((b : ℤ) - 2) ^ 2 +
        184 * ((b : ℤ) - 2) + 92 := by
    have h0 : (0 : ℤ) ≤ (b : ℤ) - 2 := by omega
    positivity
  linarith

lemma base_four (b : ℕ) (hb : 2 ≤ b) :
    (b + 2) * b ^ 4 < (b - 1) * (b + 1) ^ 4 := by
  have hb1 : 1 ≤ b := by omega
  zify [hb1]
  have hpoly :
      ((b : ℤ) - 1) * ((b : ℤ) + 1) ^ 4 - ((b : ℤ) + 2) * (b : ℤ) ^ 4 =
        ((b : ℤ) - 2) ^ 4 + 10 * ((b : ℤ) - 2) ^ 3 + 34 * ((b : ℤ) - 2) ^ 2 +
          45 * ((b : ℤ) - 2) + 17 := by
    ring
  have hpos :
      0 < ((b : ℤ) - 2) ^ 4 + 10 * ((b : ℤ) - 2) ^ 3 + 34 * ((b : ℤ) - 2) ^ 2 +
        45 * ((b : ℤ) - 2) + 17 := by
    have h0 : (0 : ℤ) ≤ (b : ℤ) - 2 := by omega
    positivity
  linarith

lemma four_of_le (b c : ℕ) (hb : 2 ≤ b) (hc : b + 1 ≤ c) :
    (c + 1) * b ^ 4 < (b - 1) * c ^ 4 := by
  induction c, hc using Nat.le_induction with
  | base =>
    have : (b + 1) + 1 = b + 2 := by omega
    rw [this]
    exact base_four b hb
  | succ t ht ih =>
    have hbin : (t + 1) ^ 4 = t ^ 4 + (4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1) := by ring
    have hdiff : (t + 1) ^ 4 - t ^ 4 = 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 :=
      Nat.sub_eq_of_eq_add' hbin
    have hpow : (b + 1) ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
    have h4 : 4 * (b - 1) * (b + 1) ^ 3 ≤ 4 * (b - 1) * t ^ 3 :=
      Nat.mul_le_mul_left (4 * (b - 1)) hpow
    have hgrow : b ^ 4 < (b - 1) * ((t + 1) ^ 4 - t ^ 4) := by
      calc
        b ^ 4 < 4 * (b - 1) * (b + 1) ^ 3 := cube_gap b hb
        _ ≤ 4 * (b - 1) * t ^ 3 := h4
        _ = (b - 1) * (4 * t ^ 3) := by ring
        _ ≤ (b - 1) * (4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1) := by
          refine Nat.mul_le_mul_left _ ?_
          omega
        _ = (b - 1) * ((t + 1) ^ 4 - t ^ 4) := by rw [hdiff]
    have hsum : (b - 1) * t ^ 4 + b ^ 4 < (b - 1) * (t + 1) ^ 4 := by
      have hcancel : t ^ 4 + ((t + 1) ^ 4 - t ^ 4) = (t + 1) ^ 4 :=
        Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ t) 4)
      calc
        (b - 1) * t ^ 4 + b ^ 4
            < (b - 1) * t ^ 4 + (b - 1) * ((t + 1) ^ 4 - t ^ 4) :=
          Nat.add_lt_add_left hgrow _
        _ = (b - 1) * (t ^ 4 + ((t + 1) ^ 4 - t ^ 4)) := by ring
        _ = (b - 1) * (t + 1) ^ 4 := by rw [hcancel]
    have hstep : (t + 1) * b ^ 4 + b ^ 4 < (b - 1) * (t + 1) ^ 4 :=
      lt_trans (Nat.add_lt_add_right ih _) hsum
    have hid : (t + 1 + 1) * b ^ 4 = (t + 1) * b ^ 4 + b ^ 4 := by ring
    rw [hid]
    exact hstep

lemma high_pow (b c r : ℕ) (hb : 2 ≤ b) (hc : b + 1 ≤ c) (hr : 4 ≤ r) :
    (c + 1) * b ^ r < (b - 1) * c ^ r := by
  induction r, hr using Nat.le_induction with
  | base => exact four_of_le b c hb hc
  | succ r hr ih =>
    calc
      (c + 1) * b ^ (r + 1) = b * ((c + 1) * b ^ r) := by
        rw [pow_succ]
        ring
      _ < b * ((b - 1) * c ^ r) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ c * ((b - 1) * c ^ r) := Nat.mul_le_mul_right _ (by omega : b ≤ c)
      _ = (b - 1) * c ^ (r + 1) := by
        rw [pow_succ]
        ring

lemma sum_ge_ends (b r : ℕ) (hr : 2 ≤ r) :
    b ^ (r - 1) + 1 ≤ ∑ i ∈ range r, b ^ i := by
  have hsub : ({0, r - 1} : Finset ℕ) ⊆ range r := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by omega)
  have hle : ∑ i ∈ ({0, r - 1} : Finset ℕ), b ^ i ≤ ∑ i ∈ range r, b ^ i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hpair : ∑ i ∈ ({0, r - 1} : Finset ℕ), b ^ i = 1 + b ^ (r - 1) := by
    rw [sum_pair (by omega : (0 : ℕ) ≠ r - 1), pow_zero]
  rw [hpair] at hle
  simpa [Nat.add_comm] using hle

lemma equal_length_ne (b c r : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 4 ≤ r) :
    (∑ i ∈ range r, b ^ i) * (c + 1) ≠ c ^ r + 1 := by
  intro heq
  by_cases hcb : c ≤ b
  · have hge : c ^ (r - 1) + 1 ≤ ∑ i ∈ range r, b ^ i := by
      have hbb := sum_ge_ends b r (by omega)
      have hpow : c ^ (r - 1) ≤ b ^ (r - 1) := Nat.pow_le_pow_left hcb _
      omega
    have hmul := Nat.mul_le_mul_right (c + 1) hge
    have hpow : c ^ (r - 1) * c = c ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hident : (c ^ (r - 1) + 1) * (c + 1) = c ^ r + c ^ (r - 1) + c + 1 := by
      calc
        (c ^ (r - 1) + 1) * (c + 1) = c ^ (r - 1) * c + c ^ (r - 1) + c + 1 := by ring
        _ = c ^ r + c ^ (r - 1) + c + 1 := by rw [hpow]
    have hbig : c ^ r + 1 < c ^ r + c ^ (r - 1) + c + 1 := by
      have hc1 : c ≤ c ^ (r - 1) := by
        simpa [pow_one] using
          Nat.pow_le_pow_right (by omega : 0 < c) (by omega : 1 ≤ r - 1)
      omega
    have hcontr : c ^ r + 1 < (∑ i ∈ range r, b ^ i) * (c + 1) := by
      calc
        c ^ r + 1 < c ^ r + c ^ (r - 1) + c + 1 := hbig
        _ = (c ^ (r - 1) + 1) * (c + 1) := hident.symm
        _ ≤ (∑ i ∈ range r, b ^ i) * (c + 1) := hmul
    rw [heq] at hcontr
    exact lt_irrefl _ hcontr
  · have hpow := high_pow b c r hb (by omega) hr
    have hclosed := geom_sum_mul_add (b - 1) r
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hclosed
    have hsub : (∑ i ∈ range r, b ^ i) * (b - 1) = b ^ r - 1 :=
      (Nat.sub_eq_of_eq_add hclosed.symm).symm
    have hpred : b ^ r - 1 < b ^ r := by
      simpa [Nat.pred_eq_sub_one] using Nat.pred_lt (pow_ne_zero r (by omega : b ≠ 0))
    have hstrict : (b ^ r - 1) * (c + 1) < (b - 1) * c ^ r := by
      calc
        (b ^ r - 1) * (c + 1) < b ^ r * (c + 1) :=
          Nat.mul_lt_mul_of_pos_right hpred (by omega)
        _ = (c + 1) * b ^ r := by ring
        _ < (b - 1) * c ^ r := hpow
    have hleft :
        (∑ i ∈ range r, b ^ i) * (c + 1) * (b - 1) = (b ^ r - 1) * (c + 1) := by
      calc
        (∑ i ∈ range r, b ^ i) * (c + 1) * (b - 1) =
            (∑ i ∈ range r, b ^ i) * (b - 1) * (c + 1) := by ring
        _ = (b ^ r - 1) * (c + 1) := by rw [hsub]
    have hmul : (∑ i ∈ range r, b ^ i) * (c + 1) * (b - 1) < c ^ r * (b - 1) := by
      calc
        (∑ i ∈ range r, b ^ i) * (c + 1) * (b - 1) = (b ^ r - 1) * (c + 1) := hleft
        _ < (b - 1) * c ^ r := hstrict
        _ = c ^ r * (b - 1) := by ring
    have hlt := Nat.lt_of_mul_lt_mul_right hmul
    rw [heq] at hlt
    omega

lemma repunit_mul (m a b : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ range a, m ^ i) * (∑ j ∈ range b, (m ^ a) ^ j) =
      ∑ k ∈ range (a * b), m ^ k := by
  have hma : 1 ≤ m ^ a := Nat.one_le_pow a m (by omega)
  have hA := geom_sum_mul_add (m - 1) a
  have hB := geom_sum_mul_add (m ^ a - 1) b
  have hS := geom_sum_mul_add (m - 1) (a * b)
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel hma] at hA hB hS
  have hAm : (∑ i ∈ range a, m ^ i) * (m - 1) = m ^ a - 1 :=
    (Nat.sub_eq_of_eq_add hA.symm).symm
  have hBm : (∑ j ∈ range b, (m ^ a) ^ j) * (m ^ a - 1) = (m ^ a) ^ b - 1 :=
    (Nat.sub_eq_of_eq_add hB.symm).symm
  have hSm : (∑ k ∈ range (a * b), m ^ k) * (m - 1) = m ^ (a * b) - 1 :=
    (Nat.sub_eq_of_eq_add hS.symm).symm
  have hprod :
      ((∑ i ∈ range a, m ^ i) * (∑ j ∈ range b, (m ^ a) ^ j)) * (m - 1) =
        (∑ k ∈ range (a * b), m ^ k) * (m - 1) := by
    calc
      ((∑ i ∈ range a, m ^ i) * (∑ j ∈ range b, (m ^ a) ^ j)) * (m - 1) =
          (∑ j ∈ range b, (m ^ a) ^ j) * ((∑ i ∈ range a, m ^ i) * (m - 1)) := by ring
      _ = (∑ j ∈ range b, (m ^ a) ^ j) * (m ^ a - 1) := by rw [hAm]
      _ = (m ^ a) ^ b - 1 := hBm
      _ = m ^ (a * b) - 1 := by rw [← pow_mul]
      _ = (∑ k ∈ range (a * b), m ^ k) * (m - 1) := hSm.symm
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m - 1) hprod

lemma geom_sum_gt_one (m a : ℕ) (hm : 2 ≤ m) (ha : 2 ≤ a) :
    1 < ∑ i ∈ range a, m ^ i := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ range a := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by omega)
  have hle : ∑ i ∈ ({0, 1} : Finset ℕ), m ^ i ≤ ∑ i ∈ range a, m ^ i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hpair : ∑ i ∈ ({0, 1} : Finset ℕ), m ^ i = 1 + m := by
    rw [sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one]
  omega

lemma length_prime (m n p : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hsum : ∑ i ∈ range n, m ^ i = p) : Nat.Prime n := by
  by_contra hnp
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hnp
  have ha2 : 2 ≤ a := by
    have ha0 : a ≠ 0 := by
      intro h
      simp [h] at hab
      omega
    have ha1 : a ≠ 1 := by
      intro h
      simp [h] at hab
      omega
    omega
  have hb2 : 2 ≤ b := by
    have hb0 : b ≠ 0 := by
      intro h
      simp [h] at hab
      omega
    have hb1 : b ≠ 1 := by
      intro h
      simp [h] at hab
      omega
    omega
  have hfac := repunit_mul m a b hm
  rw [hab] at hfac
  have hA := geom_sum_gt_one m a hm ha2
  have hbase : 2 ≤ m ^ a := by
    have hm1 : m ≤ m ^ a := by
      simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < m) (by omega : 1 ≤ a)
    omega
  have hB := geom_sum_gt_one (m ^ a) b hbase hb2
  have hprod :
      (∑ i ∈ range a, m ^ i) * (∑ j ∈ range b, (m ^ a) ^ j) = p := by
    rw [hfac, hsum]
  exact Nat.not_prime_mul (by omega) (by omega) (hprod.symm ▸ hp)

lemma even_pow_mod (c t : ℕ) (hc : 1 ≤ c) : ∃ q, c ^ (2 * t) = q * (c + 1) + 1 := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    have hsq : c ^ 2 = (c - 1) * (c + 1) + 1 := by
      zify [hc]
      ring
    rw [Nat.mul_succ, pow_add, hq, hsq]
    exact ⟨q * ((c - 1) * (c + 1) + 1) + (c - 1), by ring⟩

lemma not_even_exp (p c s : ℕ) (_hp : 2 ≤ p) (hc : 2 ≤ c) (hmul : p * (c + 1) = c ^ s + 1) :
    Odd s := by
  rw [← Nat.not_even_iff_odd]
  intro hev
  obtain ⟨t, ht⟩ := hev
  have hs2 : s = 2 * t := by omega
  obtain ⟨q, hq⟩ := even_pow_mod c t (by omega)
  rw [hs2] at hmul
  have hEq : p * (c + 1) = q * (c + 1) + 2 := by
    calc
      p * (c + 1) = c ^ (2 * t) + 1 := hmul
      _ = q * (c + 1) + 1 + 1 := by rw [hq]
      _ = q * (c + 1) + 2 := by ring
  have hdiff : p * (c + 1) - q * (c + 1) = 2 := by
    symm
    exact Nat.eq_sub_of_add_eq' hEq.symm
  have htwo : (p - q) * (c + 1) = 2 := by
    rw [Nat.sub_mul, hdiff]
  have hdiv : c + 1 ∣ 2 := ⟨p - q, by rw [mul_comm, htwo]⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

lemma plus_exp_prime (p c s : ℕ) (hp : Nat.Prime p) (hc : 2 ≤ c) (hs : 0 < s)
    (hmul : p * (c + 1) = c ^ s + 1) : Nat.Prime s := by
  have hodd : Odd s := not_even_exp p c s hp.two_le hc hmul
  have hs3 : 3 ≤ s := by
    obtain ⟨k, hk⟩ := hodd
    have hk0 : k ≠ 0 := by
      intro hk0
      have hs1 : s = 1 := by simpa [hk0] using hk
      rw [hs1, pow_one] at hmul
      have hp1 : p = 1 := by simpa [one_mul] using hmul
      exact hp.ne_one hp1
    rw [hk]
    omega
  by_contra hnp
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hnp
  have ha2 : 2 ≤ a := by
    have ha0 : a ≠ 0 := by
      intro h
      simp [h] at hab
      omega
    have ha1 : a ≠ 1 := by
      intro h
      simp [h] at hab
      omega
    omega
  have hb2 : 2 ≤ b := by
    have hb0 : b ≠ 0 := by
      intro h
      simp [h] at hab
      omega
    have hb1 : b ≠ 1 := by
      intro h
      simp [h] at hab
      omega
    omega
  have hao : Odd a := (Nat.odd_mul.mp (hab.symm ▸ hodd)).1
  have hbo : Odd b := (Nat.odd_mul.mp (hab.symm ▸ hodd)).2
  obtain ⟨d, hd⟩ := hao.nat_add_dvd_pow_add_pow c 1
  obtain ⟨e, he⟩ := hbo.nat_add_dvd_pow_add_pow (c ^ a) 1
  have hda : c < c ^ a := by
    simpa [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < c) (by omega : 1 < a)
  have hd1 : 1 < d := by
    have hmuld : (c + 1) * 1 < (c + 1) * d := by
      calc
        (c + 1) * 1 = c + 1 := by ring
        _ < c ^ a + 1 := by omega
        _ = (c + 1) * d := by simpa [one_pow] using hd
    exact Nat.lt_of_mul_lt_mul_left hmuld
  have has : a < a * b := by
    have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) (by omega : 0 < a)
    simpa using this
  have he1 : 1 < e := by
    have hpow : c ^ a < c ^ (a * b) := Nat.pow_lt_pow_right (by omega) has
    have hmulE : (c ^ a + 1) * 1 < (c ^ a + 1) * e := by
      calc
        (c ^ a + 1) * 1 = c ^ a + 1 := by ring
        _ < c ^ (a * b) + 1 := by omega
        _ = (c ^ a) ^ b + 1 := by rw [pow_mul]
        _ = (c ^ a + 1) * e := by simpa [one_pow] using he
    exact Nat.lt_of_mul_lt_mul_left hmulE
  have hpe : p = d * e := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < c + 1)
    calc
      (c + 1) * p = p * (c + 1) := by ring
      _ = c ^ s + 1 := hmul
      _ = c ^ (a * b) + 1 := by rw [← hab]
      _ = (c ^ a) ^ b + 1 := by rw [pow_mul]
      _ = (c ^ a + 1) * e := by simpa [one_pow] using he
      _ = ((c + 1) * d) * e := by rw [show c ^ a + 1 = (c + 1) * d by simpa [one_pow] using hd]
      _ = (c + 1) * (d * e) := by ring
  exact Nat.not_prime_mul (by omega) (by omega) (hpe.symm ▸ hp)

lemma at_least_five {n : ℕ} (hn : Nat.Prime n) (hne2 : n ≠ 2) (hne3 : n ≠ 3) : 5 ≤ n := by
  have hodd := hn.odd_of_ne_two hne2
  obtain ⟨t, ht⟩ := hodd
  have ht2 : 2 ≤ t := by
    have ht0 : t ≠ 0 := by
      intro h
      exact hn.ne_one (by simpa [h] using ht)
    have ht1 : t ≠ 1 := by
      intro h
      exact hne3 (by simpa [h] using ht)
    omega
  rw [ht]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002383.main := by
  intro h1 h2 p
  constructor
  · rintro ⟨hp, hp3, k, rfl⟩
    have hk : 2 ≤ k := by
      by_contra hlt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact Nat.not_prime_one (by simpa using hp)
      · exact hp3 rfl
    refine ⟨⟨hp, k, 2, by omega, by omega, ?_⟩, ⟨hp, k + 1, 3, by omega, by omega, ?_⟩⟩
    · simp [sum_range_succ, pow_zero, pow_one]
      ring
    · ring
  · rintro ⟨⟨hp, b, len, hb, hlen, hsum⟩, ⟨-, c, exp, hc0, hexp, hmul⟩⟩
    have hn3 : 3 ≤ len + 1 := by omega
    have hsub : range 3 ⊆ range (len + 1) := range_mono hn3
    have hle : ∑ i ∈ range 3, b ^ i ≤ ∑ i ∈ range (len + 1), b ^ i :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hthree : ∑ i ∈ range 3, b ^ i = 1 + b + b ^ 2 := by
      simp [sum_range_succ, pow_zero, pow_one]
    have hb2 : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ b) 2
    have hp7 : 7 ≤ p := by
      have h7 : 7 ≤ ∑ i ∈ range (len + 1), b ^ i := by
        calc
          7 ≤ 1 + b + b ^ 2 := by omega
          _ = ∑ i ∈ range 3, b ^ i := hthree.symm
          _ ≤ ∑ i ∈ range (len + 1), b ^ i := hle
      simpa [hsum] using h7
    have hp3 : p ≠ 3 := by omega
    have hc : 2 ≤ c := by
      have hc1 : c ≠ 0 := by omega
      by_contra hlt
      have hc1' : c = 1 := by omega
      rw [hc1'] at hmul
      simp at hmul
      have : p = 1 := by omega
      exact hp.ne_one this
    have hsP := plus_exp_prime p c exp hp hc hexp hmul
    have hqP := length_prime b (len + 1) p (by omega) (by omega) hp hsum.symm
    refine ⟨hp, hp3, ?_⟩
    by_cases hlen3 : len = 2
    · refine ⟨b, ?_⟩
      rw [hsum, hlen3]
      simp [sum_range_succ, pow_zero, pow_one]
      ring
    · by_cases hexp3 : exp = 3
      · let k := c - 1
        have hk : c = k + 1 := by omega
        have hid : (k ^ 2 + k + 1) * (k + 2) = (k + 1) ^ 3 + 1 := by ring
        have hk2 : k + 2 = c + 1 := by omega
        rw [hk2, ← hk] at hid
        rw [hexp3] at hmul
        have heq := hid.trans hmul.symm
        exact ⟨k, (Nat.eq_of_mul_eq_mul_right (by omega) heq).symm⟩
      · have hoddExp := not_even_exp p c exp hp.two_le hc hmul
        have hexp2 : exp ≠ 2 := by
          intro h
          exact (by decide : ¬ Odd 2) (h ▸ hoddExp)
        have hq5 := at_least_five hqP (by omega) (by omega)
        have hs5 := at_least_five hsP hexp2 hexp3
        by_cases heqLen : len + 1 = exp
        · exact (equal_length_ne b c exp (by omega) hc (by omega) (by
            simpa [heqLen, hsum] using hmul)).elim
        · rcases lt_or_gt_of_ne heqLen with hlt | hgt
          · exact h1 p b c (len + 1) exp hp (by omega) hc hqP hsP hq5 hs5 hlt hsum.symm hmul
          · exact h2 p b c (len + 1) exp hp (by omega) hc hqP hsP hq5 hs5 hgt hsum.symm hmul

end OMA.R_oeis_a002383_R1

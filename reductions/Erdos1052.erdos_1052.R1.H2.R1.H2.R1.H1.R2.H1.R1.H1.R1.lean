import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
The linear 19-supplier branch is split by the binary valuation of its successor.
At even valuation an opposite-residue prime divides the odd part. If it comes
from the binary component its order bounds the odd part below. Otherwise it is
a third repeated prime. The original supplier also needs an odd-exponent parent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem unique_factor_of_simple_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1 (kernel_seed)

/-- The supplier has odd binary valuation in its successor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    Odd (padicValNat 2 (z + 1)) → padicValNat 2 n ≤ A

/-- An even-exponent third repeated prime that divides the supplier's successor lies outside the seed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    Even (padicValNat 2 (z + 1)) → z % 4 = 3 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd (n.factorization q) ∧
      z ∣ 1 + q ^ n.factorization q) →
    (∃ p ∈ S, p % 3 = 2 ∧ Even (n.factorization p) ∧
      p ∣ z + 1 ∧ ¬ p ∣ 1 + 2 ^ padicValNat 2 n) →
    3 ≤ S.card → padicValNat 2 n ≤ A

/-- All opposite-residue factors of the successor come from the seed, giving a size constraint. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    Even (padicValNat 2 (z + 1)) → z % 4 = 3 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd (n.factorization q) ∧
      z ∣ 1 + q ^ n.factorization q) →
    (∀ p ∈ S, p % 3 = 2 → p ∣ z + 1 → p ∣ 1 + 2 ^ padicValNat 2 n) →
    19 * (2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1) ≤ Nat.divMaxPow (z + 1) 2 →
    padicValNat 2 n ≤ A

private lemma prime_two_mod_three {u : ℕ} (hu : u % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ p % 3 = 2 := by
  induction u using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_rfl, hu⟩
  | mul u v ihu ihv =>
    by_cases h : u % 3 = 2
    · obtain ⟨p, hp, hd, hpm⟩ := ihu h
      exact ⟨p, hp, hd.mul_right v, hpm⟩
    · have hv : v % 3 = 2 := by
        rw [Nat.mul_mod] at hu
        have h₁ := Nat.mod_lt u (by decide : 0 < 3)
        have h₂ := Nat.mod_lt v (by decide : 0 < 3)
        interval_cases (u % 3) <;> interval_cases (v % 3) <;> omega
      obtain ⟨p, hp, hd, hpm⟩ := ihv hv
      exact ⟨p, hp, hd.mul_left u, hpm⟩

/-- If the binary valuation of `z+1` is even, its odd part has a prime `2 mod 3`. -/
theorem opposite_residue_factor {z t m : ℕ} (hz : z % 3 = 1) (ht : Even t) (hm : Odd m)
    (he : z + 1 = 2 ^ t * m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m ∧ p % 3 = 2 := by
  obtain ⟨k, rfl⟩ := ht
  have htwo : 2 ^ (k + k) ≡ 1 [MOD 3] := by
    have h : (2 ^ 2 : ℕ) ≡ 1 [MOD 3] := by decide
    rw [← two_mul, pow_mul]
    simpa only [one_pow] using h.pow k
  have h1 := htwo.mul (Nat.ModEq.refl m)
  rw [one_mul, ← he] at h1
  have h2 : (z + 1) % 3 = 2 := by omega
  have h2' : z + 1 ≡ 2 [MOD 3] := by simpa [Nat.ModEq] using h2
  have h3' : m ≡ 2 [MOD 3] := h1.symm.trans h2'
  have h3 : m % 3 = 2 := by simpa [Nat.ModEq] using h3'
  obtain ⟨p, hp, hd, hp3⟩ := prime_two_mod_three h3
  exact ⟨p, hp, fun hn => by subst p; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd), hd, hp3⟩

/-- A prime divisor of the binary component has a fixed power of two in `p-1`. -/
theorem seed_order_dvd {p a t u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a = 2 ^ t * u) (hd : p ∣ 1 + 2 ^ a) : 2 ^ (t + 1) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let b : ZMod p := 2 ^ u
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hx
  have hn : b ^ (2 ^ t) = -1 := by
    have hpow : b ^ (2 ^ t) = (2 : ZMod p) ^ a := by rw [ha, mul_comm, pow_mul]
    rw [hpow]
    linear_combination hx
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have ht : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast ht)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd2) hp.two_le)
  have hsq : b ^ (2 ^ (t + 1)) = 1 := by rw [pow_succ, pow_mul, hn]; ring
  have ho : orderOf b = 2 ^ (t + 1) := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (hn.trans_ne hneg) hsq
  have hb : b ≠ 0 := fun hb => by rw [hb, zero_pow (by positivity)] at hsq; exact zero_ne_one hsq
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb)

/-- An odd prime `3 mod 4` cannot divide a component with even exponent. -/
theorem odd_power_for_three_mod_four {p q e : ℕ} (hp : p.Prime) (h4 : p % 4 = 3)
    (hd : p ∣ 1 + q ^ e) : Odd e := by
  by_contra he
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := (q : ZMod p)^k
  have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hx
  have hs : x ^ 2 = -1 := by
    dsimp [x]
    rw [← pow_mul, show k * 2 = k + k by omega]
    linear_combination hx
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h₂ : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h₂)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have hpower : x ^ (p - 1) = -1 := by
    have e' : p - 1 = 2 * (2 * (p/4) + 1) := by omega
    rw [e', pow_mul, hs, pow_add, pow_one, pow_mul]
    norm_num
  have hx0 : x ≠ 0 := fun hz => by rw [hz, zero_pow (by decide)] at hs; simp at hs
  exact hneg (hpower.symm.trans (ZMod.pow_card_sub_one_eq_one hx0))

/-- A repeated `3 mod 4` prime has an odd-exponent incoming supplier. -/
theorem odd_incoming_supplier {n z : ℕ} (hn : n ≠ 0) (hz : z.Prime) (hz4 : z % 4 = 3)
    (hzn : z ∣ n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∃ q ∈ n.primeFactors, q ≠ z ∧ Odd (n.factorization q) ∧ z ∣ 1 + q ^ n.factorization q := by
  have hd : z ∣ 2*n := hzn.mul_left 2
  rw [← hbal] at hd
  obtain ⟨q, hq, hqd⟩ := hz.prime.dvd_finsetProd_iff _ |>.mp hd
  refine ⟨q, hq, ?_, odd_power_for_three_mod_four hz hz4 hqd, hqd⟩
  rintro rfl
  have hfac := hz.factorization_pos_of_dvd hn hzn
  have := Nat.dvd_add_iff_left (dvd_pow dvd_rfl hfac.ne') |>.mpr hqd
  exact hz.not_dvd_one this

private theorem mod_four_of_even_valuation {z t m : ℕ} (hz : z % 2 = 1) (ht : Even t)
    (hm : Odd m) (he : z + 1 = 2 ^ t * m) : z % 4 = 3 := by
  have htpos : 0 < t := by
    cases t with
    | zero =>
      simp at he
      have hmo := Nat.odd_iff.mp hm
      omega
    | succ t => exact Nat.zero_lt_succ t
  have ht2 : 2 ≤ t := by obtain ⟨j, hj⟩ := ht; omega
  have h₄ : 4 ∣ z + 1 := by
    rw [he]
    exact (pow_dvd_pow 2 ht2).mul_right m
  have := Nat.mod_eq_zero_of_dvd h₄
  omega

private theorem five_already_supplied {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (f5 : n.factorization 5 = 1) (f19 : n.factorization 19 = 1)
    (m19 : 19 ∈ n.primeFactors) (mz : z ∈ n.primeFactors) (hzne : z ≠ 19) :
    ¬ 5 ∣ 1 + z ^ n.factorization z := by
  obtain ⟨q, -, -, huniq⟩ := unique_factor_of_simple_prime hn Nat.prime_five (by decide) f5
  have eq19 : q = 19 := by
    by_contra hne
    exact huniq 19 (mem_erase.mpr ⟨Ne.symm hne, m19⟩) (by norm_num [f19])
  subst q
  exact huniq z (mem_erase.mpr ⟨hzne,mz⟩)

private theorem nineteen_dvd_succ {z : ℕ} (hz : z % 19 = 18) : 19 ∣ z + 1 := by omega

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A₁, first⟩ ⟨A₂, second⟩ ⟨A₃, third⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn hns S hS hsmall hprod ha h16 h3 h5 h7 h19 h13 hsupport h31 h223 h433 h607
    hno7 z hz hd19 hd361 hz3 hze hz19 hseed hlinear
  let a := padicValNat 2 n
  let t := padicValNat 2 (z + 1)
  by_cases ht : Even t
  · let m := Nat.divMaxPow (z + 1) 2
    have hm : Odd m := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_divMaxPow
      (by decide) (Nat.succ_ne_zero z) (even_iff_two_dvd.mp h))
    have he : z + 1 = 2 ^ t * m := (Nat.pow_padicValNat_mul_divMaxPow 2 (z + 1)).symm
    obtain ⟨hzp, hz2, hzs⟩ := (hS z).mp hz
    have hzd := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs
    have hzodd := hzp.eq_two_or_odd.resolve_left hz2
    have hz4 := mod_four_of_even_valuation hzodd ht hm he
    have hpos := hn.2
    have hbal := prod_eq_two_mul_up hn
    have hf2 : Even (n.factorization 2) := by
      rw [Nat.factorization_def _ Nat.prime_two, even_iff_two_dvd]
      exact (by decide : 2 ∣ 16).trans h16
    have hsupply : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd (n.factorization q) ∧
        z ∣ 1 + q ^ n.factorization q := by
      obtain ⟨q,hq,hqz,hqo,hqd⟩ := odd_incoming_supplier hpos.ne' hzp hz4 hzd hbal
      exact ⟨q,hq,fun e => Nat.not_even_iff_odd.mpr (e ▸ hqo) hf2,hqz,hqo,hqd⟩
    have hzshift : z + 1 ∣ 1 + z ^ n.factorization z := by
      simpa [Nat.add_comm] using (hze.nat_add_dvd_pow_add_pow (x := z) (y := 1))
    have hzmem := Nat.mem_primeFactors.mpr ⟨hzp,hzd,hpos.ne'⟩
    have hzy : z + 1 ∣ 2 * n := by
      rw [← hbal]
      exact hzshift.trans (dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hzmem)
    have nS (q : ℕ) (hq : q < 128) : q ∉ S := fun h => (not_le_of_gt hq) (hsmall q h).1
    have f5 := factorization_eq_one_of_notMem hpos hS Nat.prime_five (by decide) h5 (nS 5 (by decide))
    have f19 := factorization_eq_one_of_notMem hpos hS (by decide : Nat.Prime 19) (by decide) h19
      (nS 19 (by decide))
    have h19mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hpos.ne'⟩
    have hzne : z ≠ 19 := (lt_of_lt_of_le (by decide : 19 < 128) (hsmall z hz).1).ne'
    have h5z : ¬ 5 ∣ z + 1 := fun h =>
      five_already_supplied hn f5 f19 h19mem hzmem hzne (h.trans hzshift)
    obtain ⟨p,hpp,hp2,hpm,hp3⟩ := opposite_residue_factor hz3 ht hm he
    have hpd : p ∣ z + 1 := by rw [he]; exact hpm.mul_left (2 ^ t)
    have seedEven := (kernel_seed hn hS hsmall hprod ha).2
    have repeated (r : ℕ) (hrp : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ z + 1)
        (hr3 : r % 3 = 2) : r ∈ S := by
      have hrdn := (hrp.dvd_mul.mp (hrd.trans hzy)).resolve_left
        (fun h => hr2 (le_antisymm (Nat.le_of_dvd (by decide) h) hrp.two_le))
      have hrmem := Nat.mem_primeFactors.mpr ⟨hrp, hrdn, hpos.ne'⟩
      have hr5 : r ≠ 5 := by intro h; subst r; exact h5z hrd
      by_contra hrS
      have hrne3 : r ≠ 3 := by
        intro e
        rw [e] at hr3
        exact (by decide : (3 : ℕ) % 3 ≠ 2) hr3
      have hc := hsupport r hrmem hr2 hrne3 hr5 hrS
      rw [hr3] at hc
      exact (by decide : (2 : ℕ) ≠ 1) hc
    have hpS := repeated p hpp hp2 hpd hp3
    by_cases hspecial : ∃ p ∈ S, p % 3 = 2 ∧ Even (n.factorization p) ∧ p ∣ z + 1 ∧ ¬ p ∣ 1 + 2 ^ a
    · obtain ⟨p',hp'S,hp'3,hp'e,hp'd,hp'no⟩ := hspecial
      have hseed' := hseed
      obtain ⟨r,hr,hrz,hr3,hre,hrd⟩ := hseed'
      have hp'z : p' ≠ z := by
        intro e
        rw [e, hz3] at hp'3
        exact (by decide : (1 : ℕ) ≠ 2) hp'3
      have hp'r : p' ≠ r := by
        intro h
        subst p'
        exact hp'no (by rw [Nat.add_comm]; exact hrd)
      have hcard : 3 ≤ S.card := by
        have hs : ({p', z, r} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hp'S
          · exact hz
          · exact hr
        have hle := card_le_card hs
        simpa [hp'z, hp'r, hrz.symm, card_insert_of_notMem] using hle
      have bound := second n hn hns S hS hsmall hprod ha h16 h3 h5 h7 h19 h13 hsupport h31 h223 h433 h607
        hno7 z hz hd19 hd361 hz3 hze hz19 hseed hlinear ht hz4 hsupply
        ⟨p',hp'S,hp'3,hp'e,hp'd,hp'no⟩ hcard
      exact bound.trans ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
    · have hall (p : ℕ) (hp : p ∈ S) (hmod : p % 3 = 2) (hdiv : p ∣ z + 1) : p ∣ 1 + 2 ^ a := by
        by_contra he
        exact hspecial ⟨p,hp,hmod,seedEven p hp hmod,hdiv,he⟩
      have hpseed := hall p hpS hp3 hpd
      have hpa : a = 2 ^ padicValNat 2 a * Nat.divMaxPow a 2 := (Nat.pow_padicValNat_mul_divMaxPow 2 a).symm
      have horder := seed_order_dvd hpp hp2 hpa hpseed
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hpp.two_le) horder
      have h19m : 19 ∣ m := by
        have hdiv := nineteen_dvd_succ hlinear
        rw [he] at hdiv
        exact ((by decide : Nat.Coprime 19 2).pow_right t).dvd_of_dvd_mul_left hdiv
      have hcop : Nat.Coprime 19 p := (Nat.coprime_primes (by decide) hpp).mpr fun e => by
        rw [← e] at hp3
        exact (by decide : (19 : ℕ) % 3 ≠ 2) hp3
      have hmpos : 0 < m := by obtain ⟨k,hk⟩ := hm; rw [hk]; exact Nat.succ_pos _
      have hpl := Nat.le_of_dvd hmpos (hcop.mul_dvd_of_dvd_of_dvd h19m hpm)
      have hbase : 2 ^ (padicValNat 2 a + 1) + 1 ≤ p := by
        have h := Nat.add_le_add_right hle 1
        rwa [Nat.sub_add_cancel hpp.pos] at h
      have hoddpart : 19 * (2 ^ (padicValNat 2 a + 1) + 1) ≤ m :=
        (Nat.mul_le_mul_left 19 hbase).trans hpl
      have bound := third n hn hns S hS hsmall hprod ha h16 h3 h5 h7 h19 h13 hsupport h31 h223 h433 h607
        hno7 z hz hd19 hd361 hz3 hze hz19 hseed hlinear ht hz4 hsupply hall hoddpart
      exact bound.trans ((le_max_right A₂ A₃).trans (le_max_right A₁ _))
  · have bound := first n hn hns S hS hsmall hprod ha h16 h3 h5 h7 h19 h13 hsupport h31 h223 h433 h607
      hno7 z hz hd19 hd361 hz3 hze hz19 hseed hlinear (Nat.not_even_iff_odd.mp ht)
    exact bound.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1

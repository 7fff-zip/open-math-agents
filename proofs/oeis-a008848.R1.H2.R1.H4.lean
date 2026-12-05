import OMAReductions.R_oeis_a008848_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a008848.R1.H2.R1.H4`

If `p`, `q` are primes, `e >= 1` and `R_n(p) = 1 + p + ... + p^(n-1) = q^a` with `n = 2e + 1`,
then `n` is prime.

* `R_n(p)` is odd, so `q` is odd.
* If `q ∣ n`, then `R_q(p)` divides `R_n(p)`, so it is a power of `q` greater than `1`; hence
  `p^q ≡ 1 (mod q)`, and Fermat gives `q ∣ p - 1`. Lifting the exponent,
  `v_q(p^q - 1) = v_q(p - 1) + 1`, so `v_q(R_q(p)) = 1` and `R_q(p) = q`, while
  `R_q(p) >= 1 + p > q`.
* If `n = u v` with `u, v >= 2`, then `R_n(p) = R_u(p) R_v(p^u)` with both factors `> 1`, hence
  both divisible by `q`. From `q ∣ R_u(p)` we get `p^u ≡ 1 (mod q)`, so `R_v(p^u) ≡ v (mod q)`
  and `q ∣ v ∣ n`, which the previous point excludes.
-/

namespace OMA.OeisA008848R1H2R1H4

open ArithmeticFunction Finset

/-- The repunit `R_n(y) = 1 + y + ... + y^(n-1)`. -/
def rep (y n : ℕ) : ℕ := ∑ i ∈ range n, y ^ i

theorem rep_mul (y u v : ℕ) : rep y (u * v) = rep y u * rep (y ^ u) v := by
  induction v with
  | zero => simp [rep]
  | succ v ih =>
    have h1 : rep y (u * (v + 1)) = rep y (u * v) + y ^ (u * v) * rep y u := by
      simp only [rep, Nat.mul_succ, Finset.sum_range_add, Finset.mul_sum, pow_add]
    have h2 : rep (y ^ u) (v + 1) = rep (y ^ u) v + y ^ (u * v) := by
      simp only [rep, Finset.sum_range_succ, ← pow_mul]
    rw [h1, h2, ih]
    ring

theorem rep_odd (y e : ℕ) : Odd (rep y (2 * e + 1)) := by
  induction e with
  | zero => simp [rep]
  | succ e ih =>
    have h : rep y (2 * (e + 1) + 1) = rep y (2 * e + 1) + y ^ (2 * e) * (y * (y + 1)) := by
      simp only [rep, show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by ring, Finset.sum_range_succ]
      ring
    rw [h]
    exact ih.add_even ((Nat.even_mul_succ_self y).mul_left _)

theorem one_add_le_rep (y n : ℕ) (hn : 2 ≤ n) : 1 + y ≤ rep y n := by
  have h : ∑ i ∈ range 2, y ^ i ≤ rep y n := Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  simpa [Finset.sum_range_succ] using h

theorem pow_eq_one_of_dvd_rep {p q u : ℕ} (h : q ∣ rep p u) : ((p : ZMod q)) ^ u = 1 := by
  have h0 : ((rep p u : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  have hg := geom_sum_mul (p : ZMod q) u
  simp only [rep, Nat.cast_sum, Nat.cast_pow] at h0
  rw [h0, zero_mul] at hg
  exact (sub_eq_zero.mp hg.symm)

theorem rep_mod {p q u : ℕ} (h : q ∣ rep p u) (v : ℕ) :
    ((rep (p ^ u) v : ℕ) : ZMod q) = v := by
  have hpu := pow_eq_one_of_dvd_rep h
  simp only [rep, Nat.cast_sum, Nat.cast_pow, hpu, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]

theorem dvd_of_dvd_pow_gt_one {q a m : ℕ} (hq : q.Prime) (hd : m ∣ q ^ a) (h1 : 1 < m) :
    q ∣ m := by
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hq).1 hd
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · rw [h0, pow_zero] at hc
    omega
  · rw [hc]
    exact dvd_pow_self q (by omega)

theorem rep_mul_sub_one {p n : ℕ} (hp : 1 ≤ p) : rep p n * (p - 1) = p ^ n - 1 := by
  have hz : ((rep p n : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ n - 1 := by
    simp only [rep, Nat.cast_sum, Nat.cast_pow]
    exact geom_sum_mul _ _
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp
  zify [hp, hpn]
  exact hz

/-- The length of a prime-power repunit is not divisible by that prime. -/
theorem not_dvd_len {p q n a : ℕ} (hp : p.Prime) (hq : q.Prime) (hodd : Odd (rep p n))
    (h : rep p n = q ^ a) (hqn : q ∣ n) : False := by
  have hq2 := hq.two_le
  have hp2 := hp.two_le
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [rep] at hodd
  have hqn' : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn
  -- `q` is odd
  have hqR : q ∣ rep p n := by
    refine dvd_of_dvd_pow_gt_one hq (dvd_of_eq h) ?_
    have := one_add_le_rep p n (by omega)
    omega
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h2 | h2
    · exfalso
      rw [h2] at hqR
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqR)
    · exact h2
  -- `R_q(p)` divides `R_n(p)`, hence is a power of `q`
  obtain ⟨w, rfl⟩ := hqn
  have hdvd : rep p q ∣ q ^ a := by
    rw [← h, rep_mul]
    exact dvd_mul_right _ _
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hq).1 hdvd
  have hrep_ge : 1 + p ≤ rep p q := one_add_le_rep p q hq2
  have hqRq : q ∣ rep p q := dvd_of_dvd_pow_gt_one hq hdvd (by omega)
  -- Fermat: `q ∣ p - 1`
  have := Fact.mk hq
  have hp1 : q ∣ p - 1 := by
    have h1 := pow_eq_one_of_dvd_rep hqRq
    rw [ZMod.pow_card] at h1
    have : ((p - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hp.one_le, h1]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  have hnp : ¬ q ∣ p := by
    intro hqp
    have h1 : q ∣ p - (p - 1) := Nat.dvd_sub hqp hp1
    rw [show p - (p - 1) = 1 by omega] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  -- lifting the exponent
  have hlte := padicValNat.pow_sub_pow (p := q) (x := p) (y := 1) hqodd (by omega)
    (by simpa using hp1) (by simpa using hnp) (n := q) (by omega)
  rw [one_pow, padicValNat.self hq.one_lt] at hlte
  have hmul : padicValNat q (p ^ q - 1) = padicValNat q (rep p q) + padicValNat q (p - 1) := by
    rw [← rep_mul_sub_one hp.one_le]
    exact padicValNat.mul (by omega) (by omega)
  have hv1 : padicValNat q (rep p q) = 1 := by omega
  rw [hc, padicValNat.prime_pow] at hv1
  rw [hv1, pow_one] at hc
  have : q ≤ p - 1 := Nat.le_of_dvd (by omega) hp1
  omega

theorem h4 : OMA.R_oeis_a008848_R1_H2_R1.H4 := by
  intro p q e a hp hq he h
  rw [sigma_one_apply_prime_pow hp] at h
  change rep p (2 * e + 1) = q ^ a at h
  have hodd := rep_odd p e
  by_contra hnp
  obtain ⟨u, ⟨v, hv⟩, hu2, hun⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).1 hnp
  have hv2 : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with h' | h'
    · interval_cases v <;> omega
    · exact h'
  have hsplit := rep_mul p u v
  rw [← hv] at hsplit
  have hd1 : rep p u ∣ q ^ a := by
    rw [← h, hsplit]
    exact dvd_mul_right _ _
  have hd2 : rep (p ^ u) v ∣ q ^ a := by
    rw [← h, hsplit]
    exact dvd_mul_left _ _
  have hp2 := hp.two_le
  have hgt1 : 1 < rep p u := by
    have := one_add_le_rep p u hu2
    omega
  have hgt2 : 1 < rep (p ^ u) v := by
    have := one_add_le_rep (p ^ u) v hv2
    have := Nat.one_le_pow u p hp.pos
    omega
  have hq1 := dvd_of_dvd_pow_gt_one hq hd1 hgt1
  have hq2 := dvd_of_dvd_pow_gt_one hq hd2 hgt2
  have hvq : q ∣ v := by
    have h0 : ((rep (p ^ u) v : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq2
    rw [rep_mod hq1 v] at h0
    exact (ZMod.natCast_eq_zero_iff _ _).1 h0
  exact not_dvd_len hp hq hodd h (hv ▸ Dvd.dvd.mul_left hvq u)

end OMA.OeisA008848R1H2R1H4

theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H4 :=
  OMA.OeisA008848R1H2R1H4.h4

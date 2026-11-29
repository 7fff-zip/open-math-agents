import OMAReductions.R_oeis_a235140_R1
import Mathlib

namespace BernNSF

open Finset

/-- The finite set of primes in von Staudt-Clausen for `B_{2k}`. -/
abbrev vsPrimes (k : ℕ) : Finset ℕ :=
  (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)

/-- `(1/q) * ∏ s = ∏ (s.erase q)` for `q ∈ s` nonzero. -/
lemma inv_mul_prod_erase (s : Finset ℕ) (q : ℕ) (hq : q ∈ s) (h0 : q ≠ 0) :
    (1 / (q : ℚ)) * ∏ r ∈ s, (r : ℚ) = ∏ r ∈ s.erase q, (r : ℚ) := by
  rw [← Finset.mul_prod_erase s (fun r => (r : ℚ)) hq]
  have : (q : ℚ) ≠ 0 := by exact_mod_cast h0
  field_simp

/-- The denominator of `B_{2k}` divides the product of the von Staudt-Clausen primes. -/
lemma den_dvd_prod (k : ℕ) : (bernoulli (2 * k)).den ∣ ∏ r ∈ vsPrimes k, r := by
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := vsPrimes k with hs
  set P : ℕ := ∏ r ∈ s, r with hP
  have hP0 : (P : ℚ) ≠ 0 := by
    rw [hP]; push_cast
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have : r.Prime := (Finset.mem_filter.mp hr).2.1
    exact_mod_cast this.ne_zero
  set z : ℤ := I * P - ∑ q ∈ s, ∏ r ∈ s.erase q, (r : ℤ) with hz
  have hx : bernoulli (2 * k) = (z : ℚ) / P := by
    rw [eq_div_iff hP0]
    have hsum : (∑ q ∈ s, (1 : ℚ) / q) * P = ∑ q ∈ s, ∏ r ∈ s.erase q, (r : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [hP]; push_cast
      exact inv_mul_prod_erase s q hq hqp.ne_zero
    have hb : bernoulli (2 * k) = (I : ℚ) - ∑ q ∈ s, (1 : ℚ) / q := by
      rw [hI]; ring
    rw [hb, sub_mul, hsum, hz]
    push_cast
    ring
  have h := Rat.den_dvd z (P : ℤ)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  rw [← hx] at h
  exact_mod_cast h

/-- A prime `p` does not have `p * p` dividing a product of distinct primes. -/
lemma not_sq_dvd_prod_primes (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime) (p : ℕ) (hp : p.Prime) :
    ¬ p * p ∣ ∏ r ∈ s, r := by
  intro h
  have hp1 : p ∣ ∏ r ∈ s, r := (Dvd.intro p rfl).trans h
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp1
  have hpa' : p = a := (Nat.prime_dvd_prime_iff_eq hp (hs a ha)).mp hpa
  subst hpa'
  rw [← Finset.mul_prod_erase s (fun r => r) ha] at h
  have h2 : p ∣ ∏ r ∈ s.erase p, r := Nat.dvd_of_mul_dvd_mul_left hp.pos h
  obtain ⟨b, hb, hpb⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h2
  have : p = b := (Nat.prime_dvd_prime_iff_eq hp (hs b (Finset.mem_of_mem_erase hb))).mp hpb
  exact (Finset.ne_of_mem_erase hb) this.symm

/-- `p * p ∤ den B_{2k}` for every prime `p`. -/
lemma not_sq_dvd_den (k p : ℕ) (hp : p.Prime) : ¬ p * p ∣ (bernoulli (2 * k)).den := fun h =>
  not_sq_dvd_prod_primes (vsPrimes k) (fun _ hr => (Finset.mem_filter.mp hr).2.1) p hp
    (h.trans (den_dvd_prod k))

/-- Main step: `m = 2k+1` with `p * p ∣ m` makes `N/m + D/m^2` non-integral. -/
theorem den_ne_one (k p : ℕ) (hp : p.Prime) (hpm : p * p ∣ 2 * k + 1) :
    (((bernoulli (2 * k)).num : ℚ) / ((2 * k + 1 : ℕ) : ℚ) +
      ((bernoulli (2 * k)).den : ℚ) / ((2 * k + 1 : ℕ) : ℚ) ^ 2).den ≠ 1 := by
  set y : ℚ := ((bernoulli (2 * k)).num : ℚ) / ((2 * k + 1 : ℕ) : ℚ) +
      ((bernoulli (2 * k)).den : ℚ) / ((2 * k + 1 : ℕ) : ℚ) ^ 2 with hy
  intro hden
  have hc : ((y.num : ℤ) : ℚ) = y := Rat.coe_int_num_of_den_eq_one hden
  set m : ℕ := 2 * k + 1 with hm
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  set N : ℤ := (bernoulli (2 * k)).num
  set D : ℕ := (bernoulli (2 * k)).den
  have heq : (N : ℚ) * m + D = (y.num : ℚ) * m ^ 2 := by
    rw [hc, hy]; field_simp
  have heqZ : N * m + D = y.num * m ^ 2 := by exact_mod_cast heq
  have hmD : (m : ℤ) ∣ (D : ℤ) := by
    have : (D : ℤ) = m * (y.num * m - N) := by linear_combination heqZ
    exact ⟨_, this⟩
  have hmD' : m ∣ D := by exact_mod_cast hmD
  exact not_sq_dvd_den k p hp (hpm.trans hmD')

end BernNSF

theorem OMA.solution : OMA.R_oeis_a235140_R1.H1 := by
  intro n _ hsq h0
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  set x : ℚ := bernoulli (2 * n) with hx
  set m : ℕ := 2 * n + 1 with hm
  set y : ℚ := (2 * (n : ℚ) + 1) * x + 1 with hy
  have hmq : ((m : ℕ) : ℚ) = 2 * (n : ℚ) + 1 := by rw [hm]; push_cast; ring
  have hmz : ((m : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by rw [hm]; push_cast; ring
  have hmy : (m : ℤ) ∣ y.num := by
    rw [hmz]; exact Int.dvd_of_emod_eq_zero h0
  -- `y * D = m N + D`
  have hxd : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
  have hD0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hyD : y = (((m : ℤ) * x.num + x.den : ℤ) : ℚ) / (x.den : ℚ) := by
    rw [eq_div_iff hD0, hy, ← hmq]
    push_cast
    rw [← hxd]; ring
  -- `den y ∣ D`
  have hden : y.den ∣ x.den := by
    have h := Rat.den_dvd ((m : ℤ) * x.num + x.den) (x.den : ℤ)
    have e : Rat.divInt ((m : ℤ) * x.num + x.den) (x.den : ℤ) = y := by
      rw [Rat.divInt_eq_div, hyD]; push_cast; ring
    rw [e] at h
    exact_mod_cast h
  -- `num y * D = (m N + D) * den y`
  have hyn : y * (y.den : ℚ) = y.num := Rat.mul_den_eq_num y
  have h2 : y * (x.den : ℚ) = (((m : ℤ) * x.num + x.den : ℤ) : ℚ) := by
    rw [hyD, div_mul_cancel₀ _ hD0]
  have hkey : (y.num : ℤ) * x.den = ((m : ℤ) * x.num + x.den) * y.den := by
    have : (y.num : ℚ) * x.den = (((m : ℤ) * x.num + x.den : ℤ) : ℚ) * y.den := by
      rw [← hyn, ← h2]; ring
    exact_mod_cast this
  have hpp' : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpp
  have hp2num : ((p * p : ℕ) : ℤ) ∣ y.num := hpp'.trans hmy
  -- `p^2 ∣ D * den y`
  have hDd : ((p * p : ℕ) : ℤ) ∣ ((x.den * y.den : ℕ) : ℤ) := by
    have e : ((x.den * y.den : ℕ) : ℤ) = y.num * x.den - (m : ℤ) * (x.num * y.den) := by
      push_cast; linear_combination -hkey
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hp2num _) (dvd_mul_of_dvd_left hpp' _)
  have hDd' : p * p ∣ x.den * y.den := by exact_mod_cast hDd
  by_cases hpd : p ∣ y.den
  · have hpn : (p : ℤ) ∣ y.num := (Int.natCast_dvd_natCast.mpr (Dvd.intro p rfl)).trans hp2num
    have hpn' : p ∣ y.num.natAbs := Int.natCast_dvd.mp hpn
    have hcop : Nat.Coprime y.num.natAbs y.den := y.reduced
    exact hp.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hpn' hpd))
  · have hc : Nat.Coprime (p * p) y.den :=
      Nat.Coprime.mul (hp.coprime_iff_not_dvd.mpr hpd) (hp.coprime_iff_not_dvd.mpr hpd)
    exact BernNSF.not_sq_dvd_den n p hp (hc.dvd_of_dvd_mul_right hDd')

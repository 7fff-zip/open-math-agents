import FormalConjectures.Wikipedia.WolstenholmePrime

-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Strategy. Set p = 2h + 1 and pair k with m = p - k (1 ≤ k ≤ h), so p = k + m.
-- With d_k = km and D = ∏ d_k = (p - 1)!, we have (p + k)(p + m) = d_k + 2p^2 and 1/k + 1/m = p/d_k.
-- Simultaneous Finset induction gives ∏(d_k + 2p^2) = D + 2p^2 R + 4p^4 W and ∑ 1/d_k = R/D for the
-- same integer R. Since gcd(p, D) = 1, both Wolstenholme conditions reduce to p^2 ∣ R.

open Finset

namespace OMA.Wolstenholme

lemma pair_prod {M : Type*} [CommMonoid M] (g : ℕ → M) (h : ℕ) :
    ∏ j ∈ Ico 1 (2 * h + 1), g j = ∏ k ∈ Ico 1 (h + 1), g k * g (2 * h + 1 - k) := by
  rw [prod_mul_distrib, ← prod_Ico_consecutive g (by omega : 1 ≤ h + 1)
      (by omega : h + 1 ≤ 2 * h + 1),
    prod_Ico_reflect g 1 (by omega : h + 1 ≤ 2 * h + 1 + 1),
    show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega,
    show 2 * h + 1 + 1 - 1 = 2 * h + 1 by omega]

lemma pair_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (h : ℕ) :
    ∑ j ∈ Ico 1 (2 * h + 1), g j = ∑ k ∈ Ico 1 (h + 1), (g k + g (2 * h + 1 - k)) := by
  rw [sum_add_distrib, ← sum_Ico_consecutive g (by omega : 1 ≤ h + 1)
      (by omega : h + 1 ≤ 2 * h + 1),
    sum_Ico_reflect g 1 (by omega : h + 1 ≤ 2 * h + 1 + 1),
    show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega,
    show 2 * h + 1 + 1 - 1 = 2 * h + 1 by omega]

lemma expand (d : ℕ → ℕ) (x : ℤ) {s : Finset ℕ} (hd : ∀ k ∈ s, d k ≠ 0) :
    ∃ R : ℤ, x ^ 2 ∣ ∏ k ∈ s, ((d k : ℤ) + x) - ∏ k ∈ s, (d k : ℤ) - x * R ∧
      (∏ k ∈ s, (d k : ℚ)) * ∑ k ∈ s, (d k : ℚ)⁻¹ = R := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨R, hP, hS⟩ := ih fun k hk => hd k (mem_insert_of_mem hk)
    have hda : (d a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hd a (mem_insert_self a s))
    refine ⟨(∏ k ∈ s, (d k : ℤ)) + d a * R, ?_, ?_⟩
    · rw [prod_insert ha, prod_insert ha]
      rw [show
        ((d a : ℤ) + x) * ∏ k ∈ s, ((d k : ℤ) + x) - (d a : ℤ) * ∏ k ∈ s, (d k : ℤ) -
          x * (∏ k ∈ s, (d k : ℤ) + (d a : ℤ) * R) =
            (∏ k ∈ s, ((d k : ℤ) + x) - ∏ k ∈ s, (d k : ℤ) - x * R) *
              ((d a : ℤ) + x) + x ^ 2 * R by ring]
      exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_right _ _)
    · rw [prod_insert ha, sum_insert ha, mul_add, mul_right_comm, mul_inv_cancel₀ hda,
        one_mul, mul_assoc, hS]
      push_cast [Int.cast_prod]; ring

end OMA.Wolstenholme

open OMA.Wolstenholme in
theorem OMA.solution : type_of% @WolstenholmePrime.wolstenholme_harmonic := by
  intro p
  unfold WolstenholmePrime.IsWolstenholmePrime
  refine and_congr_right fun h7 => and_congr_right fun hp => ?_
  rcases hp.eq_two_or_odd' with rfl | ⟨h, rfl⟩; · omega
  set p := 2 * h + 1 with hpdef
  set s := Ico 1 (h + 1)
  set d : ℕ → ℕ := fun k => k * (p - k)
  set D := ∏ k ∈ s, d k
  set C := (2 * p - 1).choose (p - 1)
  set q := harmonic (p - 1)
  have hD : D = (p - 1).factorial := by
    dsimp [D, d, s, p]
    calc
      ∏ k ∈ Ico 1 (h + 1), k * (2 * h + 1 - k) =
          ∏ j ∈ Ico 1 (2 * h + 1), j := by
        simpa only [id] using (pair_prod (M := ℕ) (fun j => j) h).symm
      _ = (2 * h).factorial := by rw [← prod_Ico_id_eq_factorial]
  have hcop : IsCoprime (p : ℤ) D := by
    rw [hD, ← prod_Ico_id_eq_factorial, show p - 1 + 1 = p by omega, Nat.cast_prod]
    exact .prod_right fun j hj => by
      have hj' := mem_Ico.1 hj
      exact Nat.isCoprime_iff_coprime.2
        (Nat.coprime_of_lt_prime (by omega) (by simpa [p] using hj'.2) hp)
  have hdne : ∀ k ∈ s, d k ≠ 0 := by
    apply prod_ne_zero_iff.1
    rw [show ∏ k ∈ s, d k = D by rfl, hD]
    exact Nat.factorial_ne_zero _
  have hA : C * D = ∏ k ∈ s, (d k + 2 * p ^ 2) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p) <| calc
      p.factorial * (C * D) = C * (p - 1).factorial * p.factorial := by rw [hD]; ring
      _ = (2 * p - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 1) (k := p - 1) (by omega)
        rwa [show 2 * p - 1 - (p - 1) = p by omega] at this
      _ = p.factorial * ∏ j ∈ Ico 1 (2 * h + 1), (p + j) := by
        rw [← prod_Ico_id_eq_factorial, show 2 * p - 1 + 1 = 2 * h + 1 + p by omega,
          ← prod_Ico_consecutive (fun j => j) (by omega : 1 ≤ 1 + p) (by omega : 1 + p ≤ 2 * h + 1 + p),
          ← prod_Ico_add (fun j => j) 1 (2 * h + 1) p, Nat.add_comm 1 p, prod_Ico_id_eq_factorial]
      _ = p.factorial * ∏ k ∈ s, (d k + 2 * p ^ 2) := by
        rw [pair_prod]; congr 1; refine prod_congr rfl fun k hk => ?_
        dsimp [d]; rw [← hpdef]; set m := p - k with hm
        rw [show p = k + m by rw [mem_Ico] at hk; omega]; ring
  obtain ⟨R, hP, hS⟩ := expand d (2 * (p : ℤ) ^ 2) hdne
  have hH : q * (D : ℚ) = (p : ℚ) * R := by
    have hsum : q = p * ∑ k ∈ s, (d k : ℚ)⁻¹ := by
      change harmonic (p - 1) = p * ∑ k ∈ s, (d k : ℚ)⁻¹
      rw [harmonic_eq_sum_Icc, show p - 1 = 2 * h by omega,
        show Icc 1 (2 * h) = Ico 1 (2 * h + 1) by ext; simp, pair_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk; dsimp [d]; rw [← hpdef]; set m := p - k with hm
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have : (k : ℚ) * m ≠ 0 := mul_ne_zero hk0 hm0
      rw [show p = k + m by omega]; push_cast; field_simp; ring
    rw [hsum, mul_right_comm, mul_assoc,
      show (D : ℚ) = ∏ k ∈ s, (d k : ℚ) by dsimp [D]; rw [Nat.cast_prod], hS]
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  trans (p : ℤ) ^ 2 ∣ R
  · have hdiv : (p : ℤ) ^ 4 ∣ ((C : ℤ) - 1) * D - (p : ℤ) ^ 2 * (2 * R) := by
      have hAz : (C : ℤ) * D = ∏ k ∈ s, ((d k : ℤ) + 2 * (p : ℤ) ^ 2) := by
        simpa [Nat.cast_prod] using congrArg (Nat.cast (R := ℤ)) hA
      have hB : ∏ k ∈ s, (d k : ℤ) = (D : ℤ) := by
        dsimp [D]
        rw [← Nat.cast_prod]
      have hEq : ((C : ℤ) - 1) * D - (p : ℤ) ^ 2 * (2 * R) =
          ∏ k ∈ s, ((d k : ℤ) + 2 * (p : ℤ) ^ 2) -
            ∏ k ∈ s, (d k : ℤ) - 2 * (p : ℤ) ^ 2 * R := by
        rw [← hAz, hB]
        ring
      rw [hEq]
      exact dvd_trans (show (p : ℤ) ^ 4 ∣ (2 * (p : ℤ) ^ 2) ^ 2 from ⟨4, by ring⟩) hP
    have hcop2 : IsCoprime ((p : ℤ) ^ 2) 2 :=
      (Nat.isCoprime_iff_coprime.2 <| (Nat.coprime_primes hp Nat.prime_two).2 (by omega)).pow_left
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd, Nat.cast_one, Nat.cast_pow]
    refine Iff.trans ⟨(dvd_mul_of_dvd_left · (D : ℤ)), hcop.pow_left.dvd_of_dvd_mul_right⟩ ?_
    rw [show ((C : ℤ) - 1) * D = (p : ℤ) ^ 2 * (2 * R) + (((C : ℤ) - 1) * D - (p : ℤ) ^ 2 * (2 * R)) by ring,
      dvd_add_left hdiv, show (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 by ring,
      mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)]
    exact ⟨hcop2.dvd_of_dvd_mul_left, (dvd_mul_of_dvd_right · 2)⟩
  · symm
    have hkey : q.num * D = (p : ℤ) * R * q.den := by
      exact_mod_cast calc
        (q.num : ℚ) * D = q * D * q.den := by rw [← Rat.mul_den_eq_num]; ring
        _ = (p : ℚ) * R * q.den := by rw [hH]
    have hDnat : D ≠ 0 := by rw [hD]; exact Nat.factorial_ne_zero _
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hDnat
    have hq : q = (((p : ℤ) * R : ℤ) : ℚ) / (D : ℤ) := by
      apply (eq_div_iff hDq).2
      exact_mod_cast hH
    obtain ⟨t, ht⟩ : (q.den : ℤ) ∣ D := by
      have := Rat.den_dvd ((p : ℤ) * R) D; rwa [Rat.divInt_eq_div, ← hq] at this
    have hcopden : IsCoprime (p : ℤ) q.den := by
      rw [ht] at hcop
      exact hcop.of_mul_right_left
    have hcd : IsCoprime ((p : ℤ) ^ 3) q.den := hcopden.pow_left
    rw [Nat.cast_pow]
    trans (p : ℤ) ^ 3 ∣ (p : ℤ) * R
    · exact ⟨fun h => hcd.dvd_of_dvd_mul_right (by rw [← hkey]; exact dvd_mul_of_dvd_left h _),
        fun h => hcop.pow_left.dvd_of_dvd_mul_right (by rw [hkey]; exact dvd_mul_of_dvd_left h _)⟩
    · rw [show (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 by ring, mul_dvd_mul_iff_left hp0]

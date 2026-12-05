import OMAReductions.R_oeis_a268112_R1

-- Step oeis-a268112.R1.H1: hypothesis H1 of reduction oeis-a268112.R1
-- Credit: @7fff-zip

/-!
The digit recursion for harmonic numbers (Eswarathasan and Levine, 1991): the multiples of `p`
up to `k` contribute `H_⌊k/p⌋ / p` to `H_k`, and the remaining terms `1/i` (`p ∤ i`) add up to a
fraction `T` whose denominator is prime to `p`. If `p` divides the numerator of `H_k`, then `p`
does not divide its denominator, so `x = H_k - T` has a denominator prime to `p`, and
`H_⌊k/p⌋ = p x` has a numerator divisible by `p`.
-/

open OMA.S_oeis_a268112
open OMA.R_oeis_a268112_R1

namespace OMA.HarmonicDigitRecursion

/-- If the denominator of `x` is prime to `p`, then `p` divides the numerator of `p x`. -/
theorem dvd_num_of_mul {p : ℕ} (hp : p.Prime) (x : ℚ) (hx : ¬ p ∣ x.den) :
    (p : ℤ) ∣ ((p : ℚ) * x).num := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have key : ((p : ℚ) * x).num * (x.den : ℤ) = (p : ℤ) * x.num * (((p : ℚ) * x).den : ℤ) := by
    have h1 := Rat.mul_den_eq_num ((p : ℚ) * x)
    have h2 := Rat.mul_den_eq_num x
    have h3 : (((p : ℚ) * x).num : ℚ) * (x.den : ℚ) =
        (p : ℚ) * (x.num : ℚ) * (((p : ℚ) * x).den : ℚ) := by
      rw [← h1, ← h2]; ring
    exact_mod_cast h3
  have hdvd : (p : ℤ) ∣ ((p : ℚ) * x).num * (x.den : ℤ) := by
    rw [key]
    exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rcases hpi.dvd_or_dvd hdvd with h | h
  · exact h
  · exfalso
    apply hx
    exact_mod_cast h

/-- A sum of reciprocals of numbers prime to `p` has a denominator prime to `p`. -/
theorem not_dvd_den_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ i ∈ s, ¬ p ∣ i) :
    ¬ p ∣ (∑ i ∈ s, (1 : ℚ) / i).den := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hpa : ¬ p ∣ a := hs a (Finset.mem_insert_self a s)
    have ih' : ¬ p ∣ (∑ i ∈ s, (1 : ℚ) / i).den :=
      ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have hden_a : ((1 : ℚ) / a).den ∣ a := by
      rw [one_div, Rat.inv_natCast_den]
      split_ifs with h
      · exact one_dvd _
      · exact dvd_rfl
    intro hdvd
    have h2 := dvd_trans hdvd (Rat.add_den_dvd ((1 : ℚ) / a) (∑ i ∈ s, (1 : ℚ) / i))
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h | h
    · exact hpa (dvd_trans h hden_a)
    · exact ih' h

/-- The multiples of `p` in `[1, k]` are `p j` for `j ∈ [1, ⌊k/p⌋]`. -/
theorem filter_dvd_eq {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (Finset.Icc 1 k).filter (fun i => p ∣ i) = (Finset.Icc 1 (k / p)).image (fun j => p * j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; simp at h1
      · exact hj
    · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact h2)
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · calc p * j ≤ p * (k / p) := Nat.mul_le_mul_left p h2
        _ ≤ k := Nat.mul_div_le k p

/-- `H_k = H_⌊k/p⌋ / p + Σ_{i ≤ k, p ∤ i} 1/i`. -/
theorem decomp {p : ℕ} (hp : 0 < p) (k : ℕ) :
    H k = H (k / p) / p + ∑ i ∈ (Finset.Icc 1 k).filter (fun i => ¬ p ∣ i), (1 : ℚ) / i := by
  unfold H
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun i => p ∣ i)]
  congr 1
  rw [filter_dvd_eq hp k, Finset.sum_image]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    push_cast
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [div_div, mul_comm (j : ℚ)]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp hab

end OMA.HarmonicDigitRecursion

open OMA.HarmonicDigitRecursion in
theorem OMA.solution : OMA.R_oeis_a268112_R1.H1 := by
  intro p k hp hd
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  set T : ℚ := ∑ i ∈ (Finset.Icc 1 k).filter (fun i => ¬ p ∣ i), (1 : ℚ) / i with hTdef
  have hdec : H k = H (k / p) / p + T := decomp hp0 k
  have hT : ¬ p ∣ T.den :=
    not_dvd_den_sum hp _ (fun i hi => (Finset.mem_filter.mp hi).2)
  have hHk : ¬ p ∣ (H k).den := by
    intro h
    have hnum : p ∣ (H k).num.natAbs := Int.ofNat_dvd_left.mp hd
    have hg := Nat.dvd_gcd hnum h
    rw [(H k).reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hsub : (H k - T).den ∣ (H k).den * T.den := by
    have := Rat.add_den_dvd (H k) (-T)
    rwa [Rat.neg_den, ← sub_eq_add_neg] at this
  have hx : ¬ p ∣ (H k - T).den := by
    intro h
    have h2 := dvd_trans h hsub
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h | h
    · exact hHk h
    · exact hT h
  have hm : H (k / p) = (p : ℚ) * (H k - T) := by
    rw [hdec]
    field_simp
    ring
  rw [hm]
  exact dvd_num_of_mul hp _ hx

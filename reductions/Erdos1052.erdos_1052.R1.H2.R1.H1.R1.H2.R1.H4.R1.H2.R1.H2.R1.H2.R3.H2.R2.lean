import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3

/-!
# Sieve for the half exponent of the repeated prime 11

Odd divisors of the half exponent give divisors of its successor.
The simple-prime balance excludes twenty more candidate divisors.
Prime and composite half exponents then have different lower bounds.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts five_dvd_two_pow_add_one prime_dvd_prime_pow
    one_add_pow_dvd_of_odd_mul S_sq)

/-- Every odd divisor of the half exponent contributes its own seed factor. -/
theorem half_seed_divisibility {e d : ℕ} (he4 : e % 4 = 2) (ho : Odd d) (hd : d ∣ e / 2) :
    1 + 11 ^ (2 * d) ∣ 1 + 11 ^ e := by
  obtain ⟨k, hk⟩ := hd
  have he : e = 2 * (e / 2) := by omega
  have hkmod : k % 2 = 1 := by
    have h : (e / 2) % 2 = 1 := by omega
    rw [hk, Nat.mul_mod, Nat.odd_iff.mp ho, one_mul, Nat.mod_mod] at h
    exact h
  have he' : e = (2 * d) * k := by
    calc
      e = 2 * (e / 2) := he
      _ = 2 * (d * k) := by rw [hk]
      _ = _ := (mul_assoc _ _ _).symm
  have hd' := Odd.nat_add_dvd_pow_add_pow (11 ^ (2 * d)) 1 (Nat.odd_iff.mpr hkmod)
  rw [one_pow, ← pow_mul, ← he'] at hd'
  simpa only [add_comm] using hd'

set_option maxHeartbeats 2000000 in
theorem additional_half_exclusions {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p∈P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p∈P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h7 : 223 ∈ P ∨ 307 ∈ P) :
    ∀ d∈([29, 37, 41, 43, 47, 61, 73, 89, 101, 113, 131, 137, 139, 149, 163, 173, 179, 181, 199, 229] : List ℕ), ¬ d ∣ e / 2 := by
  have hK := prime_dvd_prime_pow (z := 11) (e := e) (by decide)
  obtain ⟨s1, s2, s3, s4, _, _, s7, _⟩ := facts hP hK E
  have h5d := five_dvd_two_pow_add_one hm4
  have h5 := s2 5 (by norm_num) (by decide) (by decide) h5d
  have h61d : 61 ∣ 1 + 11 ^ e :=
    (show 61 ∣ 1 + 11 ^ 2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he4)
  have h61 := s7 61 (by norm_num) (by decide) (by decide) h61d
  have mod3_excluded {r : ℕ} (hne : r ≠ 5) (hr3 : r % 3 = 2) (hr : r ∈ P) : False := by
    have hrdiv : 3 ∣ r + 1 := by omega
    exact hne (s3 3 (by norm_num) (by decide) (by decide) r hr 5 h5 hrdiv (by decide))
  have spend5 (r : ℕ) (hr : r ∈ P) : ¬ 5 ∣ r + 1 :=
    s4 5 (by norm_num) (by decide) (by decide) h5d r hr
  have seed {d r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (ho : Odd d)
      (cert : r ∣ 1 + 11 ^ (2 * d)) (hd : d ∣ e / 2) : r ∈ P :=
    s7 r hr hr2 (fun h => hr11 (Finset.mem_singleton.mp h))
      (cert.trans (half_seed_divisibility he4 ho hd))
  intro d h hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact spend5 349 (seed (d := 29) (r := 349) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd) (by decide)
  · exact mod3_excluded (by decide : 149 ≠ 5) (by decide) (seed (d := 37) (r := 149) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 2789 ≠ 5) (by decide) (seed (d := 41) (r := 2789) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 173 ≠ 5) (by decide) (seed (d := 43) (r := 173) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · have hr := seed (d := 47) (r := 1693) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd
    rcases h7 with h | h
    · have eq := s3 7 (by norm_num) (by decide) (by decide) 1693 hr 223 h (by decide) (by decide)
      exact (by decide : 1693 ≠ 223) eq
    · have eq := s3 7 (by norm_num) (by decide) (by decide) 1693 hr 307 h (by decide) (by decide)
      exact (by decide : 1693 ≠ 307) eq
  · have hc : 61 * 61 ∣ 1 + 11 ^ (2 * 61) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have hd' := hc.trans (half_seed_divisibility he4 (by decide : Odd 61) hd)
    exact S_sq hP hK E (by norm_num : Nat.Prime 61) (by decide) (by decide)
      ((hd'.mul_left (2 ^ m + 1)).mul_right _)
  · exact mod3_excluded (by decide : 293 ≠ 5) (by decide) (seed (d := 73) (r := 293) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · have hr := seed (d := 89) (r := 46993) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd
    have ht := s1 23497 (by norm_num) (by decide) (by decide) 46993 hr (by decide)
    have eq := s3 31 (by norm_num) (by decide) (by decide) 23497 ht 61 h61 (by decide) (by decide)
    exact (by decide : 23497 ≠ 61) eq
  · have hr := seed (d := 101) (r := 3637) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd
    have ht := s1 17 (by norm_num) (by decide) (by decide) 3637 hr (by decide)
    exact mod3_excluded (by decide : 17 ≠ 5) (by decide) ht
  · exact mod3_excluded (by decide : 3617 ≠ 5) (by decide) (seed (d := 113) (r := 3617) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 1049 ≠ 5) (by decide) (seed (d := 131) (r := 1049) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 2741 ≠ 5) (by decide) (seed (d := 137) (r := 2741) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 557 ≠ 5) (by decide) (seed (d := 139) (r := 557) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact spend5 1789 (seed (d := 149) (r := 1789) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd) (by decide)
  · exact mod3_excluded (by decide : 16301 ≠ 5) (by decide) (seed (d := 163) (r := 16301) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 3461 ≠ 5) (by decide) (seed (d := 173) (r := 3461) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 1433 ≠ 5) (by decide) (seed (d := 179) (r := 1433) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 2897 ≠ 5) (by decide) (seed (d := 181) (r := 2897) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact mod3_excluded (by decide : 5573 ≠ 5) (by decide) (seed (d := 199) (r := 5573) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd)
  · exact spend5 2749 (seed (d := 229) (r := 2749) (by norm_num) (by decide) (by decide) (by decide)
      (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char) hd) (by decide)


theorem half_exclusions_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (hbranch : 223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) :
    ∀ d∈([29, 37, 41, 43, 47, 61, 73, 89, 101, 113, 131, 137, 139, 149, 163, 173, 179, 181, 199, 229] : List ℕ), ¬ d ∣ n.factorization 11 / 2 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have h11n : 11 ∣ n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have h11pf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11n, hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hp := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)
    exact hr11 ((hS r).1 ⟨hrp, hr2, hsq⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11pf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have mem {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11) (hd : r ∣ n) : r ∈ P := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hd, hn.2.ne'⟩⟩,
        fun h => hr11 (Finset.mem_singleton.mp h)⟩
  have h7 : 223 ∈ P ∨ 307 ∈ P :=
    hbranch.imp (mem (by norm_num) (by decide) (by decide))
      (fun h => mem (by norm_num) (by decide) (by decide) h.1)
  exact additional_half_exclusions hP E ha he h7

/-- Small factors are excluded by the inherited sieve, parity, and the new 29 certificate. -/
theorem half_prime_floor {m r : ℕ} (hm : m % 2 = 1)
    (old : ∀ k∈([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), ¬ k ∣ m) (h29 : ¬ 29 ∣ m)
    (hr : r.Prime) (hd : r ∣ m) : 31 ≤ r := by
  by_contra! h
  have small : ∀ z : Fin 31, z.val.Prime →
      z.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) := by decide +kernel
  have hc := small ⟨r, h⟩ hr
  change r ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact old 3 (by decide) hd
  · exact old 5 (by decide) hd
  · exact old 7 (by decide) hd
  · exact old 11 (by decide) hd
  · exact old 13 (by decide) hd
  · exact old 17 (by decide) hd
  · exact old 19 (by decide) hd
  · exact old 23 (by decide) hd
  · exact h29 hd

theorem composite_half_floor {m : ℕ} (hm : 3 ≤ m) (hc : ¬ m.Prime)
    (hlo : ∀ r, r.Prime → r ∣ m → 31 ≤ r) : 31 ^ 2 ≤ m := by
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have rlo := hlo r hr hrm
  obtain ⟨s, hs⟩ := hrm
  have hs1 : s ≠ 1 := by
    intro h
    apply hc
    rwa [hs, h, mul_one]
  have hspos : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega, mul_zero] at hs
    omega
  obtain ⟨t, ht, hts⟩ := Nat.exists_prime_and_dvd hs1
  have htm : t ∣ m := by rw [hs]; exact hts.mul_left r
  have hslo := (hlo t ht htm).trans (Nat.le_of_dvd hspos hts)
  rw [pow_two, hs]
  exact Nat.mul_le_mul rlo hslo


def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    16 ≤ padicValNat 2 n → 241 ∣ n → 967 ∣ n → (223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) →
    (∃ p q : ℕ, p≠q ∧ p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧
      (p=58321 ∨ p=82903 ∨ 429943≤p) ∧
      q.Prime ∧ q ∣ n ∧ n.factorization q=1 ∧ 967 ∣ q+1 ∧
      (q=1933 ∨ q=680767 ∨ 1725127≤q)) →
    (∀ d ∈ ([29, 37, 41, 43, 47, 61, 73, 89, 101, 113, 131, 137, 139, 149, 163, 173, 179, 181, 199, 229] : List ℕ), ¬ d ∣ n.factorization 11 / 2) →
    (n.factorization 11 / 2).Prime → 31 ≤ n.factorization 11 / 2 →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    16 ≤ padicValNat 2 n → 241 ∣ n → 967 ∣ n → (223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) →
    (∃ p q : ℕ, p≠q ∧ p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧
      (p=58321 ∨ p=82903 ∨ 429943≤p) ∧
      q.Prime ∧ q ∣ n ∧ n.factorization q=1 ∧ 967 ∣ q+1 ∧
      (q=1933 ∨ q=680767 ∨ 1725127≤q)) →
    (∀ d ∈ ([29, 37, 41, 43, 47, 61, 73, 89, 101, 113, 131, 137, 139, 149, 163, 173, 179, 181, 199, 229] : List ℕ), ¬ d ∣ n.factorization 11 / 2) →
    ¬ (n.factorization 11 / 2).Prime → 31 ^ 2 ≤ n.factorization 11 / 2 →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2
  obtain ⟨B₁, h₁⟩ := h1
  obtain ⟨B₂, h₂⟩ := h2
  refine ⟨max B₁ B₂, ?_⟩
  intro n hn hS h6 he ha h20 h28 h7 h13 hsmall h16 h241 h967 hbranch hd
  have hsieve := half_exclusions_of_unitary hn hS he ha hbranch
  have h29 := hsieve 29 (by decide)
  have ho : (n.factorization 11 / 2) % 2 = 1 := by omega
  have hf (r : ℕ) (hr : r.Prime) (hrd : r ∣ n.factorization 11 / 2) : 31 ≤ r :=
    half_prime_floor ho hsmall h29 hr hrd
  by_cases hp : (n.factorization 11 / 2).Prime
  · exact (h₁ n hn hS h6 he ha h20 h28 h7 h13 hsmall h16 h241 h967 hbranch hd hsieve
      hp (hf _ hp (dvd_refl _))).trans (le_max_left _ _)
  · have hh : 31 ^ 2 ≤ n.factorization 11 / 2 := composite_half_floor (by omega) hp hf
    exact (h₂ n hn hS h6 he ha h20 h28 h7 h13 hsmall h16 h241 h967 hbranch hd hsieve
      hp hh).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2

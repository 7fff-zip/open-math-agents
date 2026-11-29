import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3

/-!
# Binary exponent restrictions for the unique repeated prime 3

The 3-component already supplies the simple prime 5. Binary seed
factors and their successors exclude nineteen residue classes.
The remaining binary exponents are odd, have valuation two through
four, or are divisible by 128.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul S_sq)

theorem binary_seed_divisibility {a d : ℕ} (h : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  simpa only [add_comm] using one_add_pow_dvd_of_odd_mul (z := 2) h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem binary_residues {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p∈P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p∈P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) :
    ∀ d ∈ ([2, 11, 12, 13, 20, 24, 25, 29, 32, 44, 48, 56, 59, 64, 73, 83, 89, 97, 112] : List ℕ), a % (2 * d) ≠ d := by
  have hK := prime_dvd_prime_pow (z := 3) (e := e) (by decide)
  have other {r : ℕ} (hne : r ≠ 3) : r ∉ ({3} : Finset ℕ) :=
    fun h => hne (Finset.mem_singleton.mp h)
  obtain ⟨s1, s2, s3, _, _, s6, _, s8⟩ := facts hP hK E
  have seed {d r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
      (cert : r ∣ 2 ^ d + 1) (h : a % (2 * d) = d) : r ∈ P :=
    s2 r hr hr2 (other hr3) (cert.trans (binary_seed_divisibility h))
  have edge {p r : ℕ} (hp : p ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
      (hd : r ∣ p + 1) : r ∈ P := s1 r hr hr2 (other hr3) p hp hd
  have spent5 {p : ℕ} (hp : p ∈ P) : ¬ 5 ∣ p + 1 :=
    s8 5 (by norm_num) (by decide) (by decide) h5 p hp
  intro d hm hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hdiv : 5 ∣ 2 ^ a + 1 :=
      (by decide : 5 ∣ 2 ^ 2 + 1).trans (binary_seed_divisibility hd)
    exact S_sq hP hK E (by norm_num : Nat.Prime 5) (by decide) (by decide)
      ((Nat.mul_dvd_mul hdiv h5).mul_right _)
  · have h683 := seed (d := 11) (r := 683) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h19 := edge h683 (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)
    exact spent5 h19 (by decide)
  · have h241 := seed (d := 12) (r := 241) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    exact s6 11 (by norm_num) (by decide) (by decide) 241 h241 (by decide)
  · have h2731 := seed (d := 13) (r := 2731) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h683 := edge h2731 (by norm_num : Nat.Prime 683) (by decide) (by decide) (by decide)
    have h19 := edge h683 (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)
    exact spent5 h19 (by decide)
  · have h61681 := seed (d := 20) (r := 61681) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h30841 := edge h61681 (by norm_num : Nat.Prime 30841) (by decide) (by decide) (by decide)
    have h2203 := edge h30841 (by norm_num : Nat.Prime 2203) (by decide) (by decide) (by decide)
    have h29 := edge h2203 (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide)
    exact spent5 h29 (by decide)
  · have h97 := seed (d := 24) (r := 97) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    exact s6 7 (by norm_num) (by decide) (by decide) 97 h97 (by decide)
  · have h4051 := seed (d := 25) (r := 4051) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h1013 := edge h4051 (by norm_num : Nat.Prime 1013) (by decide) (by decide) (by decide)
    exact s6 13 (by norm_num) (by decide) (by decide) 1013 h1013 (by decide)
  · have h59 := seed (d := 29) (r := 59) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    exact spent5 h59 (by decide)
  · have h6700417 := seed (d := 32) (r := 6700417) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h3350209 := edge h6700417 (by norm_num : Nat.Prime 3350209) (by decide) (by decide) (by decide)
    exact spent5 h3350209 (by decide)
  · have h353 := seed (d := 44) (r := 353) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h59 := edge h353 (by norm_num : Nat.Prime 59) (by decide) (by decide) (by decide)
    exact spent5 h59 (by decide)
  · have h193 := seed (d := 48) (r := 193) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h97 := edge h193 (by norm_num : Nat.Prime 97) (by decide) (by decide) (by decide)
    exact s6 7 (by norm_num) (by decide) (by decide) 97 h97 (by decide)
  · have h5153 := seed (d := 56) (r := 5153) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h859 := edge h5153 (by norm_num : Nat.Prime 859) (by decide) (by decide) (by decide)
    exact spent5 h859 (by decide)
  · have h37171 := seed (d := 59) (r := 37171) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h9293 := edge h37171 (by norm_num : Nat.Prime 9293) (by decide) (by decide) (by decide)
    have h1549 := edge h9293 (by norm_num : Nat.Prime 1549) (by decide) (by decide) (by decide)
    exact spent5 h1549 (by decide)
  · have h274177 := seed (d := 64) (r := 274177) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h137089 := edge h274177 (by norm_num : Nat.Prime 137089) (by decide) (by decide) (by decide)
    exact spent5 h137089 (by decide)
  · have h1753 := seed (d := 73) (r := 1753) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h877 := edge h1753 (by norm_num : Nat.Prime 877) (by decide) (by decide) (by decide)
    have h439 := edge h877 (by norm_num : Nat.Prime 439) (by decide) (by decide) (by decide)
    exact spent5 h439 (by decide)
  · have h155377 := seed (d := 83) (r := 155377) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h77689 := edge h155377 (by norm_num : Nat.Prime 77689) (by decide) (by decide) (by decide)
    exact spent5 h77689 (by decide)
  · have h179 := seed (d := 89) (r := 179) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    exact spent5 h179 (by decide)
  · have h31817 := seed (d := 97) (r := 31817) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    have h5303 := edge h31817 (by norm_num : Nat.Prime 5303) (by decide) (by decide) (by decide)
    have h13 := edge h5303 (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide)
    have h1553 := seed (d := 97) (r := 1553) (by norm_num) (by decide) (by decide) (by norm_num) hd
    have eq := s3 7 (by norm_num) (by decide) (by decide) 13 h13 1553 h1553 (by decide) (by decide)
    exact (by decide : 13 ≠ 1553) eq
  · have h2689 := seed (d := 112) (r := 2689) (by norm_num) (by decide) (by decide)
      (by norm_num) hd
    exact spent5 h2689 (by decide)


theorem binary_residues_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h5 : 5 ∣ 1 + 3 ^ n.factorization 3) :
    ∀ d ∈ ([2, 11, 12, 13, 20, 24, 25, 29, 32, 44, 48, 56, 59, 64, 73, 83, 89, 97, 112] : List ℕ), padicValNat 2 n % (2 * d) ≠ d := by
  classical
  have h3 : 3 ∣ n := (dvd_pow_self 3 two_ne_zero).trans ((hS 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn.2.ne'⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hsq : p ^ 2 ∣ n :=
      (hprime.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)
    exact hp3 ((hS p).1 ⟨hprime, hp2, hsq⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact binary_residues hP E h5

theorem even_index_conditions {a : ℕ} (hEven : ¬ Odd a)
    (h2 : a % 4 ≠ 2) (h32 : a % 64 ≠ 32) (h64 : a % 128 ≠ 64) :
    4 ∣ a ∧ (32 ∣ a → 128 ∣ a) := by
  have hEven' : a % 2 ≠ 1 := fun h => hEven (Nat.odd_iff.mpr h)
  constructor
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro h
    have h' := Nat.mod_eq_zero_of_dvd h
    exact Nat.dvd_of_mod_eq_zero (by omega)

theorem three_excluded_in_small_even_index {a : ℕ} (h4 : 4 ∣ a) (h32 : ¬ 32 ∣ a)
    (h12 : a % 24 ≠ 12) (h24 : a % 48 ≠ 24) (h48 : a % 96 ≠ 48) : ¬ 3 ∣ a := by
  intro h3
  rw [Nat.dvd_iff_mod_eq_zero] at h3 h4 h32
  omega


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → n.factorization 5 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 4 = 1) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    Odd (padicValNat 2 n) →
    (∀ d ∈ ([11, 13, 25, 29, 59, 73, 83, 89, 97] : List ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → n.factorization 5 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 4 = 1) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    4 ∣ padicValNat 2 n → ¬ 32 ∣ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n →
    (∀ d ∈ ([12, 20, 24, 44, 48, 56, 112] : List ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → n.factorization 5 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 4 = 1) →
    5 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ n.primeFactors.erase 2) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    128 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → 257 ≤ q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3.H4 := by
  intro h1 h2 h3
  obtain ⟨Ao, ho⟩ := h1
  obtain ⟨Ae, he⟩ := h2
  obtain ⟨Al, hl⟩ := h3
  refine ⟨max Ao (max Ae Al), ?_⟩
  intro n hn hS h42 he4 hOld hval hbal h5 h5n h5one hcon h5a hclosed horder hcard
  let a := padicValNat 2 n
  have hres := binary_residues_of_unitary hn hS h5
  have odd_residues : ∀ d ∈ ([11, 13, 25, 29, 59, 73, 83, 89, 97] : List ℕ), a % (2 * d) ≠ d := by
    intro d hd
    apply hres d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    tauto
  have even_residues : ∀ d ∈ ([12, 20, 24, 44, 48, 56, 112] : List ℕ), a % (2 * d) ≠ d := by
    intro d hd
    apply hres d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    tauto
  by_cases ha : Odd a
  · exact (ho n hn hS h42 he4 hOld hval hbal h5 h5n h5one hcon h5a hclosed horder hcard
      ha odd_residues).trans (le_max_left _ _)
  · obtain ⟨h4, hlarge⟩ := even_index_conditions ha (hres 2 (by decide))
      (hres 32 (by decide)) (hres 64 (by decide))
    by_cases ha32 : 32 ∣ a
    · have ha128 := hlarge ha32
      have ha0 : a ≠ 0 := (show 0 < a from lt_of_lt_of_le (by decide : 0 < 5) h5a).ne'
      have hseven := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp
        (show 2 ^ 7 ∣ a from ha128)
      rw [Nat.factorization_def a Nat.prime_two] at hseven
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 8 ≤ padicValNat 2 a + 1 by omega)
      have hlower q (hq : q.Prime) (hqd : q ∣ 2 ^ a + 1) : 257 ≤ q :=
        (Nat.add_le_add_right hpow 1).trans (horder q hq hqd)
      exact (hl n hn hS h42 he4 hOld hval hbal h5 h5n h5one hcon h5a hclosed horder hcard
        ha128 hlower).trans ((le_max_right Ae Al).trans (le_max_right _ _))
    · have hnot3 := three_excluded_in_small_even_index h4 ha32 (hres 12 (by decide))
        (hres 24 (by decide)) (hres 48 (by decide))
      exact (he n hn hS h42 he4 hOld hval hbal h5 h5n h5one hcon h5a hclosed horder hcard
        h4 ha32 hnot3 even_residues).trans ((le_max_left Ae Al).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3_H4_R1

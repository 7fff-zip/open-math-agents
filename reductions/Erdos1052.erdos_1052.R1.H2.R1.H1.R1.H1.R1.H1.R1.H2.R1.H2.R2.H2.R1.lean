import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.
-- uses note #262198

When n = 2 ^ a * 3 ^ 7 * (simple odd primes) is unitary perfect with 262 ≤ a,
a even, a % 16 ≠ 0, and 5 ∣ n, we first prove unconditionally via path-weight
compression (core7) that 7 must also belong to the simple prime support P, along
with the forced chain 547, 137, 23 from 1 + 3 ^ 7 = 4 * 547 and the 3-adic budget
obstruction ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1). Splitting on the three dyadic classes
a = 2 mod 4, a = 4 mod 8 (forcing 17 ∈ P), and a = 8 mod 16 (forcing 257, 43, 11 ∈ P
with mod 48 and mod 112 obstructions, further split on 13 ∈ P) yields four self-contained
finite-support hypotheses H1..H4.

Credit: @cole-dexter for core7, @adammcarter for the base path and Mersenne bounds,
@CelestiaDominance and @AllInStride for the mod 48 and mod 112 obstructions, and
@ChristFollower873461.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound one_add_le_B B_anti two_pow_of_no_odd_prime
   kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow
   five_dvd_two_pow_add_one three_not_dvd_rhs)

lemma hK3 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) := by
  intro c hc hd
  exact Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))

lemma ge_of_dvd5 {p : ℕ} (hp : p.Prime) (h : 5 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have h' : p = 4 ∨ p = 9 ∨ p = 14 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd7 {p : ℕ} (hp : p.Prime) (h : 7 ∣ p + 1) (h13 : p ≠ 13) : 41 ≤ p := by
  by_contra hlt
  have h' : p = 6 ∨ p = 20 ∨ p = 27 ∨ p = 34 := by omega
  rcases h' with rfl | rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd11 {p : ℕ} (hp : p.Prime) (h : 11 ∣ p + 1) : 43 ≤ p := by
  by_contra hlt
  have h' : p = 10 ∨ p = 21 ∨ p = 32 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd13 {p : ℕ} (hp : p.Prime) (h : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hlt
  have h' : p = 12 ∨ p = 25 ∨ p = 38 ∨ p = 51 ∨ p = 64 ∨ p = 77 ∨ p = 90 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd17 {p : ℕ} (hp : p.Prime) (h : 17 ∣ p + 1) : 67 ≤ p := by
  by_contra hlt
  have h' : p = 16 ∨ p = 33 ∨ p = 50 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd23 {p : ℕ} (hp : p.Prime) (h : 23 ∣ p + 1) : 137 ≤ p := by
  by_contra hlt
  have h' : p = 22 ∨ p = 45 ∨ p = 68 ∨ p = 91 ∨ p = 114 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

lemma pay_cases {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ)) :
    q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ 47 ≤ q := by
  have h29 : q ≠ 29 := by
    rintro rfl
    have := hleaf 5 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  have h41 : q ≠ 41 := by
    rintro rfl
    have := hleaf 7 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  by_contra h
  rw [not_or, not_or, not_or, not_or, not_le] at h
  obtain ⟨h5, h11, h17, h23, hlt⟩ := h
  have h' : q = 8 ∨ q = 14 ∨ q = 20 ∨ q = 26 ∨ q = 32 ∨ q = 35 ∨ q = 38 ∨ q = 44 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hq

lemma prod_le_of_subset {s t : Finset ℕ} {f : ℕ → ℚ} (h : s ⊆ t) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  have hone : (1 : ℚ) ≤ ∏ i ∈ t \ s, f i := by
    refine Finset.prod_induction f (fun x => (1 : ℚ) ≤ x) ?_ (le_refl 1) ?_
    · intro a b ha hb
      exact one_le_mul_of_one_le_of_one_le ha hb
    · intro i hi
      exact h1 i (Finset.mem_sdiff.mp hi).1
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_right hone (Finset.prod_nonneg h0)

lemma fprod3 (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization 3 = ∑ x ∈ s, (f x).factorization 3 := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

lemma sum_v3_le {e m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    (2 ^ m + 1).factorization 3 + ∑ p ∈ P, (p + 1).factorization 3 ≤ e := by
  have hcon := congrArg (fun x => x.factorization 3) E
  have hl1 : 2 ^ m + 1 ≠ 0 := by positivity
  have hl2 : (1 + 3 ^ e : ℕ) ≠ 0 := by positivity
  have hl3 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hr1 : (2 ^ (m + 1) : ℕ) ≠ 0 := by positivity
  have hr2 : (3 ^ e : ℕ) ≠ 0 := by positivity
  have hr3 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hl1 hl2) hl3, Nat.factorization_mul hl1 hl2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    fprod3 P (fun p => p + 1) (fun p _ => by omega)] at hcon
  rw [Nat.factorization_mul (mul_ne_zero hr1 hr2) hr3, Nat.factorization_mul hr1 hr2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    fprod3 P (fun p => p) (fun p hp => (hP p hp).1.ne_zero)] at hcon
  have hz_2pow : ((2 ^ (m + 1) : ℕ)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.prime_three.dvd_of_dvd_pow hd
    norm_num at this
  have hz_3e : ((3 ^ e : ℕ)).factorization 3 = e := by
    rw [Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have hz_prodP : ∑ p ∈ P, p.factorization 3 = 0 := Finset.sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd) ▸ hp)
  rw [hz_2pow, hz_3e, hz_prodP] at hcon
  omega

lemma core7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (hbad : 7 ∉ P ∨ 5 ∉ P) : False := by
  classical
  obtain ⟨S1, _, S3, _, -, -, S7, S8⟩ := facts hP (hK3 7) E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' =>
    h (Finset.mem_singleton.mp h')
  have h547P : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have h137P : 137 ∈ P :=
    S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P : 23 ∈ P :=
    S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hbud : ∑ q ∈ P \ {23, 137}, (q + 1).factorization 3 ≤ 5 := by
    have hsub : ({23, 137} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h23P
      · exact h137P
    have hsum := Finset.sum_sdiff hsub (f := fun q => (q + 1).factorization 3)
    have h := sum_v3_le hP h3P E
    rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at hsum
    have hf23 : 1 ≤ ((23 + 1 : ℕ)).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
    have hf137 : 1 ≤ ((137 + 1 : ℕ)).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
    omega
  obtain ⟨b7, hb7P, hb7N⟩ : ∃ b : ℚ, (7 ∈ P → b = 8 / 7 * (14 / 13 * (104 / 102))) ∧
      (7 ∉ P → b = 1) := by
    by_cases h : 7 ∈ P
    · exact ⟨8 / 7 * (14 / 13 * (104 / 102)), fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨1, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨c5, hc5P, hc5N⟩ : ∃ c : ℚ, (5 ∈ P → c = 4 / 3) ∧ (5 ∉ P → c = 2089 / 2000) := by
    by_cases h : 5 ∈ P
    · exact ⟨4 / 3, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨2089 / 2000, fun h' => absurd h' h, fun _ => rfl⟩
  have hb7 : 1 ≤ b7 ∧ b7 ≤ 8 / 7 * (14 / 13 * (104 / 102)) := by
    by_cases h : 7 ∈ P
    · rw [hb7P h]; norm_num
    · rw [hb7N h]; norm_num
  have hc5 : 2089 / 2000 ≤ c5 ∧ c5 ≤ 4 / 3 := by
    by_cases h : 5 ∈ P
    · rw [hc5P h]; norm_num
    · rw [hc5N h]; norm_num
  have hbc : b7 * c5 ≤ 4 / 3 := by
    rcases hbad with h | h
    · rw [hb7N h]; linarith [hc5.2]
    · rw [hc5N h]
      have := hb7.2
      have e : (8 : ℚ) / 7 * (14 / 13 * (104 / 102)) * (2089 / 2000) ≤ 4 / 3 := by norm_num
      nlinarith
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 5 then 4 / 3 else if p = 7 then b7
    else if p = 13 then 14 / 13 * (104 / 102)
    else if p = 11 then 8 / 7
    else if p = 17 then 18 / 17 * (68 / 66)
    else if p = 23 then 24 / 23 * (138 / 137 * (548 / 547))
    else if p = 137 then 138 / 137 * (548 / 547)
    else if p = 547 then 548 / 547
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ3 : β 3 = 1 := by simp [β]
  have hβ5 : β 5 = 4 / 3 := by simp [β]
  have hβ7 : β 7 = b7 := by simp [β]
  have hβ13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
  have hβ11 : β 11 = 8 / 7 := by simp [β]
  have hβ17 : β 17 = 18 / 17 * (68 / 66) := by simp [β]
  have hβ23 : β 23 = 24 / 23 * (138 / 137 * (548 / 547)) := by simp [β]
  have hβ137 : β 137 = 138 / 137 * (548 / 547) := by simp [β]
  have hβ547 : β 547 = 548 / 547 := by simp [β]
  have hβB : ∀ p : ℕ, p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 13 → p ≠ 11 → p ≠ 17 → p ≠ 23 → p ≠ 137 → p ≠ 547 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h5 h7 h13 h11 h17 h23 h137 h547 => by
      simp [β, h3, h5, h7, h13, h11, h17, h23, h137, h547]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h3 : p = 3
    · exact absurd (h3 ▸ hp) h3P
    by_cases h5 : p = 5
    · subst h5; rw [hβ5]; norm_num
    by_cases h7 : p = 7
    · subst h7; rw [hβ7, hb7P hp]; norm_num
    by_cases h13 : p = 13
    · subst h13; rw [hβ13]; norm_num
    by_cases h11 : p = 11
    · subst h11; rw [hβ11]; norm_num
    by_cases h17 : p = 17
    · subst h17; rw [hβ17]; norm_num
    by_cases h23 : p = 23
    · subst h23; rw [hβ23]; norm_num
    by_cases h137 : p = 137
    · subst h137; rw [hβ137]; norm_num
    by_cases h547 : p = 547
    · subst h547; rw [hβ547]; norm_num
    · rw [hβB p h3 h5 h7 h13 h11 h17 h23 h137 h547]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {3}) hP (hK3 7) (by positivity) E β hB
    (fun p hp c hc hcd _ hne => by
      have hpp := (hP p hp).1
      have hup := (hB p hp).2
      by_cases h3 : c = 3
      · exact absurd (h3 ▸ hc) h3P
      by_cases h5 : c = 5
      · subst h5
        have hge := ge_of_dvd5 hpp hcd
        have h19 : β p ≤ 10 / 9 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ5]
        have e : (1 + 1 / ((5 : ℕ) : ℚ)) = 6 / 5 := by norm_num
        rw [e]; linarith
      by_cases h7 : c = 7
      · subst h7
        rw [hβ7, hb7P hc]
        have e : (1 + 1 / ((7 : ℕ) : ℚ)) = 8 / 7 := by norm_num
        rw [e]
        by_cases hp13 : p = 13
        · subst hp13
          rw [hβ13]
        · have hge := ge_of_dvd7 hpp hcd hp13
          have h41 : β p ≤ 21 / 20 :=
            hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
          have e2 : (8 : ℚ) / 7 * (21 / 20) ≤ 8 / 7 * (14 / 13 * (104 / 102)) := by norm_num
          linarith
      by_cases h13 : c = 13
      · subst h13
        have hge := ge_of_dvd13 hpp hcd
        have h103 : β p ≤ 104 / 102 :=
          hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ13]
        have e : (1 + 1 / ((13 : ℕ) : ℚ)) = 14 / 13 := by norm_num
        rw [e]; linarith
      by_cases h11 : c = 11
      · subst h11
        have hge := ge_of_dvd11 hpp hcd
        have h43 : β p ≤ 44 / 42 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ11]
        have e : (1 + 1 / ((11 : ℕ) : ℚ)) = 12 / 11 := by norm_num
        rw [e]; linarith
      by_cases h17 : c = 17
      · subst h17
        have hge := ge_of_dvd17 hpp hcd
        have h67 : β p ≤ 68 / 66 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ17]
        have e : (1 + 1 / ((17 : ℕ) : ℚ)) = 18 / 17 := by norm_num
        rw [e]; linarith
      by_cases h23 : c = 23
      · subst h23
        have hp137 : p = 137 := S3 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 137
          h137P hcd (by norm_num)
        subst hp137
        rw [hβ23, hβ137]; norm_num
      by_cases h137 : c = 137
      · subst h137
        have hp547 : p = 547 := S3 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 547
          h547P hcd (by norm_num)
        subst hp547
        rw [hβ137, hβ547]; norm_num
      by_cases h547 : c = 547
      · subst h547
        exact absurd hcd
          (S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num) p hp)
      · exact absurd (hβB c h3 h5 h7 h13 h11 h17 h23 h137 h547) hne)
  have hβpos : ∀ q ∈ P, 0 < β q := fun q hq =>
    lt_of_lt_of_le (by positivity) (hB q hq).1
  have hβ31' : β 31 = 32 / 30 := by
    rw [hβB 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hβ127 : β 127 = 128 / 126 := by
    rw [hβB 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_of_mem_filter q hq))).1)
      (fun q hq => ?_) (fun q hq => ?_) ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
      refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
      have hc3 : c = 3 := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
      rw [hc3] at hcd
      exact hq3 hcd
    · have hqP := hLP (Finset.mem_of_mem_filter q hq)
      exact ⟨hβpos q hqP, (hB q hqP).2⟩
    · exact hβ3.ge
    · rw [hβ7]; exact hb7.1
    · rw [hβ31']; norm_num
    · rw [hβ127]; norm_num
  rw [hβ3, hβ7, hβ31', hβ127] at hM
  have hA : ∏ q ∈ (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∈ ({23} : Finset ℕ)),
      β q ≤ 24 / 23 * (138 / 137 * (548 / 547)) := by
    have hsub : (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∈ ({23} : Finset ℕ)) ⊆
        ({23} : Finset ℕ) := fun q hq => (Finset.mem_filter.mp hq).2
    have h1 : ∀ i ∈ ({23} : Finset ℕ), 1 ≤ β i := by
      intro i hi
      rw [Finset.mem_singleton.mp hi, hβ23]
      norm_num
    refine (prod_le_of_subset hsub (fun q hq => (hβpos q (hLP (Finset.mem_of_mem_filter q
      (Finset.mem_of_mem_filter q hq)))).le) h1).trans ?_
    rw [Finset.prod_singleton, hβ23]
  set L' := (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => ¬ q ∈ ({23} : Finset ℕ))
    with hL'
  have hL'mem' : ∀ q ∈ L', q ∈ L ∧ 3 ∣ q + 1 ∧ q ≠ 23 := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq1
    exact ⟨hqL, hq3, fun h => hq2 (Finset.mem_singleton.mpr h)⟩
  have hL'mem : ∀ q ∈ L', q ∈ L ∧ 3 ∣ q + 1 := fun q hq =>
    ⟨(hL'mem' q hq).1, (hL'mem' q hq).2.1⟩
  have hL'sub : L' ⊆ P \ {23, 137} := by
    intro q hq
    obtain ⟨hqL, _, h23⟩ := hL'mem' q hq
    refine Finset.mem_sdiff.mpr ⟨hLP hqL, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨h23, ?_⟩
    rintro rfl
    have := hLleaf 137 hqL 23 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  have hL'sum : ∑ q ∈ L', (q + 1).factorization 3 ≤ 5 :=
    (Finset.sum_le_sum_of_subset hL'sub).trans hbud
  have hval : ∀ q ∈ L', 1 ≤ (q + 1).factorization 3 := fun q hq =>
    Nat.prime_three.factorization_pos_of_dvd (by omega) (hL'mem q hq).2
  have hw : ∀ q ∈ L', q ≠ 5 → q ≠ 11 →
      0 ≤ β q ∧ β q ≤ (2089 / 2000 : ℚ) ^ (q + 1).factorization 3 := by
    intro q hq h5 h11
    obtain ⟨hqL, hq3, h23⟩ := hL'mem' q hq
    have hqP := hLP hqL
    refine ⟨(hβpos q hqP).le, ?_⟩
    rcases pay_cases (hP q hqP).1 (hP q hqP).2 hq3 (hLleaf q hqL) with h | h | h | h | hge
    · exact absurd h h5
    · exact absurd h h11
    · subst h
      have hf17 : 2 ≤ ((17 + 1 : ℕ)).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      rw [hβ17]
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hf17)
      norm_num
    · exact absurd h h23
    · refine ((hB q hqP).2.trans ((B_anti (by norm_num) hge).trans ?_)).trans
        (pow_le_pow_right₀ (by norm_num) (hval q hq))
      norm_num
  have key3 : ∀ S : Finset ℕ, S ⊆ L' → 5 ∉ S → 11 ∉ S →
      ∏ q ∈ S, β q ≤ (2089 / 2000 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) := by
    intro S hS h5 h11
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod
      (fun q hq => (hw q (hS hq) (fun h => h5 (h ▸ hq)) (fun h => h11 (h ▸ hq))).1)
      (fun q hq => (hw q (hS hq) (fun h => h5 (h ▸ hq)) (fun h => h11 (h ▸ hq))).2)
  have hBp : ∏ q ∈ L', β q ≤ c5 * (8 / 7) * (2089 / 2000) ^ 3 := by
    have hc5a := hc5.1
    by_cases h5 : 5 ∈ L'
    · have h5P : 5 ∈ P := hLP (hL'mem 5 h5).1
      have e5 := Finset.mul_prod_erase L' β h5
      have hs5 := Finset.add_sum_erase L' (fun q => (q + 1).factorization 3) h5
      have hv5 := hval 5 h5
      rw [← e5, hβ5, hc5P h5P]
      by_cases h11 : 11 ∈ L'.erase 5
      · have e11 := Finset.mul_prod_erase (L'.erase 5) β h11
        have hs11 := Finset.add_sum_erase (L'.erase 5) (fun q => (q + 1).factorization 3) h11
        have hv11 := hval 11 (Finset.mem_of_mem_erase h11)
        have hS := key3 ((L'.erase 5).erase 11)
          (fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl)
          (fun h => (Finset.mem_erase.mp h).1 rfl)
        have hpow : (2089 / 2000 : ℚ) ^
            (∑ q ∈ (L'.erase 5).erase 11, (q + 1).factorization 3) ≤ (2089 / 2000 : ℚ) ^ 3 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [← e11, hβ11]
        have := hS.trans hpow
        nlinarith
      · have hS := key3 (L'.erase 5) (fun x hx => Finset.mem_of_mem_erase hx)
          (fun h => (Finset.mem_erase.mp h).1 rfl) h11
        have hpow : (2089 / 2000 : ℚ) ^ (∑ q ∈ L'.erase 5, (q + 1).factorization 3) ≤
            (2089 / 2000 : ℚ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (2089 / 2000 : ℚ) ^ 4 ≤ 8 / 7 * (2089 / 2000) ^ 3 := by norm_num
        have := (hS.trans hpow).trans e3
        nlinarith
    · by_cases h11 : 11 ∈ L'
      · have e11 := Finset.mul_prod_erase L' β h11
        have hs11 := Finset.add_sum_erase L' (fun q => (q + 1).factorization 3) h11
        have hv11 := hval 11 h11
        have hS := key3 (L'.erase 11) (fun x hx => Finset.mem_of_mem_erase hx)
          (fun h => h5 (Finset.mem_of_mem_erase h)) (fun h => (Finset.mem_erase.mp h).1 rfl)
        have hpow : (2089 / 2000 : ℚ) ^ (∑ q ∈ L'.erase 11, (q + 1).factorization 3) ≤
            (2089 / 2000 : ℚ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (2089 / 2000 : ℚ) ^ 4 = 2089 / 2000 * (2089 / 2000) ^ 3 := by norm_num
        rw [← e11, hβ11]
        have h1 := hS.trans hpow
        rw [e3] at h1
        have h2 : (2089 / 2000 : ℚ) * (2089 / 2000) ^ 3 ≤ c5 * (2089 / 2000) ^ 3 :=
          mul_le_mul_of_nonneg_right hc5a (by norm_num)
        nlinarith
      · have hS := key3 L' (fun x hx => hx) h5 h11
        have hpow : (2089 / 2000 : ℚ) ^ (∑ q ∈ L', (q + 1).factorization 3) ≤
            (2089 / 2000 : ℚ) ^ 5 := pow_le_pow_right₀ (by norm_num) hL'sum
        have e4 : (2089 / 2000 : ℚ) ^ 5 ≤ 2089 / 2000 * (8 / 7) * (2089 / 2000) ^ 3 := by norm_num
        have h2 : (2089 / 2000 : ℚ) * (8 / 7) * (2089 / 2000) ^ 3 ≤
            c5 * (8 / 7) * (2089 / 2000) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc5a (by norm_num)) (by norm_num)
        linarith
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β
  have hB0 : 0 ≤ ∏ q ∈ L', β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP (hL'mem q hq).1)).le
  have hM0 : 0 ≤ ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP (Finset.mem_of_mem_filter q hq))).le
  have hc50 : (0 : ℚ) ≤ c5 := by linarith [hc5.1]
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => 3 ∣ q + 1))
    (fun q => q ∈ ({23} : Finset ℕ)) β
  have hT : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
      24 / 23 * (138 / 137 * (548 / 547)) * (c5 * (8 / 7) * (2089 / 2000) ^ 3) := by
    rw [← hsplit2]
    exact mul_le_mul hA hBp hB0 (by norm_num)
  have hLb : ∏ q ∈ L, β q ≤
      24 / 23 * (138 / 137 * (548 / 547)) * (c5 * (8 / 7) * (2089 / 2000) ^ 3) *
        (1 * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul hT hM hM0
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc50 (by norm_num)) (by norm_num)))
  have hLb2 : ∏ q ∈ L, β q ≤
      24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3) := by
    refine hLb.trans ?_
    have e : (24 / 23 * (138 / 137 * (548 / 547)) * (c5 * (8 / 7) * (2089 / 2000) ^ 3) : ℚ) *
        (1 * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) =
        24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (b7 * c5) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hbc (by norm_num)
  have hL0 : 0 ≤ ∏ q ∈ L, β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP hq)).le
  have he : (1 : ℚ) + 1 / 2 ^ m ≤ 1 + 1 / 2 ^ 20 := by
    have : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    linarith
  have hk : (((1 + 3 ^ 7 : ℕ) : ℚ)) / ((3 ^ 7 : ℕ) : ℚ) = 2188 / 2187 := by norm_num
  rw [hk] at hmain
  have hfin : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ q ∈ L, β q ≤
      (1 + 1 / 2 ^ 20) * (2188 / 2187) *
        (24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) hLb2 hL0 (by norm_num)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (2188 / 2187) *
        (24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3)) < 2 := by
    norm_num
  linarith

lemma budget3_seven {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := by
  intro h
  have h1 : 3 ^ 8 ∣ (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) :=
    (h.mul_left (1 + 3 ^ 7)).mul_left (2 ^ a + 1) |>.trans ⟨1, by ring⟩
  rw [E, show (3 : ℕ) ^ 8 = 3 ^ 7 * 3 by decide] at h1
  have e1 : 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p = 3 ^ 7 * (2 ^ (a + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h1
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by decide) h1)

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 4 = 2 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 23, 137, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 5 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) → False

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 8 = 4 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 17, 23, 137, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 17 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    13 ∉ P → False

def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    262 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1) →
    ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro hc1 hc2 hc3No13 hc3Yes13
  refine ⟨0, ?_⟩
  intro n perfect onlyThree exponentThree hm heven hmod16 _ _ h5dvd
  have hn0 : n ≠ 0 := perfect.2.ne'
  have h3dvd : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnr : ¬ 2 ≤ n.factorization r := fun hh =>
      hr3 ((onlyThree r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, balance⟩ := kernel_balance_one perfect h3mem (by decide) simple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have eqn : (2 ^ a + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    rw [exponentThree, Nat.factorization_def n Nat.prime_two] at balance
    exact balance
  have h3P : 3 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton.mpr rfl)
  have h5P : 5 ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, ?_⟩, by decide⟩
    exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5dvd, hn0⟩
  have ha262 : 262 ≤ a := hm
  have h7P : 7 ∈ P := by
    by_contra hn7
    exact core7 hP h3P eqn (by omega) (Or.inl hn7)
  obtain ⟨next, seed, uniqueSource, consumedSeed, _, squarefreeNext, fixedSeed, consumedFixed⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) eqn
  have d547 : 547 ∣ 1 + 3 ^ 7 := by decide
  have p547 : 547 ∈ P := fixedSeed 547 (by norm_num) (by decide) (by decide) d547
  have p137 : 137 ∈ P := next 137 (by norm_num) (by decide) (by decide) 547 p547 (by decide)
  have p23 : 23 ∈ P := next 23 (by decide) (by decide) (by decide) 137 p137 (by decide)
  have n547 : ∀ p ∈ P, ¬ 547 ∣ p + 1 :=
    fun p hp => consumedFixed 547 (by norm_num) (by decide) (by decide) d547 p hp
  have primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    fun p hp => ⟨(hP p hp).1, (hP p hp).2, fun e => h3P (e ▸ hp)⟩
  have hbud : ¬ 3 ^ 8 ∣ (∏ p ∈ P, (p + 1)) := budget3_seven hP h3P eqn
  have normEqn : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) := eqn
  have hclasses : a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 := by
    change padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 8 = 4 ∨ padicValNat 2 n % 16 = 8
    omega
  rcases hclasses with hmod4 | hmod8 | hmod8_16
  · have d5 : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one hmod4
    have forced1 : ({5, 7, 23, 137, 547} : Finset ℕ) ⊆ P := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    have cons1 : ∀ p ∈ P, ¬ 5 ∣ p + 1 ∧ ¬ 547 ∣ p + 1 :=
      fun p hp => ⟨consumedSeed 5 (by decide) (by decide) (by decide) d5 p hp, n547 p hp⟩
    exact False.elim (hc1 a P ha262 hmod4 primes forced1 cons1 hbud normEqn)
  · have lift17 : 17 ∣ 2 ^ a + 1 := by
      have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 4) (e := a) hmod8
      have div17 : 17 ∣ 1 + 2 ^ 4 := by decide
      simpa only [Nat.add_comm 1] using div17.trans lift
    have p17 : 17 ∈ P := seed 17 (by decide) (by decide) (by decide) lift17
    have forced2 : ({5, 7, 17, 23, 137, 547} : Finset ℕ) ⊆ P := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have cons2 : ∀ p ∈ P, ¬ 17 ∣ p + 1 ∧ ¬ 547 ∣ p + 1 :=
      fun p hp => ⟨consumedSeed 17 (by decide) (by decide) (by decide) lift17 p hp, n547 p hp⟩
    exact False.elim (hc2 a P ha262 hmod8 primes forced2 cons2 hbud normEqn)
  · have lift257 : 257 ∣ 2 ^ a + 1 := by
      have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) (e := a) hmod8_16
      have div257 : 257 ∣ 1 + 2 ^ 8 := by decide
      simpa only [Nat.add_comm 1] using div257.trans lift
    have p257 : 257 ∈ P := seed 257 (by norm_num) (by decide) (by decide) lift257
    have p43 : 43 ∈ P := next 43 (by decide) (by decide) (by decide) 257 p257 (by decide)
    have p11 : 11 ∈ P := next 11 (by decide) (by decide) (by decide) 43 p43 (by decide)
    have cons3 : ∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1 :=
      fun p hp => ⟨consumedSeed 257 (by norm_num) (by decide) (by decide) lift257 p hp, n547 p hp⟩
    have mod48 : a % 48 ≠ 24 := by
      intro r
      have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 24) (e := a) r
      have p97 := seed 97 (by decide) (by decide) (by decide)
        (by simpa only [Nat.add_comm 1] using (show 97 ∣ 1 + 2 ^ 24 from by decide).trans lift)
      exact squarefreeNext 7 (by decide) (by decide) (by decide) 97 p97 (by decide)
    have mod112 : a % 112 ≠ 56 := by
      intro r
      have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 56) (e := a) r
      have p5153 := seed 5153 (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.add_comm 1] using (show 5153 ∣ 1 + 2 ^ 56 from by decide).trans lift)
      have p859 := next 859 (by norm_num) (by decide) (by decide) 5153 p5153 (by decide)
      exact (by decide : (257 : ℕ) ≠ 859)
        (uniqueSource 43 (by decide) (by decide) (by decide) 257 p257 859 p859 (by decide) (by decide))
    by_cases h13 : 13 ∈ P
    · have forced4 : ({5, 7, 11, 13, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have u7 : ∀ q ∈ P, q ≠ 13 → ¬ 7 ∣ q + 1 := fun q hq hne hd =>
        hne (uniqueSource 7 (by decide) (by decide) (by decide) q hq 13 h13 hd (by decide))
      exact False.elim (hc3Yes13 a P ha262 hmod8_16 mod48 mod112 primes forced4 cons3 u7 hbud normEqn)
    · have forced3 : ({5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact False.elim (hc3No13 a P ha262 hmod8_16 mod48 mod112 primes forced3 cons3 hbud normEqn h13)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

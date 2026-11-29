import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Separate the smaller repeated companions from the exceptional row.
In the exceptional branch, six new prime-shift certificates rule out exact
2-adic levels of the companion's exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1


private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

private lemma prime_49615828993 : Nat.Prime 49615828993 := by
  refine certify_prime 49615828993 19 [(2, 11), (3, 3), (17, 1), (47, 1), (1123, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change (19 : ZMod 49615828993) ^ 24807914496 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (19 : ZMod 49615828993) ^ 16538609664 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (19 : ZMod 49615828993) ^ 2918578176 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (19 : ZMod 49615828993) ^ 1055655936 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (19 : ZMod 49615828993) ^ 44181504 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (19 : ZMod 49615828993) ^ 49615828992 = 1
    reduce_mod_char

private lemma seed_9 : 49615828993 ∣ 1 + 926510094425921 ^ (2 ^ 9 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  reduce_mod_char

private lemma prime_130121729 : Nat.Prime 130121729 := by
  refine certify_prime 130121729 3 [(2, 15), (11, 1), (19, 2)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change (3 : ZMod 130121729) ^ 65060864 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (3 : ZMod 130121729) ^ 11829248 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (3 : ZMod 130121729) ^ 6848512 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (3 : ZMod 130121729) ^ 130121728 = 1
    reduce_mod_char

private lemma seed_14 : 130121729 ∣ 1 + 926510094425921 ^ (2 ^ 14 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  reduce_mod_char

private lemma prime_39853293569 : Nat.Prime 39853293569 := by
  refine certify_prime 39853293569 3 [(2, 16), (11, 1), (59, 1), (937, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change (3 : ZMod 39853293569) ^ 19926646784 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (3 : ZMod 39853293569) ^ 3623026688 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (3 : ZMod 39853293569) ^ 675479552 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (3 : ZMod 39853293569) ^ 42532864 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (3 : ZMod 39853293569) ^ 39853293568 = 1
    reduce_mod_char

private lemma seed_15 : 39853293569 ∣ 1 + 926510094425921 ^ (2 ^ 15 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  reduce_mod_char

private lemma prime_14155777 : Nat.Prime 14155777 := by
  refine certify_prime 14155777 7 [(2, 19), (3, 3)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨(by norm_num), by
        change (7 : ZMod 14155777) ^ 7077888 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (7 : ZMod 14155777) ^ 4718592 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (7 : ZMod 14155777) ^ 14155776 = 1
    reduce_mod_char

private lemma seed_16 : 14155777 ∣ 1 + 926510094425921 ^ (2 ^ 16 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  reduce_mod_char

private lemma prime_35033448449 : Nat.Prime 35033448449 := by
  refine certify_prime 35033448449 3 [(2, 19), (66821, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨(by norm_num), by
        change (3 : ZMod 35033448449) ^ 17516724224 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (3 : ZMod 35033448449) ^ 524288 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (3 : ZMod 35033448449) ^ 35033448448 = 1
    reduce_mod_char

private lemma seed_18 : 35033448449 ∣ 1 + 926510094425921 ^ (2 ^ 18 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  reduce_mod_char

private lemma prime_29293019137 : Nat.Prime 29293019137 := by
  refine certify_prime 29293019137 5 [(2, 25), (3, 2), (97, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change (5 : ZMod 29293019137) ^ 14646509568 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (5 : ZMod 29293019137) ^ 9764339712 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (5 : ZMod 29293019137) ^ 301989888 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (5 : ZMod 29293019137) ^ 29293019136 = 1
    reduce_mod_char

private lemma seed_22 : 29293019137 ∣ 1 + 926510094425921 ^ (2 ^ 22 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  reduce_mod_char



open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

-- The forced-shift argument follows the certificate protocol in the team notes.
-- uses note #242472
private lemma forced_shift {n b p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hb : b ∈ n.primeFactors) (hd : p ∣ 1 + b ^ n.factorization b)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpCap : p ≤ 374857981681)
    (next : q ∣ 1 + p) :
    p ∈ n.primeFactors ∧ q ∣ 1 + p ^ n.factorization p := by
  have d := hd.trans (dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hb)
  rw [prod_eq_two_mul hn] at d
  have hn2 : ¬ p ∣ 2 := by
    intro h
    have small := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  have hpn := (hp.dvd_mul.mp d).resolve_left hn2
  have positive := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have small : ¬ 2 ≤ n.factorization p := fun h =>
    sparse p hp hp5 hpCap ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  have one : n.factorization p = 1 := by omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩, by simpa [one] using next⟩

private lemma excluded_square {n q : ℕ}
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hp : q.Prime) (hp5 : 5 ≤ q) (hpCap : q ≤ 374857981681)
    (dvd : q ^ 2 ∣ 2 * n) : False := by
  have nottwo : ¬ q ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
    omega
  have cop := hp.coprime_iff_not_dvd.mpr nottwo
  exact sparse q hp hp5 hpCap ((cop.pow_left 2).dvd_of_dvd_mul_left dvd)

private lemma single_shift_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hp : q.Prime) (hp5 : 5 ≤ q) (hpCap : q ≤ 374857981681)
    (hm : p ∈ n.primeFactors) (hd : q ^ 2 ∣ 1 + p ^ n.factorization p) : False := by
  have d := hd.trans (dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hm)
  rw [prod_eq_two_mul hn] at d
  exact excluded_square sparse hp hp5 hpCap d

private lemma distinct_shifts_square {n a b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n)
    (hp : q.Prime) (hp5 : 5 ≤ q) (hpCap : q ≤ 374857981681)
    (hab : a ≠ b) (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (da : q ∣ 1 + a ^ n.factorization a) (db : q ∣ 1 + b ^ n.factorization b) : False := by
  have sub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by simp [insert_subset_iff, ha, hb]
  have d := prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [prod_pair hab, prod_eq_two_mul hn] at d
  exact excluded_square sparse hp hp5 hpCap (by
    simpa [pow_two] using (mul_dvd_mul da db).trans d)

private lemma exceptional_levels {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : 926510094425921 ∈ n.primeFactors)
    (sparse : ∀ t, t.Prime → 5 ≤ t → t ≤ 374857981681 → ¬ t ^ 2 ∣ n) :
    ∀ k ∈ ({9, 14, 15, 16, 18, 22} : Finset ℕ),
      n.factorization 926510094425921 % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro k hk h
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · have d := seed_9.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0, d0⟩ := forced_shift hn sparse pm d prime_49615828993
      (by decide) (by decide) (by decide : (645149 : ℕ) ∣ 1 + 49615828993)
    obtain ⟨m1, d1⟩ := forced_shift hn sparse m0 d0 (by norm_num : Nat.Prime 645149)
      (by decide) (by decide) (by decide : (5 ^ 2 : ℕ) ∣ 1 + 645149)
    exact single_shift_square hn sparse (by decide : Nat.Prime 5)
      (by decide) (by decide) m1 d1
  · have d := seed_14.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0, d0⟩ := forced_shift hn sparse pm d prime_130121729
      (by decide) (by decide) (by decide : (1445797 : ℕ) ∣ 1 + 130121729)
    obtain ⟨m1, d1⟩ := forced_shift hn sparse m0 d0 (by norm_num : Nat.Prime 1445797)
      (by decide) (by decide) (by decide : (722899 : ℕ) ∣ 1 + 1445797)
    obtain ⟨m2, d2⟩ := forced_shift hn sparse m1 d1 (by norm_num : Nat.Prime 722899)
      (by decide) (by decide) (by decide : (5 ^ 2 : ℕ) ∣ 1 + 722899)
    exact single_shift_square hn sparse (by decide : Nat.Prime 5)
      (by decide) (by decide) m2 d2
  · have d := seed_15.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m, left⟩ := forced_shift hn sparse pm d prime_39853293569 (by decide) (by decide)
      (by decide : (5 : ℕ) ∣ 1 + 39853293569)
    have child := (forced_shift hn sparse pm d prime_39853293569 (by decide) (by decide)
      (by decide : (15959 : ℕ) ∣ 1 + 39853293569)).2
    obtain ⟨mc, right⟩ := forced_shift hn sparse m child (by norm_num) (by decide) (by decide)
      (by decide : (5 : ℕ) ∣ 1 + 15959)
    exact distinct_shifts_square hn sparse (by decide) (by decide) (by decide)
      (by decide) m mc left right
  · have d := seed_16.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0, d0⟩ := forced_shift hn sparse pm d prime_14155777
      (by decide) (by decide) (by decide : (13 ^ 2 : ℕ) ∣ 1 + 14155777)
    exact single_shift_square hn sparse (by decide : Nat.Prime 13)
      (by decide) (by decide) m0 d0
  · have d := seed_18.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0, d0⟩ := forced_shift hn sparse pm d prime_35033448449
      (by decide) (by decide) (by decide : (5 ^ 2 : ℕ) ∣ 1 + 35033448449)
    exact single_shift_square hn sparse (by decide : Nat.Prime 5)
      (by decide) (by decide) m0 d0
  · have d := seed_22.trans (one_add_pow_dvd_of_odd_mul h)
    obtain ⟨m0, d0⟩ := forced_shift hn sparse pm d prime_29293019137
      (by decide) (by decide) (by decide : (1077821 : ℕ) ∣ 1 + 29293019137)
    obtain ⟨m1, d1⟩ := forced_shift hn sparse m0 d0 (by norm_num : Nat.Prime 1077821)
      (by decide) (by decide) (by decide : (59879 : ℕ) ∣ 1 + 1077821)
    obtain ⟨m2, d2⟩ := forced_shift hn sparse m1 d1 (by norm_num : Nat.Prime 59879)
      (by decide) (by decide) (by decide : (499 : ℕ) ∣ 1 + 59879)
    obtain ⟨m3, d3⟩ := forced_shift hn sparse m2 d2 (by norm_num : Nat.Prime 499)
      (by decide) (by decide) (by decide : (5 ^ 2 : ℕ) ∣ 1 + 499)
    exact single_shift_square hn sparse (by decide : Nat.Prime 5)
      (by decide) (by decide) m3 d3

-- The row/witness certificate follows the table split in the team notes.
-- uses note #242473
private lemma companion_case {n : ℕ} {S : Finset ℕ}
    (active : ¬ ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d)
    (cover : ∀ row ∈ ([(6, [73, 37, 19, 5]), (8, [193, 97, 7]), (9, [37, 19]), (10, [5]),
      (12, [41, 6481, 7]), (14, [29, 5]), (15, [61, 31]), (16, [21523361, 61, 31]),
      (17, [103, 13, 307, 7]), (20, [41, 42521761, 21260881, 10630441, 139, 7]),
      (21, [7]), (22, [5501, 570461, 3067, 13, 7]),
      (23, [23535794707, 79, 74480363, 98519, 5]), (25, [151, 19, 22996651, 29, 5]),
      (26, [4795973261, 266442959, 5]), (28, [41, 430697, 3121, 7]),
      (29, [5385997, 2692999, 5]), (31, [6883, 1721, 41, 7]),
      (32, [926510094425921, 6883, 1721, 41, 7]), (33, [661, 331, 83, 7]),
      (34, [956353, 68311, 8539, 5]), (35, [547, 137, 374857981681, 2851, 23]),
      (37, [18427, 271, 17]), (38, [5301533, 126227, 157, 79, 5]), (39, [157, 79])] : List (ℕ × List ℕ)),
      n.factorization 3 % (2 * row.1) = row.1 → ∃ q ∈ row.2, q ∈ S) :
    (∃ q ∈ S, 5 ≤ q ∧ q ≤ 374857981681) ∨
      (n.factorization 3 % 64 = 32 ∧ 926510094425921 ∈ S) := by
  classical
  let keys : Finset ℕ := {6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39}
  let table : List (ℕ × List ℕ) := [(6, [73, 37, 19, 5]), (8, [193, 97, 7]), (9, [37, 19]), (10, [5]),
      (12, [41, 6481, 7]), (14, [29, 5]), (15, [61, 31]), (16, [21523361, 61, 31]),
      (17, [103, 13, 307, 7]), (20, [41, 42521761, 21260881, 10630441, 139, 7]),
      (21, [7]), (22, [5501, 570461, 3067, 13, 7]),
      (23, [23535794707, 79, 74480363, 98519, 5]), (25, [151, 19, 22996651, 29, 5]),
      (26, [4795973261, 266442959, 5]), (28, [41, 430697, 3121, 7]),
      (29, [5385997, 2692999, 5]), (31, [6883, 1721, 41, 7]),
      (32, [926510094425921, 6883, 1721, 41, 7]), (33, [661, 331, 83, 7]),
      (34, [956353, 68311, 8539, 5]), (35, [547, 137, 374857981681, 2851, 23]),
      (37, [18427, 271, 17]), (38, [5301533, 126227, 157, 79, 5]), (39, [157, 79])]
  change (¬ ∀ d ∈ keys, n.factorization 3 % (2 * d) ≠ d) at active
  change (∀ row ∈ table,
    n.factorization 3 % (2 * row.1) = row.1 → ∃ q ∈ row.2, q ∈ S) at cover
  push Not at active
  obtain ⟨d, hd, hres⟩ := active
  have rows : ∀ d ∈ keys, ∃ row ∈ table, row.1 = d := by decide
  obtain ⟨row, hm, rfl⟩ := rows d hd
  obtain ⟨q, hq, hqS⟩ := cover row hm hres
  have cert : ∀ row ∈ table, ∀ q ∈ row.2,
      5 ≤ q ∧ (q ≤ 374857981681 ∨ row.1 = 32 ∧ q = 926510094425921) := by decide
  obtain ⟨hl, tiny | ⟨hr, rfl⟩⟩ := cert row hm q hq
  · exact Or.inl ⟨q, hqS, hl, tiny⟩
  · rw [hr] at hres
    exact Or.inr ⟨hres, hqS⟩

/-- The cases with a repeated companion from the smaller interval. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    ¬ (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ dL ∈ ([(6, [73, 37, 19, 5]), (8, [193, 97, 7]), (9, [37, 19]), (10, [5]),
      (12, [41, 6481, 7]), (14, [29, 5]), (15, [61, 31]), (16, [21523361, 61, 31]),
      (17, [103, 13, 307, 7]), (20, [41, 42521761, 21260881, 10630441, 139, 7]),
      (21, [7]), (22, [5501, 570461, 3067, 13, 7]),
      (23, [23535794707, 79, 74480363, 98519, 5]), (25, [151, 19, 22996651, 29, 5]),
      (26, [4795973261, 266442959, 5]), (28, [41, 430697, 3121, 7]),
      (29, [5385997, 2692999, 5]), (31, [6883, 1721, 41, 7]),
      (32, [926510094425921, 6883, 1721, 41, 7]), (33, [661, 331, 83, 7]),
      (34, [956353, 68311, 8539, 5]), (35, [547, 137, 374857981681, 2851, 23]),
      (37, [18427, 271, 17]), (38, [5301533, 126227, 157, 79, 5]), (39, [157, 79])] : List (ℕ × List ℕ)),
      n.factorization 3 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∃ c ∈ S, 5 ≤ c ∧ c ≤ 374857981681) →
    padicValNat 2 n ≤ A

/-- The sole exceptional row, with the newly eliminated exponent levels removed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    ¬ (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ dL ∈ ([(6, [73, 37, 19, 5]), (8, [193, 97, 7]), (9, [37, 19]), (10, [5]),
      (12, [41, 6481, 7]), (14, [29, 5]), (15, [61, 31]), (16, [21523361, 61, 31]),
      (17, [103, 13, 307, 7]), (20, [41, 42521761, 21260881, 10630441, 139, 7]),
      (21, [7]), (22, [5501, 570461, 3067, 13, 7]),
      (23, [23535794707, 79, 74480363, 98519, 5]), (25, [151, 19, 22996651, 29, 5]),
      (26, [4795973261, 266442959, 5]), (28, [41, 430697, 3121, 7]),
      (29, [5385997, 2692999, 5]), (31, [6883, 1721, 41, 7]),
      (32, [926510094425921, 6883, 1721, 41, 7]), (33, [661, 331, 83, 7]),
      (34, [956353, 68311, 8539, 5]), (35, [547, 137, 374857981681, 2851, 23]),
      (37, [18427, 271, 17]), (38, [5301533, 126227, 157, 79, 5]), (39, [157, 79])] : List (ℕ × List ℕ)),
      n.factorization 3 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    926510094425921 ∈ S →
    n.factorization 3 % 64 = 32 →
    (∀ c ∈ S, 5 ≤ c → 374857981681 < c) →
    (∀ k ∈ ({9, 14, 15, 16, 18, 22} : Finset ℕ),
      n.factorization 926510094425921 % (2 * 2 ^ k) ≠ 2 ^ k) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS size thin three active table3 table5 table7 _wide
  by_cases small : ∃ c ∈ S, 5 ≤ c ∧ c ≤ 374857981681
  · exact (hA n hn S hS size thin three active table3 table5 table7 small).trans (le_max_left _ _)
  obtain ⟨row, companion⟩ := (companion_case active table3).resolve_left small
  have sparse : ∀ p, p.Prime → 5 ≤ p → p ≤ 374857981681 → ¬ p ^ 2 ∣ n := by
    intro p hp h5 hc hd
    exact small ⟨p, (hS p).mpr ⟨hp, by omega, hd⟩, h5, hc⟩
  have large : ∀ c ∈ S, 5 ≤ c → 374857981681 < c := by
    intro c hc h5
    by_contra! hle
    exact small ⟨c, hc, h5, hle⟩
  obtain ⟨hp, _, hd⟩ := (hS _).mp companion
  have dvd := (dvd_pow_self 926510094425921 (by decide : (2 : ℕ) ≠ 0)).trans hd
  have pm := Nat.mem_primeFactors.mpr ⟨hp, dvd, hn.2.ne'⟩
  exact (hB n hn S hS size thin three active table3 table5 table7 companion row large
    (exceptional_levels hn pm sparse)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1

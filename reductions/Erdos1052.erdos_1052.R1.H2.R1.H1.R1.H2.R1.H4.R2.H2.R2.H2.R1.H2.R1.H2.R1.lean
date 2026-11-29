import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1

/-! The finite successor-prime windows select a supplier of 13 from three primes.
Once that supplier is known, no other simple prime can supply 13, and the
known prime factors leave little room for the abundancy of any further prime.
The subset-product estimate below comes from the parent reduction, PR #64898. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem subset_abundancy_kill {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hS : S ⊆ P)
    (hab : 2 * ∏ q ∈ S, q ≤ ∏ q ∈ S, (q + 1)) : False := by
  rw [← Finset.prod_sdiff (f := fun q => q + 1) hS,
      ← Finset.prod_sdiff (f := fun q => q) hS] at E
  have hrem_pos : 0 < ∏ q ∈ P \ S, q :=
    Finset.prod_pos fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1.pos
  have hrem_le : ∏ q ∈ P \ S, q ≤ ∏ q ∈ P \ S, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have hS_pos : 0 < 2 * ∏ q ∈ S, q :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun q hq => (hP q (hS hq)).1.pos)
  have hprod_le : (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q ≤
      (∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1) := Nat.mul_le_mul hab hrem_le
  have hker_pos : 0 < 2 ^ a * 41 ^ e := by positivity
  have hker_lt : 2 ^ a * 41 ^ e < (2 ^ a + 1) * (1 + 41 ^ e) := by
    have h2pos : 0 < 2 ^ a := by positivity
    have h41pos : 0 < 41 ^ e := by positivity
    nlinarith
  have hpos_rhs : 0 < (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q := Nat.mul_pos hS_pos hrem_pos
  have hlt : (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) <
      ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) := by
    calc (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q)
        < ((2 ^ a + 1) * (1 + 41 ^ e)) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) :=
          Nat.mul_lt_mul_of_pos_right hker_lt hpos_rhs
      _ ≤ ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) :=
          Nat.mul_le_mul_left _ hprod_le
  have hEq : ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) =
      (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by
    calc ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1))
        = (2 ^ a + 1) * (1 + 41 ^ e) * ((∏ q ∈ P \ S, (q + 1)) * ∏ q ∈ S, (q + 1)) := by ring
      _ = 2 ^ (a + 1) * 41 ^ e * ((∏ q ∈ P \ S, q) * ∏ q ∈ S, q) := E
      _ = (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by rw [pow_succ]; ring
  omega

private theorem subset_abundancy_list_kill {a e : ℕ} {P : Finset ℕ} {L : List ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hnd : L.Nodup)
    (hLP : ∀ q ∈ L, q ∈ P)
    (hab : 2 * (L.map (fun q => q)).prod ≤ (L.map (fun q => q + 1)).prod) : False := by
  refine subset_abundancy_kill hP E (fun q hq => hLP q (List.mem_toFinset.mp hq)) ?_
  rw [List.prod_toFinset (fun q => q) hnd, List.prod_toFinset (fun q => q + 1) hnd]
  exact hab


private theorem exclude_further {a e B : ℕ} {P : Finset ℕ} {L : List ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (nd : L.Nodup) (members : ∀ q ∈ L, q ∈ P)
    (weight : ∀ q ≤ B, 2 * (q * (L.map (fun t => t)).prod) ≤
      (q + 1) * (L.map (fun t => t + 1)).prod) :
    ∀ q ∈ P, q ≤ B → q ∈ L := by
  intro q qp qb
  by_contra nq
  apply subset_abundancy_list_kill hP E (List.nodup_cons.mpr ⟨nq, nd⟩)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact qp
    · exact members _ hp
  · simpa only [List.map_cons, List.prod_cons] using weight q qb

/-- A finite successor-prime search at exponent multiples of 32. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → 64 ≤ padicValNat 2 n → n.factorization 41 % 32 = 0 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → ¬ 103 ∣ n →
    1663 ∣ n ∨ 2131 ∣ n ∨ (3301 ∣ n ∧ 3361 ∣ n)

/-- Uniform exponent bound when 1663 supplies 13. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 1663 ∣ n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → 13 ∣ q + 1 → q = 1663) →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5666 → q ≠ 2 → q ≠ 41 → q ∈ ([3, 5, 7, 13, 127, 163, 1303, 1663] : List ℕ)) →
    padicValNat 2 n ≤ A

/-- Uniform exponent bound when 2131 supplies 13. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 2131 ∣ n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → 13 ∣ q + 1 → q = 2131) →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 3241 → q ≠ 2 → q ≠ 41 → q ∈ ([3, 5, 7, 13, 127, 163, 1303, 2131] : List ℕ)) →
    padicValNat 2 n ≤ A

/-- Uniform exponent bound when 3301 supplies 13. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 3301 ∣ n → 3361 ∣ n →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → 13 ∣ q + 1 → q = 3301) →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5641 → q ≠ 2 → q ≠ 41 → q ∈ ([3, 5, 7, 13, 127, 163, 1303, 3301, 3361] : List ℕ)) →
    padicValNat 2 n ≤ A

private theorem mod_twelve {a : ℕ} (h4 : a % 4 = 2) (h3 : 3 ∣ a) :
    a % 12 = 6 := by
  have m4 : a % 12 % 4 = 2 := (Nat.mod_mod_of_dvd a (by decide : 4 ∣ 12)).trans h4
  have m3 : a % 12 % 3 = 0 := (Nat.mod_mod_of_dvd a (by decide : 3 ∣ 12)).trans (Nat.mod_eq_zero_of_dvd h3)
  have lt := Nat.mod_lt a (by decide : 0 < 12)
  generalize a % 12 = r at m3 m4 lt ⊢
  revert m3 m4
  interval_cases r <;> decide

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1.H2 := by
  rintro choose ⟨A, first⟩ ⟨B, second⟩ ⟨D, third⟩
  refine ⟨max A (max B D), ?_⟩
  intro n hn hs ha h20 h28 hm he h13 h127 h163 h1303 h103 _
  have split := choose n hn hs ha hm (Nat.mod_eq_zero_of_dvd ((by decide : 32 ∣ 1048576).trans he))
    h13 h127 h163 h1303 h103
  obtain ⟨h41n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 41), h41n, hn.2.ne'⟩) (by norm_num) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have mem {p : ℕ} (hp : p.Prime) (ht : p ≠ 2) (hz : p ≠ 41) (d : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht, Nat.mem_primeFactors.mpr ⟨hp, d, hn.2.ne'⟩⟩,
      by simpa using hz⟩
  obtain ⟨child, seed, unique, lock, _, _, _, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 41) (by norm_num : Nat.Prime 41)) E
  have m5 : 5 ∈ P := seed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have m3 : 3 ∈ P := child 3 (by norm_num) (by decide) (by decide) 5 m5 (by decide)
  have m13 := mem (by norm_num) (by decide) (by decide) h13
  have m7 : 7 ∈ P := child 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  have m127 := mem (by norm_num) (by decide) (by decide) h127
  have m163 := mem (by norm_num) (by decide) (by decide) h163
  have m1303 := mem (by norm_num) (by decide) (by decide) h1303
  have restrictions {s : ℕ} (sm : s ∈ P) (ds : 13 ∣ s + 1) :
      (¬ 3 ∣ padicValNat 2 n) ∧ (∀ q : ℕ, q.Prime → q ∣ n → 13 ∣ q + 1 → q = s) := by
    constructor
    · intro h3
      have h6 : padicValNat 2 n % (2 * 6) = 6 := mod_twelve ha h3
      have d := (by decide : 13 ∣ 1 + 2 ^ 6).trans (one_add_pow_dvd_of_odd_mul h6)
      exact lock 13 (by norm_num) (by decide) (by decide) (by simpa [add_comm] using d) s sm ds
    · intro q qp qn qd
      have ht : q ≠ 2 := by rintro rfl; exact (by decide : ¬ 13 ∣ 2 + 1) qd
      have hz : q ≠ 41 := by rintro rfl; exact (by decide : ¬ 13 ∣ 41 + 1) qd
      exact unique 13 (by norm_num) (by decide) (by decide) q (mem qp ht hz qn) s sm qd ds
  rcases split with d1663 | d2131 | ⟨d3301, d3361⟩
  · have m1663 := mem (by norm_num) (by decide) (by decide) d1663
    obtain ⟨residue, onlySupplier⟩ := restrictions m1663 (by decide)
    refine Nat.le_trans (m := A) ?_ (le_max_left _ _)
    apply first n hn hs ha h20 h28 hm he h13 h127 h163 h1303 d1663 residue onlySupplier
    intro q qp qn qb ht hz
    apply exclude_further hP E (L := [3, 5, 7, 13, 127, 163, 1303, 1663]) (B := 5666) (by decide) ?_ ?_ q (mem qp ht hz qn) qb
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      change 2 * (p * 61229489942985) ≤ (p + 1) * 122437370904576
      clear * - hp
      omega
  · have m2131 := mem (by norm_num) (by decide) (by decide) d2131
    obtain ⟨residue, onlySupplier⟩ := restrictions m2131 (by decide)
    refine Nat.le_trans (m := B) ?_ ((le_max_left _ _).trans (le_max_right _ _))
    apply second n hn hs ha h20 h28 hm he h13 h127 h163 h1303 d2131 residue onlySupplier
    intro q qp qn qb ht hz
    apply exclude_further hP E (L := [3, 5, 7, 13, 127, 163, 1303, 2131]) (B := 3241) (by decide) ?_ ?_ q (mem qp ht hz qn) qb
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      change 2 * (p * 78460639247445) ≤ (p + 1) * 156872881471488
      clear * - hp
      omega
  · have m3301 := mem (by norm_num) (by decide) (by decide) d3301
    have m3361 := mem (by norm_num) (by decide) (by decide) d3361
    obtain ⟨residue, onlySupplier⟩ := restrictions m3301 (by decide)
    refine Nat.le_trans (m := D) ?_ ((le_max_right _ _).trans (le_max_right _ _))
    apply third n hn hs ha h20 h28 hm he h13 h127 h163 h1303 d3301 d3361 residue onlySupplier
    intro q qp qn qb ht hz
    apply exclude_further hP E (L := [3, 5, 7, 13, 127, 163, 1303, 3301, 3361]) (B := 5641) (by decide) ?_ ?_ q (mem qp ht hz qn) qb
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      change 2 * (p * 408490940541387795) ≤ (p + 1) * 816837093822038016
      clear * - hp
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1

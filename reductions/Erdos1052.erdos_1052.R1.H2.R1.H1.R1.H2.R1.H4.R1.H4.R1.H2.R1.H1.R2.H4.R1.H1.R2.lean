import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1

/-! The 23 and 47 cases close by putting tighter weights on three short
supplier paths and separating the small 17-leaf 67. The same weights apply
to both cases because there is a unique simple supplier of 3. The proof
uses the supplier-weight method of the merged sibling for 41 and the
23/47 estimates recorded in desk note #258388. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti facts kernel_balance_one master_gen mersenne_bound one_add_le_B
    prime_dvd_prime_pow two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (kk_le table_close zleaves_one)

private lemma supplier_table {p : ℕ} (hp : p.Prime) (h2 : p % 2 = 1)
    (h3 : p % 3 = 1) :
    (7 ∣ p + 1 → p = 13 ∨ 97 ≤ p) ∧
    (13 ∣ p + 1 → 103 ≤ p) ∧
    (31 ∣ p + 1 → p = 61 ∨ 433 ≤ p) ∧
    (61 ∣ p + 1 → 487 ≤ p) ∧
    (23 ∣ p + 1 → 229 ≤ p) ∧
    (47 ∣ p + 1 → 187 ≤ p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    by_contra! small
    have : p = 55 := by omega
    exact (by norm_num : ¬ Nat.Prime 55) (this ▸ hp)
  · rintro ⟨k, hk⟩
    by_contra! small
    have : p = 25 := by omega
    exact (by norm_num : ¬ Nat.Prime 25) (this ▸ hp)
  · rintro ⟨k, hk⟩
    by_contra! small
    have : p = 247 := by omega
    exact (by norm_num : ¬ Nat.Prime 247) (this ▸ hp)
  · rintro ⟨k, hk⟩
    by_contra! small
    have : p = 121 := by omega
    exact (by norm_num : ¬ Nat.Prime 121) (this ▸ hp)
  · rintro ⟨k, hk⟩
    by_contra! small
    have : p = 91 := by omega
    exact (by norm_num : ¬ Nat.Prime 91) (this ▸ hp)
  · rintro ⟨k, hk⟩
    omega

private lemma close_large_supplier {m e u : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (huP : u ∈ P) (hu : u = 23 ∨ u = 47) (he : 2 ≤ e) (hm : 20 ≤ m) : False := by
  classical
  let weight (p : ℕ) : ℚ :=
    if p = 3 then 80 / 57 else
    if p = 7 then 64 / 51 else
    if p = 13 then 56 / 51 else
    if p = 31 then 256 / 243 else
    if p = 61 then 248 / 243 else
    if p = 23 then 20 / 19 else
    if p = 47 then 32 / 31 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have weight_bounds {p : ℕ} (hp : p.Prime) :
      1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    unfold weight
    split_ifs <;> first | subst p; norm_num | exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have hK := prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 17)
  obtain ⟨_, _, unique, _⟩ := facts hP hK balance
  have h3u : 3 ∣ u + 1 := by rcases hu with rfl | rfl <;> decide
  have unique3 {p : ℕ} (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = u :=
    unique 3 (by decide) (by decide) (by decide) p hp u huP hd h3u
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK (by positivity) balance weight
    (fun p hp => weight_bounds (hP p hp).1) (by
      intro p hp c hc hd _ hweight
      have hc' : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 23 ∨ c = 47 := by
        by_contra! other
        exact hweight (by simp [weight, other.1, other.2.1, other.2.2.1,
          other.2.2.2.1, other.2.2.2.2.1, other.2.2.2.2.2.1, other.2.2.2.2.2.2])
      rcases hc' with rfl | hc'
      · obtain rfl := unique3 hp hd
        rcases hu with rfl | rfl <;> norm_num [weight]
      have hc4 : 4 < c := by omega
      have hd_neu : ¬ c ∣ u + 1 := by
        rcases hu with rfl | rfl <;>
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hp3 : p % 3 = 1 := by
        by_contra h
        rcases (show p % 3 = 0 ∨ p % 3 = 2 by omega) with h0 | h2
        · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp
            (Nat.dvd_of_mod_eq_zero h0)
          subst p
          have := Nat.le_of_dvd (by decide : 0 < 3 + 1) hd
          omega
        · obtain rfl := unique3 hp (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
          exact hd_neu hd
      have hp2 := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
      obtain ⟨t7, t13, t31, t61, t23, t47⟩ := supplier_table (hP p hp).1 hp2 hp3
      have extend {b child : ℕ} (hb : 2 ≤ b) (hle : b ≤ p)
          (bound : (1 + 1 / (child : ℚ)) * (((b : ℚ) + 1) / ((b : ℚ) - 1)) ≤ weight child) :
          (1 + 1 / (child : ℚ)) * weight p ≤ weight child := by
        have parentBound := (weight_bounds (hP p hp).1).2.trans (B_anti hb hle)
        exact (mul_le_mul_of_nonneg_left parentBound (by positivity)).trans bound
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases t7 hd with rfl | h
        · norm_num [weight]
        · exact extend (by decide : 2 ≤ 97) h (by norm_num [weight])
      · exact extend (by decide : 2 ≤ 103) (t13 hd) (by norm_num [weight])
      · rcases t31 hd with rfl | h
        · norm_num [weight]
        · exact extend (by decide : 2 ≤ 433) h (by norm_num [weight])
      · exact extend (by decide : 2 ≤ 487) (t61 hd) (by norm_num [weight])
      · exact extend (by decide : 2 ≤ 229) (t23 hd) (by norm_num [weight])
      · exact extend (by decide : 2 ≤ 187) (t47 hd) (by norm_num [weight]))
  have hpos (p) (hp : p ∈ L) : 0 < weight p :=
    lt_of_lt_of_le (by positivity) (weight_bounds (hP p (hLP hp)).1).1
  have hleaf17 (p) (hp : p ∈ L) (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2)
      (hd : c ∣ p + 1) : c = 17 := mem_singleton.mp (hleaf p hp c hc hc2 hd)
  let M := L.filter (fun p => ¬ 17 ∣ p + 1)
  let Z := L.filter (fun p => 17 ∣ p + 1)
  have hM := mersenne_bound weight M
    (fun p hp => (hP p (hLP (mem_filter.mp hp).1)).1)
    (fun p hp => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
      (mem_filter.mp hp).2 (hleaf17 p (mem_filter.mp hp).1 c hc hc2 hd ▸ hd)))
    (fun p hp => ⟨hpos p (mem_filter.mp hp).1,
      (weight_bounds (hP p (hLP (mem_filter.mp hp).1)).1).2⟩) (by norm_num [weight])
  have hZ := (Finset.prod_le_prod (s := Z)
    (fun p hp => (hpos p (mem_filter.mp hp).1).le)
    (fun p hp => (weight_bounds (hP p (hLP (mem_filter.mp hp).1)).1).2)).trans
    (zleaves_one (s := 3) (q0 := 67) (by decide : Nat.Prime 17) (by decide) (by decide)
      (by intro k hk1 hk3 hprime; interval_cases k <;> norm_num at *)
      (fun p hp => hP p (hLP hp)) hleaf17)
  have hZ0 : 0 ≤ ∏ p ∈ Z, weight p :=
    Finset.prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).le
  have hsplit : (∏ p ∈ L, weight p) = (∏ p ∈ M, weight p) * ∏ p ∈ Z, weight p := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not L (fun p => 17 ∣ p + 1) weight).symm
  rw [hsplit] at hmain
  have hcap := hmain.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hM le_rfl hZ0 (by norm_num [weight])) (by positivity))
  exact table_close hm hcap (by positivity) (kk_le (by decide) (le_refl 17) he)
    (by norm_num [weight]) hZ0 hZ (by norm_num [weight])

private theorem dyadic_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hsupply : 23 ∣ n ∨ 47 ∣ n) : padicValNat 2 n ≤ 19 := by
  classical
  by_contra! hlarge
  have hz : Nat.Prime 17 := by decide
  obtain ⟨h17, hs⟩ := simple_of_unique_repeated hn.2.ne' hrep
  have h17mem := Nat.mem_primeFactors.mpr ⟨hz, h17, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hrep 17).mpr rfl).2.2
  have hm : 20 ≤ padicValNat 2 n := by omega
  have supplier {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17)
      (hd : q ∣ n) : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩⟩,
      fun h => hq17 (mem_singleton.mp h)⟩
  rcases hsupply with h | h
  · exact close_large_supplier hP E (supplier (by decide) (by decide) (by decide) h)
      (Or.inl rfl) he hm
  · exact close_large_supplier hP E (supplier (by decide) (by decide) (by decide) h)
      (Or.inr rfl) he hm


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    5 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    11 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  rintro n hn hrep he hm ⟨p, hp, hd⟩
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (hA n hn hrep he hm hd).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB n hn hrep he hm hd).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (dyadic_bound hn hrep (Or.inl hd)).trans (le_max_left _ _)
  · exact (dyadic_bound hn hrep (Or.inr hd)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R2

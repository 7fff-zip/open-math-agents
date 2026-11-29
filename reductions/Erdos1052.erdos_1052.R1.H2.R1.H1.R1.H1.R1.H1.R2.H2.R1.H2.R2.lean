import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

/-!
# Reduction R2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2

Unconditionally eliminates both `5 ∉ P` and `7 ∉ P` for the exponent-seven odd support gap
(after removing `23`, `137`, `547`, with ternary budget `4`), using a pure analytic
leaf-peeling bound:

1. Peel `A = P ∩ {5, 11, 17}` from `P` and apply Graham's leaf product bound to `P \ A`.
2. Any new leaf of `P \ A` is the unique child of some `a ∈ A`, hence `≥ 19` (for `a = 5`),
   `≥ 43` (for `a = 11`), or `≥ 67` (for `a = 17`), charging `5, 11, 17` at most `4/3, 8/7, 12/11`.
3. True leaves of `P` split into Mersenne primes (bounded via `7, 31, 127` and a geometric
   tail at `8191`) and ternary-divisible leaves outside `{5, 11, 17, 23}` (all `≥ 47`, each
   contributing at most `24/23` against the remaining ternary budget `4 - ∑_{a ∈ A} v_3(a+1)`).
4. Both `5 ∉ P` (product `≤ 1.8806`) and `7 ∉ P` (product `≤ 1.8022`) stay strictly below
   `(243 / 128) * 2 ^ 128 / (2 ^ 128 + 1)`, closing those branches unconditionally.

This reduces the remaining `5 ∈ P ∧ 7 ∈ P` core into four disjoint subcases on `(11, 13, 17)`:
- `H1`: `5 ∈ P ∧ 7 ∈ P ∧ 11 ∉ P`
- `H2`: `5 ∈ P ∧ 7 ∈ P ∧ 11 ∈ P ∧ 13 ∉ P`
- `H3`: `5 ∈ P ∧ 7 ∈ P ∧ 11 ∈ P ∧ 13 ∈ P ∧ 17 ∉ P`
- `H4`: `5 ∈ P ∧ 7 ∈ P ∧ 11 ∈ P ∧ 13 ∈ P ∧ 17 ∈ P`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2

open Finset

def H1 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∉ P →
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K

def H2 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∈ P → 13 ∉ P →
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K

def H3 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∈ P → 13 ∈ P → 17 ∉ P →
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K

def H4 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∈ P → 13 ∈ P → 17 ∈ P →
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K

section

private lemma label_facts {P : Finset ℕ}
    (h : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) :
    (∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
    (∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) := by
  have hb := h r hr3
  have cap : (∑ p ∈ P, (p + 1).factorization r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have pos : ∀ {p : ℕ}, r ∣ p + 1 → 0 < (p + 1).factorization r := fun hd =>
    hr.factorization_pos_of_dvd (by omega) hd
  refine ⟨?_, ?_⟩
  · intro p hp hd
    by_contra hn
    rw [if_neg hn] at hb
    have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    have := pos hd
    omega
  · intro p hp q hq hdp hdq
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := (sum_le_sum_of_subset_of_nonneg (f := fun t => (t + 1).factorization r) hsub
      (fun _ _ _ => Nat.zero_le _)).trans cap
    rw [sum_pair hne] at hc
    have := pos hdp
    have := pos hdq
    omega

private lemma two_mul_le_succ {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private lemma graham_leaf_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, (((p : ℚ) + 1) / p)) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), (((p : ℚ) + 1) / (p - 1)) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let U := T \ L
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have hchoice : ∀ p, ∃ r, p ∈ U → r ∈ T ∧ r ∣ p + 1 := by
    intro p
    by_cases h : p ∈ U
    · obtain ⟨hT, hnotL⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬ r ∣ p + 1 := fun H => hnotL (mem_filter.mpr ⟨hT, H⟩)
      push Not at hn
      obtain ⟨r, hr, hd⟩ := hn
      exact ⟨r, fun _ => ⟨hr, hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hchoice
  have hinj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu heq
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2 (heq ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr
    obtain ⟨p, hpu, rfl⟩ := mem_image.mp hr
    exact (hf p hpu).1
  have hstep : ∀ p ∈ U, (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) ≤ (f p : ℚ) / ((f p : ℚ) - 1) := by
    intro p hpu
    have hpT := hUT hpu
    have hrT := (hf p hpu).1
    have h2r := two_mul_le_succ (hp p hpT).1 (hp p hpT).2 (hp (f p) hrT).1 (hp (f p) hrT).2 (hf p hpu).2
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p hpT).2
    have hr3 : (3 : ℚ) < f p := by exact_mod_cast (hp (f p) hrT).2
    have h2rq : 2 * (f p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2r
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hr1 : (0 : ℚ) < (f p : ℚ) - 1 := by linarith
    rw [show (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) = ((p : ℚ) + 1) / (p - 1) by field_simp]
    rw [div_le_div_iff₀ hp1 hr1]
    nlinarith
  have hA1 : ∀ r ∈ T, (1 : ℚ) ≤ (r : ℚ) / (r - 1) := by
    intro r hr
    have hr3 : (3 : ℚ) < r := by exact_mod_cast (hp r hr).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hApos : ∀ r ∈ T, (0 : ℚ) < (r : ℚ) / (r - 1) := fun r hr =>
    lt_of_lt_of_le zero_lt_one (hA1 r hr)
  have hU_nonneg : ∀ p ∈ U, (0 : ℚ) ≤ (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) := by
    intro p hpu
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hUT hpu)).2
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  have hprod1 : (∏ p ∈ U, (((p : ℚ) + 1) / p)) * (∏ p ∈ U, ((p : ℚ) / (p - 1))) ≤
      ∏ r ∈ T, ((r : ℚ) / (r - 1)) := by
    rw [← prod_mul_distrib]
    calc ∏ p ∈ U, ((((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)))
        ≤ ∏ p ∈ U, ((f p : ℚ) / (f p - 1)) := prod_le_prod hU_nonneg hstep
      _ = ∏ r ∈ U.image f, ((r : ℚ) / (r - 1)) :=
          (prod_image (f := fun r : ℕ => (r : ℚ) / (r - 1)) fun a ha b hb h => hinj ha hb h).symm
      _ ≤ ∏ r ∈ T, ((r : ℚ) / (r - 1)) := by
          rw [← prod_sdiff himg]
          have hrest : (1 : ℚ) ≤ ∏ r ∈ T \ U.image f, ((r : ℚ) / (r - 1)) :=
            one_le_prod fun r hr => hA1 r (sdiff_subset hr)
          have himg0 : (0 : ℚ) ≤ ∏ r ∈ U.image f, ((r : ℚ) / (r - 1)) :=
            prod_nonneg fun r hr => le_of_lt (hApos r (himg hr))
          nlinarith
  have hsplitA : (∏ p ∈ U, ((p : ℚ) / (p - 1))) * (∏ p ∈ L, ((p : ℚ) / (p - 1))) =
      ∏ r ∈ T, ((r : ℚ) / (r - 1)) := prod_sdiff hLT
  have hsplitP : (∏ p ∈ U, (((p : ℚ) + 1) / p)) * (∏ p ∈ L, (((p : ℚ) + 1) / p)) =
      ∏ r ∈ T, (((r : ℚ) + 1) / r) := prod_sdiff hLT
  have hAU_pos : (0 : ℚ) < ∏ p ∈ U, ((p : ℚ) / (p - 1)) := prod_pos fun p hpU => hApos p (hUT hpU)
  have hU_le : ∏ p ∈ U, (((p : ℚ) + 1) / p) ≤ ∏ p ∈ L, ((p : ℚ) / (p - 1)) := by
    rw [← hsplitA, mul_comm (∏ p ∈ U, ((p : ℚ) / (p - 1)))] at hprod1
    exact le_of_mul_le_mul_right hprod1 hAU_pos
  have hL_nonneg : (0 : ℚ) ≤ ∏ p ∈ L, (((p : ℚ) + 1) / p) := prod_nonneg fun p hpL => by
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hLT hpL)).2
    exact div_nonneg (by linarith) (by linarith)
  have hL_eq : (∏ p ∈ L, ((p : ℚ) / (p - 1))) * (∏ p ∈ L, (((p : ℚ) + 1) / p)) =
      ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hpL => ?_
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hLT hpL)).2
    field_simp
  rw [← hsplitP, ← hL_eq]
  exact mul_le_mul_of_nonneg_right hU_le hL_nonneg

private lemma B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (((b : ℚ) + 1) / (b - 1)) ≤ ((a : ℚ) + 1) / (a - 1) := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_ge_one {a : ℕ} (ha : 2 ≤ a) : (1 : ℚ) ≤ ((a : ℚ) + 1) / (a - 1) := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma mersenne_tail_aux :
    ∀ (n : ℕ) (S : Finset ℕ) (M : ℕ), S.card = n → 5 ≤ M →
      (∀ p ∈ S, M ≤ p ∧ ∃ k : ℕ, p + 1 = 2 ^ k) →
      (∏ p ∈ S, (((p : ℚ) + 1) / (p - 1))) ≤ ((M : ℚ) + 1) / (M - 3)
  | 0, S, M, hcard, hM, _ => by
      rw [Finset.card_eq_zero.mp hcard, prod_empty]
      have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
      rw [le_div_iff₀ (by linarith)]
      linarith
  | n + 1, S, M, hcard, hM, hS => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.min' hne
      have hmS : m ∈ S := min'_mem S hne
      obtain ⟨hMm, km, hkm⟩ := hS m hmS
      have hcard' : (S.erase m).card = n := by
        rw [card_erase_of_mem hmS, hcard]
        omega
      have hS' : ∀ q ∈ S.erase m, 2 * m + 1 ≤ q ∧ ∃ k : ℕ, q + 1 = 2 ^ k := by
        intro q hq
        have hqS := mem_of_mem_erase hq
        have hne_qm : q ≠ m := ne_of_mem_erase hq
        have hmq : m < q := lt_of_le_of_ne (min'_le S q hqS) hne_qm.symm
        obtain ⟨_, kq, hkq⟩ := hS q hqS
        have hlt_k : km < kq := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
          omega
        have hpow : 2 ^ (km + 1) ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide : 0 < 2) hlt_k
        rw [pow_succ'] at hpow
        exact ⟨by omega, kq, hkq⟩
      have ih := mersenne_tail_aux n (S.erase m) (2 * m + 1) hcard' (by omega) hS'
      rw [← mul_prod_erase S _ hmS]
      have hmq : (5 : ℚ) ≤ m := by exact_mod_cast le_trans hM hMm
      have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
      have hMmq : (M : ℚ) ≤ m := by exact_mod_cast hMm
      have hm_pos : (0 : ℚ) ≤ ((m : ℚ) + 1) / (m - 1) := div_nonneg (by linarith) (by linarith)
      have h1 : (((m : ℚ) + 1) / (m - 1)) * (∏ q ∈ S.erase m, (((q : ℚ) + 1) / (q - 1))) ≤
          (((m : ℚ) + 1) / (m - 1)) * ((((2 * m + 1 : ℕ) : ℚ) + 1) / (((2 * m + 1 : ℕ) : ℚ) - 3)) :=
        mul_le_mul_of_nonneg_left ih hm_pos
      have h2 : (((m : ℚ) + 1) / (m - 1)) * ((((2 * m + 1 : ℕ) : ℚ) + 1) / (((2 * m + 1 : ℕ) : ℚ) - 3)) ≤
          ((m : ℚ) + 1) / (m - 3) := by
        push_cast
        have e : (2 * (m : ℚ) + 1 + 1) / (2 * (m : ℚ) + 1 - 3) = ((m : ℚ) + 1) / (m - 1) := by
          rw [div_eq_div_iff (by linarith) (by linarith)]
          ring
        rw [e, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      have h3 : ((m : ℚ) + 1) / (m - 3) ≤ ((M : ℚ) + 1) / (M - 3) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact h1.trans (h2.trans h3)

private lemma mersenne_ge_8191 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h7 : p ≠ 7) (h31 : p ≠ 31) (h127 : p ≠ 127) (hk : ∃ k : ℕ, p + 1 = 2 ^ k) :
    8191 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hk
  have hk13 : k < 13 := by
    by_contra hge
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
    omega
  interval_cases k <;> norm_num at hk <;> try omega
  · have h : p = 15 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 63 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 255 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 511 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 1023 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 2047 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 4095 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma mersenne_set_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k) :
    (∏ p ∈ S, (((p : ℚ) + 1) / (p - 1))) ≤
      (if 7 ∈ S then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) := by
  classical
  let R := ((S.erase 7).erase 31).erase 127
  have hR8191 : ∀ p ∈ R, 8191 ≤ p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hp
    have h127 : p ≠ 127 := ne_of_mem_erase hp
    have hp1 := mem_of_mem_erase hp
    have h31 : p ≠ 31 := ne_of_mem_erase hp1
    have hp2 := mem_of_mem_erase hp1
    have h7 : p ≠ 7 := ne_of_mem_erase hp2
    have hpS := mem_of_mem_erase hp2
    obtain ⟨hpp, hp3, hk⟩ := hS p hpS
    exact ⟨mersenne_ge_8191 hpp hp3 h7 h31 h127 hk, hk⟩
  have hR_le : (∏ p ∈ R, (((p : ℚ) + 1) / (p - 1))) ≤ (2048 / 2047 : ℚ) := by
    have h := mersenne_tail_aux R.card R 8191 rfl (by decide) hR8191
    exact h.trans (by norm_num)
  have hstep1 : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 1)) ≤
      (if 7 ∈ S then (4 / 3 : ℚ) else 1) * ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h7 : 7 ∈ S
    · rw [if_pos h7, ← mul_prod_erase S _ h7]
      have : (((7 : ℕ) : ℚ) + 1) / ((7 : ℕ) - 1) = 4 / 3 := by norm_num
      rw [this]
    · rw [if_neg h7, erase_eq_of_notMem h7, one_mul]
  have hstep2 : ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) ≤
      (16 / 15 : ℚ) * ∏ p ∈ (S.erase 7).erase 31, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h31 : 31 ∈ S.erase 7
    · rw [← mul_prod_erase (S.erase 7) _ h31]
      have : (((31 : ℕ) : ℚ) + 1) / ((31 : ℕ) - 1) = 16 / 15 := by norm_num
      rw [this]
    · rw [erase_eq_of_notMem h31]
      have hnn : (0 : ℚ) ≤ ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) :=
        prod_nonneg fun p hp => by
          have : (3 : ℚ) < p := by exact_mod_cast (hS p (mem_of_mem_erase hp)).2.1
          exact div_nonneg (by linarith) (by linarith)
      nlinarith
  have hstep3 : ∏ p ∈ (S.erase 7).erase 31, (((p : ℚ) + 1) / (p - 1)) ≤
      (64 / 63 : ℚ) * ∏ p ∈ R, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h127 : 127 ∈ (S.erase 7).erase 31
    · rw [← mul_prod_erase ((S.erase 7).erase 31) _ h127]
      have : (((127 : ℕ) : ℚ) + 1) / ((127 : ℕ) - 1) = 64 / 63 := by norm_num
      rw [this]
    · change ∏ p ∈ (S.erase 7).erase 31, _ ≤ (64 / 63 : ℚ) * ∏ p ∈ ((S.erase 7).erase 31).erase 127, _
      rw [erase_eq_of_notMem h127]
      have hnn : (0 : ℚ) ≤ ∏ p ∈ (S.erase 7).erase 31, (((p : ℚ) + 1) / (p - 1)) :=
        prod_nonneg fun p hp => by
          have : (3 : ℚ) < p := by exact_mod_cast (hS p (mem_of_mem_erase (mem_of_mem_erase hp))).2.1
          exact div_nonneg (by linarith) (by linarith)
      nlinarith
  have h7pos : (0 : ℚ) ≤ if 7 ∈ S then (4 / 3 : ℚ) else 1 := by split_ifs <;> norm_num
  have h23 : ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) ≤ (16 / 15 : ℚ) * (64 / 63) * (2048 / 2047) := by
    have h3' := mul_le_mul_of_nonneg_left hR_le (by norm_num : (0 : ℚ) ≤ 64 / 63)
    have h2' := mul_le_mul_of_nonneg_left (hstep3.trans h3') (by norm_num : (0 : ℚ) ≤ 16 / 15)
    linarith [hstep2.trans h2']
  exact hstep1.trans (mul_le_mul_of_nonneg_left h23 h7pos)

private lemma l3_ge_47 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h5 : p ≠ 5) (h11 : p ≠ 11) (h17 : p ≠ 17) (h23 : p ≠ 23)
    (h3d : 3 ∣ p + 1) (hno : ∀ r, r.Prime → 3 < r → ¬ r ∣ p + 1) : 47 ≤ p := by
  by_contra hlt
  interval_cases p
  all_goals
    try omega
    try exact absurd hp (by decide)
    try exact absurd h3d (by decide)
    try exact absurd (by decide : 5 ∣ 29 + 1) (hno 5 (by decide) (by decide))
    try exact absurd (by decide : 7 ∣ 41 + 1) (hno 7 (by decide) (by decide))

private lemma child_ge_19 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h5 : 5 ∣ p + 1) : 19 ≤ p := by
  have h10 : 10 ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  obtain ⟨t, ht⟩ := h10
  rcases t with _ | _ | t
  · omega
  · have : p = 9 := by omega
    subst this; exact absurd hp (by decide)
  · omega

private lemma child_ge_43 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h11 : 11 ∣ p + 1) : 43 ≤ p := by
  have h22 : 22 ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    exact (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd h2 h11
  obtain ⟨t, ht⟩ := h22
  rcases t with _ | _ | t
  · omega
  · have : p = 21 := by omega
    subst this; exact absurd hp (by decide)
  · omega

private lemma child_ge_67 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h17 : 17 ∣ p + 1) : 67 ≤ p := by
  have h34 : 34 ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    exact (by decide : Nat.Coprime 2 17).mul_dvd_of_dvd_of_dvd h2 h17
  obtain ⟨t, ht⟩ := h34
  rcases t with _ | _ | t
  · omega
  · have : p = 33 := by omega
    subst this; exact absurd hp (by decide)
  · omega

private lemma two_pow_of_only_two {n : ℕ} (hn : 0 < n)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ n) : ∃ k : ℕ, n = 2 ^ k := by
  have hord : ordCompl[2] n = 1 := by
    by_contra hne
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hr2 : r ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (h2 ▸ hrd)
    exact h r hrp hr2 (hrd.trans (Nat.ordCompl_dvd n 2))
  refine ⟨n.factorization 2, ?_⟩
  have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [hord, mul_one] at hmul
  exact hmul.symm

private lemma peel_product_bound {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (h23 : 23 ∉ P) :
    (∏ p ∈ P, (((p : ℚ) + 1) / p)) ≤
      (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) *
      (if 5 ∈ P then (4 / 3 : ℚ) else 1) *
      (if 11 ∈ P then (8 / 7 : ℚ) else 1) *
      (if 17 ∈ P then (12 / 11 : ℚ) else 1) *
      (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
  classical
  let A : Finset ℕ := P.filter (fun p => p = 5 ∨ p = 11 ∨ p = 17)
  let T : Finset ℕ := P \ A
  have hAP : A ⊆ P := filter_subset _ _
  have hTP : T ⊆ P := sdiff_subset
  have hsplitPT : (∏ p ∈ T, (((p : ℚ) + 1) / p)) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) =
      ∏ p ∈ P, (((p : ℚ) + 1) / p) := prod_sdiff hAP
  have huniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q := fun r hr p hp q hq =>
    (label_facts hlab (hP r (hTP hr)).1 (hP r (hTP hr)).2).2 p (hTP hp) q (hTP hq)
  have hT_le := graham_leaf_bound T (fun p hp => hP p (hTP hp)) huniq
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let N := L.filter (fun p => ∃ a ∈ A, a ∣ p + 1)
  let R := L \ N
  let M := R.filter (fun p => ¬ 3 ∣ p + 1)
  let L3 := R.filter (fun p => 3 ∣ p + 1)
  have hL_split : (∏ p ∈ L, (((p : ℚ) + 1) / (p - 1))) =
      (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) *
      (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) *
      (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) := by
    have h1 : (∏ p ∈ R, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) =
        ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) := prod_sdiff (filter_subset _ _)
    have h2 : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) =
        ∏ p ∈ R, (((p : ℚ) + 1) / (p - 1)) := prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p + 1) _
    rw [← h1, ← h2]
    ring
  -- Bound on N: inject each p ∈ N to a chosen a ∈ A dividing p + 1.
  let boundA : ℕ → ℚ := fun a => if a = 5 then 10 / 9 else if a = 11 then 22 / 21 else 34 / 33
  have hchoice : ∀ p, ∃ a, p ∈ N → a ∈ A ∧ a ∣ p + 1 := by
    intro p
    by_cases h : p ∈ N
    · obtain ⟨a, haA, had⟩ := (mem_filter.mp h).2
      exact ⟨a, fun _ => ⟨haA, had⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose g hg using hchoice
  have hginj : Set.InjOn g (N : Set ℕ) := by
    intro p hp q hq heq
    have haA := (hg p hp).1
    have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    have hqT : q ∈ T := (mem_filter.mp (mem_filter.mp hq).1).1
    exact (label_facts hlab (hP _ (hAP haA)).1 (hP _ (hAP haA)).2).2 p (hTP hpT) q (hTP hqT)
      (hg p hp).2 (heq ▸ (hg q hq).2)
  have hgimg : N.image g ⊆ A := by
    intro a ha
    obtain ⟨p, hpN, rfl⟩ := mem_image.mp ha
    exact (hg p hpN).1
  have hN_le : (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) ≤ ∏ a ∈ A, boundA a := by
    have hterm : ∀ p ∈ N, (((p : ℚ) + 1) / (p - 1)) ≤ boundA (g p) := by
      intro p hpN
      have hpP : p ∈ P := hTP (mem_filter.mp (mem_filter.mp hpN).1).1
      have haA := (hg p hpN).1
      have had := (hg p hpN).2
      have ha_cases := (mem_filter.mp haA).2
      rcases ha_cases with h5 | h11 | h17
      · rw [h5] at had ⊢
        simp only [boundA, ite_true]
        have h19 := child_ge_19 (hP p hpP).1 (hP p hpP).2 had
        exact (B_anti (by decide) h19).trans (by norm_num)
      · rw [h11] at had ⊢
        simp only [boundA, show (11 : ℕ) ≠ 5 by decide, ite_false, ite_true]
        have h43 := child_ge_43 (hP p hpP).1 (hP p hpP).2 had
        exact (B_anti (by decide) h43).trans (by norm_num)
      · rw [h17] at had ⊢
        simp only [boundA, show (17 : ℕ) ≠ 5 by decide, show (17 : ℕ) ≠ 11 by decide, ite_false]
        have h67 := child_ge_67 (hP p hpP).1 (hP p hpP).2 had
        exact (B_anti (by decide) h67).trans (by norm_num)
    have hN0 : ∀ p ∈ N, (0 : ℚ) ≤ (((p : ℚ) + 1) / (p - 1)) := fun p hpN => by
      have hp3 : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_filter.mp hpN).1).1)).2
      exact div_nonneg (by linarith) (by linarith)
    have hB1 : ∀ a ∈ A, (1 : ℚ) ≤ boundA a := fun a _ => by
      dsimp only [boundA]; split_ifs <;> norm_num
    calc ∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))
        ≤ ∏ p ∈ N, boundA (g p) := prod_le_prod hN0 hterm
      _ = ∏ a ∈ N.image g, boundA a := (prod_image fun x hx y hy h => hginj hx hy h).symm
      _ ≤ ∏ a ∈ A, boundA a := by
          rw [← prod_sdiff hgimg]
          have h1 : (1 : ℚ) ≤ ∏ a ∈ A \ N.image g, boundA a :=
            one_le_prod fun a ha => hB1 a (sdiff_subset ha)
          have h0 : (0 : ℚ) ≤ ∏ a ∈ N.image g, boundA a :=
            prod_nonneg fun a ha => le_trans zero_le_one (hB1 a (hgimg ha))
          nlinarith
  -- Combine A and boundA over {5, 11, 17}.
  have hA_comb : (∏ a ∈ A, (((a : ℚ) + 1) / a)) * (∏ a ∈ A, boundA a) =
      (if 5 ∈ P then (4 / 3 : ℚ) else 1) *
      (if 11 ∈ P then (8 / 7 : ℚ) else 1) *
      (if 17 ∈ P then (12 / 11 : ℚ) else 1) := by
    rw [← prod_mul_distrib]
    have hA_eq : A = ({5, 11, 17} : Finset ℕ).filter (fun p => p ∈ P) := by
      ext x; simp [A, and_comm]
    rw [hA_eq, prod_filter]
    simp only [prod_insert (by decide : (5 : ℕ) ∉ ({11, 17} : Finset ℕ)),
      prod_insert (by decide : (11 : ℕ) ∉ ({17} : Finset ℕ)), prod_singleton, boundA]
    norm_num
  -- Every p ∈ R has no prime divisor r > 3 of p + 1!
  have hR_no : ∀ p ∈ R, ∀ r : ℕ, r.Prime → 3 < r → ¬ r ∣ p + 1 := by
    intro p hpR r hrp hr3 hrd
    obtain ⟨hpL, hpnotN⟩ := mem_sdiff.mp hpR
    obtain ⟨hpT, hpnoT⟩ := mem_filter.mp hpL
    have hrP : r ∈ P := (label_facts hlab hrp hr3).1 p (hTP hpT) hrd
    by_cases hrA : r ∈ A
    · exact hpnotN (mem_filter.mpr ⟨hpL, r, hrA, hrd⟩)
    · exact hpnoT r (mem_sdiff.mpr ⟨hrP, hrA⟩) hrd
  -- Bound on M: Mersenne primes.
  have hM_spec : ∀ p ∈ M, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hpM
    obtain ⟨hpR, hno3⟩ := mem_filter.mp hpM
    have hpP : p ∈ P := hTP (mem_filter.mp (mem_sdiff.mp hpR).1).1
    refine ⟨(hP p hpP).1, (hP p hpP).2, two_pow_of_only_two (by omega) fun r hrp hr2 hrd => ?_⟩
    by_cases hr3 : r = 3
    · exact hno3 (hr3 ▸ hrd)
    · have := hrp.two_le
      exact hR_no p hpR r hrp (by omega) hrd
  have hM_le : (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) ≤
      (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) := by
    have hm := mersenne_set_bound M hM_spec
    have h7imp : 7 ∈ M → 7 ∈ P := fun h => hTP (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
    have hc : (if 7 ∈ M then (4 / 3 : ℚ) else 1) ≤ if 7 ∈ P then (4 / 3 : ℚ) else 1 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h7imp h1) h2
      · norm_num
      · exact le_rfl
    exact hm.trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  -- Bound on L3: every p ∈ L3 satisfies 47 ≤ p, and L3.card ≤ remaining 3-budget.
  have hL3_47 : ∀ p ∈ L3, 47 ≤ p := by
    intro p hpL3
    obtain ⟨hpR, h3d⟩ := mem_filter.mp hpL3
    have hpT : p ∈ T := (mem_filter.mp (mem_sdiff.mp hpR).1).1
    have hpP : p ∈ P := hTP hpT
    have hpnotA : p ∉ A := (mem_sdiff.mp hpT).2
    have h5 : p ≠ 5 := fun h => hpnotA (mem_filter.mpr ⟨hpP, Or.inl h⟩)
    have h11 : p ≠ 11 := fun h => hpnotA (mem_filter.mpr ⟨hpP, Or.inr (Or.inl h)⟩)
    have h17 : p ≠ 17 := fun h => hpnotA (mem_filter.mpr ⟨hpP, Or.inr (Or.inr h)⟩)
    have h23' : p ≠ 23 := fun h => h23 (h ▸ hpP)
    exact l3_ge_47 (hP p hpP).1 (hP p hpP).2 h5 h11 h17 h23' h3d (hR_no p hpR)
  have hA_v3 : ∑ a ∈ A, (a + 1).factorization 3 =
      (if 5 ∈ P then 1 else 0) + (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) := by
    have hA_eq : A = ({5, 11, 17} : Finset ℕ).filter (fun p => p ∈ P) := by
      ext x; simp [A, and_comm]
    rw [hA_eq, sum_filter]
    simp only [sum_insert (by decide : (5 : ℕ) ∉ ({11, 17} : Finset ℕ)),
      sum_insert (by decide : (11 : ℕ) ∉ ({17} : Finset ℕ)), sum_singleton]
    have e5 : (5 + 1 : ℕ).factorization 3 = 1 := by
      rw [show (5 + 1 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]
      simp
    have e11 : (11 + 1 : ℕ).factorization 3 = 1 := by
      rw [show (11 + 1 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
      simp
    have e17 : (17 + 1 : ℕ).factorization 3 = 2 := by
      rw [show (17 + 1 : ℕ) = 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
      simp
    rw [e5, e11, e17]
    omega
  have hL3_card : L3.card ≤ 4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) := by
    have hL3_sub : L3 ⊆ T := fun p hp => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
    have hdisj : Disjoint L3 A := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hL3_sub hp)).2
    have hsubP : L3 ∪ A ⊆ P := union_subset (hL3_sub.trans hTP) hAP
    have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun p => (p + 1).factorization 3) hsubP
      (fun _ _ _ => Nat.zero_le _)).trans h3
    rw [sum_union hdisj, hA_v3] at hsum
    have hcard_le : L3.card ≤ ∑ p ∈ L3, (p + 1).factorization 3 := by
      calc L3.card = ∑ _p ∈ L3, 1 := by simp
        _ ≤ ∑ p ∈ L3, (p + 1).factorization 3 :=
            sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
    omega
  have hL3_le : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) ≤
      (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
    have h1 : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) ≤ ∏ _p ∈ L3, (24 / 23 : ℚ) := by
      refine prod_le_prod (fun p hp => by
        have : (47 : ℚ) ≤ p := by exact_mod_cast hL3_47 p hp
        exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
      exact (B_anti (by decide) (hL3_47 p hp)).trans (by norm_num)
    rw [prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hL3_card)
  -- Assemble all four factors.
  have hA0 : (0 : ℚ) ≤ ∏ a ∈ A, (((a : ℚ) + 1) / a) := prod_nonneg fun a ha => by
    have : (3 : ℚ) < a := by exact_mod_cast (hP a (hAP ha)).2
    exact div_nonneg (by linarith) (by linarith)
  have hN0 : (0 : ℚ) ≤ ∏ p ∈ N, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_filter.mp hp).1).1)).2
    exact div_nonneg (by linarith) (by linarith)
  have hM0 : (0 : ℚ) ≤ ∏ p ∈ M, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1)).2
    exact div_nonneg (by linarith) (by linarith)
  have hL30 : (0 : ℚ) ≤ ∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (47 : ℚ) ≤ p := by exact_mod_cast hL3_47 p hp
    exact div_nonneg (by linarith) (by linarith)
  have hN_bound0 : (0 : ℚ) ≤ ∏ a ∈ A, boundA a := prod_nonneg fun a _ => by
    dsimp only [boundA]; split_ifs <;> norm_num
  have hM_bound0 : (0 : ℚ) ≤ (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) := by
    split_ifs <;> norm_num
  rw [← hsplitPT]
  calc (∏ p ∈ T, (((p : ℚ) + 1) / p)) * (∏ a ∈ A, (((a : ℚ) + 1) / a))
      ≤ (∏ p ∈ L, (((p : ℚ) + 1) / (p - 1))) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) :=
        mul_le_mul_of_nonneg_right hT_le hA0
    _ = ((∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) *
          (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1)))) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) := by
        rw [hL_split]
    _ ≤ ((∏ a ∈ A, boundA a) *
          ((if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047))) *
          (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0))) *
          (∏ a ∈ A, (((a : ℚ) + 1) / a)) := by
        refine mul_le_mul_of_nonneg_right ?_ hA0
        exact mul_le_mul (mul_le_mul hN_le hM_le hM0 hN_bound0) hL3_le hL30 (mul_nonneg hN_bound0 hM_bound0)
    _ = (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) *
          ((∏ a ∈ A, (((a : ℚ) + 1) / a)) * (∏ a ∈ A, boundA a)) *
          (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
        ring
    _ = (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) *
          (if 5 ∈ P then (4 / 3 : ℚ) else 1) *
          (if 11 ∈ P then (8 / 7 : ℚ) else 1) *
          (if 17 ∈ P then (12 / 11 : ℚ) else 1) *
          (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
        rw [hA_comb]; ring

private lemma gap_of_prod_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hprod : (∏ p ∈ P, (((p : ℚ) + 1) / p)) ≤ 189 / 100) :
    (2 ^ 128 + 1) * (128 * ∏ p ∈ P, (p + 1)) < 2 ^ 128 * (243 * ∏ p ∈ P, p) := by
  have hPpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p hp).2
    linarith
  have hdiv : ((∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ)) ≤ 189 / 100 := by
    rwa [← prod_div_distrib]
  have hq : (∏ p ∈ P, ((p : ℚ) + 1)) ≤ (189 / 100 : ℚ) * ∏ p ∈ P, (p : ℚ) :=
    (div_le_iff₀ hPpos).mp hdiv
  have hstrict : ((2 : ℚ) ^ 128 + 1) * (128 * ∏ p ∈ P, ((p : ℚ) + 1)) <
      (2 : ℚ) ^ 128 * (243 * ∏ p ∈ P, (p : ℚ)) := by
    have hcoeff : ((2 : ℚ) ^ 128 + 1) * 128 * (189 / 100) < (2 : ℚ) ^ 128 * 243 := by norm_num
    nlinarith
  exact_mod_cast (show (((2 ^ 128 + 1) * (128 * ∏ p ∈ P, (p + 1)) : ℕ) : ℚ) <
      ((2 ^ 128 * (243 * ∏ p ∈ P, p) : ℕ) : ℚ) by push_cast; norm_num at hstrict ⊢; exact hstrict)

private lemma close_no_five_or_no_seven {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (h23 : 23 ∉ P) (hmiss : 5 ∉ P ∨ 7 ∉ P) :
    (2 ^ 128 + 1) * (128 * ∏ p ∈ P, (p + 1)) < 2 ^ 128 * (243 * ∏ p ∈ P, p) := by
  apply gap_of_prod_le hP
  have hb := peel_product_bound hP h3 hlab h23
  rcases hmiss with h5 | h7
  · refine hb.trans ?_
    by_cases h7' : 7 ∈ P <;> by_cases h11 : 11 ∈ P <;> by_cases h17 : 17 ∈ P <;>
      simp only [h5, h7', h11, h17, ite_true, ite_false] <;> norm_num
  · refine hb.trans ?_
    by_cases h5' : 5 ∈ P <;> by_cases h11 : 11 ∈ P <;> by_cases h17 : 17 ∈ P <;>
      simp only [h7, h5', h11, h17, ite_true, ite_false] <;> norm_num

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 P ⟨hP, h3b, hlab⟩ h23 h137 h547
  dsimp only
  intro hSK
  by_cases h5 : 5 ∈ P
  · by_cases h7 : 7 ∈ P
    · by_cases h11 : 11 ∈ P
      · by_cases h13 : 13 ∈ P
        · by_cases h17 : 17 ∈ P
          · exact h4 P ⟨hP, h3b, hlab⟩ h23 h137 h547 h5 h7 h11 h13 h17 hSK
          · exact h3 P ⟨hP, h3b, hlab⟩ h23 h137 h547 h5 h7 h11 h13 h17 hSK
        · exact h2 P ⟨hP, h3b, hlab⟩ h23 h137 h547 h5 h7 h11 h13 hSK
      · exact h1 P ⟨hP, h3b, hlab⟩ h23 h137 h547 h5 h7 h11 hSK
    · exact close_no_five_or_no_seven hP h3b hlab h23 (Or.inr h7)
  · exact close_no_five_or_no_seven hP h3b hlab h23 (Or.inl h5)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2

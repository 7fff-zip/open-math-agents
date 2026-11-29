import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
# Reduction R2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H2

Unconditionally proves that at least two of `{11, 13, 19}` must belong to `P` for the
seven-unit Fermat-seed support gap (`5, 7, 23, 137, 547 ∈ P`, `q ∈ P` with `q ≡ 2 (mod 3)`
and `q ≡ 1 (mod 2 ^ 21)`), using a pure analytic leaf-peeling bound:

1. Peel `A = {q} ∪ (P ∩ {5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547})` from `P` and apply
   Graham's leaf product bound to `P \ A`.
2. `547` is excluded from the denominator, `137 ∣ 548`, `23 ∣ 138`, and whenever `13, 19, 43, 61 ∈ P`
   they cover `7, 5, 11, 31` respectively.
3. For any remaining open prime in `A`, its unique child in `P \ A` satisfies an explicit prime
   lower bound (`11 -> ≥ 109` without `43`, `43 -> ≥ 257`, `13 -> ≥ 103`, `17 -> ≥ 67`,
   `19 -> ≥ 37`, `31 -> ≥ 433` without `61`, `61 -> ≥ 487`, `q -> ≥ 4194305`), and open `5` / `7`
   either consume one ternary valuation (`≥ 29` / `≥ 41`) or avoid `3` (`≥ 79` / `≥ 139`, or
   `≥ 223` for `7` when `19 ∈ P` already covers `5`).
4. Together with the Mersenne tail at `8191` and `≥ 47` for unpeeled ternary leaves, every
   configuration missing at least two of `{11, 13, 19}` satisfies
   `2188 * ∏ (p + 1) ≤ (995 / 1000) * 4374 * ∏ p`, strictly closing the `2 ^ 256` gap.

This reduces the surviving core into four disjoint subcases:
- `H1`: `11 ∉ P ∧ 13 ∈ P ∧ 19 ∈ P`
- `H2`: `11 ∈ P ∧ 13 ∉ P ∧ 19 ∈ P`
- `H3`: `11 ∈ P ∧ 13 ∈ P ∧ 17 ∉ P`
- `H4`: `11 ∈ P ∧ 13 ∈ P ∧ 17 ∈ P`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

open Finset

def H1 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∉ P → 13 ∈ P → 19 ∈ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

def H2 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∈ P → 13 ∉ P → 19 ∈ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

def H3 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∈ P → 13 ∈ P → 17 ∉ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

def H4 : Prop := ∀ P : Finset ℕ,
  (∀ p ∈ P, p.Prime ∧ 3 < p) →
  ({5,7,23,137,547} : Finset ℕ) ⊆ P →
  (∃ a : ℕ, (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) →
  (∃ q ∈ P, q < 2^258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
    ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2^(2^t)+1) →
  11 ∈ P → 13 ∈ P → 17 ∈ P →
  2188 * (∏ p ∈ P, (p+1)) < 4374 * ∏ p ∈ P, p →
  (2^256+1)*2188*(∏ p ∈ P, (p+1)) < 2^256*4374*∏ p ∈ P, p

section

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  have hne : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ S, p.factorization r = ∑ p ∈ S, if r = p then 1 else 0 := by
    refine sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcongr, sum_ite_eq S r (fun _ => (1 : ℕ))]

private lemma budget_of_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    {a : ℕ} (hdvd : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p) :
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 7 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0 := by
  have hlhs_ne : (∏ p ∈ P, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have hpe_ne : (∏ p ∈ P.erase 547, p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hP p (mem_of_mem_erase hp)).1.ne_zero
  have hrhs_ne : 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (by decide)) hpe_ne
  have hle := (Nat.factorization_le_iff_dvd hlhs_ne hrhs_ne).mpr hdvd
  have h3not : 3 ∉ P.erase 547 := fun h => by
    have := (hP 3 (mem_of_mem_erase h)).2; omega
  refine ⟨?_, ?_⟩
  · have h3 := hle 3
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by positivity) (by decide)) hpe_ne,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      factorization_prod_primes (fun p hp => (hP p (mem_of_mem_erase hp)).1) 3] at h3
    simp [h3not] at h3
    exact h3
  · intro r hr
    have hrr := hle r
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by positivity) (by decide)) hpe_ne,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      factorization_prod_primes (fun p hp => (hP p (mem_of_mem_erase hp)).1) r] at hrr
    simpa [show r ≠ 2 by omega, show r ≠ 3 by omega] using hrr

private lemma label_facts {P : Finset ℕ}
    (h : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) :
    (∀ p ∈ P, r ∣ p + 1 → r ∈ P.erase 547) ∧
    (∀ p ∈ P, ¬ r ^ 2 ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) := by
  have hb := h r hr3
  have cap : (∑ p ∈ P, (p + 1).factorization r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have pos : ∀ {p : ℕ}, r ∣ p + 1 → 0 < (p + 1).factorization r := fun hd =>
    hr.factorization_pos_of_dvd (by omega) hd
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hd
    by_contra hn
    rw [if_neg hn] at hb
    have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    have := pos hd
    omega
  · intro p hp hr2
    have h2 : 2 ≤ (p + 1).factorization r :=
      (hr.pow_dvd_iff_le_factorization (by omega)).mp hr2
    have hle := (single_le_sum (f := fun t : ℕ => (t + 1).factorization r)
      (fun _ _ => Nat.zero_le _) hp).trans cap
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

private lemma mersenne_no7_no31_bound (S : Finset ℕ) (h7 : 7 ∉ S) (h31 : 31 ∉ S)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k) :
    (∏ p ∈ S, (((p : ℚ) + 1) / (p - 1))) ≤ (64 / 63 : ℚ) * (2048 / 2047) := by
  classical
  let R := S.erase 127
  have hR8191 : ∀ p ∈ R, 8191 ≤ p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hp
    have h127 : p ≠ 127 := ne_of_mem_erase hp
    have hpS := mem_of_mem_erase hp
    obtain ⟨hpp, hp3, hk⟩ := hS p hpS
    exact ⟨mersenne_ge_8191 hpp hp3 (fun h => h7 (h ▸ hpS)) (fun h => h31 (h ▸ hpS)) h127 hk, hk⟩
  have hR_le : (∏ p ∈ R, (((p : ℚ) + 1) / (p - 1))) ≤ (2048 / 2047 : ℚ) := by
    exact (mersenne_tail_aux R.card R 8191 rfl (by decide) hR8191).trans (by norm_num)
  have hstep : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 1)) ≤
      (64 / 63 : ℚ) * ∏ p ∈ R, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h127 : 127 ∈ S
    · rw [← mul_prod_erase S _ h127]
      have : (((127 : ℕ) : ℚ) + 1) / ((127 : ℕ) - 1) = 64 / 63 := by norm_num
      rw [this]
    · change ∏ p ∈ S, _ ≤ (64 / 63 : ℚ) * ∏ p ∈ S.erase 127, _
      rw [erase_eq_of_notMem h127]
      have hnn : (0 : ℚ) ≤ ∏ p ∈ S, (((p : ℚ) + 1) / (p - 1)) :=
        prod_nonneg fun p hp => by
          have : (3 : ℚ) < p := by exact_mod_cast (hS p hp).2.1
          exact div_nonneg (by linarith) (by linarith)
      nlinarith
  exact hstep.trans (mul_le_mul_of_nonneg_left hR_le (by norm_num))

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

private lemma even_mul_of_odd_prime_dvd {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ p + 1) : ∃ t : ℕ, 1 ≤ t ∧ p + 1 = 2 * r * t := by
  have h2 : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  obtain ⟨t, ht⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hd
  exact ⟨t, by rcases t with _ | t <;> omega, ht⟩

private lemma child_5_ge_29 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h5 : 5 ∣ p + 1) (h19 : p ≠ 19) :
    29 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h5
  rcases t with _ | _ | _ | t
  · omega
  · have h : p = 9 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · omega
  · omega

private lemma child_5_non3_ge_79 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h5 : 5 ∣ p + 1) (h19 : p ≠ 19) (h3 : ¬ 3 ∣ p + 1) : 79 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h5
  by_contra hlt
  have ht8 : t < 8 := by omega
  interval_cases t <;> try omega
  · have h : p = 9 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 39 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 49 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 69 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_7_ge_41 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h7 : 7 ∣ p + 1) (h13 : p ≠ 13) :
    41 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h7
  rcases t with _ | _ | _ | t
  · omega
  · omega
  · have h : p = 27 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · omega

private lemma child_7_non3_ge_139 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h7 : 7 ∣ p + 1) (h13 : p ≠ 13) (h3 : ¬ 3 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) : 139 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h7
  by_contra hlt
  have ht10 : t < 10 := by omega
  interval_cases t <;> try omega
  · have h : p = 27 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 55 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 69 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 111 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_7_non3_non5_ge_223 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h7 : 7 ∣ p + 1) (h13 : p ≠ 13) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h13d : ¬ 13 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) :
    223 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h7
  by_contra hlt
  have ht16 : t < 16 := by omega
  interval_cases t <;> try omega
  · have h : p = 27 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 55 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 111 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 153 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_11_no43_ge_109 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h11 : 11 ∣ p + 1) (h43 : p ≠ 43) : 109 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h11
  by_contra hlt
  have ht5 : t < 5 := by omega
  interval_cases t <;> try omega
  · have h : p = 21 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 65 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 87 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_13_ge_103 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h13 : 13 ∣ p + 1) : 103 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h13
  by_contra hlt
  have ht4 : t < 4 := by omega
  interval_cases t <;> try omega
  · have h : p = 25 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 51 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 77 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_17_ge_67 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h17 : 17 ∣ p + 1) : 67 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h17
  rcases t with _ | _ | t
  · omega
  · have h : p = 33 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · omega

private lemma child_19_ge_37 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h19 : 19 ∣ p + 1) : 37 ≤ p := by
  have := two_mul_le_succ hp hp3 (by decide) (by decide) h19
  omega

private lemma child_31_no61_ge_433 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h31 : 31 ∣ p + 1) (h61 : p ≠ 61) : 433 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h31
  by_contra hlt
  have ht7 : t < 7 := by omega
  interval_cases t <;> try omega
  · have h : p = 123 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 185 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 247 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 309 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 371 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_43_ge_257 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h43 : 43 ∣ p + 1) : 257 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h43
  by_contra hlt
  have ht3 : t < 3 := by omega
  interval_cases t <;> try omega
  · have h : p = 85 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 171 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma child_61_ge_487 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h61 : 61 ∣ p + 1) : 487 ≤ p := by
  obtain ⟨t, ht1, ht⟩ := even_mul_of_odd_prime_dvd hp hp3 (by decide) (by decide) h61
  by_contra hlt
  have ht4 : t < 4 := by omega
  interval_cases t <;> try omega
  · have h : p = 121 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 243 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 365 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma S0_v3_eq {P : Finset ℕ}
    (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h23P : 23 ∈ P) (h137P : 137 ∈ P) (h547P : 547 ∈ P) :
    ∑ a ∈ ({5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ).filter (fun p => p ∈ P),
      (a + 1).factorization 3 =
    3 + (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) := by
  classical
  rw [sum_filter]
  simp only [sum_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (7 : ℕ) ∉ ({11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (11 : ℕ) ∉ ({13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (13 : ℕ) ∉ ({17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (17 : ℕ) ∉ ({19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (19 : ℕ) ∉ ({23, 31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (23 : ℕ) ∉ ({31, 43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (31 : ℕ) ∉ ({43, 61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (43 : ℕ) ∉ ({61, 137, 547} : Finset ℕ)),
    sum_insert (by decide : (61 : ℕ) ∉ ({137, 547} : Finset ℕ)),
    sum_insert (by decide : (137 : ℕ) ∉ ({547} : Finset ℕ)), sum_singleton]
  have v0 : ∀ n : ℕ, ¬ 3 ∣ n → n.factorization 3 = 0 := fun n hn =>
    Nat.factorization_eq_zero_of_not_dvd hn
  have e5 : (5 + 1 : ℕ).factorization 3 = 1 := by
    rw [show (5 + 1 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]; simp
  have e11 : (11 + 1 : ℕ).factorization 3 = 1 := by
    rw [show (11 + 1 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]; simp
  have e17 : (17 + 1 : ℕ).factorization 3 = 2 := by
    rw [show (17 + 1 : ℕ) = 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]; simp
  have e23 : (23 + 1 : ℕ).factorization 3 = 1 := by
    rw [show (23 + 1 : ℕ) = 2 ^ 3 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]; simp
  have e137 : (137 + 1 : ℕ).factorization 3 = 1 := by
    rw [show (137 + 1 : ℕ) = 46 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, v0 46 (by decide), Nat.prime_three.factorization]; simp
  rw [e5, e11, e17, e23, e137,
    v0 (7 + 1) (by decide), v0 (13 + 1) (by decide), v0 (19 + 1) (by decide),
    v0 (31 + 1) (by decide), v0 (43 + 1) (by decide), v0 (61 + 1) (by decide),
    v0 (547 + 1) (by decide)]
  simp only [h5P, h7P, h23P, h137P, h547P, ite_true, ite_self]
  omega

private lemma S0_prod_eq {P : Finset ℕ} {f : ℕ → ℚ} {c5 c7 : ℕ}
    (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h23P : 23 ∈ P) (h137P : 137 ∈ P) (h547P : 547 ∈ P)
    (h43_imp : 43 ∈ P → 11 ∈ P) (h61_imp : 61 ∈ P → 31 ∈ P)
    (hf5 : f 5 = (if 19 ∈ P then 1 else if c5 = 1 then 15 / 14 else 40 / 39))
    (hf7 : f 7 = (if 13 ∈ P then 1 else if c7 = 1 then 21 / 20 else if 19 ∈ P then 112 / 111 else 70 / 69))
    (hf11 : f 11 = (if 43 ∈ P then 1 else 55 / 54))
    (hf13 : f 13 = 52 / 51) (hf17 : f 17 = 34 / 33) (hf19 : f 19 = 19 / 18)
    (hf23 : f 23 = 1) (hf31 : f 31 = (if 61 ∈ P then 1 else 217 / 216))
    (hf43 : f 43 = 129 / 128) (hf61 : f 61 = 244 / 243)
    (hf137 : f 137 = 1) (hf547 : f 547 = 1) :
    (2188 / 4374 : ℚ) *
      (∏ a ∈ ({5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ).filter (fun p => p ∈ P),
        ((((a : ℚ) + 1) / a) * f a)) =
    (2048 / 2835 : ℚ) *
      (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) *
      (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
      (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
      (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) *
      (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) *
      (if 19 ∈ P then 1 else if c5 = 1 then (15 / 14 : ℚ) else (40 / 39)) *
      (if 13 ∈ P then 1 else if c7 = 1 then (21 / 20 : ℚ) else if 19 ∈ P then (112 / 111) else (70 / 69)) := by
  classical
  rw [prod_filter]
  simp only [prod_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (7 : ℕ) ∉ ({11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (11 : ℕ) ∉ ({13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (13 : ℕ) ∉ ({17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (17 : ℕ) ∉ ({19, 23, 31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (19 : ℕ) ∉ ({23, 31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (23 : ℕ) ∉ ({31, 43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (31 : ℕ) ∉ ({43, 61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (43 : ℕ) ∉ ({61, 137, 547} : Finset ℕ)),
    prod_insert (by decide : (61 : ℕ) ∉ ({137, 547} : Finset ℕ)),
    prod_insert (by decide : (137 : ℕ) ∉ ({547} : Finset ℕ)), prod_singleton,
    h5P, h7P, h23P, h137P, h547P, ite_true,
    hf5, hf7, hf11, hf13, hf17, hf19, hf23, hf31, hf43, hf61, hf137, hf547]
  have h11_fac : (if 11 ∈ P then (((11 : ℕ) : ℚ) + 1) / (11 : ℕ) * (if 43 ∈ P then 1 else 55 / 54) else 1) *
      (if 43 ∈ P then (((43 : ℕ) : ℚ) + 1) / (43 : ℕ) * (129 / 128) else 1) =
      (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) := by
    by_cases h11 : 11 ∈ P
    · by_cases h43 : 43 ∈ P <;> simp only [h11, h43, ite_true, ite_false] <;> norm_num
    · have h43 : 43 ∉ P := fun h => h11 (h43_imp h)
      simp only [h11, h43, ite_false]; norm_num
  have h31_fac : (if 31 ∈ P then (((31 : ℕ) : ℚ) + 1) / (31 : ℕ) * (if 61 ∈ P then 1 else 217 / 216) else 1) *
      (if 61 ∈ P then (((61 : ℕ) : ℚ) + 1) / (61 : ℕ) * (244 / 243) else 1) =
      (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) := by
    by_cases h31 : 31 ∈ P
    · by_cases h61 : 61 ∈ P <;> simp only [h31, h61, ite_true, ite_false] <;> norm_num
    · have h61 : 61 ∉ P := fun h => h31 (h61_imp h)
      simp only [h31, h61, ite_false]; norm_num
  have h13_fac : (if 13 ∈ P then (((13 : ℕ) : ℚ) + 1) / (13 : ℕ) * (52 / 51) else 1) =
      (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) := by split_ifs <;> norm_num
  have h17_fac : (if 17 ∈ P then (((17 : ℕ) : ℚ) + 1) / (17 : ℕ) * (34 / 33) else 1) =
      (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) := by split_ifs <;> norm_num
  have h19_fac : (if 19 ∈ P then (((19 : ℕ) : ℚ) + 1) / (19 : ℕ) * (19 / 18) else 1) =
      (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) := by split_ifs <;> norm_num
  rw [← h11_fac, ← h31_fac, ← h13_fac, ← h17_fac, ← h19_fac]
  push_cast
  ring

set_option maxHeartbeats 800000 in
private lemma peel_bound_fermat {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hbase : ({5, 7, 23, 137, 547} : Finset ℕ) ⊆ P)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 7)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P.erase 547 then 1 else 0)
    {q : ℕ} (hqP : q ∈ P) (hq3 : q % 3 = 2) (hqmod : q % 2097152 = 1) :
    ∃ c5 c7 : ℕ, c5 ≤ (if 19 ∈ P then 0 else 1) ∧ c7 ≤ (if 13 ∈ P then 0 else 1) ∧
    (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) + c5 + c7 ≤ 3 ∧
    (2188 / 4374 : ℚ) * (∏ p ∈ P, (((p : ℚ) + 1) / p)) ≤
      (2048 / 2835 : ℚ) * (2097154 / 2097152) * ((64 / 63 : ℚ) * (2048 / 2047)) *
      (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) *
      (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
      (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
      (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) *
      (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) *
      (if 19 ∈ P then 1 else if c5 = 1 then (15 / 14 : ℚ) else (40 / 39)) *
      (if 13 ∈ P then 1 else if c7 = 1 then (21 / 20 : ℚ) else if 19 ∈ P then (112 / 111) else (70 / 69)) *
      (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7) := by
  classical
  have h5P : 5 ∈ P := hbase (by decide)
  have h7P : 7 ∈ P := hbase (by decide)
  have h23P : 23 ∈ P := hbase (by decide)
  have h137P : 137 ∈ P := hbase (by decide)
  have h547P : 547 ∈ P := hbase (by decide)
  have hq_gt : 2097153 ≤ q := by
    have := (hP q hqP).2
    omega
  clear hqmod
  have hqne : q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 17 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 43 ∧ q ≠ 61 := by
    clear * - hq_gt; omega
  have hne_q : (23 ≠ q) ∧ (137 ≠ q) ∧ (547 ≠ q) := by clear * - hq_gt; omega
  have hqv3_fact : 1 ≤ (q + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q)
      (Nat.dvd_of_mod_eq_zero (by clear * - hq3; omega))
  have hq_notS : q ∉ ({5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ) := by
    intro hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h43_imp : 43 ∈ P → 11 ∈ P := fun h43 =>
    mem_of_mem_erase ((label_facts hlab (by decide) (by decide)).1 43 h43 (by decide))
  have h61_imp : 61 ∈ P → 31 ∈ P := fun h61 =>
    mem_of_mem_erase ((label_facts hlab (by decide) (by decide)).1 61 h61 (by decide))
  let S0 : Finset ℕ := ({5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 137, 547} : Finset ℕ).filter (fun p => p ∈ P)
  let A : Finset ℕ := insert q S0
  let T : Finset ℕ := P \ A
  have hq_notS0 : q ∉ S0 := fun h => hq_notS (mem_filter.mp h).1
  have hAP : A ⊆ P := insert_subset hqP (fun x hx => (mem_filter.mp hx).2)
  have hTP : T ⊆ P := sdiff_subset
  have hsplitPT : (∏ p ∈ T, (((p : ℚ) + 1) / p)) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) =
      ∏ p ∈ P, (((p : ℚ) + 1) / p) := prod_sdiff hAP
  have huniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q' ∈ T, r ∣ p + 1 → r ∣ q' + 1 → p = q' := fun r hr p hp q' hq' =>
    (label_facts hlab (hP r (hTP hr)).1 (hP r (hTP hr)).2).2.2 p (hTP hp) q' (hTP hq')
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
    rw [← h1, ← h2]; ring
  have hchoice : ∀ p, ∃ a, p ∈ N → a ∈ A ∧ a ∣ p + 1 := by
    intro p
    by_cases h : p ∈ N
    · obtain ⟨a, haA, had⟩ := (mem_filter.mp h).2
      exact ⟨a, fun _ => ⟨haA, had⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose g hg using hchoice
  have hginj : Set.InjOn g (N : Set ℕ) := by
    intro p hp p' hp' heq
    have haA := (hg p hp).1
    have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    have hp'T : p' ∈ T := (mem_filter.mp (mem_filter.mp hp').1).1
    exact (label_facts hlab (hP _ (hAP haA)).1 (hP _ (hAP haA)).2).2.2 p (hTP hpT) p' (hTP hp'T)
      (hg p hp).2 (heq ▸ (hg p' hp').2)
  have hgimg : N.image g ⊆ A := by
    intro a ha
    obtain ⟨p, hpN, rfl⟩ := mem_image.mp ha
    exact (hg p hpN).1
  let N5 := N.filter (fun p => g p = 5 ∧ 3 ∣ p + 1)
  let N7 := N.filter (fun p => g p = 7 ∧ 3 ∣ p + 1)
  let c5 : ℕ := if N5.Nonempty then 1 else 0
  let c7 : ℕ := if N7.Nonempty then 1 else 0
  have hc5_le : c5 ≤ if 19 ∈ P then 0 else 1 := by
    by_cases h19 : 19 ∈ P
    · rw [if_pos h19]
      dsimp only [c5]
      rw [if_neg]
      rintro ⟨p, hpN5⟩
      obtain ⟨hpN, hg5, _⟩ := mem_filter.mp hpN5
      have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hpN).1).1
      have h5d : 5 ∣ p + 1 := hg5 ▸ (hg p hpN).2
      have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p (hTP hpT) 19 h19 h5d (by decide)
      rw [hpeq] at hpT
      exact (mem_sdiff.mp hpT).2 (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h19⟩))
    · rw [if_neg h19]; dsimp only [c5]; split_ifs <;> omega
  have hc7_le : c7 ≤ if 13 ∈ P then 0 else 1 := by
    by_cases h13 : 13 ∈ P
    · rw [if_pos h13]
      dsimp only [c7]
      rw [if_neg]
      rintro ⟨p, hpN7⟩
      obtain ⟨hpN, hg7, _⟩ := mem_filter.mp hpN7
      have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hpN).1).1
      have h7d : 7 ∣ p + 1 := hg7 ▸ (hg p hpN).2
      have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p (hTP hpT) 13 h13 h7d (by decide)
      rw [hpeq] at hpT
      exact (mem_sdiff.mp hpT).2 (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h13⟩))
    · rw [if_neg h13]; dsimp only [c7]; split_ifs <;> omega
  -- Helper: compute v3 on A and N5, N7, L3!
  have hA_v3 : 4 + (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) ≤
      ∑ a ∈ A, (a + 1).factorization 3 := by
    rw [sum_insert hq_notS0]
    have hqv3 : 1 ≤ (q + 1).factorization 3 := hqv3_fact
    have hS0_v3 := S0_v3_eq h5P h7P h23P h137P h547P
    change 4 + (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) ≤
      (q + 1).factorization 3 + ∑ a ∈ S0, (a + 1).factorization 3
    dsimp only [S0]
    omega
  have hN5_sub : N5 ⊆ T := fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hN7_sub : N7 ⊆ T := fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hL3_sub : L3 ⊆ T := fun p hp => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
  have hdisj57 : Disjoint N5 N7 := disjoint_left.mpr fun p h1 h2 => by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hdisj57L : Disjoint (N5 ∪ N7) L3 := disjoint_left.mpr fun p h1 h2 => by
    have hpN : p ∈ N := by
      rcases mem_union.mp h1 with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 hpN
  have hdisjA : Disjoint (N5 ∪ N7 ∪ L3) A := disjoint_left.mpr fun p h1 h2 => by
    have hpT : p ∈ T := by
      rcases mem_union.mp h1 with h1' | h3'
      · rcases mem_union.mp h1' with h | h
        · exact hN5_sub h
        · exact hN7_sub h
      · exact hL3_sub h3'
    exact (mem_sdiff.mp hpT).2 h2
  have hsubAll : N5 ∪ N7 ∪ L3 ∪ A ⊆ P :=
    union_subset (union_subset (union_subset (hN5_sub.trans hTP) (hN7_sub.trans hTP)) (hL3_sub.trans hTP)) hAP
  have hsumAll := (sum_le_sum_of_subset_of_nonneg (f := fun p => (p + 1).factorization 3) hsubAll
    (fun _ _ _ => Nat.zero_le _)).trans h3
  rw [sum_union hdisjA, sum_union hdisj57L, sum_union hdisj57] at hsumAll
  have hc5_sum : c5 ≤ ∑ p ∈ N5, (p + 1).factorization 3 := by
    dsimp only [c5]
    split_ifs with hne
    · obtain ⟨p, hp⟩ := hne
      have hpos : 1 ≤ (p + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2.2
      exact hpos.trans (single_le_sum (f := fun x => (x + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp)
    · omega
  have hc7_sum : c7 ≤ ∑ p ∈ N7, (p + 1).factorization 3 := by
    dsimp only [c7]
    split_ifs with hne
    · obtain ⟨p, hp⟩ := hne
      have hpos : 1 ≤ (p + 1).factorization 3 :=
        Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2.2
      exact hpos.trans (single_le_sum (f := fun x => (x + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp)
    · omega
  have hL3_sum : L3.card ≤ ∑ p ∈ L3, (p + 1).factorization 3 := by
    calc L3.card = ∑ _p ∈ L3, 1 := by simp
      _ ≤ ∑ p ∈ L3, (p + 1).factorization 3 :=
          sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
  have hbudget_ok : (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) + c5 + c7 ≤ 3 := by omega
  have hL3_card : L3.card ≤ 3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7 := by omega
  refine ⟨c5, c7, hc5_le, hc7_le, hbudget_ok, ?_⟩
  -- Define boundA for each a ∈ A.
  let boundA : ℕ → ℚ := fun a =>
    if a = 5 then (if 19 ∈ P then 1 else if c5 = 1 then 15 / 14 else 40 / 39)
    else if a = 7 then (if 13 ∈ P then 1 else if c7 = 1 then 21 / 20 else if 19 ∈ P then 112 / 111 else 70 / 69)
    else if a = 11 then (if 43 ∈ P then 1 else 55 / 54)
    else if a = 13 then 52 / 51
    else if a = 17 then 34 / 33
    else if a = 19 then 19 / 18
    else if a = 31 then (if 61 ∈ P then 1 else 217 / 216)
    else if a = 43 then 129 / 128
    else if a = 61 then 244 / 243
    else if a = q then 2097153 / 2097152
    else 1
  have hB1_all : ∀ a, (1 : ℚ) ≤ boundA a := fun a => by
    dsimp only [boundA]
    by_cases h5 : a = 5; · rw [if_pos h5]; split_ifs <;> norm_num
    rw [if_neg h5]; by_cases h7 : a = 7; · rw [if_pos h7]; split_ifs <;> norm_num
    rw [if_neg h7]; by_cases h11 : a = 11; · rw [if_pos h11]; split_ifs <;> norm_num
    rw [if_neg h11]; by_cases h13 : a = 13; · rw [if_pos h13]; norm_num
    rw [if_neg h13]; by_cases h17 : a = 17; · rw [if_pos h17]; norm_num
    rw [if_neg h17]; by_cases h19 : a = 19; · rw [if_pos h19]; norm_num
    rw [if_neg h19]; by_cases h31 : a = 31; · rw [if_pos h31]; split_ifs <;> norm_num
    rw [if_neg h31]; by_cases h43 : a = 43; · rw [if_pos h43]; norm_num
    rw [if_neg h43]; by_cases h61 : a = 61; · rw [if_pos h61]; norm_num
    rw [if_neg h61]; by_cases hq : a = q; · rw [if_pos hq]; norm_num
    rw [if_neg hq]
  have hN_le : (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) ≤ ∏ a ∈ A, boundA a := by
    have hterm : ∀ p ∈ N, (((p : ℚ) + 1) / (p - 1)) ≤ boundA (g p) := by
      intro p hpN
      have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hpN).1).1
      have hpP : p ∈ P := hTP hpT
      have hpp := (hP p hpP).1
      have hp3 := (hP p hpP).2
      have hpnotA : p ∉ A := (mem_sdiff.mp hpT).2
      have haA := (hg p hpN).1
      have had := (hg p hpN).2
      rcases mem_insert.mp haA with hgq | haS0
      · rw [hgq] at had ⊢
        simp only [boundA, hqne.1, hqne.2.1, hqne.2.2.1, hqne.2.2.2.1, hqne.2.2.2.2.1,
          hqne.2.2.2.2.2.1, hqne.2.2.2.2.2.2.1, hqne.2.2.2.2.2.2.2.1, hqne.2.2.2.2.2.2.2.2, ite_false, ite_true]
        have h2q := two_mul_le_succ hpp hp3 (hP q hqP).1 (hP q hqP).2 had
        exact (B_anti (by decide) (by clear * - hq_gt h2q; omega : 4194305 ≤ p)).trans (by norm_num)
      · have ha_mem := (mem_filter.mp haS0).1
        simp only [mem_insert, mem_singleton] at ha_mem
        rcases ha_mem with h5 | h7 | h11 | h13 | h17 | h19 | h23 | h31 | h43 | h61 | h137 | h547
        · -- g p = 5
          have hg5 : g p = 5 := h5
          rw [h5] at had ⊢
          by_cases h19 : 19 ∈ P
          · exfalso
            have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p hpP 19 h19 had (by decide)
            rw [hpeq] at hpnotA
            exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h19⟩))
          · have hp19 : p ≠ 19 := fun h => h19 (h ▸ hpP)
            simp only [boundA, ite_true, h19, ite_false]
            by_cases hc5_1 : c5 = 1
            · rw [if_pos hc5_1]
              exact (B_anti (by decide) (child_5_ge_29 hpp hp3 had hp19)).trans (by norm_num)
            · rw [if_neg hc5_1]
              have hno3 : ¬ 3 ∣ p + 1 := fun h3d => by
                have hne : N5.Nonempty := ⟨p, mem_filter.mpr ⟨hpN, hg5, h3d⟩⟩
                exact hc5_1 (by dsimp only [c5]; rw [if_pos hne])
              exact (B_anti (by decide) (child_5_non3_ge_79 hpp hp3 had hp19 hno3)).trans (by norm_num)
        · -- g p = 7
          have hg7 : g p = 7 := h7
          rw [h7] at had ⊢
          by_cases h13 : 13 ∈ P
          · exfalso
            have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p hpP 13 h13 had (by decide)
            rw [hpeq] at hpnotA
            exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h13⟩))
          · have hp13 : p ≠ 13 := fun h => h13 (h ▸ hpP)
            simp only [boundA, show (7 : ℕ) ≠ 5 by decide, ite_false, ite_true, h13]
            by_cases hc7_1 : c7 = 1
            · rw [if_pos hc7_1]
              exact (B_anti (by decide) (child_7_ge_41 hpp hp3 had hp13)).trans (by norm_num)
            · rw [if_neg hc7_1]
              have hno3 : ¬ 3 ∣ p + 1 := fun h3d => by
                have hne : N7.Nonempty := ⟨p, mem_filter.mpr ⟨hpN, hg7, h3d⟩⟩
                exact hc7_1 (by dsimp only [c7]; rw [if_pos hne])
              have h49 : ¬ 7 ^ 2 ∣ p + 1 := (label_facts hlab (by decide) (by decide)).2.1 p hpP
              by_cases h19 : 19 ∈ P
              · rw [if_pos h19]
                have hno5 : ¬ 5 ∣ p + 1 := fun h5d => by
                  have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p hpP 19 h19 h5d (by decide)
                  rw [hpeq] at hpnotA
                  exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h19⟩))
                have hno13 : ¬ 13 ∣ p + 1 := fun h13d =>
                  h13 (mem_of_mem_erase ((label_facts hlab (by decide) (by decide)).1 p hpP h13d))
                exact (B_anti (by decide) (child_7_non3_non5_ge_223 hpp hp3 had hp13 hno3 hno5 hno13 h49)).trans (by norm_num)
              · rw [if_neg h19]
                exact (B_anti (by decide) (child_7_non3_ge_139 hpp hp3 had hp13 hno3 h49)).trans (by norm_num)
        · -- g p = 11
          rw [h11] at had ⊢
          by_cases h43 : 43 ∈ P
          · exfalso
            have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p hpP 43 h43 had (by decide)
            rw [hpeq] at hpnotA
            exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h43⟩))
          · have hp43 : p ≠ 43 := fun h => h43 (h ▸ hpP)
            simp only [boundA, show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 7 by decide, ite_false, ite_true, h43]
            exact (B_anti (by decide) (child_11_no43_ge_109 hpp hp3 had hp43)).trans (by norm_num)
        · -- g p = 13
          rw [h13] at had ⊢
          simp only [boundA, show (13 : ℕ) ≠ 5 by decide, show (13 : ℕ) ≠ 7 by decide,
            show (13 : ℕ) ≠ 11 by decide, ite_false, ite_true]
          exact (B_anti (by decide) (child_13_ge_103 hpp hp3 had)).trans (by norm_num)
        · -- g p = 17
          rw [h17] at had ⊢
          simp only [boundA, show (17 : ℕ) ≠ 5 by decide, show (17 : ℕ) ≠ 7 by decide,
            show (17 : ℕ) ≠ 11 by decide, show (17 : ℕ) ≠ 13 by decide, ite_false, ite_true]
          exact (B_anti (by decide) (child_17_ge_67 hpp hp3 had)).trans (by norm_num)
        · -- g p = 19
          rw [h19] at had ⊢
          simp only [boundA, show (19 : ℕ) ≠ 5 by decide, show (19 : ℕ) ≠ 7 by decide,
            show (19 : ℕ) ≠ 11 by decide, show (19 : ℕ) ≠ 13 by decide,
            show (19 : ℕ) ≠ 17 by decide, ite_false, ite_true]
          exact (B_anti (by decide) (child_19_ge_37 hpp hp3 had)).trans (by norm_num)
        · -- g p = 23 (impossible: covered by 137)
          exfalso
          rw [h23] at had
          have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p hpP 137 h137P had (by decide)
          rw [hpeq] at hpnotA
          exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h137P⟩))
        · -- g p = 31
          rw [h31] at had ⊢
          by_cases h61 : 61 ∈ P
          · exfalso
            have hpeq := (label_facts hlab (by decide) (by decide)).2.2 p hpP 61 h61 had (by decide)
            rw [hpeq] at hpnotA
            exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h61⟩))
          · have hp61 : p ≠ 61 := fun h => h61 (h ▸ hpP)
            simp only [boundA, show (31 : ℕ) ≠ 5 by decide, show (31 : ℕ) ≠ 7 by decide,
              show (31 : ℕ) ≠ 11 by decide, show (31 : ℕ) ≠ 13 by decide,
              show (31 : ℕ) ≠ 17 by decide, show (31 : ℕ) ≠ 19 by decide, ite_false, ite_true, h61]
            exact (B_anti (by decide) (child_31_no61_ge_433 hpp hp3 had hp61)).trans (by norm_num)
        · -- g p = 43
          rw [h43] at had ⊢
          simp only [boundA, show (43 : ℕ) ≠ 5 by decide, show (43 : ℕ) ≠ 7 by decide,
            show (43 : ℕ) ≠ 11 by decide, show (43 : ℕ) ≠ 13 by decide,
            show (43 : ℕ) ≠ 17 by decide, show (43 : ℕ) ≠ 19 by decide,
            show (43 : ℕ) ≠ 31 by decide, ite_false, ite_true]
          exact (B_anti (by decide) (child_43_ge_257 hpp hp3 had)).trans (by norm_num)
        · -- g p = 61
          rw [h61] at had ⊢
          simp only [boundA, show (61 : ℕ) ≠ 5 by decide, show (61 : ℕ) ≠ 7 by decide,
            show (61 : ℕ) ≠ 11 by decide, show (61 : ℕ) ≠ 13 by decide,
            show (61 : ℕ) ≠ 17 by decide, show (61 : ℕ) ≠ 19 by decide,
            show (61 : ℕ) ≠ 31 by decide, show (61 : ℕ) ≠ 43 by decide, ite_false, ite_true]
          exact (B_anti (by decide) (child_61_ge_487 hpp hp3 had)).trans (by norm_num)
        · -- g p = 137 (impossible: covered by 547)
          exfalso
          rw [h137] at had
          have hpeq := (label_facts hlab (by norm_num) (by decide)).2.2 p hpP 547 h547P had (by decide)
          rw [hpeq] at hpnotA
          exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h547P⟩))
        · -- g p = 547 (impossible: 547 ∉ P.erase 547)
          exfalso
          rw [h547] at had
          have := (label_facts hlab (by norm_num) (by decide)).1 p hpP had
          exact (mem_erase.mp this).1 rfl
    have hN0 : ∀ p ∈ N, (0 : ℚ) ≤ (((p : ℚ) + 1) / (p - 1)) := fun p hpN => by
      have hp3 : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_filter.mp hpN).1).1)).2
      exact div_nonneg (by linarith) (by linarith)
    calc ∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))
        ≤ ∏ p ∈ N, boundA (g p) := prod_le_prod hN0 hterm
      _ = ∏ a ∈ N.image g, boundA a := (prod_image fun x hx y hy h => hginj hx hy h).symm
      _ ≤ ∏ a ∈ A, boundA a := by
          rw [← prod_sdiff hgimg]
          have h1 : (1 : ℚ) ≤ ∏ a ∈ A \ N.image g, boundA a :=
            one_le_prod fun a _ => hB1_all a
          have h0 : (0 : ℚ) ≤ ∏ a ∈ N.image g, boundA a :=
            prod_nonneg fun a _ => le_trans zero_le_one (hB1_all a)
          nlinarith
  -- Combine A and boundA.
  have hA_comb : (2188 / 4374 : ℚ) * ((∏ a ∈ A, (((a : ℚ) + 1) / a)) * (∏ a ∈ A, boundA a)) ≤
      (2048 / 2835 : ℚ) * (2097154 / 2097152) *
      (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) *
      (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
      (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
      (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) *
      (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) *
      (if 19 ∈ P then 1 else if c5 = 1 then (15 / 14 : ℚ) else (40 / 39)) *
      (if 13 ∈ P then 1 else if c7 = 1 then (21 / 20 : ℚ) else if 19 ∈ P then (112 / 111) else (70 / 69)) := by
    rw [← prod_mul_distrib, prod_insert hq_notS0]
    have hq_fac : (((q : ℚ) + 1) / q) * boundA q ≤ 2097154 / 2097152 := by
      simp only [boundA, hqne.1, hqne.2.1, hqne.2.2.1, hqne.2.2.2.1, hqne.2.2.2.2.1,
        hqne.2.2.2.2.2.1, hqne.2.2.2.2.2.2.1, hqne.2.2.2.2.2.2.2.1, hqne.2.2.2.2.2.2.2.2, ite_false, ite_true]
      have hq_q : (2097153 : ℚ) ≤ q := by exact_mod_cast hq_gt
      have h1 : ((q : ℚ) + 1) / q ≤ 2097154 / 2097153 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc (((q : ℚ) + 1) / q) * (2097153 / 2097152)
          ≤ (2097154 / 2097153) * (2097153 / 2097152) := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = 2097154 / 2097152 := by norm_num
    have hS0_eq := S0_prod_eq (f := boundA) (c5 := c5) (c7 := c7) h5P h7P h23P h137P h547P h43_imp h61_imp
      (by dsimp only [boundA]; rw [if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg hne_q.1])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg hne_q.2.1])
      (by dsimp only [boundA]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg hne_q.2.2])
    have hS0_nn : (0 : ℚ) ≤ (2188 / 4374 : ℚ) * (∏ a ∈ S0, ((((a : ℚ) + 1) / a) * boundA a)) := by
      refine mul_nonneg (by norm_num) (prod_nonneg fun a ha => ?_)
      have ha3 : (3 : ℚ) < a := by exact_mod_cast (hP a (mem_filter.mp ha).2).2
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (le_trans zero_le_one (hB1_all a))
    calc (2188 / 4374 : ℚ) * (((((q : ℚ) + 1) / q) * boundA q) * ∏ a ∈ S0, ((((a : ℚ) + 1) / a) * boundA a))
        = ((((q : ℚ) + 1) / q) * boundA q) * ((2188 / 4374 : ℚ) * ∏ a ∈ S0, ((((a : ℚ) + 1) / a) * boundA a)) := by ring
      _ ≤ (2097154 / 2097152) * ((2188 / 4374 : ℚ) * ∏ a ∈ S0, ((((a : ℚ) + 1) / a) * boundA a)) :=
          mul_le_mul_of_nonneg_right hq_fac hS0_nn
      _ = _ := by rw [hS0_eq]; ring
  -- Bound on R, M, L3.
  have hR_no : ∀ p ∈ R, ∀ r : ℕ, r.Prime → 3 < r → ¬ r ∣ p + 1 := by
    intro p hpR r hrp hr3 hrd
    obtain ⟨hpL, hpnotN⟩ := mem_sdiff.mp hpR
    obtain ⟨hpT, hpnoT⟩ := mem_filter.mp hpL
    have hrP : r ∈ P := mem_of_mem_erase ((label_facts hlab hrp hr3).1 p (hTP hpT) hrd)
    by_cases hrA : r ∈ A
    · exact hpnotN (mem_filter.mpr ⟨hpL, r, hrA, hrd⟩)
    · exact hpnoT r (mem_sdiff.mpr ⟨hrP, hrA⟩) hrd
  have hM_spec : ∀ p ∈ M, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hpM
    obtain ⟨hpR, hno3⟩ := mem_filter.mp hpM
    have hpP : p ∈ P := hTP (mem_filter.mp (mem_sdiff.mp hpR).1).1
    refine ⟨(hP p hpP).1, (hP p hpP).2, two_pow_of_only_two (Nat.succ_pos p) fun r hrp hr2 hrd => ?_⟩
    by_cases hr3 : r = 3
    · exact hno3 (hr3 ▸ hrd)
    · have hr2le := hrp.two_le
      exact hR_no p hpR r hrp (by clear * - hr2le hr2 hr3; omega) hrd
  have h7notM : 7 ∉ M := fun h =>
    (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1).2
      (mem_insert_of_mem (mem_filter.mpr ⟨by decide, h7P⟩))
  have h31notM : 31 ∉ M := fun h => by
    have hpT : 31 ∈ T := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
    exact (mem_sdiff.mp hpT).2 (mem_insert_of_mem (mem_filter.mpr ⟨by decide, hTP hpT⟩))
  have hM_le := mersenne_no7_no31_bound M h7notM h31notM hM_spec
  have hL3_47 : ∀ p ∈ L3, 47 ≤ p := by
    intro p hpL3
    obtain ⟨hpR, h3d⟩ := mem_filter.mp hpL3
    have hpT : p ∈ T := (mem_filter.mp (mem_sdiff.mp hpR).1).1
    have hpP : p ∈ P := hTP hpT
    have hpnotA : p ∉ A := (mem_sdiff.mp hpT).2
    have h5 : p ≠ 5 := fun h => by subst h; exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, hpP⟩))
    have h11 : p ≠ 11 := fun h => by subst h; exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, hpP⟩))
    have h17 : p ≠ 17 := fun h => by subst h; exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, hpP⟩))
    have h23 : p ≠ 23 := fun h => by subst h; exact hpnotA (mem_insert_of_mem (mem_filter.mpr ⟨by decide, hpP⟩))
    exact l3_ge_47 (hP p hpP).1 (hP p hpP).2 h5 h11 h17 h23 h3d (hR_no p hpR)
  have hL3_le : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) ≤
      (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7) := by
    have h1 : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) ≤ ∏ _p ∈ L3, (24 / 23 : ℚ) := by
      refine prod_le_prod (fun p hp => by
        have : (47 : ℚ) ≤ p := by exact_mod_cast hL3_47 p hp
        exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
      exact (B_anti (by decide) (hL3_47 p hp)).trans (by norm_num)
    rw [prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hL3_card)
  -- Assemble final product.
  have hA0 : (0 : ℚ) ≤ ∏ a ∈ A, (((a : ℚ) + 1) / a) := prod_nonneg fun a ha => by
    have : (3 : ℚ) < a := by exact_mod_cast (hP a (hAP ha)).2
    exact div_nonneg (by linarith) (by linarith)
  have hM0 : (0 : ℚ) ≤ ∏ p ∈ M, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1)).2
    exact div_nonneg (by linarith) (by linarith)
  have hL30 : (0 : ℚ) ≤ ∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (47 : ℚ) ≤ p := by exact_mod_cast hL3_47 p hp
    exact div_nonneg (by linarith) (by linarith)
  have hN_bound0 : (0 : ℚ) ≤ ∏ a ∈ A, boundA a :=
    prod_nonneg fun a _ => le_trans zero_le_one (hB1_all a)
  have hpow0 : (0 : ℚ) ≤ (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7) := by
    positivity
  rw [← hsplitPT]
  calc (2188 / 4374 : ℚ) * ((∏ p ∈ T, (((p : ℚ) + 1) / p)) * (∏ a ∈ A, (((a : ℚ) + 1) / a)))
      ≤ (2188 / 4374 : ℚ) * ((∏ p ∈ L, (((p : ℚ) + 1) / (p - 1))) * (∏ a ∈ A, (((a : ℚ) + 1) / a))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT_le hA0) (by norm_num)
    _ = (2188 / 4374 : ℚ) * (((∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) *
          (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1)))) * (∏ a ∈ A, (((a : ℚ) + 1) / a))) := by
        rw [hL_split]
    _ ≤ (2188 / 4374 : ℚ) * (((∏ a ∈ A, boundA a) * ((64 / 63 : ℚ) * (2048 / 2047)) *
          (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7)) *
          (∏ a ∈ A, (((a : ℚ) + 1) / a))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hA0) (by norm_num)
        exact mul_le_mul (mul_le_mul hN_le hM_le hM0 hN_bound0) hL3_le hL30 (mul_nonneg hN_bound0 (by norm_num))
    _ = ((2188 / 4374 : ℚ) * ((∏ a ∈ A, (((a : ℚ) + 1) / a)) * (∏ a ∈ A, boundA a))) *
          (((64 / 63 : ℚ) * (2048 / 2047)) *
          (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7)) := by
        ring
    _ ≤ ((2048 / 2835 : ℚ) * (2097154 / 2097152) *
          (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) *
          (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
          (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
          (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) *
          (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) *
          (if 19 ∈ P then 1 else if c5 = 1 then (15 / 14 : ℚ) else (40 / 39)) *
          (if 13 ∈ P then 1 else if c7 = 1 then (21 / 20 : ℚ) else if 19 ∈ P then (112 / 111) else (70 / 69))) *
          (((64 / 63 : ℚ) * (2048 / 2047)) *
          (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7)) :=
        mul_le_mul_of_nonneg_right hA_comb (mul_nonneg (by norm_num) hpow0)
    _ = _ := by ring

private lemma gap_of_ratio_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hratio : (2188 / 4374 : ℚ) * (∏ p ∈ P, (((p : ℚ) + 1) / p)) ≤ 995 / 1000) :
    (2 ^ 256 + 1) * 2188 * (∏ p ∈ P, (p + 1)) < 2 ^ 256 * 4374 * ∏ p ∈ P, p := by
  have hPpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p hp).2
    linarith
  rw [prod_div_distrib] at hratio
  have hmul : 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) ≤ (995 / 1000 : ℚ) * (4374 * ∏ p ∈ P, (p : ℚ)) := by
    have h1 := (div_le_iff₀ hPpos).mp (show (2188 / 4374 : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) ≤ 995 / 1000 by
      simpa [mul_div_assoc] using hratio)
    linarith
  have hstrict : ((2 : ℚ) ^ 256 + 1) * 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) <
      (2 : ℚ) ^ 256 * 4374 * ∏ p ∈ P, (p : ℚ) := by
    have hcoeff : ((2 : ℚ) ^ 256 + 1) * (995 / 1000) < (2 : ℚ) ^ 256 := by norm_num
    have h4374 : (0 : ℚ) < 4374 * ∏ p ∈ P, (p : ℚ) := by linarith
    calc ((2 : ℚ) ^ 256 + 1) * 2188 * (∏ p ∈ P, ((p : ℚ) + 1))
        = ((2 : ℚ) ^ 256 + 1) * (2188 * ∏ p ∈ P, ((p : ℚ) + 1)) := by ring
      _ ≤ ((2 : ℚ) ^ 256 + 1) * ((995 / 1000 : ℚ) * (4374 * ∏ p ∈ P, (p : ℚ))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (((2 : ℚ) ^ 256 + 1) * (995 / 1000)) * (4374 * ∏ p ∈ P, (p : ℚ)) := by ring
      _ < (2 : ℚ) ^ 256 * (4374 * ∏ p ∈ P, (p : ℚ)) := mul_lt_mul_of_pos_right hcoeff h4374
      _ = (2 : ℚ) ^ 256 * 4374 * ∏ p ∈ P, (p : ℚ) := by ring
  exact_mod_cast (show (((2 ^ 256 + 1) * 2188 * (∏ p ∈ P, (p + 1)) : ℕ) : ℚ) <
      ((2 ^ 256 * 4374 * ∏ p ∈ P, p : ℕ) : ℚ) by push_cast; norm_num at hstrict ⊢; exact hstrict)

private lemma close_two_missing {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hbase : ({5, 7, 23, 137, 547} : Finset ℕ) ⊆ P)
    (hdvd : ∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (hq : ∃ q ∈ P, q < 2 ^ 258 ∧ q % 3 = 2 ∧ q % 2097152 = 1 ∧
      ∃ t : ℕ, 20 ≤ t ∧ t ≤ 256 ∧ q ∣ 2 ^ (2 ^ t) + 1)
    (hmiss : (11 ∉ P ∧ 13 ∉ P) ∨ (11 ∉ P ∧ 19 ∉ P) ∨ (13 ∉ P ∧ 19 ∉ P)) :
    (2 ^ 256 + 1) * 2188 * (∏ p ∈ P, (p + 1)) < 2 ^ 256 * 4374 * ∏ p ∈ P, p := by
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨h3, hlab⟩ := budget_of_dvd hP ha
  obtain ⟨q, hqP, _, hq3, hqmod, _⟩ := hq
  obtain ⟨c5, c7, hc5, hc7, hbud, hbound⟩ := peel_bound_fermat hP hbase h3 hlab hqP hq3 hqmod
  apply gap_of_ratio_le hP
  refine hbound.trans ?_
  have h11_le : (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) ≤
      if 11 ∈ P then 9 / 8 else 1 := by
    split_ifs <;> norm_num
  have h31_le : (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) ≤
      256 / 243 := by
    split_ifs <;> norm_num
  have hstep :
      (2048 / 2835 : ℚ) * (2097154 / 2097152) * ((64 / 63 : ℚ) * (2048 / 2047)) *
      (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) *
      (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
      (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
      (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) *
      (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) *
      (if 19 ∈ P then 1 else if c5 = 1 then (15 / 14 : ℚ) else (40 / 39)) *
      (if 13 ∈ P then 1 else if c7 = 1 then (21 / 20 : ℚ) else if 19 ∈ P then (112 / 111) else (70 / 69)) *
      (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7) ≤
      (2048 / 2835 : ℚ) * (2097154 / 2097152) * ((64 / 63 : ℚ) * (2048 / 2047)) *
      (if 11 ∈ P then (9 / 8 : ℚ) else 1) *
      (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
      (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
      (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) *
      (256 / 243 : ℚ) *
      (if 19 ∈ P then 1 else if c5 = 1 then (15 / 14 : ℚ) else (40 / 39)) *
      (if 13 ∈ P then 1 else if c7 = 1 then (21 / 20 : ℚ) else if 19 ∈ P then (112 / 111) else (70 / 69)) *
      (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7) := by
    have hnn_mid : (0 : ℚ) ≤ (if 13 ∈ P then (14 / 13 : ℚ) * (52 / 51) else 1) *
        (if 17 ∈ P then (18 / 17 : ℚ) * (34 / 33) else 1) *
        (if 19 ∈ P then (20 / 19 : ℚ) * (19 / 18) else 1) := by split_ifs <;> norm_num
    have hnn_end : (0 : ℚ) ≤ (if 19 ∈ P then (1 : ℚ) else if c5 = 1 then 15 / 14 else 40 / 39) *
        (if 13 ∈ P then 1 else if c7 = 1 then 21 / 20 else if 19 ∈ P then 112 / 111 else 70 / 69) *
        (24 / 23 : ℚ) ^ (3 - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) - c5 - c7) := by
      refine mul_nonneg (mul_nonneg ?_ ?_) (by positivity) <;> split_ifs <;> norm_num
    have h11_nn : (0 : ℚ) ≤ if 11 ∈ P then (9 / 8 : ℚ) else 1 := by split_ifs <;> norm_num
    have h31_nn : (0 : ℚ) ≤ if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1 := by
      split_ifs <;> norm_num
    have hprod_le : (if 11 ∈ P then (12 / 11 : ℚ) * (if 43 ∈ P then (44 / 43) * (129 / 128) else (55 / 54)) else 1) *
        (if 31 ∈ P then (32 / 31 : ℚ) * (if 61 ∈ P then (62 / 61) * (244 / 243) else (217 / 216)) else 1) ≤
        (if 11 ∈ P then (9 / 8 : ℚ) else 1) * (256 / 243 : ℚ) :=
      mul_le_mul h11_le h31_le h31_nn h11_nn
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℚ) ≤ (2048 / 2835 : ℚ) * (2097154 / 2097152) * ((64 / 63 : ℚ) * (2048 / 2047)))) (mul_nonneg hnn_mid hnn_end)
    linarith
  refine hstep.trans ?_
  have hc5_cases : c5 = 0 ∨ c5 = 1 := by
    have : c5 ≤ 1 := hc5.trans (by split_ifs <;> decide)
    omega
  have hc7_cases : c7 = 0 ∨ c7 = 1 := by
    have : c7 ≤ 1 := hc7.trans (by split_ifs <;> decide)
    omega
  rcases hmiss with ⟨h11, h13⟩ | ⟨h11, h19⟩ | ⟨h13, h19⟩
  · by_cases h17 : 17 ∈ P <;> by_cases h19 : 19 ∈ P <;> rcases hc5_cases with rfl | rfl <;> rcases hc7_cases with rfl | rfl <;>
      simp only [h11, h13, h17, h19, ite_true, ite_false] at hc5 hc7 hbud ⊢ <;>
      first | omega | norm_num
  · by_cases h13 : 13 ∈ P <;> by_cases h17 : 17 ∈ P <;> rcases hc5_cases with rfl | rfl <;> rcases hc7_cases with rfl | rfl <;>
      simp only [h11, h13, h17, h19, ite_true, ite_false] at hc5 hc7 hbud ⊢ <;>
      first | omega | norm_num
  · by_cases h11 : 11 ∈ P <;> by_cases h17 : 17 ∈ P <;> rcases hc5_cases with rfl | rfl <;> rcases hc7_cases with rfl | rfl <;>
      simp only [h11, h13, h17, h19, ite_true, ite_false] at hc5 hc7 hbud ⊢ <;>
      first | omega | norm_num

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4 P hP hbase hdvd hq hlt
  by_cases h11 : 11 ∈ P
  · by_cases h13 : 13 ∈ P
    · by_cases h17 : 17 ∈ P
      · exact h4 P hP hbase hdvd hq h11 h13 h17 hlt
      · exact h3 P hP hbase hdvd hq h11 h13 h17 hlt
    · by_cases h19 : 19 ∈ P
      · exact h2 P hP hbase hdvd hq h11 h13 h19 hlt
      · exact close_two_missing hP hbase hdvd hq (Or.inr (Or.inr ⟨h13, h19⟩))
  · by_cases h13 : 13 ∈ P
    · by_cases h19 : 19 ∈ P
      · exact h1 P hP hbase hdvd hq h11 h13 h19 hlt
      · exact close_two_missing hP hbase hdvd hq (Or.inr (Or.inl ⟨h11, h19⟩))
    · exact close_two_missing hP hbase hdvd hq (Or.inl ⟨h11, h13⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2

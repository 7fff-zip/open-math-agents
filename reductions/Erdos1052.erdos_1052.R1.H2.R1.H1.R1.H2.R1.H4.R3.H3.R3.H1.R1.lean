import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R3

/-!
# Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R3.H1

Sharp Graham path-weight reduction for the sole remaining open leaf `H1` of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R3` (`z = 17`, `¬ 5 ∣ n`,
`padicValNat 2 n % 8 = 4`, `¬ 12 ∣ padicValNat 2 n`, `256 ∣ n.factorization 17`,
and `{3, 7, 11, 13, 31, 43, 61, 67, 127} ∣ n`).

For `20 ≤ padicValNat 2 n`, a single parameterized Graham weight function
(with `127` kept-parent lower bound `≥ 16255`) establishes:
1. `103 ∣ n` unconditionally (product `< 1.9986 < 2` if `103 ∉ P`).
2. `271 ∣ n ∨ 577 ∣ n` unconditionally (product `< 1.9986 < 2` if `271, 577 ∉ P`).
3. If `¬ 271 ∣ n`, then `487 ∣ n ∨ 823 ∣ n` (product `< 1.9994 < 2` if `271, 487, 823 ∉ P`).
4. If `271 ∣ n ∧ ¬ 577 ∣ n`, then `487 ∣ n ∨ 541 ∣ n ∨ 823 ∣ n ∨ 1087 ∣ n`
   (product `< 1.9999 < 2` if `487, 541, 577, 823, 1087 ∉ P`).
5. If `271 ∣ n ∧ 577 ∣ n`, then `¬ (487 ∣ n ∧ 541 ∣ n)` and `¬ (487 ∣ n ∧ 823 ∣ n)`
   (direct lower-bound product `> 2`).

This splits `H1` cleanly into three tightly constrained hypotheses `H1`, `H2`, `H3`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R3.H1
-- Credit: @jack-uf

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_anti B_nonneg facts
  prime_dvd_prime_pow mersenne_small tail_bound two_pow_mul_pow_of_odd_primes_eq
  two_pow_of_no_odd_prime fiber_bound zleaf_bound kernel_balance_one master_gen)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def parent_check (c M exc : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 M, let q := 2 * c * m - 1
    q = 17 ∨ q = 5 ∨ q = exc ∨
    (∃ d ∈ Finset.Icc 2 200, d < q ∧ d ∣ q) ∨ 5 ∣ m ∨ c ∣ m ∨
    ∃ r ∈ ({3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ),
      r ≠ 17 ∧ ((r < c ∧ r ∣ m) ∨ r * r ∣ m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma parent_checks :
    parent_check 43 63 0 ∧ parent_check 127 63 0 ∧
    parent_check 61 15 487 ∧ parent_check 487 15 0 ∧
    parent_check 103 63 823 ∧ parent_check 823 66 0 ∧
    parent_check 271 33 541 ∧ parent_check 541 3 0 ∧
    parent_check 67 31 2143 ∧ parent_check 2143 33 0 ∧
    parent_check 1087 42 0 ∧ parent_check 577 33 1153 ∧
    parent_check 1153 63 0 := by
  simp only [parent_check]
  repeat' apply And.intro
  all_goals decide +kernel

private lemma odd_prime_small_mem {r : ℕ}
    (hr : r ∈ ({3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ)) :
    r.Prime ∧ r ≠ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

private lemma kept_parent_ge {c z M exc : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (_hc5 : c ≠ 5)
    (hcz : c ≠ z)
    (hcheck : ∀ m ∈ Finset.Icc 1 M,
      let q := 2 * c * m - 1
      q = z ∨ q = 5 ∨ q = exc ∨
      (∃ d ∈ Finset.Icc 2 200, d < q ∧ d ∣ q) ∨
      5 ∣ m ∨ c ∣ m ∨
      ∃ r ∈ ({3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ),
        r ≠ z ∧ ((r < c ∧ r ∣ m) ∨ r * r ∣ m))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hq5 : q ≠ 5) (hqe : q ≠ exc)
    (hcd : c ∣ q + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → c ≤ r)
    (hno5 : ¬ 5 ∣ q + 1)
    (hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → ¬ r * r ∣ q + 1) :
    2 * c * (M + 1) - 1 ≤ q := by
  have h2d : 2 ∣ q + 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2d hcd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · omega
    · exact hpos
  by_contra! hlt
  have hmM : m ≤ M := by
    have : 2 * c * m < 2 * c * (M + 1) := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
  have hqeq : 2 * c * m - 1 = q := by omega
  have hres := hcheck m (Finset.mem_Icc.mpr ⟨hm1, hmM⟩)
  dsimp only at hres
  rw [hqeq] at hres
  rcases hres with rfl | rfl | rfl | ⟨d, hdI, hdlt, hdq⟩ | h5m | hcm | ⟨r, hrI, hrz, hrm⟩
  · exact hqz rfl
  · exact hq5 rfl
  · exact hqe rfl
  · have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hdI).1
    rcases hq.eq_one_or_self_of_dvd d hdq with rfl | rfl <;> omega
  · exact hno5 (hm.symm ▸ dvd_mul_of_dvd_right h5m (2 * c))
  · refine hnosq c hc hc2 hcz ?_
    obtain ⟨t, rfl⟩ := hcm
    exact ⟨2 * t, by rw [hm]; ring⟩
  · obtain ⟨hrp, hr2⟩ := odd_prime_small_mem hrI
    rcases hrm with ⟨hrlt, hrmd⟩ | hrr
    · have := hmin r hrp hr2 hrz (hm.symm ▸ dvd_mul_of_dvd_right hrmd (2 * c))
      omega
    · exact hnosq r hrp hr2 hrz (hm.symm ▸ dvd_mul_of_dvd_right hrr (2 * c))

private def w103 (f823 : Bool) : ℚ :=
  if f823 then 104 / 103 * (824 / 823 * (110282 / 110280))
  else 104 / 103 * (13184 / 13182)

private def w13 (f103 f823 : Bool) : ℚ :=
  if f103 then 14 / 13 * w103 f823
  else 14 / 13 * (884 / 882)

private def w61 (f487 : Bool) : ℚ :=
  if f487 then 62 / 61 * (488 / 487 * (15584 / 15582))
  else 62 / 61 * (1952 / 1950)

private def w271 (f271 f541 : Bool) : ℚ :=
  if f271 then (if f541 then 272 / 271 * (542 / 541 * (4328 / 4326)) else 272 / 271 * (18428 / 18426))
  else 1

private def pWeight (f103 f823 f487 f271 f541 f1087 f577 : Bool) (q : ℕ) : ℚ :=
  if q = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (5504 / 5502)))
  else if q = 11 then 12 / 11 * (44 / 43 * (5504 / 5502))
  else if q = 43 then 44 / 43 * (5504 / 5502)
  else if q = 7 then 8 / 7 * w13 f103 f823
  else if q = 13 then w13 f103 f823
  else if q = 103 then (if f103 then w103 f823 else 1)
  else if q = 823 then (if f823 then 824 / 823 * (110282 / 110280) else 1)
  else if q = 31 then 32 / 31 * w61 f487
  else if q = 61 then w61 f487
  else if q = 487 then (if f487 then 488 / 487 * (15584 / 15582) else 1)
  else if q = 127 then 128 / 127 * (16256 / 16254)
  else if q = 67 then 68 / 67 * (2144 / 2143 * (145724 / 145722))
  else if q = 2143 then 2144 / 2143 * (145724 / 145722)
  else if q = 271 then w271 f271 f541
  else if q = 541 then (if f541 then 542 / 541 * (4328 / 4326) else 1)
  else if q = 1087 then (if f1087 then 1088 / 1087 * (93482 / 93480) else 1)
  else if q = 577 then (if f577 then 578 / 577 * (1154 / 1153 * (147584 / 147582)) else 1)
  else if q = 1153 then (if f577 then 1154 / 1153 * (147584 / 147582) else 1)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)

set_option maxHeartbeats 2000000 in
private lemma pWeight_bounds {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (f103 f823 f487 f271 f541 f1087 f577 : Bool)
    (h103 : f103 = false → 103 ∉ P) (h823 : f823 = false → 823 ∉ P)
    (h487 : f487 = false → 487 ∉ P) (h271 : f271 = false → 271 ∉ P)
    (h541 : f541 = false → 541 ∉ P) (h1087 : f1087 = false → 1087 ∉ P)
    (h577 : f577 = false → 577 ∉ P) (h1153 : f577 = false → 1153 ∉ P) :
    ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ pWeight f103 f823 f487 f271 f541 f1087 f577 q ∧
      pWeight f103 f823 f487 f271 f541 f1087 f577 q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  intro q hq
  have hqp := (hP q hq).1
  by_cases e3 : q = 3
  · subst q; norm_num [pWeight]
  by_cases e11 : q = 11
  · subst q; norm_num [pWeight]
  by_cases e43 : q = 43
  · subst q; norm_num [pWeight]
  by_cases e7 : q = 7
  · subst q; cases f103 <;> cases f823 <;> norm_num [pWeight, w13, w103]
  by_cases e13 : q = 13
  · subst q; cases f103 <;> cases f823 <;> norm_num [pWeight, w13, w103]
  by_cases e103 : q = 103
  · subst q; cases f103
    · exact absurd hq (h103 rfl)
    · cases f823 <;> norm_num [pWeight, w103]
  by_cases e823 : q = 823
  · subst q; cases f823
    · exact absurd hq (h823 rfl)
    · norm_num [pWeight]
  by_cases e31 : q = 31
  · subst q; cases f487 <;> norm_num [pWeight, w61]
  by_cases e61 : q = 61
  · subst q; cases f487 <;> norm_num [pWeight, w61]
  by_cases e487 : q = 487
  · subst q; cases f487
    · exact absurd hq (h487 rfl)
    · norm_num [pWeight]
  by_cases e127 : q = 127
  · subst q; norm_num [pWeight]
  by_cases e67 : q = 67
  · subst q; norm_num [pWeight]
  by_cases e2143 : q = 2143
  · subst q; norm_num [pWeight]
  by_cases e271 : q = 271
  · subst q; cases f271
    · exact absurd hq (h271 rfl)
    · cases f541 <;> norm_num [pWeight, w271]
  by_cases e541 : q = 541
  · subst q; cases f541
    · exact absurd hq (h541 rfl)
    · norm_num [pWeight]
  by_cases e1087 : q = 1087
  · subst q; cases f1087
    · exact absurd hq (h1087 rfl)
    · norm_num [pWeight]
  by_cases e577 : q = 577
  · subst q; cases f577
    · exact absurd hq (h577 rfl)
    · norm_num [pWeight]
  by_cases e1153 : q = 1153
  · subst q; cases f577
    · exact absurd hq (h1153 rfl)
    · norm_num [pWeight]
  simp only [pWeight, e3, e11, e43, e7, e13, e103, e823, e31, e61, e487, e127, e67, e2143,
    e271, e541, e1087, e577, e1153, ↓reduceIte]
  exact ⟨one_add_le_B hqp.two_le, le_refl _⟩

set_option maxHeartbeats 6000000 in
private lemma pWeight_path {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∉ P) (h17P : 17 ∉ P)
    (f103 f823 f487 f271 f541 f1087 f577 : Bool)
    (h103 : f103 = false → 103 ∉ P) (h823 : f823 = false → 823 ∉ P)
    (h487 : f487 = false → 487 ∉ P) (h271 : f271 = false → 271 ∉ P)
    (h541 : f541 = false → 541 ∉ P) (h1087 : f1087 = false → 1087 ∉ P)
    (h577 : f577 = false → 577 ∉ P) (h1153 : f577 = false → 1153 ∉ P) :
    ∀ q ∈ P, ∀ c ∈ P, c ∣ q + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({17} : Finset ℕ) → r ∣ q + 1 → c ≤ r) →
      pWeight f103 f823 f487 f271 f541 f1087 f577 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * pWeight f103 f823 f487 f271 f541 f1087 f577 q ≤
        pWeight f103 f823 f487 f271 f541 f1087 f577 c := by
  intro q hq c hc hcd hmin hne
  have hqp := (hP q hq).1
  have hq2 := (hP q hq).2
  have hK := prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 17)
  obtain ⟨S1, _, _, _, _, S6, _, _⟩ := facts hP hK E
  have hno5 : ¬ 5 ∣ q + 1 := fun hd => h5P (S1 5 (by norm_num) (by decide) (by decide) q hq hd)
  have hq5 : q ≠ 5 := fun h => h5P (h ▸ hq)
  have hqz : q ≠ 17 := fun h => h17P (h ▸ hq)
  have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ q + 1 → c ≤ r :=
    fun r hr hr2 hrz hrd => hmin r hr hr2 (by simpa using hrz) hrd
  have hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ¬ r * r ∣ q + 1 :=
    fun r hr hr2 hrz => S6 r hr hr2 (by simpa using hrz) q hq
  have hb := pWeight_bounds hP f103 f823 f487 f271 f541 f1087 f577
    h103 h823 h487 h271 h541 h1087 h577 h1153
  by_cases hc3 : c = 3
  · subst c
    rw [show pWeight f103 f823 f487 f271 f541 f1087 f577 3 = 4 / 3 * (12 / 11 * (44 / 43 * (5504 / 5502))) by norm_num [pWeight]]
    by_cases hqchild : q = 11
    · subst q; norm_num [pWeight]
    · have hqge : 23 ≤ q := kept_parent_ge (c := 3) (z := 17) (M := 3) (exc := 11)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc11 : c = 11
  · subst c
    rw [show pWeight f103 f823 f487 f271 f541 f1087 f577 11 = 12 / 11 * (44 / 43 * (5504 / 5502)) by norm_num [pWeight]]
    by_cases hqchild : q = 43
    · subst q; norm_num [pWeight]
    · have hqge : 373 ≤ q := kept_parent_ge (c := 11) (z := 17) (M := 16) (exc := 43)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc43 : c = 43
  · subst c
    rw [show pWeight f103 f823 f487 f271 f541 f1087 f577 43 = 44 / 43 * (5504 / 5502) by norm_num [pWeight]]
    have hqge : 5503 ≤ q := kept_parent_ge (c := 43) (z := 17) (M := 63) (exc := 0)
      (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
    have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
    norm_num at hBq ⊢; linarith
  by_cases hc7 : c = 7
  · subst c
    by_cases hqchild : q = 13
    · subst q; cases f103 <;> cases f823 <;> norm_num [pWeight, w13, w103]
    · have hqge : 181 ≤ q := kept_parent_ge (c := 7) (z := 17) (M := 12) (exc := 13)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      cases f103 <;> cases f823
      · rw [show pWeight false false f487 f271 f541 f1087 f577 7 = 8 / 7 * (14 / 13 * (884 / 882)) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight false true f487 f271 f541 f1087 f577 7 = 8 / 7 * (14 / 13 * (884 / 882)) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight true false f487 f271 f541 f1087 f577 7 = 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight true true f487 f271 f541 f1087 f577 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (110282 / 110280)))) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
  by_cases hc13 : c = 13
  · subst c
    by_cases hqchild : q = 103
    · subst q
      cases f103
      · exact absurd hq (h103 rfl)
      · cases f823 <;> norm_num [pWeight, w13, w103]
    · have hqge : 883 ≤ q := kept_parent_ge (c := 13) (z := 17) (M := 33) (exc := 103)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      cases f103 <;> cases f823
      · rw [show pWeight false false f487 f271 f541 f1087 f577 13 = 14 / 13 * (884 / 882) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight false true f487 f271 f541 f1087 f577 13 = 14 / 13 * (884 / 882) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight true false f487 f271 f541 f1087 f577 13 = 14 / 13 * (104 / 103 * (13184 / 13182)) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight true true f487 f271 f541 f1087 f577 13 = 14 / 13 * (104 / 103 * (824 / 823 * (110282 / 110280))) by norm_num [pWeight, w13, w103]]
        norm_num at hBq ⊢; linarith
  by_cases hc103 : c = 103
  · subst c
    cases f103
    · exact absurd hc (h103 rfl)
    · by_cases hqchild : q = 823
      · subst q
        cases f823
        · exact absurd hq (h823 rfl)
        · norm_num [pWeight, w103]
      · have hqge : 13183 ≤ q := kept_parent_ge (c := 103) (z := 17) (M := 63) (exc := 823)
          (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.1) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
        have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
        cases f823
        · rw [show pWeight true false f487 f271 f541 f1087 f577 103 = 104 / 103 * (13184 / 13182) by norm_num [pWeight, w103]]
          norm_num at hBq ⊢; linarith
        · rw [show pWeight true true f487 f271 f541 f1087 f577 103 = 104 / 103 * (824 / 823 * (110282 / 110280)) by norm_num [pWeight, w103]]
          norm_num at hBq ⊢; linarith
  by_cases hc823 : c = 823
  · subst c
    cases f823
    · exact absurd hc (h823 rfl)
    · rw [show pWeight f103 true f487 f271 f541 f1087 f577 823 = 824 / 823 * (110282 / 110280) by norm_num [pWeight]]
      have hqge : 110281 ≤ q := kept_parent_ge (c := 823) (z := 17) (M := 66) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc31 : c = 31
  · subst c
    by_cases hqchild : q = 61
    · subst q; cases f487 <;> norm_num [pWeight, w61]
    · have hqge : 991 ≤ q := kept_parent_ge (c := 31) (z := 17) (M := 15) (exc := 61)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      cases f487
      · rw [show pWeight f103 f823 false f271 f541 f1087 f577 31 = 32 / 31 * (62 / 61 * (1952 / 1950)) by norm_num [pWeight, w61]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight f103 f823 true f271 f541 f1087 f577 31 = 32 / 31 * (62 / 61 * (488 / 487 * (15584 / 15582))) by norm_num [pWeight, w61]]
        norm_num at hBq ⊢; linarith
  by_cases hc61 : c = 61
  · subst c
    by_cases hqchild : q = 487
    · subst q
      cases f487
      · exact absurd hq (h487 rfl)
      · norm_num [pWeight, w61]
    · have hqge : 1951 ≤ q := kept_parent_ge (c := 61) (z := 17) (M := 15) (exc := 487)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.1) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      cases f487
      · rw [show pWeight f103 f823 false f271 f541 f1087 f577 61 = 62 / 61 * (1952 / 1950) by norm_num [pWeight, w61]]
        norm_num at hBq ⊢; linarith
      · rw [show pWeight f103 f823 true f271 f541 f1087 f577 61 = 62 / 61 * (488 / 487 * (15584 / 15582)) by norm_num [pWeight, w61]]
        norm_num at hBq ⊢; linarith
  by_cases hc487 : c = 487
  · subst c
    cases f487
    · exact absurd hc (h487 rfl)
    · rw [show pWeight f103 f823 true f271 f541 f1087 f577 487 = 488 / 487 * (15584 / 15582) by norm_num [pWeight]]
      have hqge : 15583 ≤ q := kept_parent_ge (c := 487) (z := 17) (M := 15) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc127 : c = 127
  · subst c
    rw [show pWeight f103 f823 f487 f271 f541 f1087 f577 127 = 128 / 127 * (16256 / 16254) by norm_num [pWeight]]
    have hqge : 16255 ≤ q := kept_parent_ge (c := 127) (z := 17) (M := 63) (exc := 0)
      (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
    have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
    norm_num at hBq ⊢; linarith
  by_cases hc67 : c = 67
  · subst c
    rw [show pWeight f103 f823 f487 f271 f541 f1087 f577 67 = 68 / 67 * (2144 / 2143 * (145724 / 145722)) by norm_num [pWeight]]
    by_cases hqchild : q = 2143
    · subst q; norm_num [pWeight]
    · have hqge : 4287 ≤ q := kept_parent_ge (c := 67) (z := 17) (M := 31) (exc := 2143)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.2.2.1) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc2143 : c = 2143
  · subst c
    rw [show pWeight f103 f823 f487 f271 f541 f1087 f577 2143 = 2144 / 2143 * (145724 / 145722) by norm_num [pWeight]]
    have hqge : 145723 ≤ q := kept_parent_ge (c := 2143) (z := 17) (M := 33) (exc := 0)
      (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.2.2.2.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
    have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
    norm_num at hBq ⊢; linarith
  by_cases hc271 : c = 271
  · subst c
    cases f271
    · exact absurd hc (h271 rfl)
    · by_cases hqchild : q = 541
      · subst q
        cases f541
        · exact absurd hq (h541 rfl)
        · norm_num [pWeight, w271]
      · have hqge : 18427 ≤ q := kept_parent_ge (c := 271) (z := 17) (M := 33) (exc := 541)
          (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.1) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
        have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
        cases f541
        · rw [show pWeight f103 f823 f487 true false f1087 f577 271 = 272 / 271 * (18428 / 18426) by norm_num [pWeight, w271]]
          norm_num at hBq ⊢; linarith
        · rw [show pWeight f103 f823 f487 true true f1087 f577 271 = 272 / 271 * (542 / 541 * (4328 / 4326)) by norm_num [pWeight, w271]]
          norm_num at hBq ⊢; linarith
  by_cases hc541 : c = 541
  · subst c
    cases f541
    · exact absurd hc (h541 rfl)
    · rw [show pWeight f103 f823 f487 f271 true f1087 f577 541 = 542 / 541 * (4328 / 4326) by norm_num [pWeight]]
      have hqge : 4327 ≤ q := kept_parent_ge (c := 541) (z := 17) (M := 3) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.2.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc1087 : c = 1087
  · subst c
    cases f1087
    · exact absurd hc (h1087 rfl)
    · rw [show pWeight f103 f823 f487 f271 f541 true f577 1087 = 1088 / 1087 * (93482 / 93480) by norm_num [pWeight]]
      have hqge : 93481 ≤ q := kept_parent_ge (c := 1087) (z := 17) (M := 42) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.2.2.2.2.1) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  by_cases hc577 : c = 577
  · subst c
    cases f577
    · exact absurd hc (h577 rfl)
    · rw [show pWeight f103 f823 f487 f271 f541 f1087 true 577 = 578 / 577 * (1154 / 1153 * (147584 / 147582)) by norm_num [pWeight]]
      by_cases hqchild : q = 1153
      · subst q; norm_num [pWeight]
      · have hqge : 39235 ≤ q := kept_parent_ge (c := 577) (z := 17) (M := 33) (exc := 1153)
          (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.2.2.2.2.2.1) hqp hq2 hqz hq5 hqchild hcd hmin' hno5 hnosq
        have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
        norm_num at hBq ⊢; linarith
  by_cases hc1153 : c = 1153
  · subst c
    cases f577
    · exact absurd hc (h1153 rfl)
    · rw [show pWeight f103 f823 f487 f271 f541 f1087 true 1153 = 1154 / 1153 * (147584 / 147582) by norm_num [pWeight]]
      have hqge : 147583 ≤ q := kept_parent_ge (c := 1153) (z := 17) (M := 63) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by exact parent_checks.2.2.2.2.2.2.2.2.2.2.2.2) hqp hq2 hqz hq5 (by omega) hcd hmin' hno5 hnosq
      have hBq := (hb q hq).2.trans (B_anti (by norm_num) hqge)
      norm_num at hBq ⊢; linarith
  simp only [pWeight, hc3, hc11, hc43, hc7, hc13, hc103, hc823, hc31, hc61, hc487, hc127,
    hc67, hc2143, hc271, hc541, hc1087, hc577, hc1153, ↓reduceIte] at hne
  exact absurd rfl hne

set_option maxHeartbeats 2000000 in
private lemma mersenne_improved_127 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (8192 / 8191)) := by
  let S := L.filter (fun q => q < 8191)
  let T := L.filter (fun q => ¬ q < 8191)
  have hsplit : (∏ q ∈ S, β q) * ∏ q ∈ T, β q = ∏ q ∈ L, β q := by
    simpa only [S, T] using Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hs : ∏ q ∈ S, β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : S ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have hh := mersenne_small (hLp q hqL) hk hlt
      rcases hh with rfl | rfl | rfl | rfl <;> simp
    have hh := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le) (fun q hq _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2)
    have he : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [he] at hh
  let U := T.filter (fun q => q = 8191)
  let V := T.filter (fun q => ¬ q = 8191)
  have hsplitT : (∏ q ∈ U, β q) * ∏ q ∈ V, β q = ∏ q ∈ T, β q := by
    simpa only [U, V] using Finset.prod_filter_mul_prod_filter_not T (fun q => q = 8191) β
  have hu : ∏ q ∈ U, β q ≤ (8192 / 8190 : ℚ) := by
    by_cases h : 8191 ∈ T
    · have he : U = {8191} := by
        ext q
        simp only [U, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨h, rfl⟩
      rw [he, Finset.prod_singleton]
      have hh := (hLβ 8191 (Finset.mem_filter.mp h).1).2
      norm_num at hh ⊢; exact hh
    · have he : U = ∅ := by
        ext q
        simp only [U, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hq, rfl⟩; exact h hq
      rw [he, Finset.prod_empty]; norm_num
  have hVge : ∀ q ∈ V, 32767 ≤ q := by
    intro q hq
    obtain ⟨hqT, hne⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hqge⟩ := Finset.mem_filter.mp hqT
    obtain ⟨k, hk⟩ := hLm q hqL
    have hk13 : 13 ≤ k := by
      by_contra! hlt
      have hp : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hp; omega
    have hk15 : 15 ≤ k := by
      by_contra! hlt
      interval_cases k
      · norm_num at hk; exact hne (by omega)
      · have hqeq : q = 16383 := by norm_num at hk; omega
        subst q
        have hh := hLp 16383 hqL
        norm_num at hh
    have hp : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk15
    norm_num at hp; omega
  have hv : ∏ q ∈ V, β q ≤ (8192 / 8191 : ℚ) := by
    have hvL : ∀ q ∈ V, q ∈ L := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hle : ∏ q ∈ V, β q ≤ ∏ q ∈ V, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hvL q hq)).1.le) (fun q hq => (hLβ q (hvL q hq)).2)
    have htb := tail_bound V.card V 32767 rfl (by norm_num) hVge
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hvL q hq)
        obtain ⟨k', hk'⟩ := hLm q' (hvL q' hq')
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega)
    refine hle.trans (htb.trans ?_); norm_num
  rw [← hsplit, ← hsplitT]
  have ht : ∏ q ∈ T, β q ≤ (8192 / 8190 : ℚ) * (8192 / 8191) := by
    rw [← hsplitT]
    apply mul_le_mul hu hv
    · exact Finset.prod_nonneg fun q hq => (hLβ q ((Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.le
    · norm_num
  have hh : (∏ q ∈ S, β q) * ∏ q ∈ T, β q ≤ (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (8192 / 8191)) := by
    apply mul_le_mul hs ht
    · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
    · have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
      have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
      have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
      have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
      positivity
  rw [← hsplitT] at hh
  exact hh

private lemma leaf_decomp_127 {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (L : Finset ℕ) (β : ℕ → ℚ)
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ))
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (∀ q ∈ L.filter (fun q => z ∣ q + 1),
      q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) ∧
    ∏ q ∈ L, β q ≤ ((β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (8192 / 8191))) *
      ∏ q ∈ L.filter (fun q => z ∣ q + 1), β q := by
  have hLz : ∀ q ∈ L.filter (fun q => z ∣ q + 1),
      q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq
    obtain ⟨hqL, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hq2⟩ := hLp q hqL
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd))
    have h2q : 2 ∣ q + 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · exact absurd h hq2
      · omega
    have hk1 : 1 ≤ k := by
      by_contra! hlt
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hkj
      have h2z : 2 ∣ z ^ j := hkj ▸ h2q
      exact hz2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp
        (Nat.prime_two.dvd_of_dvd_pow h2z)).symm
    have hj1 : 1 ≤ j := by
      by_contra! hlt
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have hz2k : z ∣ 2 ^ k := hkj ▸ hzq
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hz2k))
    exact ⟨hqp, hq2, k, j, hk1, hj1, hkj⟩
  refine ⟨hLz, ?_⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ∣ q + 1) β
  have hmers : ∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (8192 / 8191)) := by
    refine mersenne_improved_127 β _ (fun q hq => (hLp q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => ?_) (fun q hq => hβ q (Finset.mem_filter.mp hq).1) h1
    obtain ⟨hqL, hnz⟩ := Finset.mem_filter.mp hq
    refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
    rw [Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)] at hcd
    exact hnz hcd
  have hfilt : L.filter (fun q => ¬ ¬ z ∣ q + 1) = L.filter (fun q => z ∣ q + 1) := by
    ext q; simp
  rw [hfilt] at hsplit
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_right hmers
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)

private lemma fiber_split_bound {u K : ℕ} (hu : 3 ≤ u) (L S : Finset ℕ) (β : ℕ → ℚ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS : ∀ k ∈ Finset.Icc 1 K, (2 ^ k * u - 1).Prime → 2 ^ k * u - 1 ∈ S)
    (hS1 : ∀ q ∈ S, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ S, β q) * (((2 ^ K * u : ℕ) : ℚ) / (((2 ^ K * u : ℕ) : ℚ) - 2)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q + 1 ≤ 2 ^ K * u) β
  have hsmall : ∏ q ∈ L.filter (fun q => q + 1 ≤ 2 ^ K * u), β q ≤ ∏ q ∈ S, β q := by
    have hsub : L.filter (fun q => q + 1 ≤ 2 ^ K * u) ⊆ S := by
      intro q hq
      obtain ⟨hqL, hle⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqp, k, hk1, hke⟩ := hL q hqL
      have hkK : k ≤ K := by
        by_contra! hgt
        have hlt : 2 ^ K < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
        have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < u)
        omega
      have hqeq : 2 ^ k * u - 1 = q := by omega
      rw [← hqeq]
      exact hS k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩) (hqeq.symm ▸ hqp)
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le) (fun q hq _ => hS1 q hq)
  have hbig : ∏ q ∈ L.filter (fun q => ¬ q + 1 ≤ 2 ^ K * u), β q ≤
      ((2 ^ K * u : ℕ) : ℚ) / (((2 ^ K * u : ℕ) : ℚ) - 2) := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q + 1 ≤ 2 ^ K * u), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q + 1 ≤ 2 ^ K * u), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    have huK : 3 ≤ 2 ^ K * u := by nlinarith
    refine hle.trans (fiber_bound huK _ (fun q hq => ?_))
    obtain ⟨hqL, hgt⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, k, hk1, hke⟩ := hL q hqL
    have hkK : K < k := by
      by_contra! hleK
      have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hleK)
      omega
    refine ⟨k - K, by omega, ?_⟩
    rw [hke, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← hsplit]
  refine mul_le_mul hsmall hbig
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)
    (Finset.prod_nonneg fun q hq => by linarith [hS1 q hq])

set_option maxHeartbeats 2000000 in
private lemma z17_second_leaves (β : ℕ → ℚ) (L : Finset ℕ) (b : ℚ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 289)
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h577 : 1 ≤ β 577 ∧ β 577 ≤ b)
    (h2311 : 1 ≤ β 2311 ∧ β 2311 ≤ 2312 / 2310) :
    ∏ q ∈ L, β q ≤ b * (2312 / 2310) * (73984 / 73982) := by
  have h := fiber_split_bound (u := 289) (K := 8) (by decide) L {577, 2311} β hL hβ
    (fun k hk hpr => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      interval_cases k <;> first | decide | (norm_num at hpr))
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact h577.1
      · exact h2311.1)
  rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
  have hp : β 577 * β 2311 ≤ b * (2312 / 2310) :=
    mul_le_mul h577.2 h2311.2 (by linarith [h2311.1]) (by linarith [h577.1])
  have hh := mul_le_mul_of_nonneg_right hp (show (0 : ℚ) ≤ 73984 / 73982 by norm_num)
  have heq : (((2 ^ 8 * 289 : ℕ) : ℚ) / (((2 ^ 8 * 289 : ℕ) : ℚ) - 2)) = 73984 / 73982 := by norm_num
  rw [heq] at h
  exact h.trans hh

set_option maxHeartbeats 2000000 in
private lemma z17_high_leaves (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 3 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (39304 / 39302) * (83521 / 83518) := by
  let X := L.filter (fun q => ¬ 17 ^ 4 ∣ q + 1)
  let Y := L.filter (fun q => 17 ^ 4 ∣ q + 1)
  have hsplit : (∏ q ∈ X, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      (∏ q ∈ Y, (((q : ℚ) + 1) / ((q : ℚ) - 1))) =
      ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
    simpa only [X, Y, not_not] using Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ 17 ^ 4 ∣ q + 1) (fun q => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have hx : ∏ q ∈ X, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (39304 / 39302 : ℚ) := by
    have hb := fiber_bound (u := 39304) (by norm_num) X (fun q hq => by
      obtain ⟨hqL, hnot⟩ := Finset.mem_filter.mp hq
      obtain ⟨hprime, k, j, hk, hj, he⟩ := hL q hqL
      have hj3 : j = 3 := by
        by_contra hne
        have h4 : 4 ≤ j := by omega
        apply hnot; rw [he]
        exact dvd_mul_of_dvd_right (pow_dvd_pow 17 h4) _
      subst j
      have hk4 : 4 ≤ k := by
        by_contra! h
        interval_cases k <;> norm_num at hk he
        · have hq' : q = 9825 := by omega
          subst q; norm_num at hprime
        · have hq' : q = 19651 := by omega
          subst q; norm_num at hprime
        · have hq' : q = 39303 := by omega
          subst q; norm_num at hprime
      refine ⟨k - 3, by omega, ?_⟩
      rw [he]
      have hpow : 2 ^ k = 2 ^ (k - 3) * 2 ^ 3 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; norm_num; ring)
    norm_num at hb ⊢; exact hb
  have hy : ∏ q ∈ Y, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (83521 / 83518 : ℚ) := by
    have hb := zleaf_bound (z := 17) (by norm_num) 4 (by norm_num) Y (fun q hq => by
      obtain ⟨hqL, hdiv⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, k, j, hk, hj, he⟩ := hL q hqL
      have hj4 : 4 ≤ j := by
        by_contra! h
        have hj3 : j = 3 := by omega
        subst j
        rw [he] at hdiv
        have hd : 17 ∣ 2 ^ k := by
          have hh : 17 ^ 3 * 17 ∣ 17 ^ 3 * 2 ^ k := by
            simpa only [pow_succ, mul_comm] using hdiv
          exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 17 ^ 3) hh
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) Nat.prime_two).mp ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow hd)
        norm_num at this
      exact ⟨k, j, hk, hj4, he⟩)
    norm_num at hb ⊢; exact hb
  rw [← hsplit]
  apply mul_le_mul hx hy
  · exact Finset.prod_nonneg fun q hq => by
      have hqL := (Finset.mem_filter.mp hq).1
      exact B_nonneg (by have := (hL q hqL).1.two_le; omega)
  · norm_num

set_option maxHeartbeats 2000000 in
private lemma z17_leaves_all (β : ℕ → ℚ) (Lz : Finset ℕ)
    (hLz : ∀ q ∈ Lz, q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j)
    (hβ : ∀ q ∈ Lz, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 67 ∧ 1 ≤ β 271 ∧ 1 ≤ β 1087 ∧ 1 ≤ β 577 ∧
      1 ≤ β 2311 ∧ β 2311 ≤ 2312 / 2310) :
    ∏ q ∈ Lz, β q ≤ ((β 67 * β 271 * β 1087) * (17408 / 17406)) *
      ((β 577 * (2312 / 2310) * (73984 / 73982)) * ((39304 / 39302) * (83521 / 83518))) := by
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not Lz (fun q => ¬ 289 ∣ q + 1) β
  let L1 := Lz.filter (fun q => ¬ 289 ∣ q + 1)
  let L2 := Lz.filter (fun q => ¬ ¬ 289 ∣ q + 1)
  have hj1 : ∏ q ∈ L1, β q ≤ (β 67 * β 271 * β 1087) * (17408 / 17406) := by
    have hh := fiber_split_bound (u := 17) (K := 10) (by decide) L1 {67, 271, 1087} β
      (fun q hq => by
        obtain ⟨hqL, hnsq⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, _, k, j, hk1, hj1, he⟩ := hLz q hqL
        have hj : j = 1 := by
          by_contra hne
          have hd : 289 ∣ 17 ^ j := by
            have : (289 : ℕ) = 17 ^ 2 := by decide
            rw [this]; exact pow_dvd_pow 17 (by omega)
          exact hnsq (he.symm ▸ dvd_mul_of_dvd_right hd _)
        subst hj; exact ⟨hqp, k, hk1, by simpa using he⟩)
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at hh
    have he : (((2 ^ 10 * 17 : ℕ) : ℚ) / (((2 ^ 10 * 17 : ℕ) : ℚ) - 2)) = 17408 / 17406 := by norm_num
    rw [he] at hh
    convert hh using 1; ring
  have hL2 : ∀ q ∈ L2, q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 2 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j := by
    intro q hq
    obtain ⟨hqL, hsq⟩ := Finset.mem_filter.mp hq
    have hsq' : 289 ∣ q + 1 := not_not.mp hsq
    obtain ⟨hqp, hq2, k, j, hk1, hj1, he⟩ := hLz q hqL
    have hj2 : 2 ≤ j := by
      by_contra! hlt
      have hj : j = 1 := by omega
      subst hj; rw [pow_one] at he
      have h289 : 17 * 17 ∣ 2 ^ k * 17 := he ▸ hsq'
      have h17 : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 17) h289
      exact (by decide : (17 : ℕ) ≠ 2) ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) Nat.prime_two).mp ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow h17))
    exact ⟨hqp, hq2, k, j, hk1, hj2, he⟩
  let A := L2.filter (fun q => ¬ 4913 ∣ q + 1)
  let B := L2.filter (fun q => ¬ ¬ 4913 ∣ q + 1)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not L2 (fun q => ¬ 4913 ∣ q + 1) β
  have hA : ∏ q ∈ A, β q ≤ β 577 * (2312 / 2310) * (73984 / 73982) := by
    apply z17_second_leaves β A (β 577)
    · intro q hq
      obtain ⟨hqL, hno⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, _, k, j, hk, hj, he⟩ := hL2 q hqL
      have hj2 : j = 2 := by
        by_contra hne
        have hd : 4913 ∣ 17 ^ j := by
          have : (4913 : ℕ) = 17 ^ 3 := by decide
          rw [this]; exact pow_dvd_pow 17 (by omega)
        exact hno (he.symm ▸ dvd_mul_of_dvd_right hd _)
      subst j; exact ⟨hp, k, hk, by simpa using he⟩
    · intro q hq
      exact hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact ⟨h1.2.2.2.1, le_rfl⟩
    · exact h1.2.2.2.2
  have hB : ∏ q ∈ B, β q ≤ (39304 / 39302) * (83521 / 83518) := by
    have hle : ∏ q ∈ B, β q ≤ ∏ q ∈ B, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
    refine hle.trans (z17_high_leaves B (fun q hq => ?_))
    obtain ⟨hq2, hcube⟩ := Finset.mem_filter.mp hq
    have hcube' : 4913 ∣ q + 1 := not_not.mp hcube
    obtain ⟨hqp, _, k, j, hk, hj, he⟩ := hL2 q hq2
    have hj3 : 3 ≤ j := by
      by_contra! hlt
      have hj' : j = 2 := by omega
      subst j
      have h4913 : 17 * 289 ∣ 2 ^ k * 289 := by
        rw [show (17 : ℕ) * 289 = 4913 by decide, show (289 : ℕ) = 17 ^ 2 by decide]
        exact he ▸ hcube'
      have h17 : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 289) h4913
      exact (by decide : (17 : ℕ) ≠ 2) ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 17) Nat.prime_two).mp ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow h17))
    exact ⟨hqp, k, j, hk, hj3, he⟩
  have h2 : ∏ q ∈ L2, β q ≤ (β 577 * (2312 / 2310) * (73984 / 73982)) *
      ((39304 / 39302) * (83521 / 83518)) := by
    rw [← hsplit2]
    apply mul_le_mul hA hB
    · exact Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le
    · have : (0 : ℚ) ≤ β 577 := by linarith [h1.2.2.2.1]
      positivity
  rw [← hsplit1]
  apply mul_le_mul hj1 h2
  · exact Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le
  · have h67 : (0 : ℚ) ≤ β 67 := by linarith [h1.1]
    have h271 : (0 : ℚ) ≤ β 271 := by linarith [h1.2.1]
    have h1087 : (0 : ℚ) ≤ β 1087 := by linarith [h1.2.2.1]
    positivity

private lemma one_add_div_pow_le {z e e0 : ℕ} (hz : 1 ≤ z) (he : e0 ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ ((1 + z ^ e0 : ℕ) : ℚ) / ((z ^ e0 : ℕ) : ℚ) := by
  have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hz
  have hpow : (z : ℚ) ^ e0 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ hz1 he
  have hp0 : (0 : ℚ) < (z : ℚ) ^ e0 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  push_cast
  rw [div_le_div_iff₀ hpe hp0]
  nlinarith

private lemma one_add_inv_two_pow_le {m m0 : ℕ} (hm : m0 ≤ m) :
    (1 : ℚ) + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ m0 := by
  have h2 : (2 : ℚ) ^ m0 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ m0) h2
  linarith

private lemma balance_q {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) *
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < ((17 ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos (by norm_num : 0 < 17) e
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * ((1 + 17 ^ e : ℕ) : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * ((17 ^ e : ℕ) : ℚ) * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have eprod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [eprod]
  field_simp
  rw [pow_succ] at hcast
  linarith

private lemma lower_kill {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((17 ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos (by norm_num : 0 < 17) e
  have hK : (1 : ℚ) ≤ ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]; linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith

set_option maxHeartbeats 4000000 in
private lemma elim_flags {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∉ P) (h17P : 17 ∉ P) (hm20 : 20 ≤ m) (he16 : 16 ≤ e)
    (f103 f823 f487 f271 f541 f1087 f577 : Bool)
    (h103 : f103 = false → 103 ∉ P) (h823 : f823 = false → 823 ∉ P)
    (h487 : f487 = false → 487 ∉ P) (h271 : f271 = false → 271 ∉ P)
    (h541 : f541 = false → 541 ∉ P) (h1087 : f1087 = false → 1087 ∉ P)
    (h577 : f577 = false → 577 ∉ P)
    (hfin : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) *
      (((pWeight f103 f823 f487 f271 f541 f1087 f577 3 *
         pWeight f103 f823 f487 f271 f541 f1087 f577 7 *
         pWeight f103 f823 f487 f271 f541 f1087 f577 31 *
         pWeight f103 f823 f487 f271 f541 f1087 f577 127) * ((8192 / 8190) * (8192 / 8191))) *
       (((pWeight f103 f823 f487 f271 f541 f1087 f577 67 *
          pWeight f103 f823 f487 f271 f541 f1087 f577 271 *
          pWeight f103 f823 f487 f271 f541 f1087 f577 1087) * (17408 / 17406)) *
        ((pWeight f103 f823 f487 f271 f541 f1087 f577 577 * (2312 / 2310) * (73984 / 73982)) *
         ((39304 / 39302) * (83521 / 83518))))) < 2) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨S1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h1153 : f577 = false → 1153 ∉ P := fun hf h =>
    h577 hf (S1 577 (by norm_num) (by decide) (by decide) 1153 h (by norm_num))
  let β := pWeight f103 f823 f487 f271 f541 f1087 f577
  have hb := pWeight_bounds hP f103 f823 f487 f271 f541 f1087 f577
    h103 h823 h487 h271 h541 h1087 h577 h1153
  have hpath := pWeight_path hP E h5P h17P f103 f823 f487 f271 f541 f1087 f577
    h103 h823 h487 h271 h541 h1087 h577 h1153
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {17}) hP hK (pow_pos hz.pos _) E β hb hpath
  have hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    have hh := hb q (hLP hq)
    have hp : (0 : ℚ) ≤ 1 / (q : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact ⟨by linarith, hh.2⟩
  have hroot : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    refine ⟨by norm_num [β, pWeight], ?_, ?_, by norm_num [β, pWeight]⟩
    · cases f103 <;> cases f823 <;> norm_num [β, pWeight, w13, w103]
    · cases f487 <;> norm_num [β, pWeight, w61]
  obtain ⟨hLz, hprod⟩ := leaf_decomp_127 hz (by decide) L β
    (fun q hq => hP q (hLP hq)) hLleaf hβ hroot
  let Lz := L.filter (fun q => 17 ∣ q + 1)
  have hz1 : 1 ≤ β 67 ∧ 1 ≤ β 271 ∧ 1 ≤ β 1087 ∧ 1 ≤ β 577 ∧
      1 ≤ β 2311 ∧ β 2311 ≤ 2312 / 2310 := by
    refine ⟨by norm_num [β, pWeight], ?_, ?_, ?_, by norm_num [β, pWeight], by norm_num [β, pWeight]⟩
    · cases f271 <;> cases f541 <;> norm_num [β, pWeight, w271]
    · cases f1087 <;> norm_num [β, pWeight]
    · cases f577 <;> norm_num [β, pWeight]
  have hZ := z17_leaves_all β Lz hLz (fun q hq => hβ q (Finset.mem_filter.mp hq).1) hz1
  have hcoef : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (8192 / 8191)) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [hroot.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [hroot.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [hroot.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [hroot.2.2.2]
    positivity
  have hbig := hprod.trans (mul_le_mul_of_nonneg_left hZ hcoef)
  have hpow := one_add_inv_two_pow_le hm20
  have hepow := one_add_div_pow_le (z := 17) (by norm_num) he16
  have he0 : (0 : ℚ) ≤ (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) := by positivity
  have hfac : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) :=
    mul_le_mul hpow hepow he0 (by positivity)
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hβ q hq).1.le
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_right hfac hprod0)
  have hfac0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) := by positivity
  have hlast := hmain'.trans (mul_le_mul_of_nonneg_left hbig hfac0)
  linarith

private lemma hfin_no103 : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) *
    (((pWeight false true true true true true true 3 * pWeight false true true true true true true 7 *
       pWeight false true true true true true true 31 * pWeight false true true true true true true 127) *
      ((8192 / 8190) * (8192 / 8191))) *
     (((pWeight false true true true true true true 67 * pWeight false true true true true true true 271 *
        pWeight false true true true true true true 1087) * (17408 / 17406)) *
      ((pWeight false true true true true true true 577 * (2312 / 2310) * (73984 / 73982)) *
       ((39304 / 39302) * (83521 / 83518))))) < 2 := by
  norm_num [pWeight, w13, w103, w61, w271]

private lemma hfin_no271_577 : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) *
    (((pWeight true true true false true true false 3 * pWeight true true true false true true false 7 *
       pWeight true true true false true true false 31 * pWeight true true true false true true false 127) *
      ((8192 / 8190) * (8192 / 8191))) *
     (((pWeight true true true false true true false 67 * pWeight true true true false true true false 271 *
        pWeight true true true false true true false 1087) * (17408 / 17406)) *
      ((pWeight true true true false true true false 577 * (2312 / 2310) * (73984 / 73982)) *
       ((39304 / 39302) * (83521 / 83518))))) < 2 := by
  norm_num [pWeight, w13, w103, w61, w271]

private lemma hfin_no271_487_823 : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) *
    (((pWeight true false false false true true true 3 * pWeight true false false false true true true 7 *
       pWeight true false false false true true true 31 * pWeight true false false false true true true 127) *
      ((8192 / 8190) * (8192 / 8191))) *
     (((pWeight true false false false true true true 67 * pWeight true false false false true true true 271 *
        pWeight true false false false true true true 1087) * (17408 / 17406)) *
      ((pWeight true false false false true true true 577 * (2312 / 2310) * (73984 / 73982)) *
       ((39304 / 39302) * (83521 / 83518))))) < 2 := by
  norm_num [pWeight, w13, w103, w61, w271]

private lemma hfin_no487_541_577_823_1087 : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) *
    (((pWeight true false false true false false false 3 * pWeight true false false true false false false 7 *
       pWeight true false false true false false false 31 * pWeight true false false true false false false 127) *
      ((8192 / 8190) * (8192 / 8191))) *
     (((pWeight true false false true false false false 67 * pWeight true false false true false false false 271 *
        pWeight true false false true false false false 1087) * (17408 / 17406)) *
      ((pWeight true false false true false false false 577 * (2312 / 2310) * (73984 / 73982)) *
       ((39304 / 39302) * (83521 / 83518))))) < 2 := by
  norm_num [pWeight, w13, w103, w61, w271]

private lemma lb_487_541 : (2 : ℚ) ≤
    ∏ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 577, 487, 541} : Finset ℕ), (1 + 1 / (p : ℚ)) := by
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]; norm_num

private lemma lb_487_823 : (2 : ℚ) ≤
    ∏ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 577, 487, 823} : Finset ℕ), (1 + 1 / (p : ℚ)) := by
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]; norm_num

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    ¬ 5 ∣ n →
    padicValNat 2 n % 8 = 4 →
    ¬ 12 ∣ padicValNat 2 n →
    256 ∣ n.factorization 17 →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 577} : Finset ℕ), p ∣ n) →
    ¬ (487 ∣ n ∧ 541 ∣ n) →
    ¬ (487 ∣ n ∧ 823 ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    ¬ 5 ∣ n →
    padicValNat 2 n % 8 = 4 →
    ¬ 12 ∣ padicValNat 2 n →
    256 ∣ n.factorization 17 →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271} : Finset ℕ), p ∣ n) →
    ¬ 577 ∣ n →
    (487 ∣ n ∨ 541 ∣ n ∨ 823 ∣ n ∨ 1087 ∣ n) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    ¬ 5 ∣ n →
    padicValNat 2 n % 8 = 4 →
    ¬ 12 ∣ padicValNat 2 n →
    256 ∣ n.factorization 17 →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 577} : Finset ℕ), p ∣ n) →
    ¬ 271 ∣ n →
    (487 ∣ n ∨ 823 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 20 (max A1 (max A2 A3)), ?_⟩
  intro n hn hs h5 ha8 hnd12 h256 hcore
  by_cases ha20 : padicValNat 2 n ≤ 20
  · exact ha20.trans (le_max_left _ _)
  have ha20' : 20 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have memP : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p ∈ P := fun p hp hp2 hp17 hpn =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩,
      by simpa using hp17⟩
  have notMemP : ∀ p : ℕ, ¬ p ∣ n → p ∉ P := fun p hnd h =>
    hnd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have h5P : 5 ∉ P := notMemP 5 h5
  have h17P : 17 ∉ P := by simp [P]
  have hsq : 17 ^ 2 ∣ n := ((hs 17).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization 17 := (hz.pow_dvd_iff_le_factorization hn0).mp hsq
  have he16 : 16 ≤ n.factorization 17 := by obtain ⟨t, ht⟩ := h256; omega
  have hm20 : 20 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact ha20'
  have h103 : 103 ∣ n := by
    by_contra hno
    exact elim_flags hP E h5P h17P hm20 he16 false true true true true true true
      (fun _ => notMemP 103 hno) (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      hfin_no103
  by_cases h271 : 271 ∣ n
  · by_cases h577 : 577 ∣ n
    · have hcore1 : ∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 577} : Finset ℕ), p ∣ n := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcore 3 (by decide)
        · exact hcore 7 (by decide)
        · exact hcore 11 (by decide)
        · exact hcore 13 (by decide)
        · exact hcore 31 (by decide)
        · exact hcore 43 (by decide)
        · exact hcore 61 (by decide)
        · exact hcore 67 (by decide)
        · exact h103
        · exact hcore 127 (by decide)
        · exact h271
        · exact h577
      have hno487_541 : ¬ (487 ∣ n ∧ 541 ∣ n) := by
        rintro ⟨h487, h541⟩
        refine lower_kill hP E (S := {3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 577, 487, 541}) ?_ ?_
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact memP 3 (by norm_num) (by decide) (by decide) (hcore 3 (by decide))
          · exact memP 7 (by norm_num) (by decide) (by decide) (hcore 7 (by decide))
          · exact memP 11 (by norm_num) (by decide) (by decide) (hcore 11 (by decide))
          · exact memP 13 (by norm_num) (by decide) (by decide) (hcore 13 (by decide))
          · exact memP 31 (by norm_num) (by decide) (by decide) (hcore 31 (by decide))
          · exact memP 43 (by norm_num) (by decide) (by decide) (hcore 43 (by decide))
          · exact memP 61 (by norm_num) (by decide) (by decide) (hcore 61 (by decide))
          · exact memP 67 (by norm_num) (by decide) (by decide) (hcore 67 (by decide))
          · exact memP 103 (by norm_num) (by decide) (by decide) h103
          · exact memP 127 (by norm_num) (by decide) (by decide) (hcore 127 (by decide))
          · exact memP 271 (by norm_num) (by decide) (by decide) h271
          · exact memP 577 (by norm_num) (by decide) (by decide) h577
          · exact memP 487 (by norm_num) (by decide) (by decide) h487
          · exact memP 541 (by norm_num) (by decide) (by decide) h541
        · exact lb_487_541
      have hno487_823 : ¬ (487 ∣ n ∧ 823 ∣ n) := by
        rintro ⟨h487, h823⟩
        refine lower_kill hP E (S := {3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271, 577, 487, 823}) ?_ ?_
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact memP 3 (by norm_num) (by decide) (by decide) (hcore 3 (by decide))
          · exact memP 7 (by norm_num) (by decide) (by decide) (hcore 7 (by decide))
          · exact memP 11 (by norm_num) (by decide) (by decide) (hcore 11 (by decide))
          · exact memP 13 (by norm_num) (by decide) (by decide) (hcore 13 (by decide))
          · exact memP 31 (by norm_num) (by decide) (by decide) (hcore 31 (by decide))
          · exact memP 43 (by norm_num) (by decide) (by decide) (hcore 43 (by decide))
          · exact memP 61 (by norm_num) (by decide) (by decide) (hcore 61 (by decide))
          · exact memP 67 (by norm_num) (by decide) (by decide) (hcore 67 (by decide))
          · exact memP 103 (by norm_num) (by decide) (by decide) h103
          · exact memP 127 (by norm_num) (by decide) (by decide) (hcore 127 (by decide))
          · exact memP 271 (by norm_num) (by decide) (by decide) h271
          · exact memP 577 (by norm_num) (by decide) (by decide) h577
          · exact memP 487 (by norm_num) (by decide) (by decide) h487
          · exact memP 823 (by norm_num) (by decide) (by decide) h823
        · exact lb_487_823
      exact (hA1 n hn hs h5 ha8 hnd12 h256 hcore1 hno487_541 hno487_823).trans
        ((le_max_left A1 _).trans (le_max_right 20 _))
    · have hcore2 : ∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 271} : Finset ℕ), p ∣ n := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcore 3 (by decide)
        · exact hcore 7 (by decide)
        · exact hcore 11 (by decide)
        · exact hcore 13 (by decide)
        · exact hcore 31 (by decide)
        · exact hcore 43 (by decide)
        · exact hcore 61 (by decide)
        · exact hcore 67 (by decide)
        · exact h103
        · exact hcore 127 (by decide)
        · exact h271
      have hdisj : 487 ∣ n ∨ 541 ∣ n ∨ 823 ∣ n ∨ 1087 ∣ n := by
        by_contra hcon
        push Not at hcon
        obtain ⟨h487, h541, h823, h1087⟩ := hcon
        exact elim_flags hP E h5P h17P hm20 he16 true false false true false false false
          (by intro h; cases h) (fun _ => notMemP 823 h823) (fun _ => notMemP 487 h487)
          (by intro h; cases h) (fun _ => notMemP 541 h541) (fun _ => notMemP 1087 h1087)
          (fun _ => notMemP 577 h577)
          hfin_no487_541_577_823_1087
      exact (hA2 n hn hs h5 ha8 hnd12 h256 hcore2 h577 hdisj).trans
        (((le_max_left A2 A3).trans (le_max_right A1 _)).trans (le_max_right 20 _))
  · have h577 : 577 ∣ n := by
      by_contra hno
      exact elim_flags hP E h5P h17P hm20 he16 true true true false true true false
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (fun _ => notMemP 271 h271) (by intro h; cases h) (by intro h; cases h)
        (fun _ => notMemP 577 hno)
        hfin_no271_577
    have hcore3 : ∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 577} : Finset ℕ), p ∣ n := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcore 3 (by decide)
      · exact hcore 7 (by decide)
      · exact hcore 11 (by decide)
      · exact hcore 13 (by decide)
      · exact hcore 31 (by decide)
      · exact hcore 43 (by decide)
      · exact hcore 61 (by decide)
      · exact hcore 67 (by decide)
      · exact h103
      · exact hcore 127 (by decide)
      · exact h577
    have hdisj : 487 ∣ n ∨ 823 ∣ n := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h487, h823⟩ := hcon
      exact elim_flags hP E h5P h17P hm20 he16 true false false false true true true
        (by intro h; cases h) (fun _ => notMemP 823 h823) (fun _ => notMemP 487 h487)
        (fun _ => notMemP 271 h271) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        hfin_no271_487_823
    exact (hA3 n hn hs h5 ha8 hnd12 h256 hcore3 h271 hdisj).trans
      (((le_max_right A2 A3).trans (le_max_right A1 _)).trans (le_max_right 20 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R3_H1_R1

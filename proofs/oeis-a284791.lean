import OMAStatements.S_oeis_a284791

open OMA.S_oeis_a284791

namespace OeisA284791Proof

open Classical

private lemma tm_lt_two (n : ℕ) : tm n < 2 := Nat.mod_lt _ (by decide)

private lemma tm_zero : tm 0 = 0 := by decide

private lemma tm_one : tm 1 = 1 := by decide

private lemma tm_two : tm 2 = 1 := by decide

private lemma tm_two_mul (k : ℕ) : tm (2 * k) = tm k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hpos : 0 < 2 * k := by omega
    rw [tm, Nat.digits_def' (by decide) hpos]
    simp [tm]

private lemma tm_two_mul_add_one (k : ℕ) : tm (2 * k + 1) = 1 - tm k := by
  have hpos : 0 < 2 * k + 1 := by omega
  rw [tm, Nat.digits_def' (by decide) hpos]
  simp only [List.sum_cons, tm]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, Nat.add_mod]
  have hlt := tm_lt_two k
  simp only [tm] at hlt
  omega

private lemma tm_pair_ne (k : ℕ) : tm (2 * k) ≠ tm (2 * k + 1) := by
  rw [tm_two_mul, tm_two_mul_add_one]
  have := tm_lt_two k
  omega

private lemma tm_pair_sum (k : ℕ) : tm (2 * k) + tm (2 * k + 1) = 1 := by
  rw [tm_two_mul, tm_two_mul_add_one]
  have := tm_lt_two k
  omega

private lemma tm_no_triple (k c : ℕ) : ¬ (tm k = c ∧ tm (k + 1) = c ∧ tm (k + 2) = c) := by
  rintro ⟨h0, h1, h2⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · apply tm_pair_ne m
    rw [show m + m = 2 * m by omega] at h0 h1
    omega
  · apply tm_pair_ne (m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at h2
    omega

private lemma tm_no_11011 (k : ℕ) :
    ¬ (tm k = 1 ∧ tm (k + 1) = 1 ∧ tm (k + 2) = 0 ∧ tm (k + 3) = 1 ∧ tm (k + 4) = 1) := by
  rintro ⟨h0, h1, _, h3, h4⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · apply tm_pair_ne m
    rw [show m + m = 2 * m by omega] at h0 h1
    omega
  · apply tm_pair_ne (m + 2)
    rw [show 2 * m + 1 + 3 = 2 * (m + 2) by omega] at h3
    rw [show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by omega] at h4
    omega

private lemma tm_no_00100 (k : ℕ) :
    ¬ (tm k = 0 ∧ tm (k + 1) = 0 ∧ tm (k + 2) = 1 ∧ tm (k + 3) = 0 ∧ tm (k + 4) = 0) := by
  rintro ⟨h0, h1, _, h3, h4⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · apply tm_pair_ne m
    rw [show m + m = 2 * m by omega] at h0 h1
    omega
  · apply tm_pair_ne (m + 2)
    rw [show 2 * m + 1 + 3 = 2 * (m + 2) by omega] at h3
    rw [show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by omega] at h4
    omega

private lemma tm_no_001010 (k : ℕ) (hk : 1 ≤ k) :
    ¬ (tm (k - 1) = 0 ∧ tm k = 0 ∧ tm (k + 1) = 1 ∧
      tm (k + 2) = 0 ∧ tm (k + 3) = 1 ∧ tm (k + 4) = 0) := by
  rintro ⟨hm1, h0, h1, h2, h3, h4⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega] at h0
    rw [show m + m + 2 = 2 * (m + 1) by omega] at h2
    rw [show m + m + 4 = 2 * (m + 2) by omega] at h4
    rw [tm_two_mul] at h0 h2 h4
    rcases Nat.even_or_odd m with ⟨q, hmq⟩ | ⟨q, hmq⟩
    · have a0 : tm (2 * q) = 0 := by rwa [show 2 * q = m by omega]
      have a1 : tm (2 * q + 1) = 0 := by rwa [show 2 * q + 1 = m + 1 by omega]
      exact tm_pair_ne q (by omega)
    · have h1' : tm (m + 2) = tm (2 * (q + 1) + 1) := by
        congr 1; omega
      rw [tm_two_mul_add_one] at h1'
      have h2' : tm (m + 1) = tm (2 * (q + 1)) := by
        congr 1; omega
      rw [tm_two_mul] at h2'
      omega
  · apply tm_pair_ne m
    rw [show 2 * m + 1 - 1 = 2 * m by omega] at hm1
    omega

private lemma tm_no_110101 (k : ℕ) :
    ¬ (tm k = 1 ∧ tm (k + 1) = 1 ∧ tm (k + 2) = 0 ∧
      tm (k + 3) = 1 ∧ tm (k + 4) = 0 ∧ tm (k + 5) = 1) := by
  rintro ⟨h0, h1, _, h3, _, h5⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · apply tm_pair_ne m
    rw [show m + m = 2 * m by omega] at h0 h1
    omega
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, tm_two_mul] at h1
    rw [show 2 * m + 1 + 3 = 2 * (m + 2) by omega, tm_two_mul] at h3
    rw [show 2 * m + 1 + 5 = 2 * (m + 3) by omega, tm_two_mul] at h5
    exact tm_no_triple (m + 1) 1 ⟨h1, h3, h5⟩

private lemma inS_odd_false (m : ℕ) : ¬ inS (2 * m + 1) := by
  rintro ⟨_, h1, h2, _⟩
  apply tm_pair_ne (m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1
  rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at h2
  omega

private lemma inS_even_iff (m : ℕ) : inS (2 * m) ↔ tm m = 1 ∧ tm (m + 1) = 0 := by
  constructor
  · rintro ⟨h0, _, h2, _⟩
    rw [tm_two_mul] at h0
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, tm_two_mul] at h2
    exact ⟨h0, h2⟩
  · rintro ⟨hm, hm1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [tm_two_mul, hm]
    · rw [tm_two_mul_add_one, hm]
    · rw [show 2 * m + 2 = 2 * (m + 1) by omega, tm_two_mul, hm1]
    · rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, tm_two_mul_add_one, hm1]

private lemma tail_even_iff (k : ℕ) :
    tail (2 * k) ↔ 1 ≤ k ∧ tm (k - 1) = 1 ∧ tm k = 0 := by
  constructor
  · rintro ⟨j, hjk, hkj, hjS⟩
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m = k - 1 := by omega
      have hk1 : 1 ≤ k := by omega
      subst hm
      rw [show (k - 1) + (k - 1) = 2 * (k - 1) by omega, inS_even_iff] at hjS
      refine ⟨hk1, ?_⟩
      simpa [show k - 1 + 1 = k by omega] using hjS
    · exfalso
      exact inS_odd_false m hjS
  · rintro ⟨hk1, hkm1, hk0⟩
    refine ⟨2 * (k - 1), by omega, by omega, ?_⟩
    rw [inS_even_iff, show k - 1 + 1 = k by omega]
    exact ⟨hkm1, hk0⟩

private lemma tail_odd_iff (k : ℕ) :
    tail (2 * k + 1) ↔ (tm k = 1 ∧ tm (k + 1) = 0) ∨ (1 ≤ k ∧ tm (k - 1) = 1 ∧ tm k = 0) := by
  constructor
  · rintro ⟨j, hjk, hkj, hjS⟩
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, inS_even_iff] at hjS
      rcases Nat.lt_trichotomy m k with hlt | rfl | hgt
      · have hm : m = k - 1 := by omega
        have hk1 : 1 ≤ k := by omega
        right
        refine ⟨hk1, ?_⟩
        simpa [hm, show k - 1 + 1 = k by omega] using hjS
      · left; exact hjS
      · omega
    · exfalso
      exact inS_odd_false m hjS
  · rintro (h | ⟨hk1, hkm1, hk0⟩)
    · refine ⟨2 * k, by omega, by omega, ?_⟩
      rw [inS_even_iff]
      exact h
    · refine ⟨2 * (k - 1), by omega, by omega, ?_⟩
      rw [inS_even_iff, show k - 1 + 1 = k by omega]
      exact ⟨hkm1, hk0⟩

private def block (k : ℕ) : List ℕ :=
  if tm k = 1 then
    if tm (k + 1) = 0 then [0] else [1, 0]
  else
    if 1 ≤ k ∧ tm (k - 1) = 1 then [] else [0, 1]

private lemma pair_filter_eq_block (k : ℕ) :
    ([2 * k, 2 * k + 1].filter (fun i => decide (keep i))).map letter = block k := by
  have hk0 := tm_lt_two k
  have hk1 := tm_lt_two (k + 1)
  have keep_even : keep (2 * k) ↔ ¬ (1 ≤ k ∧ tm (k - 1) = 1 ∧ tm k = 0) := by
    rw [keep, tail_even_iff]
  have keep_odd : keep (2 * k + 1) ↔
      ¬ ((tm k = 1 ∧ tm (k + 1) = 0) ∨ (1 ≤ k ∧ tm (k - 1) = 1 ∧ tm k = 0)) := by
    rw [keep, tail_odd_iff]
  by_cases htm : tm k = 1
  · by_cases htm1 : tm (k + 1) = 0
    · have ke : keep (2 * k) := by rw [keep_even]; omega
      have ko : ¬ keep (2 * k + 1) := by rw [keep_odd]; exact not_not.mpr (Or.inl ⟨htm, htm1⟩)
      have hin : inS (2 * k) := (inS_even_iff k).mpr ⟨htm, htm1⟩
      simp [block, htm, htm1, ke, ko, letter, hin]
    · have htm1' : tm (k + 1) = 1 := by omega
      have ke : keep (2 * k) := by rw [keep_even]; omega
      have ko : keep (2 * k + 1) := by rw [keep_odd]; omega
      have hin0 : ¬ inS (2 * k) := by rw [inS_even_iff]; omega
      have hin1 : ¬ inS (2 * k + 1) := inS_odd_false k
      simp [block, htm, htm1, ke, ko, letter, hin0, hin1, tm_two_mul, tm_two_mul_add_one]
  · have htm0 : tm k = 0 := by omega
    by_cases hprev : 1 ≤ k ∧ tm (k - 1) = 1
    · have ke : ¬ keep (2 * k) := by rw [keep_even]; exact not_not.mpr ⟨hprev.1, hprev.2, htm0⟩
      have ko : ¬ keep (2 * k + 1) := by
        rw [keep_odd]; exact not_not.mpr (Or.inr ⟨hprev.1, hprev.2, htm0⟩)
      simp [block, htm0, hprev, ke, ko]
    · have ke : keep (2 * k) := by rw [keep_even]; intro h; exact hprev ⟨h.1, h.2.1⟩
      have ko : keep (2 * k + 1) := by rw [keep_odd]; rintro (h | h); omega; exact hprev ⟨h.1, h.2.1⟩
      have hin0 : ¬ inS (2 * k) := by rw [inS_even_iff]; omega
      have hin1 : ¬ inS (2 * k + 1) := inS_odd_false k
      simp [block, htm0, hprev, ke, ko, letter, hin0, hin1, tm_two_mul, tm_two_mul_add_one]

private lemma keep_infinite : (Set.ofPred keep).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  by_cases h1 : tm (n + 1) = 1
  · refine ⟨2 * (n + 1), ?_, by omega⟩
    dsimp [keep]; rw [tail_even_iff]; omega
  · by_cases h2 : tm (n + 2) = 1
    · refine ⟨2 * (n + 2), ?_, by omega⟩
      dsimp [keep]; rw [tail_even_iff]; omega
    · have h1' : tm (n + 1) = 0 := by have := tm_lt_two (n + 1); omega
      have h2' : tm (n + 2) = 0 := by have := tm_lt_two (n + 2); omega
      have h3' : tm (n + 3) = 1 := by
        by_contra hne
        have h30 : tm (n + 3) = 0 := by have := tm_lt_two (n + 3); omega
        exact tm_no_triple (n + 1) 0 ⟨h1', h2', h30⟩
      refine ⟨2 * (n + 3), ?_, by omega⟩
      dsimp [keep]; rw [tail_even_iff]; omega

private def keptLen (M : ℕ) : ℕ := ((List.range M).flatMap block).length

private def onesLen (M : ℕ) : ℕ := ((List.range M).flatMap block).count 1

private lemma keptLen_zero : keptLen 0 = 0 := by simp [keptLen]

private lemma onesLen_zero : onesLen 0 = 0 := by simp [onesLen]

private lemma keptLen_succ (M : ℕ) : keptLen (M + 1) = keptLen M + (block M).length := by
  simp [keptLen, List.range_succ]

private lemma onesLen_succ (M : ℕ) : onesLen (M + 1) = onesLen M + (block M).count 1 := by
  simp [onesLen, List.range_succ, List.count_append]

private lemma range_filter_keep_eq_flatMap (M : ℕ) :
    ((List.range (2 * M)).filter (fun i => decide (keep i))).map letter =
      (List.range M).flatMap block := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hrange : List.range (2 * (M + 1)) = List.range (2 * M) ++ [2 * M, 2 * M + 1] := by
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, List.range_succ, List.range_succ,
        List.append_assoc]
      rfl
    rw [hrange, List.filter_append, List.map_append, ih, pair_filter_eq_block,
      List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private lemma range_filter_bval_eq (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (f : ℕ → ℕ) :
    ((List.range N).filter (fun i => decide (P i))).length = Nat.count P N ∧
    ((List.range N).filter (fun i => decide (P i))).map f =
      (List.range (Nat.count P N)).map (fun idx => f (Nat.nth P idx)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, Nat.count_succ]
    by_cases hP : P N
    · have hlen : ((List.range N).filter (fun i => decide (P i)) ++ [N]).length =
          Nat.count P N + 1 := by
        simp [ih.1]
      refine ⟨by simpa [hP] using hlen, ?_⟩
      simp [hP, List.range_succ, ih.2, Nat.nth_count hP]
    · simp [hP, ih.1, ih.2]

private lemma keptLen_eq_count (M : ℕ) : keptLen M = Nat.count keep (2 * M) := by
  have h := (range_filter_bval_eq keep (2 * M) letter).1
  have h2 : (((List.range (2 * M)).filter (fun i => decide (keep i))).map letter).length =
      keptLen M := by
    rw [range_filter_keep_eq_flatMap]
    rfl
  rw [List.length_map] at h2
  omega

private lemma bval_eq_flatMap_getElem (M idx : ℕ) (hidx : idx < keptLen M) :
    bval idx = ((List.range M).flatMap block)[idx]'(by simpa [keptLen] using hidx) := by
  have h := (range_filter_bval_eq keep (2 * M) letter).2
  rw [range_filter_keep_eq_flatMap, ← keptLen_eq_count] at h
  have hget := congrArg (fun l => l[idx]?) h
  have hlen1 : idx < ((List.range (keptLen M)).map (fun j => letter (Nat.nth keep j))).length := by
    simpa using hidx
  have hlen2 : idx < ((List.range M).flatMap block).length := by
    simpa [keptLen] using hidx
  simp only [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, Option.some.injEq,
    List.getElem_map, List.getElem_range] at hget
  exact hget.symm

private lemma bval_block_getElem (k r : ℕ) (hr : r < (block k).length) :
    bval (keptLen k + r) = (block k)[r] := by
  have hlt : keptLen k + r < keptLen (k + 1) := by
    rw [keptLen_succ]
    omega
  rw [bval_eq_flatMap_getElem (k + 1) (keptLen k + r) hlt]
  have happ : (List.range (k + 1)).flatMap block = (List.range k).flatMap block ++ block k := by
    simp [List.range_succ]
  simp_rw [happ]
  have hlen : ((List.range k).flatMap block).length = keptLen k := rfl
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

private lemma onesLen_eq_count (M : ℕ) :
    onesLen M = Nat.count (fun i => bval i = 1) (keptLen M) := by
  have h : (List.range (keptLen M)).map bval = (List.range M).flatMap block := by
    apply List.ext_getElem
    · simp [keptLen]
    · intro idx h1 h2
      have hidx : idx < keptLen M := by simpa using h1
      simpa using bval_eq_flatMap_getElem M idx hidx
  have hcnt : ∀ N : ℕ, ((List.range N).map bval).count 1 =
      Nat.count (fun i => bval i = 1) N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.count_append, ih, Nat.count_succ]
      by_cases hb : bval N = 1
      · simp [hb]
      · have hne : ([bval N] : List ℕ).count 1 = 0 := by simp [hb]
        simp [hb, hne]
  rw [onesLen, ← h, hcnt]

private def hasOne (k : ℕ) : Prop := (block k).count 1 = 1

private instance (k : ℕ) : Decidable (hasOne k) := inferInstanceAs (Decidable ((block k).count 1 = 1))

private def posOne (k : ℕ) : ℕ :=
  if block k = [1, 0] then keptLen k else keptLen k + 1

private lemma block_cases (k : ℕ) :
    block k = [0] ∨ block k = [1, 0] ∨ block k = [] ∨ block k = [0, 1] := by
  dsimp [block]
  split_ifs <;> simp

private lemma hasOne_iff_block (k : ℕ) :
    hasOne k ↔ block k = [1, 0] ∨ block k = [0, 1] := by
  rcases block_cases k with h | h | h | h <;> simp [hasOne, h]

private lemma bval_posOne {k : ℕ} (hk : hasOne k) : bval (posOne k) = 1 := by
  rw [hasOne_iff_block] at hk
  rcases hk with h | h
  · simp only [posOne, h, ↓reduceIte]
    simpa [h] using bval_block_getElem k 0 (by simp [h])
  · have hne : block k ≠ [1, 0] := by simp [h]
    simp only [posOne, hne, ↓reduceIte]
    simpa [h] using bval_block_getElem k 1 (by simp [h])

private lemma posOne_lt_keptLen_succ {k : ℕ} (hk : hasOne k) : posOne k < keptLen (k + 1) := by
  rw [keptLen_succ]
  rw [hasOne_iff_block] at hk
  rcases hk with h | h <;> simp [posOne, h]

private lemma keptLen_le_posOne (k : ℕ) : keptLen k ≤ posOne k := by
  dsimp [posOne]
  split_ifs <;> omega

private lemma keptLen_mono {a b : ℕ} (hab : a ≤ b) : keptLen a ≤ keptLen b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => rw [keptLen_succ]; omega

private lemma posOne_strictMono {k₁ k₂ : ℕ} (h1 : hasOne k₁) (h12 : k₁ < k₂) :
    posOne k₁ < posOne k₂ :=
  lt_of_lt_of_le (posOne_lt_keptLen_succ h1)
    (le_trans (keptLen_mono h12) (keptLen_le_posOne k₂))

private lemma keptLen_two_step (M : ℕ) : keptLen (M + 2) ≥ keptLen M + 1 := by
  rw [keptLen_succ, keptLen_succ]
  rcases eq_or_ne (block M) [] with hM | hM
  · have htm0 : tm M = 0 := by
      by_contra h1
      have : tm M = 1 := by have := tm_lt_two M; omega
      by_cases c2 : tm (M + 1) = 0 <;> simp [block, this, c2] at hM
    have hM1 : block (M + 1) ≠ [] := by
      by_cases c1 : tm (M + 1) = 1 <;> simp [block, c1, htm0]
      split_ifs <;> simp
    have hlen : 0 < (block (M + 1)).length := List.length_pos_of_ne_nil hM1
    omega
  · have hlen : 0 < (block M).length := List.length_pos_of_ne_nil hM
    omega

private lemma bval_eq_one_exists_posOne {i : ℕ} (hi : bval i = 1) :
    ∃ k, hasOne k ∧ i = posOne k := by
  have hex : ∃ M, i < keptLen M := by
    by_contra hno
    push Not at hno
    have hbd : ∀ M, keptLen M ≤ i := hno
    have hgrow : ∀ t, t ≤ keptLen (2 * t) := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        have := keptLen_two_step (2 * t)
        rw [show 2 * (t + 1) = 2 * t + 2 by omega]
        omega
    have := hbd (2 * (i + 1))
    have := hgrow (i + 1)
    omega
  classical
  let M := Nat.find hex
  have hMlt : i < keptLen M := Nat.find_spec hex
  have hMpos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, keptLen_zero] at hMlt
    omega
  let k := M - 1
  have hMk : M = k + 1 := by omega
  have hk_le : keptLen k ≤ i := by
    by_contra hlt
    exact Nat.find_min hex (by omega : k < M) (by omega)
  have hik : i < keptLen (k + 1) := by rwa [← hMk]
  let r := i - keptLen k
  have hr : r < (block k).length := by
    rw [keptLen_succ] at hik
    omega
  have hb : (block k)[r] = 1 := by
    have := bval_block_getElem k r hr
    rw [show keptLen k + r = i by omega] at this
    omega
  rcases block_cases k with h | h | h | h
  · simp [h] at hb
  · have hk1 : hasOne k := by rw [hasOne_iff_block]; left; exact h
    have hr0 : r = 0 := by
      have : r < 2 := by simpa [h] using hr
      rcases (by omega : r = 0 ∨ r = 1) with h0 | h1
      · exact h0
      · simp [h, h1] at hb
    exact ⟨k, hk1, by simp [posOne, h]; omega⟩
  · simp [h] at hr
  · have hk1 : hasOne k := by rw [hasOne_iff_block]; right; exact h
    have hr1 : r = 1 := by
      have : r < 2 := by simpa [h] using hr
      rcases (by omega : r = 0 ∨ r = 1) with h0 | h1
      · simp [h, h0] at hb
      · exact h1
    have hne : block k ≠ [1, 0] := by simp [h]
    exact ⟨k, hk1, by simp [posOne, hne]; omega⟩

private lemma hasOne_gap {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (h1 : hasOne k₁) (h2 : hasOne k₂)
    (hmin : ∀ j, k₁ < j → j < k₂ → ¬ hasOne j) :
    ((posOne k₂ : ℤ) - (posOne k₁ : ℤ)) ∈ ({1, 2, 4, 5} : Set ℤ) := by
  have hk0 : ∀ m, tm m = 0 ∨ tm m = 1 := fun m => by have := tm_lt_two m; omega
  have hasOne_11 : ∀ m, tm m = 1 → tm (m + 1) = 1 → hasOne m ∧ block m = [1, 0] := by
    intro m hm hm1
    have hb : block m = [1, 0] := by simp [block, hm, hm1]
    exact ⟨(hasOne_iff_block m).mpr (Or.inl hb), hb⟩
  have not_hasOne_10 : ∀ m, tm m = 1 → tm (m + 1) = 0 → ¬ hasOne m ∧ block m = [0] := by
    intro m hm hm1
    have hb : block m = [0] := by simp [block, hm, hm1]
    exact ⟨by simp [hasOne, hb], hb⟩
  have not_hasOne_0_prev1 : ∀ m, 1 ≤ m → tm (m - 1) = 1 → tm m = 0 → ¬ hasOne m ∧ block m = [] := by
    intro m hm hm1 hm0
    have hb : block m = [] := by simp [block, hm, hm1, hm0]
    exact ⟨by simp [hasOne, hb], hb⟩
  have hasOne_0_noprev : ∀ m, tm m = 0 → (m = 0 ∨ tm (m - 1) = 0) →
      hasOne m ∧ block m = [0, 1] := by
    intro m hm hprev
    have hnp : ¬ (1 ≤ m ∧ tm (m - 1) = 1) := by rcases hprev with rfl | hp <;> omega
    have hb : block m = [0, 1] := by simp [block, hm, hnp]
    exact ⟨(hasOne_iff_block m).mpr (Or.inr hb), hb⟩
  rw [hasOne_iff_block] at h1
  rcases h1 with hb1 | hb1
  · -- block k₁ = [1, 0]
    have hp1 : posOne k₁ = keptLen k₁ := by simp [posOne, hb1]
    have htm_k1 : tm k₁ = 1 ∧ tm (k₁ + 1) = 1 := by
      by_cases c1 : tm k₁ = 1 <;> by_cases c2 : tm (k₁ + 1) = 0
      · simp [block, c1, c2] at hb1
      · exact ⟨c1, by have := tm_lt_two (k₁ + 1); omega⟩
      · by_cases c3 : 1 ≤ k₁ ∧ tm (k₁ - 1) = 1 <;> simp [block, c1, c3] at hb1
      · by_cases c3 : 1 ≤ k₁ ∧ tm (k₁ - 1) = 1 <;> simp [block, c1, c3] at hb1
    have htm_k1_2 : tm (k₁ + 2) = 0 := by
      rcases hk0 (k₁ + 2) with h0 | h1'
      · exact h0
      · exfalso; exact tm_no_triple k₁ 1 ⟨htm_k1.1, htm_k1.2, h1'⟩
    have hnh1 := not_hasOne_10 (k₁ + 1) htm_k1.2 htm_k1_2
    have hnh2 := not_hasOne_0_prev1 (k₁ + 2) (by omega) (by simpa using htm_k1.2) htm_k1_2
    have hk2_ge3 : k₁ + 3 ≤ k₂ := by
      by_contra hlt
      have : k₂ = k₁ + 1 ∨ k₂ = k₁ + 2 := by omega
      rcases this with rfl | rfl
      · exact hnh1.1 h2
      · exact hnh2.1 h2
    rcases hk0 (k₁ + 3) with htm3 | htm3
    · have hh3 := hasOne_0_noprev (k₁ + 3) htm3 (Or.inr (by simpa using htm_k1_2))
      have hk2_eq : k₂ = k₁ + 3 := by
        by_contra hne
        exact hmin (k₁ + 3) (by omega) (by omega) hh3.1
      subst hk2_eq
      have hp2 : posOne (k₁ + 3) = keptLen (k₁ + 3) + 1 := by simp [posOne, hh3.2]
      have hl : keptLen (k₁ + 3) = keptLen k₁ + 3 := by
        rw [keptLen_succ, keptLen_succ, keptLen_succ, hb1, hnh1.2, hnh2.2]
        simp
      have : (posOne (k₁ + 3) : ℤ) - posOne k₁ = 4 := by omega
      simp [this]
    · have htm4 : tm (k₁ + 4) = 0 := by
        rcases hk0 (k₁ + 4) with h0 | h1'
        · exact h0
        · exfalso; exact tm_no_11011 k₁ ⟨htm_k1.1, htm_k1.2, htm_k1_2, htm3, h1'⟩
      have hnh3 := not_hasOne_10 (k₁ + 3) htm3 htm4
      have hnh4 := not_hasOne_0_prev1 (k₁ + 4) (by omega) (by simpa using htm3) htm4
      have htm5 : tm (k₁ + 5) = 0 := by
        rcases hk0 (k₁ + 5) with h0 | h1'
        · exact h0
        · exfalso; exact tm_no_110101 k₁ ⟨htm_k1.1, htm_k1.2, htm_k1_2, htm3, htm4, h1'⟩
      have hh5 := hasOne_0_noprev (k₁ + 5) htm5 (Or.inr (by simpa using htm4))
      have hk2_eq : k₂ = k₁ + 5 := by
        by_contra hne
        rcases (by omega : k₂ = k₁ + 3 ∨ k₂ = k₁ + 4 ∨ k₁ + 5 < k₂) with rfl | rfl | hgt
        · exact hnh3.1 h2
        · exact hnh4.1 h2
        · exact hmin (k₁ + 5) (by omega) hgt hh5.1
      subst hk2_eq
      have hp2 : posOne (k₁ + 5) = keptLen (k₁ + 5) + 1 := by simp [posOne, hh5.2]
      have hl : keptLen (k₁ + 5) = keptLen k₁ + 4 := by
        rw [keptLen_succ, keptLen_succ, keptLen_succ, keptLen_succ, keptLen_succ,
          hb1, hnh1.2, hnh2.2, hnh3.2, hnh4.2]
        simp
      have : (posOne (k₁ + 5) : ℤ) - posOne k₁ = 5 := by omega
      simp [this]
  · -- block k₁ = [0, 1]
    have hne1 : block k₁ ≠ [1, 0] := by simp [hb1]
    have hp1 : posOne k₁ = keptLen k₁ + 1 := by simp [posOne, hne1]
    have htm_k1 : tm k₁ = 0 ∧ (k₁ = 0 ∨ (1 ≤ k₁ ∧ tm (k₁ - 1) = 0)) := by
      by_cases c1 : tm k₁ = 1
      · exfalso; by_cases c2 : tm (k₁ + 1) = 0 <;> simp [block, c1, c2] at hb1
      · have h0 : tm k₁ = 0 := by have := tm_lt_two k₁; omega
        by_cases c2 : 1 ≤ k₁ ∧ tm (k₁ - 1) = 1
        · simp [block, c1, c2] at hb1
        · refine ⟨h0, ?_⟩
          rcases eq_or_ne k₁ 0 with rfl | hkpos
          · left; rfl
          · right; exact ⟨by omega, by have := tm_lt_two (k₁ - 1); omega⟩
    have htm_next : tm (k₁ + 1) = 1 := by
      rcases htm_k1.2 with rfl | ⟨hk1p, hp⟩
      · exact tm_one
      · rcases hk0 (k₁ + 1) with h0 | h1'
        · exfalso
          exact tm_no_triple (k₁ - 1) 0 ⟨hp,
            by simpa [show k₁ - 1 + 1 = k₁ by omega] using htm_k1.1,
            by simpa [show k₁ - 1 + 2 = k₁ + 1 by omega] using h0⟩
        · exact h1'
    rcases hk0 (k₁ + 2) with htm2 | htm2
    · have h0ne : k₁ ≠ 0 := by
        rintro rfl
        simp only [Nat.zero_add, tm_two] at htm2
        omega
      have hprev : 1 ≤ k₁ ∧ tm (k₁ - 1) = 0 := by
        rcases htm_k1.2 with h0 | hp
        · exact absurd h0 h0ne
        · exact hp
      have hnh1 := not_hasOne_10 (k₁ + 1) htm_next htm2
      have hnh2 := not_hasOne_0_prev1 (k₁ + 2) (by omega) (by simpa using htm_next) htm2
      have htm3 : tm (k₁ + 3) = 1 := by
        rcases hk0 (k₁ + 3) with h0 | h1'
        · exfalso
          exact tm_no_00100 (k₁ - 1) ⟨hprev.2,
            by simpa [show k₁ - 1 + 1 = k₁ by omega] using htm_k1.1,
            by simpa [show k₁ - 1 + 2 = k₁ + 1 by omega] using htm_next,
            by simpa [show k₁ - 1 + 3 = k₁ + 2 by omega] using htm2,
            by simpa [show k₁ - 1 + 4 = k₁ + 3 by omega] using h0⟩
        · exact h1'
      have htm4 : tm (k₁ + 4) = 1 := by
        rcases hk0 (k₁ + 4) with h0 | h1'
        · exfalso
          exact tm_no_001010 k₁ hprev.1 ⟨hprev.2, htm_k1.1, htm_next, htm2, htm3, h0⟩
        · exact h1'
      have hh3 := hasOne_11 (k₁ + 3) htm3 htm4
      have hk2_eq : k₂ = k₁ + 3 := by
        by_contra hne
        rcases (by omega : k₂ = k₁ + 1 ∨ k₂ = k₁ + 2 ∨ k₁ + 3 < k₂) with rfl | rfl | hgt
        · exact hnh1.1 h2
        · exact hnh2.1 h2
        · exact hmin (k₁ + 3) (by omega) hgt hh3.1
      subst hk2_eq
      have hp2 : posOne (k₁ + 3) = keptLen (k₁ + 3) := by simp [posOne, hh3.2]
      have hl : keptLen (k₁ + 3) = keptLen k₁ + 3 := by
        rw [keptLen_succ, keptLen_succ, keptLen_succ, hb1, hnh1.2, hnh2.2]
        simp
      have : (posOne (k₁ + 3) : ℤ) - posOne k₁ = 2 := by omega
      simp [this]
    · have hh1 := hasOne_11 (k₁ + 1) htm_next htm2
      have hk2_eq : k₂ = k₁ + 1 := by
        by_contra hne
        exact hmin (k₁ + 1) (by omega) (by omega) hh1.1
      subst hk2_eq
      have hp2 : posOne (k₁ + 1) = keptLen (k₁ + 1) := by simp [posOne, hh1.2]
      have hl : keptLen (k₁ + 1) = keptLen k₁ + 2 := by
        rw [keptLen_succ, hb1]
        simp
      have : (posOne (k₁ + 1) : ℤ) - posOne k₁ = 1 := by omega
      simp [this]

private lemma tm_no_10101 (k : ℕ) :
    ¬ (tm k = 1 ∧ tm (k + 1) = 0 ∧ tm (k + 2) = 1 ∧ tm (k + 3) = 0 ∧ tm (k + 4) = 1) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show q + q = 2 * q by omega, tm_two_mul] at h0
    rw [show q + q + 2 = 2 * (q + 1) by omega, tm_two_mul] at h2
    rw [show q + q + 4 = 2 * (q + 2) by omega, tm_two_mul] at h4
    exact tm_no_triple q 1 ⟨h0, h2, h4⟩
  · rw [tm_two_mul_add_one] at h0
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, tm_two_mul] at h1
    rw [show 2 * q + 1 + 3 = 2 * (q + 2) by omega, tm_two_mul] at h3
    have hq0 : tm q = 0 := by have := tm_lt_two q; omega
    exact tm_no_triple q 0 ⟨hq0, h1, h3⟩

private lemma tm_no_01010 (k : ℕ) :
    ¬ (tm k = 0 ∧ tm (k + 1) = 1 ∧ tm (k + 2) = 0 ∧ tm (k + 3) = 1 ∧ tm (k + 4) = 0) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show q + q = 2 * q by omega, tm_two_mul] at h0
    rw [show q + q + 2 = 2 * (q + 1) by omega, tm_two_mul] at h2
    rw [show q + q + 4 = 2 * (q + 2) by omega, tm_two_mul] at h4
    exact tm_no_triple q 0 ⟨h0, h2, h4⟩
  · rw [tm_two_mul_add_one] at h0
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, tm_two_mul] at h1
    rw [show 2 * q + 1 + 3 = 2 * (q + 2) by omega, tm_two_mul] at h3
    have hq1 : tm q = 1 := by have := tm_lt_two q; omega
    exact tm_no_triple q 1 ⟨hq1, h1, h3⟩

private lemma onesLen_five_step (M : ℕ) : onesLen (M + 5) ≥ onesLen M + 1 := by
  have hstep : ∀ j, ¬ hasOne j → ¬ hasOne (j + 1) →
      (tm j = 1 ∧ tm (j + 1) = 0) ∨ (tm j = 0 ∧ tm (j + 1) = 1) := by
    intro j hj hj1
    have ht0 : tm j = 0 ∨ tm j = 1 := by have := tm_lt_two j; omega
    have ht1 : tm (j + 1) = 0 ∨ tm (j + 1) = 1 := by have := tm_lt_two (j + 1); omega
    rcases ht0 with h0 | h0 <;> rcases ht1 with h1 | h1
    · exfalso; apply hj1; rw [hasOne_iff_block]; right
      have h1ne : tm (j + 1) ≠ 1 := by omega
      simp [block, h1ne, h0]
    · right; exact ⟨h0, h1⟩
    · left; exact ⟨h0, h1⟩
    · exfalso; apply hj; rw [hasOne_iff_block]; left; simp [block, h0, h1]
  rw [onesLen_succ, onesLen_succ, onesLen_succ, onesLen_succ, onesLen_succ]
  by_cases h0 : hasOne M
  · rw [hasOne] at h0; omega
  by_cases h1 : hasOne (M + 1)
  · rw [hasOne] at h1; omega
  by_cases h2 : hasOne (M + 2)
  · rw [hasOne] at h2; omega
  by_cases h3 : hasOne (M + 3)
  · rw [hasOne] at h3; omega
  by_cases h4 : hasOne (M + 4)
  · rw [hasOne] at h4; omega
  exfalso
  have hs0 := hstep M h0 h1
  have hs1 := hstep (M + 1) h1 h2
  have hs2 := hstep (M + 2) h2 h3
  have hs3 := hstep (M + 3) h3 h4
  rw [show M + 1 + 1 = M + 2 by omega] at hs1
  rw [show M + 2 + 1 = M + 3 by omega] at hs2
  rw [show M + 3 + 1 = M + 4 by omega] at hs3
  rcases hs0 with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
  rcases hs1 with ⟨b1, a2⟩ | ⟨b1, a2⟩ <;>
  rcases hs2 with ⟨b2, a3⟩ | ⟨b2, a3⟩ <;>
  rcases hs3 with ⟨b3, a4⟩ | ⟨b3, a4⟩ <;>
  first
  | omega
  | exact tm_no_10101 M ⟨a0, a1, a2, a3, a4⟩
  | exact tm_no_01010 M ⟨a0, a1, a2, a3, a4⟩

private lemma bval_one_infinite : (Set.ofPred (fun i => bval i = 1)).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro i
  have hgrow : ∀ t, t ≤ keptLen (2 * t) := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have := keptLen_two_step (2 * t)
      rw [show 2 * (t + 1) = 2 * t + 2 by omega]
      omega
  let M := 2 * (i + 1)
  have hMgt : i < keptLen M := lt_of_lt_of_le (Nat.lt_succ_self i) (hgrow (i + 1))
  have h5 := onesLen_five_step M
  rw [onesLen_succ, onesLen_succ, onesLen_succ, onesLen_succ, onesLen_succ] at h5
  have hcnt0 : ∀ k, ¬ hasOne k → (block k).count 1 = 0 := by
    intro k hk
    rcases block_cases k with h | h | h | h <;> simp [hasOne, h] at hk ⊢
  have hmem : hasOne M ∨ hasOne (M + 1) ∨ hasOne (M + 2) ∨ hasOne (M + 3) ∨ hasOne (M + 4) := by
    by_contra hnone
    simp only [not_or] at hnone
    rw [hcnt0 M hnone.1, hcnt0 (M + 1) hnone.2.1, hcnt0 (M + 2) hnone.2.2.1,
      hcnt0 (M + 3) hnone.2.2.2.1, hcnt0 (M + 4) hnone.2.2.2.2] at h5
    omega
  rcases hmem with h | h | h | h | h
  · exact ⟨posOne M, bval_posOne h, lt_of_lt_of_le hMgt (keptLen_le_posOne M)⟩
  · exact ⟨posOne (M + 1), bval_posOne h,
      lt_of_lt_of_le hMgt (le_trans (keptLen_mono (by omega)) (keptLen_le_posOne (M + 1)))⟩
  · exact ⟨posOne (M + 2), bval_posOne h,
      lt_of_lt_of_le hMgt (le_trans (keptLen_mono (by omega)) (keptLen_le_posOne (M + 2)))⟩
  · exact ⟨posOne (M + 3), bval_posOne h,
      lt_of_lt_of_le hMgt (le_trans (keptLen_mono (by omega)) (keptLen_le_posOne (M + 3)))⟩
  · exact ⟨posOne (M + 4), bval_posOne h,
      lt_of_lt_of_le hMgt (le_trans (keptLen_mono (by omega)) (keptLen_le_posOne (M + 4)))⟩

private lemma part1 : ∀ n : ℕ, 2 ≤ n → ((a n : ℤ) - (a (n - 1) : ℤ)) ∈ ({1, 2, 4, 5} : Set ℤ) := by
  intro n hn
  classical
  let P : ℕ → Prop := fun i => bval i = 1
  have hinf := bval_one_infinite
  let r := n - 2
  have hn1 : n - 1 = r + 1 := by omega
  have hn2 : n - 1 - 1 = r := by omega
  let i₁ := Nat.nth P r
  let i₂ := Nat.nth P (r + 1)
  have hi1 : bval i₁ = 1 := Nat.nth_mem_of_infinite hinf r
  have hi2 : bval i₂ = 1 := Nat.nth_mem_of_infinite hinf (r + 1)
  have hi12 : i₁ < i₂ := Nat.nth_strictMono hinf (by omega)
  rcases bval_eq_one_exists_posOne hi1 with ⟨k₁, hk1, hpos1⟩
  rcases bval_eq_one_exists_posOne hi2 with ⟨k₂, hk2, hpos2⟩
  have hk12 : k₁ < k₂ := by
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hlt
    · rw [hpos1, hpos2] at hi12; exact absurd hi12 (lt_irrefl _)
    · have := posOne_strictMono hk2 hgt
      rw [← hpos1, ← hpos2] at this
      omega
  have hmin : ∀ j, k₁ < j → j < k₂ → ¬ hasOne j := by
    intro j hj1 hj2 hj
    have hlt1 : i₁ < posOne j := by rw [hpos1]; exact posOne_strictMono hk1 hj1
    have hlt2 : posOne j < i₂ := by rw [hpos2]; exact posOne_strictMono hj hj2
    have hPj : P (posOne j) := bval_posOne hj
    have hc1 : Nat.count P (i₁ + 1) = r + 1 := by
      rw [Nat.count_succ, if_pos hi1, Nat.count_nth (fun hf => False.elim (hinf hf))]
    have hc2 : Nat.count P i₂ = r + 1 := Nat.count_nth (fun hf => False.elim (hinf hf))
    have hc_le1 : Nat.count P (i₁ + 1) ≤ Nat.count P (posOne j) :=
      Nat.count_monotone P hlt1
    have hc_le2 : Nat.count P (posOne j + 1) ≤ Nat.count P i₂ :=
      Nat.count_monotone P hlt2
    rw [Nat.count_succ, if_pos hPj] at hc_le2
    omega
  have hgap := hasOne_gap hk12 hk1 hk2 hmin
  have ha : (a n : ℤ) - (a (n - 1) : ℤ) = (posOne k₂ : ℤ) - (posOne k₁ : ℤ) := by
    dsimp [a]
    rw [show n - 1 - 1 = r by omega, show n - 1 = r + 1 by omega]
    change (i₂ + 1 : ℤ) - (i₁ + 1 : ℤ) = (posOne k₂ : ℤ) - (posOne k₁ : ℤ)
    rw [hpos1, hpos2]
    ring
  rw [ha]
  exact hgap

private def c00 (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun k => tm k = 0 ∧ tm (k + 1) = 0)).card

private def c10 (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun k => tm k = 1 ∧ tm (k + 1) = 0)).card

private def c10_prev (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun k => 1 ≤ k ∧ tm (k - 1) = 1 ∧ tm k = 0)).card

private def halfOnes (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun j => tm j = 1)).card

private lemma c00_zero : c00 0 = 0 := by simp [c00]
private lemma c10_zero : c10 0 = 0 := by simp [c10]
private lemma c10_prev_zero : c10_prev 0 = 0 := by simp [c10_prev]
private lemma halfOnes_zero : halfOnes 0 = 0 := by simp [halfOnes]

private lemma c00_succ (M : ℕ) :
    c00 (M + 1) = c00 M + if tm M = 0 ∧ tm (M + 1) = 0 then 1 else 0 := by
  simp only [c00, Finset.range_add_one, Finset.filter_insert]
  have hm : M ∉ (Finset.range M).filter (fun k => tm k = 0 ∧ tm (k + 1) = 0) := by simp
  split_ifs <;> simp [hm]

private lemma c10_succ (M : ℕ) :
    c10 (M + 1) = c10 M + if tm M = 1 ∧ tm (M + 1) = 0 then 1 else 0 := by
  simp only [c10, Finset.range_add_one, Finset.filter_insert]
  have hm : M ∉ (Finset.range M).filter (fun k => tm k = 1 ∧ tm (k + 1) = 0) := by simp
  split_ifs <;> simp [hm]

private lemma c10_prev_succ (M : ℕ) :
    c10_prev (M + 1) = c10_prev M + if 1 ≤ M ∧ tm (M - 1) = 1 ∧ tm M = 0 then 1 else 0 := by
  simp only [c10_prev, Finset.range_add_one, Finset.filter_insert]
  have hm : M ∉ (Finset.range M).filter (fun k => 1 ≤ k ∧ tm (k - 1) = 1 ∧ tm k = 0) := by simp
  split_ifs <;> simp [hm]

private lemma halfOnes_succ (M : ℕ) :
    halfOnes (M + 1) = halfOnes M + if tm M = 1 then 1 else 0 := by
  simp only [halfOnes, Finset.range_add_one, Finset.filter_insert]
  have hm : M ∉ (Finset.range M).filter (fun j => tm j = 1) := by simp
  split_ifs <;> simp [hm]

private lemma c10_prev_succ_eq (M : ℕ) : c10_prev (M + 1) = c10 M := by
  induction M with
  | zero => simp [c10_prev_succ, c10_prev_zero, c10_zero]
  | succ M ih =>
    rw [c10_prev_succ, ih, c10_succ]
    simp

private lemma c10_prev_eq (M : ℕ) : c10_prev M = c10 (M - 1) := by
  rcases M with _ | M
  · simp [c10_prev_zero, c10_zero]
  · exact c10_prev_succ_eq M

private lemma keptLen_sum_eq (M : ℕ) :
    keptLen M + c10 M + 2 * c10_prev M = 2 * M := by
  induction M with
  | zero => simp [keptLen_zero, c10_zero, c10_prev_zero]
  | succ M ih =>
    rw [keptLen_succ, c10_succ, c10_prev_succ]
    have htm := tm_lt_two M
    have htm1 := tm_lt_two (M + 1)
    dsimp [block]
    split_ifs <;> simp <;> omega

private lemma onesLen_sum_eq (M : ℕ) :
    onesLen M + c10 M + c10_prev M = M := by
  induction M with
  | zero => simp [onesLen_zero, c10_zero, c10_prev_zero]
  | succ M ih =>
    rw [onesLen_succ, c10_succ, c10_prev_succ]
    have htm := tm_lt_two M
    have htm1 := tm_lt_two (M + 1)
    dsimp [block]
    split_ifs <;> simp <;> omega

private lemma c00_two_mul (M : ℕ) : c00 (2 * M) = c10 M := by
  induction M with
  | zero => simp [c00_zero, c10_zero]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, c00_succ, c00_succ, ih, c10_succ]
    have h1 : ¬ (tm (2 * M) = 0 ∧ tm (2 * M + 1) = 0) := fun ⟨a, b⟩ => tm_pair_ne M (by omega)
    have h2 : (tm (2 * M + 1) = 0 ∧ tm (2 * M + 1 + 1) = 0) ↔ (tm M = 1 ∧ tm (M + 1) = 0) := by
      rw [tm_two_mul_add_one, show 2 * M + 1 + 1 = 2 * (M + 1) by omega, tm_two_mul]
      have := tm_lt_two M
      omega
    simp [h1, h2]

private lemma c10_two_mul (M : ℕ) : c10 (2 * M) = halfOnes M + c00 M := by
  induction M with
  | zero => simp [c10_zero, halfOnes_zero, c00_zero]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, c10_succ, c10_succ, ih,
      halfOnes_succ, c00_succ]
    have h1 : (tm (2 * M) = 1 ∧ tm (2 * M + 1) = 0) ↔ tm M = 1 := by
      rw [tm_two_mul, tm_two_mul_add_one]
      have := tm_lt_two M
      omega
    have h2 : (tm (2 * M + 1) = 1 ∧ tm (2 * M + 1 + 1) = 0) ↔ (tm M = 0 ∧ tm (M + 1) = 0) := by
      rw [tm_two_mul_add_one, show 2 * M + 1 + 1 = 2 * (M + 1) by omega, tm_two_mul]
      have := tm_lt_two M
      omega
    simp [h1, h2]
    omega

private lemma halfOnes_two_mul (q : ℕ) : halfOnes (2 * q) = q := by
  induction q with
  | zero => simp [halfOnes_zero]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, halfOnes_succ, halfOnes_succ, ih]
    have := tm_pair_sum q
    have h0 := tm_lt_two (2 * q)
    have h1 := tm_lt_two (2 * q + 1)
    split_ifs <;> omega

private lemma halfOnes_bound (M : ℕ) : |2 * (halfOnes M : ℤ) - (M : ℤ)| ≤ 1 := by
  rcases Nat.even_or_odd M with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show q + q = 2 * q by omega, halfOnes_two_mul]
    simp
  · rw [halfOnes_succ, halfOnes_two_mul]
    split_ifs <;> (rw [abs_le]; omega)

private lemma S_D_bound : ∀ M : ℕ,
    |2 * ((c10 M : ℤ) + (c00 M : ℤ)) - (M : ℤ)| ≤ 5 * (Nat.log2 M : ℤ) + 5 ∧
    |6 * ((c10 M : ℤ) - (c00 M : ℤ)) - (M : ℤ)| ≤ 10 * (Nat.log2 M : ℤ) + 10 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases (by omega : M = 0 ∨ M = 1 ∨ 2 ≤ M) with rfl | rfl | hM2
    · simp [c10_zero, c00_zero]
    · have h10 : c10 1 = 0 := by simp [c10_succ, c10_zero, tm_zero, tm_one]
      have h00 : c00 1 = 0 := by simp [c00_succ, c00_zero, tm_zero, tm_one]
      simp [h10, h00]
      omega
    · let q := M / 2
      have hq_pos : 1 ≤ q := by omega
      have hq_lt : q < M := by omega
      have ihq := ih q hq_lt
      have hlog : Nat.log2 M = Nat.log2 q + 1 := by
        rw [Nat.log2_def M, if_pos hM2]
      have hhalf := halfOnes_bound q
      have hS2 : |2 * ((c10 (2 * q) : ℤ) + (c00 (2 * q) : ℤ)) - (2 * q : ℤ)| ≤
          5 * (Nat.log2 q : ℤ) + 5 + 1 := by
        rw [c00_two_mul, c10_two_mul]
        have heq : 2 * (((halfOnes q + c00 q : ℕ) : ℤ) + (c10 q : ℤ)) - (2 * q : ℤ) =
            (2 * ((c10 q : ℤ) + (c00 q : ℤ)) - (q : ℤ)) + (2 * (halfOnes q : ℤ) - (q : ℤ)) := by
          push_cast; ring
        rw [heq]
        exact le_trans (abs_add_le _ _) (add_le_add ihq.1 hhalf)
      have hD2 : |6 * ((c10 (2 * q) : ℤ) - (c00 (2 * q) : ℤ)) - (2 * q : ℤ)| ≤
          10 * (Nat.log2 q : ℤ) + 10 + 3 := by
        rw [c00_two_mul, c10_two_mul]
        have heq : 6 * (((halfOnes q + c00 q : ℕ) : ℤ) - (c10 q : ℤ)) - (2 * q : ℤ) =
            3 * (2 * (halfOnes q : ℤ) - (q : ℤ)) - (6 * ((c10 q : ℤ) - (c00 q : ℤ)) - (q : ℤ)) := by
          push_cast; ring
        rw [heq]
        calc
          |3 * (2 * (halfOnes q : ℤ) - (q : ℤ)) - (6 * ((c10 q : ℤ) - (c00 q : ℤ)) - (q : ℤ))|
              ≤ |3 * (2 * (halfOnes q : ℤ) - (q : ℤ))| + |6 * ((c10 q : ℤ) - (c00 q : ℤ)) - (q : ℤ)| :=
            abs_sub _ _
          _ = 3 * |2 * (halfOnes q : ℤ) - (q : ℤ)| + |6 * ((c10 q : ℤ) - (c00 q : ℤ)) - (q : ℤ)| := by
            rw [abs_mul]; norm_num
          _ ≤ 3 * 1 + (10 * (Nat.log2 q : ℤ) + 10) := add_le_add (by linarith) ihq.2
          _ = 10 * (Nat.log2 q : ℤ) + 10 + 3 := by ring
      rcases Nat.even_or_odd M with ⟨q', hq'⟩ | ⟨q', hq'⟩
      · have hqq : q = q' := by omega
        have hlog2 : Nat.log2 (2 * q) = Nat.log2 q + 1 := by
          rw [← show M = 2 * q by omega]; exact hlog
        rw [show M = 2 * q by omega, hlog2]
        push_cast
        refine ⟨by linarith, by linarith⟩
      · have hqq : q = q' := by omega
        have hc0 : c00 (2 * q + 1) = c00 (2 * q) := by
          rw [c00_succ]
          have hno : ¬ (tm (2 * q) = 0 ∧ tm (2 * q + 1) = 0) := fun ⟨a, b⟩ => tm_pair_ne q (by omega)
          simp [hno]
        have hlog2 : Nat.log2 (2 * q + 1) = Nat.log2 q + 1 := by
          rw [← show M = 2 * q + 1 by omega]; exact hlog
        rw [show M = 2 * q + 1 by omega, c10_succ, hc0, hlog2]
        push_cast
        split_ifs
        · refine ⟨?_, ?_⟩
          · have heq : 2 * (((c10 (2 * q) : ℤ) + 1) + (c00 (2 * q) : ℤ)) - (2 * (q : ℤ) + 1) =
                (2 * ((c10 (2 * q) : ℤ) + (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) + 1 := by ring
            rw [heq]
            have htri := abs_add_le (2 * ((c10 (2 * q) : ℤ) + (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) 1
            norm_num at htri; linarith
          · have heq : 6 * (((c10 (2 * q) : ℤ) + 1) - (c00 (2 * q) : ℤ)) - (2 * (q : ℤ) + 1) =
                (6 * ((c10 (2 * q) : ℤ) - (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) + 5 := by ring
            rw [heq]
            have htri := abs_add_le (6 * ((c10 (2 * q) : ℤ) - (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) 5
            norm_num at htri; linarith
        · simp only [add_zero]
          refine ⟨?_, ?_⟩
          · have heq : 2 * ((c10 (2 * q) : ℤ) + (c00 (2 * q) : ℤ)) - (2 * (q : ℤ) + 1) =
                (2 * ((c10 (2 * q) : ℤ) + (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) - 1 := by ring
            rw [heq]
            have htri := abs_sub (2 * ((c10 (2 * q) : ℤ) + (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) 1
            norm_num at htri; linarith
          · have heq : 6 * ((c10 (2 * q) : ℤ) - (c00 (2 * q) : ℤ)) - (2 * (q : ℤ) + 1) =
                (6 * ((c10 (2 * q) : ℤ) - (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) - 1 := by ring
            rw [heq]
            have htri := abs_sub (6 * ((c10 (2 * q) : ℤ) - (c00 (2 * q) : ℤ)) - (2 * q : ℤ)) 1
            norm_num at htri; linarith

private lemma c10_bound (M : ℕ) : |3 * (c10 M : ℤ) - (M : ℤ)| ≤ 7 * (Nat.log2 M : ℤ) + 7 := by
  have hSD := S_D_bound M
  have heq : 4 * (3 * (c10 M : ℤ) - (M : ℤ)) =
      3 * (2 * ((c10 M : ℤ) + (c00 M : ℤ)) - (M : ℤ)) +
      (6 * ((c10 M : ℤ) - (c00 M : ℤ)) - (M : ℤ)) := by ring
  have habs : 4 * |3 * (c10 M : ℤ) - (M : ℤ)| ≤ 25 * (Nat.log2 M : ℤ) + 25 := by
    have h4 : |4 * (3 * (c10 M : ℤ) - (M : ℤ))| = 4 * |3 * (c10 M : ℤ) - (M : ℤ)| := by
      rw [abs_mul]; norm_num
    rw [← h4, heq]
    calc
      |3 * (2 * ((c10 M : ℤ) + (c00 M : ℤ)) - (M : ℤ)) +
          (6 * ((c10 M : ℤ) - (c00 M : ℤ)) - (M : ℤ))|
          ≤ |3 * (2 * ((c10 M : ℤ) + (c00 M : ℤ)) - (M : ℤ))| +
            |6 * ((c10 M : ℤ) - (c00 M : ℤ)) - (M : ℤ)| := abs_add_le _ _
      _ = 3 * |2 * ((c10 M : ℤ) + (c00 M : ℤ)) - (M : ℤ)| +
          |6 * ((c10 M : ℤ) - (c00 M : ℤ)) - (M : ℤ)| := by
        rw [abs_mul]; norm_num
      _ ≤ 3 * (5 * (Nat.log2 M : ℤ) + 5) + (10 * (Nat.log2 M : ℤ) + 10) :=
        add_le_add (by linarith [hSD.1]) hSD.2
      _ = 25 * (Nat.log2 M : ℤ) + 25 := by ring
  omega

private lemma log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.log2_zero]
  · have hb : b ≠ 0 := by omega
    by_contra hlt
    have hle : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
    have ha1 := Nat.log2_self_le ha
    have hb1 := Nat.lt_log2_self (n := b)
    have hpow : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hle
    omega

private lemma onesLen_bound (M : ℕ) :
    |3 * (onesLen M : ℤ) - (M : ℤ)| ≤ 14 * (Nat.log2 M : ℤ) + 15 := by
  have hs := onesLen_sum_eq M
  rw [c10_prev_eq] at hs
  have h1 := c10_bound M
  have h2 := c10_bound (M - 1)
  have hlog : Nat.log2 (M - 1) ≤ Nat.log2 M := log2_mono (by omega)
  rcases M with _ | M
  · simp [onesLen_zero]
  · simp only [Nat.add_one_sub_one] at hs h2 hlog
    have hZ : (onesLen (M + 1) : ℤ) + (c10 (M + 1) : ℤ) + (c10 M : ℤ) = (M : ℤ) + 1 := by
      exact_mod_cast hs
    have heq : 3 * (onesLen (M + 1) : ℤ) - ((M : ℤ) + 1) =
        -(3 * (c10 (M + 1) : ℤ) - ((M : ℤ) + 1)) - (3 * (c10 M : ℤ) - (M : ℤ)) + 1 := by
      linarith
    push_cast at h1 heq ⊢
    rw [heq]
    have hlogZ : (Nat.log2 M : ℤ) ≤ (Nat.log2 (M + 1) : ℤ) := by exact_mod_cast hlog
    have h12 := abs_add_le
      (-(3 * (c10 (M + 1) : ℤ) - ((M : ℤ) + 1)) - (3 * (c10 M : ℤ) - (M : ℤ))) 1
    have h13 := abs_sub
      (-(3 * (c10 (M + 1) : ℤ) - ((M : ℤ) + 1))) (3 * (c10 M : ℤ) - (M : ℤ))
    rw [abs_neg] at h13
    have h1n : |(1 : ℤ)| = 1 := by decide
    rw [h1n] at h12
    linarith

private lemma keptLen_bound (M : ℕ) :
    |(keptLen M : ℤ) - (M : ℤ)| ≤ 7 * (Nat.log2 M : ℤ) + 8 := by
  have hs := keptLen_sum_eq M
  rw [c10_prev_eq] at hs
  have h1 := c10_bound M
  have h2 := c10_bound (M - 1)
  have hlog : Nat.log2 (M - 1) ≤ Nat.log2 M := log2_mono (by omega)
  rcases M with _ | M
  · simp [keptLen_zero]
  · simp only [Nat.add_one_sub_one] at hs h2 hlog
    have hZ : (keptLen (M + 1) : ℤ) + (c10 (M + 1) : ℤ) + 2 * (c10 M : ℤ) = 2 * ((M : ℤ) + 1) := by
      exact_mod_cast hs
    have heq : 3 * ((keptLen (M + 1) : ℤ) - ((M : ℤ) + 1)) =
        -(3 * (c10 (M + 1) : ℤ) - ((M : ℤ) + 1)) - 2 * (3 * (c10 M : ℤ) - (M : ℤ)) + 2 := by
      linarith
    push_cast at h1 heq ⊢
    have hlogZ : (Nat.log2 M : ℤ) ≤ (Nat.log2 (M + 1) : ℤ) := by exact_mod_cast hlog
    have habs : 3 * |(keptLen (M + 1) : ℤ) - ((M : ℤ) + 1)| ≤ 21 * (Nat.log2 (M + 1) : ℤ) + 23 := by
      have h3 : |3 * ((keptLen (M + 1) : ℤ) - ((M : ℤ) + 1))| =
          3 * |(keptLen (M + 1) : ℤ) - ((M : ℤ) + 1)| := by
        rw [abs_mul]; norm_num
      rw [← h3, heq]
      have h12 := abs_add_le
        (-(3 * (c10 (M + 1) : ℤ) - ((M : ℤ) + 1)) - 2 * (3 * (c10 M : ℤ) - (M : ℤ))) 2
      have h13 := abs_sub
        (-(3 * (c10 (M + 1) : ℤ) - ((M : ℤ) + 1))) (2 * (3 * (c10 M : ℤ) - (M : ℤ)))
      rw [abs_neg, abs_mul] at h13
      have h2n : |(2 : ℤ)| = 2 := by decide
      rw [h2n] at h12 h13
      linarith
    omega

private lemma linear_le_pow2 (k : ℕ) : 10 ≤ k → 28 * (k + 1) + 2 ≤ 2 ^ k := by
  intro hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have hpow : 28 ≤ 2 ^ k := le_trans (by decide : 28 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hk)
    omega

private lemma sq_le_pow2 (k : ℕ) : k ^ 2 ≤ 2 ^ k + 3 := by
  have hlin : ∀ m, 4 ≤ m → 2 * m + 1 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have h2 : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
      omega
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
      rfl | rfl | rfl | rfl | rfl | hk
    · decide
    · decide
    · decide
    · decide
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have ih1 := ih m (by omega)
      have hm4 := hlin m (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      rw [hpow]
      nlinarith

private lemma part2 : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 3) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN0 : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (45 : ℝ) ^ 2 * (14 * (N₀ : ℝ) + 600) < (N₀ : ℝ) ^ 2 * ε ^ 2 := by
    have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨N₀, hN⟩ := exists_nat_gt ((45 : ℝ) ^ 2 * 614 / ε ^ 2)
    refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
    have h1 : (1 : ℝ) ≤ (max N₀ 1 : ℕ) := by exact_mod_cast le_max_right N₀ 1
    have h2 : (45 : ℝ) ^ 2 * 614 / ε ^ 2 < (max N₀ 1 : ℕ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N₀ 1)
    have h3 : (45 : ℝ) ^ 2 * 614 < (max N₀ 1 : ℕ) * ε ^ 2 := (div_lt_iff₀ hpos).mp h2
    have h4 : (45 : ℝ) ^ 2 * (14 * ((max N₀ 1 : ℕ) : ℝ) + 600) ≤
        (45 : ℝ) ^ 2 * 614 * ((max N₀ 1 : ℕ) : ℝ) := by
      nlinarith
    nlinarith
  rcases hN0 with ⟨N₀, hN0_ge, hN0_lt⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := le_trans hN0_ge hn
  let P : ℕ → Prop := fun i => bval i = 1
  have hinf : (Set.ofPred P).Infinite := bval_one_infinite
  have hexM : ∃ M, n ≤ onesLen M := ⟨5 * n, by
    have : ∀ t, t ≤ onesLen (5 * t) := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        have := onesLen_five_step (5 * t)
        rw [show 5 * (t + 1) = 5 * t + 5 by omega]
        omega
    exact le_trans (by omega) (this n)⟩
  classical
  let M := Nat.find hexM
  have hMn : n ≤ onesLen M := Nat.find_spec hexM
  have hMpos : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, onesLen_zero] at hMn
    omega
  let m := M - 1
  have hm_succ : m + 1 = M := by omega
  have hmn : onesLen m < n := by
    by_contra hge
    exact Nat.find_min hexM (by omega : m < M) (by omega)
  have hm_one : onesLen m + 1 = n := by
    have hstep := onesLen_succ m
    rw [hm_succ] at hstep
    have hcnt : (block m).count 1 ≤ 1 := by
      rcases block_cases m with h | h | h | h <;> simp [h]
    omega
  have hnth_ge : keptLen m ≤ Nat.nth P (n - 1) := by
    by_contra hlt
    have hle1 : Nat.nth P (n - 1) + 1 ≤ keptLen m := by omega
    have hc := Nat.count_monotone P hle1
    rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite hinf (n - 1)),
      Nat.count_nth (fun hf => False.elim (hinf hf)), ← onesLen_eq_count] at hc
    omega
  have hnth_lt : Nat.nth P (n - 1) < keptLen (m + 1) := by
    by_contra hge
    have hc := Nat.count_monotone P (by omega : keptLen (m + 1) ≤ Nat.nth P (n - 1))
    rw [Nat.count_nth (fun hf => False.elim (hinf hf)), ← onesLen_eq_count, hm_succ] at hc
    omega
  have ha_bounds : keptLen m + 1 ≤ a n ∧ a n ≤ keptLen m + 2 := by
    have ha_def : a n = Nat.nth P (n - 1) + 1 := rfl
    rw [keptLen_succ] at hnth_lt
    have hbl : (block m).length ≤ 2 := by
      rcases block_cases m with h | h | h | h <;> simp [h]
    omega
  have hm_le : m ≤ 6 * n + 283 := by
    have hob := abs_le.mp (onesLen_bound m)
    have hlog_bd : 14 * (Nat.log2 m : ℤ) + 15 ≤ (m : ℤ) / 2 + 141 := by
      by_cases hm10 : 10 ≤ Nat.log2 m
      · have hlin := linear_le_pow2 (Nat.log2 m) hm10
        have hpow : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by
          by_contra hm0
          simp [hm0, Nat.log2_zero] at hm10)
        omega
      · omega
    omega
  have hdiff_int : |(a n : ℤ) - 3 * (n : ℤ)| ≤ 21 * (Nat.log2 m : ℤ) + 27 := by
    have hkb := abs_le.mp (keptLen_bound m)
    have hob := abs_le.mp (onesLen_bound m)
    rw [abs_le]
    omega
  have hlog_le : Nat.log2 m ≤ Nat.log2 (6 * n + 283) := log2_mono hm_le
  have hdiff_n : |(a n : ℤ) - 3 * (n : ℤ)| ≤ 21 * (Nat.log2 (6 * n + 283) : ℤ) + 27 := by
    omega
  have hk_sq : (Nat.log2 (6 * n + 283)) ^ 2 ≤ 6 * n + 286 := by
    have hs := sq_le_pow2 (Nat.log2 (6 * n + 283))
    have hp := Nat.log2_self_le (n := 6 * n + 283) (by omega)
    omega
  have hdiff_real : |(a n : ℝ) / (n : ℝ) - 3| ^ 2 ≤
      (45 : ℝ) ^ 2 * (14 * (n : ℝ) + 600) / (n : ℝ) ^ 2 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h1 : |(a n : ℝ) / (n : ℝ) - 3| = |(a n : ℝ) - 3 * (n : ℝ)| / (n : ℝ) := by
      rw [show (a n : ℝ) / (n : ℝ) - 3 = ((a n : ℝ) - 3 * (n : ℝ)) / (n : ℝ) by field_simp,
        abs_div, abs_of_pos hnR]
    rw [h1, div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hdiff_r : |(a n : ℝ) - 3 * (n : ℝ)| ≤
        21 * ((Nat.log2 (6 * n + 283) : ℕ) : ℝ) + 27 := by
      exact_mod_cast hdiff_n
    have hk_r : ((Nat.log2 (6 * n + 283) : ℕ) : ℝ) ^ 2 ≤ 6 * (n : ℝ) + 286 := by
      exact_mod_cast hk_sq
    have hk_nonneg : (0 : ℝ) ≤ (Nat.log2 (6 * n + 283) : ℕ) := Nat.cast_nonneg _
    have hsq1 : |(a n : ℝ) - 3 * (n : ℝ)| ^ 2 ≤
        (21 * ((Nat.log2 (6 * n + 283) : ℕ) : ℝ) + 27) ^ 2 := by
      nlinarith [abs_nonneg ((a n : ℝ) - 3 * (n : ℝ))]
    have hsq2 : (21 * ((Nat.log2 (6 * n + 283) : ℕ) : ℝ) + 27) ^ 2 ≤
        (45 : ℝ) ^ 2 * (14 * (n : ℝ) + 600) := by
      nlinarith
    exact le_trans hsq1 hsq2
  have hn_ge_N0 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlt_eps2 : (45 : ℝ) ^ 2 * (14 * (n : ℝ) + 600) / (n : ℝ) ^ 2 < ε ^ 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hn_pos_r)]
    have hcompare : (45 : ℝ) ^ 2 * (14 * (n : ℝ) + 600) / (n : ℝ) ≤
        (45 : ℝ) ^ 2 * (14 * (N₀ : ℝ) + 600) / (N₀ : ℝ) := by
      rw [div_le_div_iff₀ hn_pos_r hN0_pos]
      nlinarith
    have hN0' : (45 : ℝ) ^ 2 * (14 * (N₀ : ℝ) + 600) / (N₀ : ℝ) < (N₀ : ℝ) * ε ^ 2 := by
      rw [div_lt_iff₀ hN0_pos]
      nlinarith
    have hn_ε : (N₀ : ℝ) * ε ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      nlinarith [sq_nonneg ε]
    have h3 : (45 : ℝ) ^ 2 * (14 * (n : ℝ) + 600) / (n : ℝ) < (n : ℝ) * ε ^ 2 :=
      lt_of_le_of_lt hcompare (lt_of_lt_of_le hN0' hn_ε)
    rw [div_lt_iff₀ hn_pos_r] at h3
    nlinarith
  have hdist_sq : dist ((a n : ℝ) / (n : ℝ)) 3 ^ 2 < ε ^ 2 := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdiff_real hlt_eps2
  nlinarith [dist_nonneg (x := (a n : ℝ) / (n : ℝ)) (y := (3 : ℝ)), hε]

end OeisA284791Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a284791.main :=
  ⟨OeisA284791Proof.part1, OeisA284791Proof.part2⟩

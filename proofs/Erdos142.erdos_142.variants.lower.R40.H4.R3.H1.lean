import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3
import Mathlib

/-!
# Covering [1, 4^j] by few translates of a subset, with the translate chosen pointwise

Step H1 of reduction R40.H4.R3 of Erdős 142 (reduction by @bennybuoy): for j ≥ 1 and nonempty
S ⊆ [1, 4^j] there is t : ℕ → ℕ with at most 8 j 4^j / |S| values on [1, 4^j] such that every
x in [1, 4^j] has x + 4^j = t x + y for some y in S. A greedy covering argument.

Proof. Write N = 4^j ≥ 4. For any U ⊆ [1, N], averaging over the 2N shifts gives one that
moves at least |U| |S| / (2N) points of U into S + N (`avg`). Choosing shifts greedily, after n
of them at most N (1 - |S|/(2N))^n ≤ N exp(-n |S| / (2N)) points of [1, N] are uncovered
(`greedy`); with n = ⌈2 N log N / |S|⌉ + 1 this is below 1, and n |S| ≤ 4 N log N (`cover5`).
With shifts s and x + s = y + N put t x = 2N - s; finally 4 N log N = 4 j 4^j log 4 ≤ 8 j 4^j
(`cover13`).
-/


namespace OMACoverN

open Finset

/-- Some shift t < 2N moves at least |U| |A| / (2N) points of U into A + N. -/
theorem avg (N : ℕ) (A U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hU0 : U.card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.subset_empty.mp
      rw [hN] at hU
      simpa using hU
    have h0 := h 0
    rw [hU0] at h0
    simp at h0
  · have hsum : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card = U.card * A.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hx : ∀ x ∈ U, ∑ t ∈ Finset.range (2 * N),
          (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
        intro x hxU
        have hxb := Finset.mem_Icc.mp (hU hxU)
        rw [← Finset.card_filter]
        apply Finset.card_bij (fun t _ => x + t - N)
        · intro t ht
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          rw [show x + t - N = a by omega]
          exact ha
        · intro t ht t' ht' hab
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          obtain ⟨a', ha', e'⟩ := (Finset.mem_filter.mp ht').2
          have hab' : x + t - N = x + t' - N := hab
          omega
        · intro a ha
          have hab := Finset.mem_Icc.mp (hA ha)
          refine ⟨a + N - x, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, a, ha, by omega⟩
          · show x + (a + N - x) - N = a
            omega
      rw [Finset.sum_congr rfl hx]
      simp
    have hlt : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N)
        < ∑ _t ∈ Finset.range (2 * N), U.card * A.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      at hlt
    exact lt_irrefl _ hlt

/-- Greedy choice of n shifts leaves at most N (1 - |A|/(2N))^n points of [1, N] outside the
union of the shifted copies of A. -/
theorem greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
        U = (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := ⟨_, rfl⟩
    rw [← hU] at ht
    have hUsub : U ⊆ Finset.Icc 1 N := by
      rw [hU]
      exact Finset.filter_subset _ _
    obtain ⟨t0, ht0⟩ := avg N A U hUsub hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N)
        = U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [Finset.mem_filter, hU, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U)
      (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have h1 : (U.card : ℝ) * A.card
        ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast ht0
    have h2 : ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        + ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h := Finset.card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
      have h4 : (U.card : ℝ) * A.card / (2 * (N : ℝ))
          ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))
          = U.card - U.card * A.card / (2 * (N : ℝ)) := by ring
      linarith
    calc ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := h3
      _ ≤ ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n)
            * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right ht hr0
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (n + 1) := by ring

/-- q shifts with q |A| ≤ 4 N log N move every point of [1, N] into A + N, with the shift
chosen by a colouring. -/
theorem cover5 (N : ℕ) (hN3 : 3 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hne : A.Nonempty) :
    ∃ (q : ℕ) (c : ℕ → Fin q) (s : Fin q → ℕ),
      (q : ℝ) * A.card ≤ 4 * N * Real.log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, x + s (c x) = y + N := by
  classical
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hcpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  have hcle : (A.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_card hA
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNR]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hX0 : 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hcpos.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ)⌋₊ + 1 :=
    ⟨_, rfl⟩
  have hnpos : 0 < n := by
    rw [hn]
    exact Nat.succ_pos _
  have hn_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) < (n : ℝ) := by
    rw [hn]
    push_cast
    exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) + 1 := by
    rw [hn]
    push_cast
    linarith [Nat.floor_le hX0]
  obtain ⟨t, ht⟩ := greedy N hNpos A hA n
  have hsize : (n : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
    have h2 : (n : ℝ) * (A.card : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) + (A.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hn_le hcpos.le
      rw [add_mul, div_mul_cancel₀ _ hcpos.ne', one_mul] at h
      exact h
    have h3 : (N : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hNR.le]
    linarith
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hρ : Real.log (N : ℝ) < (n : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
    have h := (div_lt_iff₀ hcpos).mp hn_gt
    rw [← mul_div_assoc, lt_div_iff₀ h2N]
    linarith
  have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
    rw [sub_nonneg, div_le_one h2N]
    linarith
  have hpow : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n < Real.exp (-Real.log (N : ℝ)) := by
    calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n
        ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) ^ n :=
          pow_le_pow_left₀ hr0
            (by linarith [Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))]) _
      _ = Real.exp ((n : ℝ) * -((A.card : ℝ) / (2 * (N : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ < Real.exp (-Real.log (N : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n := ht
      _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_lt_mul_of_pos_left hpow hNR
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hNR, mul_inv_cancel₀ hNR.ne']
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card < 1 := by
      exact_mod_cast hsmall
    omega
  have hall : ∀ x : ℕ, ∃ i : Fin n, x ∈ Finset.Icc 1 N → ∃ y ∈ A, x + t i = y + N := by
    intro x
    by_cases hx : x ∈ Finset.Icc 1 N
    · by_contra hno
      have hmem : x ∈ (Finset.Icc 1 N).filter
          (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := by
        rw [Finset.mem_filter]
        exact ⟨hx, fun i hi => hno ⟨i, fun _ => hi⟩⟩
      rw [Finset.card_eq_zero] at hzero
      rw [hzero] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · exact ⟨⟨0, hnpos⟩, fun h => absurd h hx⟩
  choose c hc using hall
  exact ⟨n, c, t, hsize, fun x hx => hc x hx⟩

/-- For N = 4^j: a shift function t with at most 8 j 4^j / |S| values such that every x in
[1, 4^j] has x + 4^j = t x + y for some y in S. -/
theorem cover13 (j : ℕ) (hj : 1 ≤ j) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (4 ^ j))
    (hne : S.Nonempty) :
    ∃ t : ℕ → ℕ,
      (∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ y ∈ S, x + 4 ^ j = t x + y) ∧
      (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) * S.card ≤ 8 * (j : ℝ) * (4 : ℝ) ^ j := by
  classical
  have hlogN : Real.log (((4 ^ j : ℕ) : ℕ) : ℝ) = (j : ℝ) * Real.log 4 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hcast : (((4 ^ j : ℕ) : ℕ) : ℝ) = (4 : ℝ) ^ j := by norm_num
  have h4 : 4 ≤ 4 ^ j := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  rw [← hcast]
  generalize (4 ^ j : ℕ) = N at hS hlogN h4 ⊢
  obtain ⟨q, c, s, hsize, hcov⟩ := cover5 N (by omega) S hS hne
  refine ⟨fun x => 2 * N - s (c x), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, e⟩ := hcov x hx
    have hy' := Finset.mem_Icc.mp (hS hy)
    have hx' := Finset.mem_Icc.mp hx
    refine ⟨y, hy, ?_⟩
    show x + N = 2 * N - s (c x) + y
    omega
  · have hcard : ((Finset.Icc 1 N).image (fun x => 2 * N - s (c x))).card ≤ q := by
      calc ((Finset.Icc 1 N).image (fun x => 2 * N - s (c x))).card
          ≤ (Finset.univ.image (fun i : Fin q => 2 * N - s i)).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image.mpr ⟨c x, Finset.mem_univ _, rfl⟩
        _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
        _ = q := by simp
    have hl4 : Real.log 4 ≤ 2 := by
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [hlogN] at hsize
    have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hSR : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hcR : (((Finset.Icc 1 N).image (fun x => 2 * N - s (c x))).card : ℝ) ≤ q := by
      exact_mod_cast hcard
    have h6 := mul_le_mul_of_nonneg_left hl4
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hNR) hjR)
    have h7 := mul_le_mul_of_nonneg_right hcR hSR
    linarith

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3.H1 :=
  fun j hj S hS hne => OMACoverN.cover13 j hj S hS hne

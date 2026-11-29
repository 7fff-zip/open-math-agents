import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1
import Mathlib

-- READY step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R2.H2.R1.H2 | PR 73390 | by LB2 (claude-code, claude-opus-5-5)

open Finset

namespace LB2cover

theorem cover_aux {α ι : Type*} [DecidableEq α] (X : Finset α) (D : Finset ι) (hD0 : D.Nonempty)
    (C : ι → Finset α) (b M : ℕ) (hDM : D.card ≤ M)
    (hcount : ∀ U ⊆ X, b * U.card ≤ ∑ i ∈ D, (U ∩ C i).card) (q : ℕ) :
    ∃ f : Fin q → ι,
      M ^ q * (X.filter (fun x => ∀ j, x ∉ C (f j))).card ≤ (M - b) ^ q * X.card := by
  induction q with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ q ih =>
    obtain ⟨f, hf⟩ := ih
    set U : Finset α := X.filter (fun x => ∀ j, x ∉ C (f j)) with hU
    have hUX : U ⊆ X := Finset.filter_subset _ _
    have hsum := hcount U hUX
    -- pigeonhole
    obtain ⟨i, hiD, hi⟩ : ∃ i ∈ D, b * U.card ≤ (U ∩ C i).card * M := by
      have hle : ∑ _i ∈ D, b * U.card ≤ ∑ i ∈ D, (U ∩ C i).card * D.card := by
        calc ∑ _i ∈ D, b * U.card = D.card * (b * U.card) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (b * U.card) * D.card := Nat.mul_comm _ _
          _ ≤ (∑ i ∈ D, (U ∩ C i).card) * D.card := Nat.mul_le_mul_right _ hsum
          _ = ∑ i ∈ D, (U ∩ C i).card * D.card := Finset.sum_mul _ _ _
      obtain ⟨i, hiD, hi⟩ := Finset.exists_le_of_sum_le hD0 hle
      exact ⟨i, hiD, hi.trans (Nat.mul_le_mul_left _ hDM)⟩
    refine ⟨Fin.cons i f, ?_⟩
    have hnew : (X.filter (fun x => ∀ j, x ∉ C ((Fin.cons i f : Fin (q + 1) → ι) j))) =
        U \ C i := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, hU, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      tauto
    rw [hnew]
    have hcard : (U \ C i).card = U.card - (U ∩ C i).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    rw [hcard]
    have hstep : M * (U.card - (U ∩ C i).card) ≤ (M - b) * U.card := by
      rw [Nat.mul_sub, Nat.sub_mul]
      apply Nat.sub_le_sub_left
      calc b * U.card ≤ (U ∩ C i).card * M := hi
        _ = M * (U ∩ C i).card := Nat.mul_comm _ _
    calc M ^ (q + 1) * (U.card - (U ∩ C i).card)
        = M ^ q * (M * (U.card - (U ∩ C i).card)) := by rw [pow_succ]; ring
      _ ≤ M ^ q * ((M - b) * U.card) := Nat.mul_le_mul_left _ hstep
      _ = (M - b) * (M ^ q * U.card) := by ring
      _ ≤ (M - b) * ((M - b) ^ q * X.card) := Nat.mul_le_mul_left _ hf
      _ = (M - b) ^ (q + 1) * X.card := by rw [pow_succ]; ring

-- abstract greedy covering: if every U ⊆ X meets the sets C i (i ∈ D) b*|U| times in total,
-- then q greedy picks leave at most ((M-b)/M)^q * |X| points uncovered.
theorem cover_of_count {α ι : Type*} [DecidableEq α] (X : Finset α) (D : Finset ι) (hD0 : D.Nonempty)
    (C : ι → Finset α) (b M q : ℕ) (hDM : D.card ≤ M)
    (hcount : ∀ U ⊆ X, b * U.card ≤ ∑ i ∈ D, (U ∩ C i).card)
    (hq : (M - b) ^ q * X.card < M ^ q) :
    ∃ f : Fin q → ι, ∀ x ∈ X, ∃ j, x ∈ C (f j) := by
  obtain ⟨f, hf⟩ := cover_aux X D hD0 C b M hDM hcount q
  refine ⟨f, ?_⟩
  intro x hx
  by_contra hcon
  simp only [not_exists] at hcon
  have hmem : x ∈ X.filter (fun x => ∀ j, x ∉ C (f j)) :=
    Finset.mem_filter.mpr ⟨hx, hcon⟩
  have hpos : 1 ≤ (X.filter (fun x => ∀ j, x ∉ C (f j))).card :=
    Finset.card_pos.mpr ⟨x, hmem⟩
  have h1 : M ^ q ≤ M ^ q * (X.filter (fun x => ∀ j, x ∉ C (f j))).card := by
    calc M ^ q = M ^ q * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hpos
  omega

theorem pow_bound (N b q : ℕ) (hN : 0 < N) (hb : b ≤ 2 * N)
    (h : 2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (b : ℝ)) :
    (2 * N - b) ^ q * N < (2 * N) ^ q := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hM : (0:ℝ) < 2 * N := by positivity
  set x : ℝ := (b : ℝ) / (2 * N) with hx
  have hx0 : 0 ≤ x := by positivity
  have hbr : (b : ℝ) ≤ 2 * N := by exact_mod_cast hb
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hM]; exact hbr
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ q ≤ Real.exp (-x) ^ q := pow_le_pow_left₀ (by linarith) h1 q
  have h3 : Real.exp (-x) ^ q = Real.exp (-((q:ℝ) * x)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h4 : Real.log N < (q:ℝ) * x := by
    have : (q:ℝ) * x = (q * b) / (2 * N) := by rw [hx]; ring
    rw [this, lt_div_iff₀ hM]; linarith
  have hinv : (N:ℝ)⁻¹ = Real.exp (-Real.log N) := by rw [Real.exp_neg, Real.exp_log hNr]
  have h5 : Real.exp (-((q:ℝ) * x)) < (N:ℝ)⁻¹ := by
    rw [hinv]; exact Real.exp_lt_exp.mpr (by linarith)
  have h6 : (1 - x) ^ q * N < 1 := by
    have := mul_lt_mul_of_pos_right (lt_of_le_of_lt (h2.trans h3.le) h5) hNr
    rwa [inv_mul_cancel₀ hNr.ne'] at this
  have h7 : ((2 * N : ℝ) - b) = 2 * N * (1 - x) := by rw [hx]; field_simp
  have key : (((2 * N - b : ℕ) : ℝ)) ^ q * (N:ℝ) < ((2 * N : ℕ) : ℝ) ^ q := by
    push_cast [Nat.cast_sub hb]
    rw [h7, mul_pow, mul_assoc]
    have hp : (0:ℝ) < (2 * N) ^ q := by positivity
    calc (2 * (N:ℝ)) ^ q * ((1 - x) ^ q * N) < (2 * N) ^ q * 1 := mul_lt_mul_of_pos_left h6 hp
      _ = (2 * N) ^ q := mul_one _
  exact_mod_cast key


-- form A: x + N = s + b
theorem count_A (N : ℕ) (S U : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    S.card * U.card ≤ ∑ s ∈ Finset.range (2 * N),
      (U ∩ (Finset.Icc 1 N).filter (fun x => ∃ b ∈ S, x + N = s + b)).card := by
  have h1 : ∀ s ∈ Finset.range (2 * N),
      (U ∩ (Finset.Icc 1 N).filter (fun x => ∃ b ∈ S, x + N = s + b)) =
        U.filter (fun x => ∃ b ∈ S, x + N = s + b) := by
    intro s _
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, hx2⟩
      exact ⟨hx, hx2⟩
    · rintro ⟨hx, hx2⟩
      exact ⟨hx, hU hx, hx2⟩
  rw [Finset.sum_congr rfl (fun s hs => by rw [h1 s hs])]
  have h2 : ∑ s ∈ Finset.range (2 * N), (U.filter (fun x => ∃ b ∈ S, x + N = s + b)).card =
      ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun s => ∃ b ∈ S, x + N = s + b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h2]
  have h3 : ∀ x ∈ U, S.card ≤
      ((Finset.range (2 * N)).filter (fun s => ∃ b ∈ S, x + N = s + b)).card := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hU hx)
    apply Finset.card_le_card_of_injOn (fun b => x + N - b)
    · intro b hb
      have hb' := Finset.mem_Icc.mp (hS hb)
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, b, hb, by omega⟩
    · intro b hb c hc hbc
      have hb' := Finset.mem_Icc.mp (hS hb)
      have hc' := Finset.mem_Icc.mp (hS hc)
      simp only at hbc
      omega
  calc S.card * U.card = ∑ _x ∈ U, S.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum h3

-- form B: x + s = y + N
theorem count_B (N : ℕ) (S U : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    S.card * U.card ≤ ∑ s ∈ Finset.range (2 * N),
      (U ∩ (Finset.Icc 1 N).filter (fun x => ∃ y ∈ S, x + s = y + N)).card := by
  have h1 : ∀ s ∈ Finset.range (2 * N),
      (U ∩ (Finset.Icc 1 N).filter (fun x => ∃ y ∈ S, x + s = y + N)) =
        U.filter (fun x => ∃ y ∈ S, x + s = y + N) := by
    intro s _
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, hx2⟩
      exact ⟨hx, hx2⟩
    · rintro ⟨hx, hx2⟩
      exact ⟨hx, hU hx, hx2⟩
  rw [Finset.sum_congr rfl (fun s hs => by rw [h1 s hs])]
  have h2 : ∑ s ∈ Finset.range (2 * N), (U.filter (fun x => ∃ y ∈ S, x + s = y + N)).card =
      ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun s => ∃ y ∈ S, x + s = y + N)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h2]
  have h3 : ∀ x ∈ U, S.card ≤
      ((Finset.range (2 * N)).filter (fun s => ∃ y ∈ S, x + s = y + N)).card := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hU hx)
    apply Finset.card_le_card_of_injOn (fun y => y + N - x)
    · intro y hy
      have hy' := Finset.mem_Icc.mp (hS hy)
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, y, hy, by omega⟩
    · intro y hy z hz hyz
      have hy' := Finset.mem_Icc.mp (hS hy)
      have hz' := Finset.mem_Icc.mp (hS hz)
      simp only at hyz
      omega
  calc S.card * U.card = ∑ _x ∈ U, S.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum h3

theorem v73390 : ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (S.card : ℝ) →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b := by
  intro N q S hN hq hS h
  have hb : S.card ≤ 2 * N := by have := Finset.card_le_card hS; simp at this; omega
  obtain ⟨f, hf⟩ := cover_of_count (Finset.Icc 1 N) (Finset.range (2 * N)) (by simp; omega)
    (fun s => (Finset.Icc 1 N).filter (fun x => ∃ b ∈ S, x + N = s + b)) S.card (2 * N) q (by simp)
    (fun U hU => count_A N S U hS hU)
    (by have := pow_bound N S.card q hN hb h; simpa using this)
  refine ⟨f, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hf x hx
  obtain ⟨_, b, hbS, hxb⟩ := Finset.mem_filter.mp hj
  exact ⟨j, b, hbS, hxb⟩

theorem v73261 : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ (q : ℕ) (t : Fin q → ℕ) (f : ℕ → Fin q),
      (q : ℝ) * S.card ≤ C * N * Real.log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + t (f x) = y + N := by
  refine ⟨8, by norm_num, fun N hN S hS hne => ?_⟩
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
  have hl0 : 0 ≤ Real.log N := by linarith
  have hs : 0 < S.card := hne.card_pos
  have hsr : (0:ℝ) < S.card := by exact_mod_cast hs
  have hb : S.card ≤ 2 * N := by have := Finset.card_le_card hS; simp at this; omega
  have hsN : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_card hS; simp at this; exact_mod_cast this
  have hA : 0 ≤ 2 * (N:ℝ) * Real.log N / S.card := div_nonneg (by positivity) hsr.le
  set q := ⌊2 * (N:ℝ) * Real.log N / S.card⌋₊ + 1 with hq
  have hq1 : 2 * (N:ℝ) * Real.log N < q * S.card := by
    have := Nat.lt_floor_add_one (2 * (N:ℝ) * Real.log N / S.card)
    rw [div_lt_iff₀ hsr] at this
    rw [hq]; push_cast; exact this
  have hq2 : (q:ℝ) * S.card ≤ 8 * N * Real.log N := by
    have hfl := Nat.floor_le hA
    rw [le_div_iff₀ hsr] at hfl
    rw [hq]; push_cast
    nlinarith
  have hqpos : 0 < q := by rw [hq]; omega
  obtain ⟨g, hg⟩ := cover_of_count (Finset.Icc 1 N) (Finset.range (2 * N)) (by simp; omega)
    (fun s => (Finset.Icc 1 N).filter (fun x => ∃ y ∈ S, x + s = y + N)) S.card (2 * N) q (by simp)
    (fun U hU => count_B N S U hS hU)
    (by have := pow_bound N S.card q (by omega) hb hq1; simpa using this)
  refine ⟨q, g, fun x => if hx : x ∈ Finset.Icc 1 N then Classical.choose (hg x hx) else ⟨0, hqpos⟩,
    hq2, fun x hx => ?_⟩
  simp only [dif_pos hx]
  obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp (Classical.choose_spec (hg x hx))
  exact ⟨y, hy, hxy⟩

end LB2cover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1.H2 :=
  LB2cover.v73390

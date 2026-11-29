import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2

open Finset
open scoped Classical

private lemma dyadicW {α : Type*} (W : Finset α) (f : α → ℕ) (lo K : ℕ) (hlo : 0 < lo)
    (hf : ∀ p ∈ W, lo ≤ f p ∧ f p < lo * 2 ^ K) :
    ∃ j : ℕ, ∑ p ∈ W, f p ≤
      K * ∑ p ∈ W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)), f p := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · exact ⟨0, by simp⟩
  let g p := Nat.log 2 (f p / lo)
  have hmaps : ∀ p ∈ W, g p ∈ range K := fun p hp => by
    obtain ⟨h1, h2⟩ := hf p hp
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.div_pos h1 hlo).ne'
      ((Nat.div_lt_iff_lt_mul hlo).mpr (by linarith)))
  obtain ⟨j, -, hmax⟩ := (range K).exists_max_image (fun j => ∑ p ∈ W.filter (fun p => g p = j), f p)
    ⟨g p0, hmaps p0 hp0⟩
  have hsub : W.filter (fun p => g p = j) ⊆
      W.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j)) := fun p hp => by
    obtain ⟨hpW, rfl⟩ := mem_filter.mp hp
    have hne := (Nat.div_pos (hf p hpW).1 hlo).ne'
    refine mem_filter.mpr ⟨hpW,
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hne)).trans (Nat.mul_div_le _ _), ?_⟩
    calc f p < lo * (f p / lo + 1) := Nat.lt_mul_div_succ _ hlo
      _ ≤ lo * 2 ^ (g p + 1) := Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by norm_num) _)
      _ = 2 * (lo * 2 ^ g p) := by ring
  refine ⟨j, ?_⟩
  calc ∑ p ∈ W, f p = ∑ b ∈ range K, ∑ p ∈ W.filter (fun p => g p = b), f p :=
        (sum_fiberwise_of_maps_to hmaps f).symm
    _ ≤ K * ∑ p ∈ W.filter (fun p => g p = j), f p := by
        simpa [card_range, smul_eq_mul] using sum_le_card_nsmul (range K) _ _ hmax
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2.H1 := by
  intro ε hε
  set K : ℕ := ⌈1 / ε⌉₊
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hε2K : 1 < ε * 2 ^ K := by
    have : 1 / ε < 2 ^ K := (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
    rw [div_lt_iff₀ hε] at this; linarith
  set c0 : ℝ := ε / (2 * K) with hc0
  have hc0pos : 0 < c0 := by positivity
  have hc0ε : c0 ≤ ε := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
    rw [hc0, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨c0, hc0pos, 1, fun V W hN hVne0 hVindep hW4 hWindep hWc => ?_⟩
  set n := V.card
  have hn0 : (0 : ℝ) ≤ n := by positivity
  let f (v : Fin 3 → ℝ) := (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
  have hup : ∀ q ∈ V, 3 * f q ≤ n - 1 := fun q hq =>
    OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_star_cap hVne0 hVindep hW4 hWindep hq
  have hfn : ∀ q ∈ V, (f q : ℝ) < n := fun q hq => by
    exact_mod_cast (by have := hup q hq; omega : f q < n)
  have hsumf : ((∑ q ∈ V, f q : ℕ) : ℝ) = 4 * W.card := by
    exact_mod_cast OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_sum_deg hW4
  set lo : ℕ := ⌈ε * n⌉₊
  have hloR : ε * n ≤ lo := Nat.le_ceil _
  have hlo1 : (lo : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlopos : 0 < lo := Nat.ceil_pos.mpr (by positivity)
  set H := V.filter (fun p => lo ≤ f p)
  set Lw := V.filter (fun p => ¬ lo ≤ f p)
  have hlow : ((∑ p ∈ Lw, f p : ℕ) : ℝ) ≤ n * ((lo : ℝ) - 1) := by
    have h1 : ∑ p ∈ Lw, f p ≤ ∑ _p ∈ Lw, (lo - 1) :=
      sum_le_sum fun p hp => by have := (mem_filter.mp hp).2; omega
    have h2 : ∑ p ∈ Lw, f p ≤ n * (lo - 1) := by
      rw [sum_const, smul_eq_mul] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset (fun p => ¬ lo ≤ f p) V)))
    exact (Nat.cast_le.mpr h2).trans_eq (by rw [Nat.cast_mul, Nat.cast_sub hlopos]; push_cast; rfl)
  have hhigh : ε * (n : ℝ) ^ 2 ≤ ((∑ p ∈ H, f p : ℕ) : ℝ) := by
    have hsplitR : ((∑ p ∈ H, f p : ℕ) : ℝ) + ((∑ p ∈ Lw, f p : ℕ) : ℝ) = 4 * W.card := by
      rw [← hsumf]; exact_mod_cast sum_filter_add_sum_filter_not V (fun p => lo ≤ f p) f
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (lo : ℝ) - 1 ≤ ε * n) hn0]
  have hf : ∀ p ∈ H, lo ≤ f p ∧ f p < lo * 2 ^ K := fun p hp => by
    obtain ⟨hpS, hlop⟩ := mem_filter.mp hp
    refine ⟨hlop, by exact_mod_cast (show (f p : ℝ) < lo * 2 ^ K by
      have h1 := mul_le_mul_of_nonneg_right hloR (by positivity : (0 : ℝ) ≤ 2 ^ K)
      have h2 := mul_le_mul_of_nonneg_right hε2K.le hn0
      nlinarith [hfn p hpS])⟩
  obtain ⟨j, hj⟩ := dyadicW H f lo K hlopos hf
  set Bk := H.filter (fun p => lo * 2 ^ j ≤ f p ∧ f p < 2 * (lo * 2 ^ j))
  set D : ℕ := lo * 2 ^ j
  have hjR : ((∑ p ∈ H, f p : ℕ) : ℝ) ≤ K * ((∑ p ∈ Bk, f p : ℕ) : ℝ) := by exact_mod_cast hj
  have hWsum : ((∑ p ∈ Bk, f p : ℕ) : ℝ) ≤ Bk.card * (2 * D) := by
    have hs : ∑ p ∈ Bk, f p ≤ ∑ _p ∈ Bk, 2 * D := sum_le_sum fun p hp => (mem_filter.mp hp).2.2.le
    rw [sum_const, smul_eq_mul] at hs
    exact_mod_cast hs
  have hWDc : c0 * n ^ 2 ≤ Bk.card * D := by
    have hWD := hhigh.trans (hjR.trans (mul_le_mul_of_nonneg_left hWsum (by positivity)))
    rw [show c0 * (n : ℝ) ^ 2 = ε * n ^ 2 / (2 * K) by rw [hc0]; ring, div_le_iff₀ (by positivity)]
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hWpos : 0 < Bk.card := by
    by_contra! h
    have h0 : (Bk.card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h
    rw [h0, zero_mul] at hWDc; nlinarith [ (by positivity : 0 < c0 * (n : ℝ) ^ 2) ]
  obtain ⟨p0, hp0⟩ := card_pos.mp hWpos
  obtain ⟨hp0H, hp0a, _⟩ := mem_filter.mp hp0
  have h3D : 3 * D ≤ n := by have := hup p0 (mem_filter.mp hp0H).1; omega
  have h3DR : 3 * (D : ℝ) ≤ n := by exact_mod_cast h3D
  have hDlo : (lo : ℝ) ≤ D := by exact_mod_cast Nat.le_mul_of_pos_right lo (by positivity)
  have hDpos : (0 : ℝ) < D := (by positivity : (0 : ℝ) < ε * n).trans_le (hloR.trans hDlo)
  refine ⟨Bk, D, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_, h3D, hWDc,
    fun p hp => (mem_filter.mp hp).2⟩
  · exact le_of_mul_le_mul_right (by nlinarith [mul_nonneg hc0pos.le hn0] : c0 * n * D ≤ Bk.card * D) hDpos
  · linarith [mul_le_mul_of_nonneg_right hc0ε hn0]

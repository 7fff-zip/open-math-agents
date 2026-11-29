import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

namespace OMA.Fable

theorem prime_count_le (K : ℕ) [DecidablePred Nat.Prime] :
    ∃ L₀ : ℕ, ∀ N ≥ L₀, K * ((Finset.range N).filter Nat.Prime).card ≤ N := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, 2 * (K : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.and hlog)
  refine ⟨⌈X⌉₊ + 1, fun N hN => ?_⟩
  have hNX : X ≤ (N : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith
  obtain ⟨hpi, hl⟩ := hX (N : ℝ) hNX
  rw [Nat.floor_natCast] at hpi
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_lt_d9
    rw [h4]
    linarith
  have hcard : ((Finset.range N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    have h1 : ((Finset.range N).filter Nat.Prime).card = Nat.primeCounting' N := by
      rw [← Nat.primesBelow_card_eq_primeCounting']
      unfold Nat.primesBelow
      congr
    rw [h1]
    exact Nat.monotone_primeCounting' (Nat.le_succ N)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h7 : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) := Nat.cast_nonneg _
  have h5 : (Nat.primeCounting N : ℝ) * Real.log N ≤ (Real.log 4 + 1 / 2) * N := by
    rw [← le_div_iff₀ hlogpos]
    exact hpi
  have h6 : (Nat.primeCounting N : ℝ) * Real.log N ≤ 2 * N := by nlinarith
  have hreal : (K : ℝ) * (Nat.primeCounting N : ℝ) ≤ (N : ℝ) := by nlinarith
  have hnat : K * Nat.primeCounting N ≤ N := by exact_mod_cast hreal
  exact le_trans (Nat.mul_le_mul_left _ hcard) hnat

theorem window_cover (C : ℕ) : ∃ L₀ : ℕ, ∀ N ≥ L₀, ∀ X : Finset ℕ,
    (∀ m ∈ X, m < N ∧ ∃ t ∈ Finset.Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t) →
    C * X.card ≤ N := by
  obtain ⟨L₁, hL₁⟩ := prime_count_le (144 * C)
  refine ⟨max L₁ (18 * C + 28), fun N hN X hX => ?_⟩
  have hN0 : L₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 18 * C + 28 ≤ N := le_trans (le_max_right _ _) hN
  have hpi := hL₁ (N + 9) (by omega)
  have hsub : X ⊆ Finset.range 9 ∪ (((Finset.range (N + 9)).filter Nat.Prime) ×ˢ
      (Finset.Icc 1 4 ×ˢ Finset.range 18)).image
        (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 + 8 - x.2.2) := by
    intro m hm
    obtain ⟨hmN, t, ht, p, hp, hNp, hpt⟩ := hX m hm
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_union]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · left
      rw [Finset.mem_range]
      omega
    · right
      obtain ⟨s, hs⟩ := hpt
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · rw [h, Nat.mul_zero] at hs
          omega
        · exact h
      have hs4 : s ≤ 4 := by
        by_contra hcon
        have h6 : p * 5 ≤ p * s := Nat.mul_le_mul_left _ (by omega)
        omega
      have hpN : p < N + 9 := by
        have h7 : p * 1 ≤ p * s := Nat.mul_le_mul_left _ hs1
        omega
      rw [Finset.mem_image]
      refine ⟨(p, s, t + 8 - m), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨hpN, hp⟩, ⟨hs1, hs4⟩, (by omega : t + 8 - m < 18)⟩
      · show p * s + 8 - (t + 8 - m) = m
        rw [← hs]
        omega
  have e4 : (Finset.Icc 1 4).card = 4 := by simp
  have hcard : X.card ≤ 9 + ((Finset.range (N + 9)).filter Nat.Prime).card * (4 * 18) := by
    calc X.card ≤ (Finset.range 9 ∪ (((Finset.range (N + 9)).filter Nat.Prime) ×ˢ
          (Finset.Icc 1 4 ×ˢ Finset.range 18)).image
            (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 + 8 - x.2.2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 9).card + ((((Finset.range (N + 9)).filter Nat.Prime) ×ˢ
          (Finset.Icc 1 4 ×ˢ Finset.range 18)).image
            (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 + 8 - x.2.2)).card := Finset.card_union_le _ _
      _ ≤ 9 + (((Finset.range (N + 9)).filter Nat.Prime) ×ˢ
          (Finset.Icc 1 4 ×ˢ Finset.range 18)).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_image_le _
      _ = 9 + ((Finset.range (N + 9)).filter Nat.Prime).card * (4 * 18) := by
          rw [Finset.card_product, Finset.card_product, e4, Finset.card_range]
  have h1 : C * X.card ≤ C * (9 + ((Finset.range (N + 9)).filter Nat.Prime).card * (4 * 18)) :=
    Nat.mul_le_mul_left _ hcard
  have e : 2 * (C * (9 + ((Finset.range (N + 9)).filter Nat.Prime).card * (4 * 18))) =
      18 * C + 144 * C * ((Finset.range (N + 9)).filter Nat.Prime).card := by ring
  omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H2 := by
  intro C _
  obtain ⟨L₀, h⟩ := OMA.Fable.window_cover C
  refine ⟨L₀, fun N hN => h N hN _ (fun m hm => ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  exact hm

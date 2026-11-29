import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R1
import Mathlib

-- READY step Erdos1072.erdos_1072.parts.ii.R1.H1 | PR 73735 | by LD (claude-code, claude-opus-5-5)

namespace LD1072

open Nat Filter Finset Set
open scoped Topology Classical

/-- Block index of n for a threshold schedule T. -/
noncomputable def blk (T : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => T k ≤ n) n

theorem blk_spec (T : ℕ → ℕ) (hT0 : T 0 = 0) (n : ℕ) : T (blk T n) ≤ n := by
  unfold blk
  exact Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le n) (by rw [hT0]; exact Nat.zero_le n)

theorem le_blk (T : ℕ → ℕ) (hT : StrictMono T) {k n : ℕ} (h : T k ≤ n) : k ≤ blk T n := by
  unfold blk
  exact Nat.le_findGreatest (le_trans (hT.id_le k) h) h

theorem blk_mono (T : ℕ → ℕ) : Monotone (blk T) := by
  intro m n hmn
  unfold blk
  exact Nat.findGreatest_mono (fun k hk => le_trans hk hmn) hmn

theorem blk_tendsto (T : ℕ → ℕ) (hT : StrictMono T) : Tendsto (blk T) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun k => ⟨T k, fun n hn => le_blk T hT hn⟩

/-- Ratio limit along P. -/
theorem tendsto_ratio (P : Set ℕ) (f g : ℕ → ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ (g p + 1) * f p ≤ p) (hg : Tendsto g atTop atTop) :
    Tendsto (fun p => ((f p : ℝ) / (p : ℝ))) (atTop ⊓ principal P) (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ => (1 : ℝ) / ((g p : ℝ) + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun p : ℕ => (g p : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hg)
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp h2
  have h3 : Tendsto (fun p : ℕ => (1 : ℝ) / ((g p : ℝ) + 1)) (atTop ⊓ principal P) (𝓝 0) :=
    h1.mono_left inf_le_left
  have hmem : P ∈ atTop ⊓ principal P := mem_inf_of_right (mem_principal_self P)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [hmem] with p hp
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hmem] with p hp
    obtain ⟨hp0, hpb⟩ := hP p hp
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have hg0 : (0 : ℝ) < (g p : ℝ) + 1 := by positivity
    have hpb' : ((g p : ℝ) + 1) * (f p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpb
    rw [div_le_div_iff₀ hp0' hg0]
    linarith

/-- Relative density one from eventual counting bounds on the bad primes. -/
theorem density_one (P : Set ℕ) (g : ℕ → ℕ) (hPsub : P ⊆ {p | p.Prime})
    (hbad : ∀ᶠ b in atTop, (g b + 1) * ((Finset.range b).filter (fun p => p.Prime ∧ p ∉ P)).card ≤
      ((Finset.range b).filter Nat.Prime).card)
    (hg : Tendsto g atTop atTop) : P.HasDensity 1 {p | p.Prime} := by
  have hgood : ∀ b : ℕ, ((P ∩ {p | p.Prime}) ∩ Set.Iio b).ncard
      = ((Finset.range b).filter (fun p => p ∈ P)).card := by
    intro b
    have h : (P ∩ {p | p.Prime}) ∩ Set.Iio b
        = ↑((Finset.range b).filter (fun p => p ∈ P)) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio, Finset.coe_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h3, h1⟩
      · rintro ⟨h3, h1⟩
        exact ⟨⟨h1, hPsub h1⟩, h3⟩
    rw [h, Set.ncard_coe_finset]
  have hpi : ∀ b : ℕ, (({p | p.Prime} : Set ℕ) ∩ Set.Iio b).ncard
      = ((Finset.range b).filter Nat.Prime).card := by
    intro b
    have h : ({p | p.Prime} : Set ℕ) ∩ Set.Iio b = ↑((Finset.range b).filter Nat.Prime) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio, Finset.coe_filter,
        Finset.mem_range]
      tauto
    rw [h, Set.ncard_coe_finset]
  have hsplit : ∀ b : ℕ, ((Finset.range b).filter (fun p => p ∈ P)).card
      + ((Finset.range b).filter (fun p => p.Prime ∧ p ∉ P)).card
      = ((Finset.range b).filter Nat.Prime).card := by
    intro b
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.range b).filter Nat.Prime) (fun p => p ∈ P)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have e : (Finset.range b).filter (fun p => p ∈ P)
        = (Finset.range b).filter (fun p => p.Prime ∧ p ∈ P) := by
      apply Finset.filter_congr
      intro p _
      constructor
      · intro h'
        exact ⟨hPsub h', h'⟩
      · intro h'
        exact h'.2
    rw [e]
    exact h
  have hlow : Tendsto (fun b : ℕ => 1 - 1 / ((g b : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun b : ℕ => (g b : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hg
    have h2 : Tendsto (fun b : ℕ => (g b : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 h1
    have h3 : Tendsto (fun b : ℕ => ((g b : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h2
    have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
    simpa [one_div] using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hbad, eventually_ge_atTop 3] with b hb hb3
    show 1 - 1 / ((g b : ℝ) + 1) ≤ Set.partialDensity P {p | p.Prime} b
    unfold Set.partialDensity
    rw [hgood b, hpi b]
    have hpos : 0 < ((Finset.range b).filter Nat.Prime).card := by
      apply Finset.card_pos.mpr
      refine ⟨2, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    have hsp := hsplit b
    have hposR : (0 : ℝ) < (((Finset.range b).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hpos
    have hspR : (((Finset.range b).filter (fun p => p ∈ P)).card : ℝ)
        + (((Finset.range b).filter (fun p => p.Prime ∧ p ∉ P)).card : ℝ)
        = (((Finset.range b).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hsp
    have hbR : ((g b : ℝ) + 1) * (((Finset.range b).filter (fun p => p.Prime ∧ p ∉ P)).card : ℝ)
        ≤ (((Finset.range b).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hb
    have hg0 : (0 : ℝ) < (g b : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hposR]
    have hB : (((Finset.range b).filter (fun p => p.Prime ∧ p ∉ P)).card : ℝ)
        ≤ (((Finset.range b).filter Nat.Prime).card : ℝ) * (1 / ((g b : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ hg0]
      linarith
    have hexp : (1 - 1 / ((g b : ℝ) + 1)) * (((Finset.range b).filter Nat.Prime).card : ℝ)
        = (((Finset.range b).filter Nat.Prime).card : ℝ)
          - (((Finset.range b).filter Nat.Prime).card : ℝ) * (1 / ((g b : ℝ) + 1)) := by
      ring
    rw [hexp]
    linarith
  · exact Filter.Eventually.of_forall (fun b => Set.partialDensity_le_one _ _ b)

theorem solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R1.H1 := by
  intro hyp
  have hyp' : ∀ K : ℕ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (K + 1) * ((Finset.range N).filter
        (fun p => p.Prime ∧ p < (K + 1) * Erdos1072.f p)).card ≤
        ((Finset.range N).filter Nat.Prime).card :=
    fun K => hyp (K + 1) (K + 1) (by omega) (by omega)
  choose N0 hN0 using hyp'
  let T : ℕ → ℕ := fun k => if k = 0 then 0 else ∑ i ∈ Finset.range (k + 1), (N0 i + 1)
  have hT0 : T 0 = 0 := by simp [T]
  have hTge : ∀ j, 1 ≤ j → N0 j ≤ T j := by
    intro j hj
    have hj0 : j ≠ 0 := by omega
    simp only [T, hj0, if_false]
    have h := Finset.single_le_sum (f := fun i => N0 i + 1) (fun i _ => Nat.zero_le _)
      (Finset.self_mem_range_succ j)
    omega
  have hT : StrictMono T := by
    apply strictMono_nat_of_lt_succ
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [T, if_true, show (0 + 1 = 0) = False by simp, if_false]
      rw [Finset.sum_range_succ]
      omega
    · have hk0 : k ≠ 0 := by omega
      simp only [T, hk0, if_false, show (k + 1 = 0) = False by simp]
      rw [Finset.sum_range_succ _ (k + 1)]
      omega
  let P : Set ℕ := {p | p.Prime ∧ (blk T p + 1) * Erdos1072.f p ≤ p}
  have hPsub : P ⊆ {p | p.Prime} := fun p hp => hp.1
  refine ⟨P, hPsub, ?_, ?_⟩
  · apply density_one P (blk T) hPsub _ (blk_tendsto T hT)
    refine Filter.Eventually.of_forall (fun b => ?_)
    have hsub : (Finset.range b).filter (fun p => p.Prime ∧ p ∉ P) ⊆
        (Finset.range b).filter (fun p => p.Prime ∧ p < (blk T b + 1) * Erdos1072.f p) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      obtain ⟨hpb, hpp, hpP⟩ := hp
      refine ⟨hpb, hpp, ?_⟩
      have hnot : ¬ ((blk T p + 1) * Erdos1072.f p ≤ p) := fun h => hpP ⟨hpp, h⟩
      have hmono : blk T p ≤ blk T b := blk_mono T (le_of_lt hpb)
      have h2 : (blk T p + 1) * Erdos1072.f p ≤ (blk T b + 1) * Erdos1072.f p :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rcases Nat.eq_zero_or_pos (blk T b) with h0 | hpos
    · rw [h0, zero_add, one_mul]
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    · have hb : N0 (blk T b) ≤ b := (hTge _ hpos).trans (blk_spec T hT0 b)
      have h4 := Nat.mul_le_mul_left (blk T b + 1) (Finset.card_le_card hsub)
      have h3 := hN0 _ b hb
      refine le_trans (b := (blk T b + 1) * ((Finset.range b).filter
        (fun p => p.Prime ∧ p < (blk T b + 1) * Erdos1072.f p)).card) ?_ ?_
      · convert h4 <;> rfl
      · convert h3 <;> rfl
  · exact tendsto_ratio P Erdos1072.f (blk T) (fun p hp => ⟨hp.1.pos, hp.2⟩)
      (blk_tendsto T hT)

end LD1072

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R1.H1 := LD1072.solution

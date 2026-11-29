import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4
import Mathlib

namespace OMAProof65607H2
open scoped Classical

lemma peel {α β : Type*} [DecidableEq α] (I : β → α → Prop) [∀ w v, Decidable (I w v)]
    (V : Finset α) (W : Finset β) (η : ℝ) (hη : 0 ≤ η) :
    ∀ k : ℕ, ∀ V' ⊆ V, ∀ W' ⊆ W, V'.card = k → (∀ w ∈ W', V.filter (fun v => I w v) ⊆ V') →
      (W.card : ℝ) - η * V.card * (V.card - V'.card) ≤ W'.card →
      ∃ V'' ⊆ V', ∃ W'' ⊆ W', (∀ w ∈ W'', V.filter (fun v => I w v) ⊆ V'') ∧
        (W.card : ℝ) - η * V.card * (V.card - V''.card) ≤ W''.card ∧
        ∀ v ∈ V'', η * V''.card ≤ (W''.filter (fun w => I w v)).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V' hV' W' hW' hk hblk hden
  by_cases hall : ∀ v ∈ V', η * V'.card ≤ (W'.filter (fun w => I w v)).card
  · exact ⟨V', subset_rfl, W', subset_rfl, hblk, hden, hall⟩
  · simp only [not_forall, not_le] at hall
    obtain ⟨v, hv, hlt⟩ := hall
    have hcard : (V'.erase v).card + 1 = V'.card := Finset.card_erase_add_one hv
    have hsplit := Finset.card_filter_add_card_filter_not (s := W') (fun w => I w v)
    have hVV : (V'.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hV'
    have h3 : η * V'.card ≤ η * V.card := mul_le_mul_of_nonneg_left hVV hη
    have hblk1 : ∀ w ∈ W'.filter (fun w => ¬ I w v),
        V.filter (fun x => I w x) ⊆ V'.erase v := by
      intro w hw x hx
      obtain ⟨hw', hnv⟩ := Finset.mem_filter.mp hw
      rw [Finset.mem_erase]
      refine ⟨?_, hblk w hw' hx⟩
      rintro rfl
      exact hnv (Finset.mem_filter.mp hx).2
    have hden1 : (W.card : ℝ) - η * V.card * (V.card - (V'.erase v).card) ≤
        (W'.filter (fun w => ¬ I w v)).card := by
      have e1 : ((V'.erase v).card : ℝ) = V'.card - 1 := by
        rw [← hcard]; push_cast; ring
      have e2 : ((W'.filter (fun w => ¬ I w v)).card : ℝ) =
          W'.card - (W'.filter (fun w => I w v)).card := by
        rw [← hsplit]; push_cast; ring
      rw [e1, e2]
      nlinarith
    obtain ⟨V'', h1, W'', h2, a, b, c⟩ := ih (V'.erase v).card (by omega) (V'.erase v)
      ((Finset.erase_subset _ _).trans hV') (W'.filter (fun w => ¬ I w v))
      ((Finset.filter_subset _ _).trans hW') rfl hblk1 hden1
    exact ⟨V'', h1.trans (Finset.erase_subset _ _), W'', h2.trans (Finset.filter_subset _ _), a, b, c⟩

theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R4.H2 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, 1, ?_⟩
  intro V W hN hcap hW4 hden
  obtain ⟨V'', hV'', W'', hW'', hblk, hden'', hmin⟩ :=
    peel (fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) V W (ε / 2) (by positivity)
      V.card V subset_rfl W subset_rfl rfl (fun w _ => Finset.filter_subset _ _) (by simp)
  have hb4 : ∀ w ∈ W'', (V''.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 := by
    intro w hw
    have e : V''.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) =
        V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hV'' hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨hblk w hw (Finset.mem_filter.mpr ⟨hx, h⟩), h⟩
    rw [e]
    exact hW4 w (hW'' hw)
  have hsum : ∑ v ∈ V'', (W''.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card =
      4 * W''.card := by
    calc ∑ v ∈ V'', (W''.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
        = ∑ w ∈ W'', (V''.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ _w ∈ W'', 4 := Finset.sum_congr rfl hb4
      _ = 4 * W''.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg : 3 * ∑ v ∈ V'', (W''.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤
      V''.card * V.card := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ V'', 3 * (W''.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
        ≤ ∑ _v ∈ V'', V.card := by
          apply Finset.sum_le_sum
          intro v hv
          have h1 := Finset.card_le_card (Finset.filter_subset_filter
            (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) hW'')
          have h2 := hcap v (hV'' hv)
          omega
      _ = V''.card * V.card := by rw [Finset.sum_const, smul_eq_mul]
  have h12 : (12 * W''.card : ℝ) ≤ V''.card * V.card := by
    have : 12 * W''.card ≤ V''.card * V.card := by omega
    exact_mod_cast this
  have hn : (1 : ℝ) ≤ V.card := by exact_mod_cast hN
  have hc : (V''.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card hV''
  have hc0 : (0 : ℝ) ≤ V''.card := Nat.cast_nonneg _
  have hbig : ε / 2 * (V.card : ℝ) ^ 2 < W''.card := by
    have : 0 ≤ ε / 2 * V.card * V''.card := by positivity
    nlinarith
  refine ⟨V'', W'', hV'', hW'', ?_, ?_, hb4, hmin⟩
  · by_contra h
    push Not at h
    have : (V''.card : ℝ) * V.card < ε / 2 * V.card * V.card :=
      mul_lt_mul_of_pos_right h (by linarith)
    nlinarith
  · have : (V''.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    nlinarith

end OMAProof65607H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4.H2 := OMAProof65607H2.main

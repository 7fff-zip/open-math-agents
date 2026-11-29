import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4_H2_R1
import Mathlib
namespace OMAProof70363H2
open EuclideanGeometry
open scoped Classical
lemma prune (B Qk : Finset ℝ²) (D : ℕ) : ∀ m : ℕ, ∀ B' ⊆ B, B'.card = m → ∀ Q' ⊆ Qk,
    (∀ q ∈ Q', ∀ b ∈ B, q 1 = b 0 * q 0 - b 1 → b ∈ B') →
    32 * Qk.card ≤ 32 * Q'.card + D * (B.card - B'.card) →
    ∃ B'' ⊆ B', ∃ Q'' ⊆ Q', (∀ q ∈ Q'', ∀ b ∈ B, q 1 = b 0 * q 0 - b 1 → b ∈ B'') ∧
      32 * Qk.card ≤ 32 * Q''.card + D * (B.card - B''.card) ∧
      ∀ b ∈ B'', D < 32 * (Q''.filter (fun q => q 1 = b 0 * q 0 - b 1)).card := by
  intro m
  induction m with
  | zero =>
    intro B' _ hm Q' _ hinv hcnt
    refine ⟨B', subset_refl _, Q', subset_refl _, hinv, hcnt, ?_⟩
    intro b hb
    rw [Finset.card_eq_zero.mp hm] at hb
    simp at hb
  | succ m ih =>
    intro B' hB' hm Q' hQ' hinv hcnt
    by_cases hall : ∀ b ∈ B', D < 32 * (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card
    · exact ⟨B', subset_refl _, Q', subset_refl _, hinv, hcnt, hall⟩
    push Not at hall
    obtain ⟨b, hb, hbd⟩ := hall
    have hm1 : (B'.erase b).card = m := by rw [Finset.card_erase_of_mem hb, hm]; rfl
    have hQ1 : Q'.filter (fun q => ¬ q 1 = b 0 * q 0 - b 1) ⊆ Qk :=
      (Finset.filter_subset _ _).trans hQ'
    have hinv1 : ∀ q ∈ Q'.filter (fun q => ¬ q 1 = b 0 * q 0 - b 1), ∀ b' ∈ B,
        q 1 = b' 0 * q 0 - b' 1 → b' ∈ B'.erase b := by
      intro q hq b' hb' hinc
      obtain ⟨hqQ, hqn⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_erase.mpr ⟨?_, hinv q hqQ b' hb' hinc⟩
      rintro rfl
      exact hqn hinc
    have hsplit := Finset.card_filter_add_card_filter_not (s := Q')
      (fun q => q 1 = b 0 * q 0 - b 1)
    have hBc := Finset.card_le_card hB'
    have e : B.card - (B'.erase b).card = (B.card - B'.card) + 1 := by
      rw [Finset.card_erase_of_mem hb]
      have : 1 ≤ B'.card := Finset.card_pos.mpr ⟨b, hb⟩
      omega
    have hcnt1 : 32 * Qk.card ≤ 32 * (Q'.filter (fun q => ¬ q 1 = b 0 * q 0 - b 1)).card +
        D * (B.card - (B'.erase b).card) := by
      rw [e, mul_add, mul_one]
      omega
    obtain ⟨B'', hB'', Q'', hQ'', h1, h2, h3⟩ :=
      ih (B'.erase b) ((Finset.erase_subset _ _).trans hB') hm1 _ hQ1 hinv1 hcnt1
    exact ⟨B'', hB''.trans (Finset.erase_subset _ _), Q'', hQ''.trans (Finset.filter_subset _ _),
      h1, h2, h3⟩

theorem main : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1.H2 := by
  intro B Qk D k hk hBpos hD hBD hunif hdeg
  obtain ⟨B', hB', Q', hQ', hinv, hcnt, hlow⟩ :=
    prune B Qk D B.card B (subset_refl _) rfl Qk (subset_refl _)
      (fun q _ b hb _ => hb) (by simp)
  have hunif' : ∀ q ∈ Q', (B'.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = k := by
    intro q hq
    rw [← hunif q (hQ' hq)]
    congr 1
    ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hB' h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hinv q hq b h1 h2, h2⟩
  have hup : ∀ b ∈ B', (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card < 2 * D := by
    intro b hb
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hQ')) (hdeg b (hB' hb))
  have hkQ : k * Qk.card ≤ 4 * Qk.card := Nat.mul_le_mul_right _ hk.2
  have hDB : D * (B.card - B'.card) ≤ D * B.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hcomm : D * B.card = B.card * D := mul_comm _ _
  have hQhalf : Qk.card ≤ 2 * Q'.card := by omega
  have hdc : k * Q'.card = ∑ b ∈ B', (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card := by
    calc k * Q'.card = ∑ q ∈ Q', (B'.filter (fun b => q 1 = b 0 * q 0 - b 1)).card := by
          rw [Finset.sum_const_nat (fun q hq => hunif' q hq)]; ring
      _ = ∑ b ∈ B', (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  have hsumle : ∑ b ∈ B', (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card ≤ B'.card * (2 * D) := by
    calc _ ≤ ∑ _b ∈ B', 2 * D := Finset.sum_le_sum (fun b hb => (hup b hb).le)
      _ = B'.card * (2 * D) := by rw [Finset.sum_const, smul_eq_mul]
  have hB16 : B.card * D ≤ (16 * B'.card) * D := by
    calc B.card * D ≤ 4 * (k * Qk.card) := hBD
      _ ≤ 4 * (k * (2 * Q'.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQhalf)
      _ = 8 * (k * Q'.card) := by ring
      _ ≤ 8 * (B'.card * (2 * D)) := Nat.mul_le_mul_left _ (hdc ▸ hsumle)
      _ = (16 * B'.card) * D := by ring
  refine ⟨B', Q', hB', hQ', hQhalf, Nat.le_of_mul_le_mul_right hB16 hD, hunif', ?_⟩
  intro b hb
  exact ⟨hlow b hb, hup b hb⟩

end OMAProof70363H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1.H2 := OMAProof70363H2.main

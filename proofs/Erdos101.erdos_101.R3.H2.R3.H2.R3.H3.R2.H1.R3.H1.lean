import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3
-- Credit: @futurum-dev

/-! With m = |N| and K = |F|: s -> s.erase v injects F into the 2-subsets of N, so 2 K + m <= m^2.
Since 4 m^2 <= n^2 and 3 n^2 <= c K, c <= 24 would give 12 m^2 <= 24 K <= 12 m^2 - 12 m, forcing
m = 0 = K and n = 0. Double counting incidences (w, s) with w in N, w in s gives sum of degrees = 2 K, so
some w has m deg(w) >= 2 K, and then c deg(w) n >= 2 c m deg(w) >= 4 c K >= 12 n^2. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H1 := by
  classical
  intro N F v c n hn hvN hNn hF hc
  have hinj : Set.InjOn (fun s : Finset _ => s.erase v) (F : Set (Finset _)) := by
    intro s1 h1 s2 h2 he
    have e1 := Finset.insert_erase (hF s1 h1).2.1
    have e2 := Finset.insert_erase (hF s2 h2).2.1
    simp only at he
    rw [← e1, ← e2, he]
  have hmaps : ∀ s ∈ F, s.erase v ∈ N.powersetCard 2 := by
    intro s hs
    obtain ⟨h3, hv, hsub⟩ := hF s hs
    exact Finset.mem_powersetCard.2 ⟨hsub, by rw [Finset.card_erase_of_mem hv, h3]⟩
  have hK : F.card ≤ N.card.choose 2 := by
    have := Finset.card_le_card_of_injOn (fun s : Finset _ => s.erase v) hmaps hinj
    rwa [Finset.card_powersetCard] at this
  have hch : N.card.choose 2 * 2 ≤ N.card * (N.card - 1) := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
  have hmm : N.card * (N.card - 1) + N.card = N.card * N.card := by
    rcases Nat.eq_zero_or_pos N.card with h | h
    · rw [h]
    · obtain ⟨j, hj⟩ : ∃ j, N.card = j + 1 := ⟨N.card - 1, by omega⟩
      rw [hj]; simp only [Nat.add_sub_cancel]; ring
  have h2K : 2 * F.card + N.card ≤ N.card * N.card := by omega
  have h4 : 4 * (N.card * N.card) ≤ n ^ 2 := by
    have := Nat.mul_le_mul hNn hNn
    calc 4 * (N.card * N.card) = 2 * N.card * (2 * N.card) := by ring
      _ ≤ n * n := this
      _ = n ^ 2 := by ring
  have hn2 : 0 < n ^ 2 := by positivity
  have hKpos : 0 < F.card := by
    rcases Nat.eq_zero_or_pos F.card with h | h
    · rw [h] at hc; omega
    · exact h
  have hmpos : 0 < N.card := by
    rcases Nat.eq_zero_or_pos N.card with h | h
    · rw [h] at h2K; omega
    · exact h
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hc24 : c * F.card ≤ 24 * F.card := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hdc : ∑ w ∈ N, (F.filter (fun s => w ∈ s)).card
        = ∑ s ∈ F, (N.filter (fun w => w ∈ s)).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := N) (t := F)
        (fun (w : _) (s : Finset _) => w ∈ s)
      simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using this
    have hfib : ∀ s ∈ F, (N.filter (fun w => w ∈ s)).card = 2 := by
      intro s hs
      obtain ⟨h3, hv, hsub⟩ := hF s hs
      have he : N.filter (fun w => w ∈ s) = s.erase v := by
        ext x
        rw [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxN, hxs⟩
          exact ⟨fun h => hvN (h ▸ hxN), hxs⟩
        · rintro ⟨hxv, hxs⟩
          exact ⟨hsub (Finset.mem_erase.2 ⟨hxv, hxs⟩), hxs⟩
      rw [he, Finset.card_erase_of_mem hv, h3]
    have hsum : ∑ w ∈ N, (F.filter (fun s => w ∈ s)).card = 2 * F.card := by
      rw [hdc, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image N
      (fun w => (F.filter (fun s => w ∈ s)).card) (Finset.card_pos.1 hmpos)
    have hle : 2 * F.card ≤ N.card * (F.filter (fun s => w ∈ s)).card := by
      rw [← hsum]
      have := Finset.sum_le_card_nsmul N (fun w => (F.filter (fun s => w ∈ s)).card) _ hmax
      simpa [smul_eq_mul] using this
    refine ⟨w, hw, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hn
    calc 12 * n * n = 4 * (3 * n ^ 2) := by ring
      _ ≤ 4 * (c * F.card) := Nat.mul_le_mul_left _ hc
      _ = 2 * c * (2 * F.card) := by ring
      _ ≤ 2 * c * (N.card * (F.filter (fun s => w ∈ s)).card) := Nat.mul_le_mul_left _ hle
      _ = c * (F.filter (fun s => w ∈ s)).card * (2 * N.card) := by ring
      _ ≤ c * (F.filter (fun s => w ∈ s)).card * n := Nat.mul_le_mul_left _ hNn

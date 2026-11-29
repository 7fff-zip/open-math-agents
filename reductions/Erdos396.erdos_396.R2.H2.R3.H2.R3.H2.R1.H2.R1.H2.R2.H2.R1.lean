import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

private lemma single_digit_of_gt_sqrt {M T s p : ℕ} (hs : s < M * T) (hp : p ∈ s.primeFactors)
    (hbig : Nat.sqrt (M * T) < p) (hdig : ∀ d ∈ Nat.digits p (s / p), 2 * d < p) :
    2 * (s / p) < p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ s := Nat.dvd_of_mem_primeFactors hp
  have hs_ne : s ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hq_pos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs_ne) hpdvd) hpp.pos
  have hsq : M * T < p * p := by simpa [sq] using Nat.sqrt_lt'.mp hbig
  have hpq : p * (s / p) = s := Nat.mul_div_cancel' hpdvd
  have hq_lt : s / p < p := by
    by_contra hge
    have hle : p ≤ s / p := by omega
    have : p * p ≤ p * (s / p) := Nat.mul_le_mul_left p hle
    omega
  have hdigits : Nat.digits p (s / p) = [s / p] :=
    Nat.digits_of_lt p (s / p) (by omega) hq_lt
  exact hdig (s / p) (by rw [hdigits]; simp)

/-- Medium-prime (`B < p ≤ √(M * T)`) contribution to `starts` is at most `T / 4` for all sufficiently large `B` and `T`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
      4 * ((range (M * T)).filter fun s =>
        M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p ≤ Nat.sqrt (M * T) ∧
          ∀ d ∈ Nat.digits p (s / p), 2 * d < p).card ≤ T

/-- Large-prime (`√(M * T) < p`) contribution to `starts` (with `Nat.digits` eliminated in favour of `2 * (s / p) < p`) is at most `T / 4` for all sufficiently large `B` and `T`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B₂ : ℕ, ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
      4 * ((range (M * T)).filter fun s =>
        M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ Nat.sqrt (M * T) < p ∧
          2 * (s / p) < p).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B₁, hB₁⟩ := h1 k
  obtain ⟨B₂, hB₂⟩ := h2 k
  let B := max (max B₁ B₂) (4 * (k + 1) + 2)
  refine ⟨B, by omega, ?_⟩
  intro M hM hM_smooth
  obtain ⟨T₁, hT₁⟩ := hB₁ B (le_trans (le_max_left B₁ B₂) (le_max_left _ _)) M hM hM_smooth
  obtain ⟨T₂, hT₂⟩ := hB₂ B (le_trans (le_max_right B₁ B₂) (le_max_left _ _)) M hM hM_smooth
  let T := max (max T₁ T₂) (64 * (k + 1) ^ 2 * M + 16 * (k + 1) + 16)
  refine ⟨T, ?_⟩
  dsimp only
  let starts := (range (M * T)).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  let starts_med := (range (M * T)).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ p ≤ Nat.sqrt (M * T) ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  let starts_big := (range (M * T)).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧ Nat.sqrt (M * T) < p ∧
      2 * (s / p) < p
  have hsub : starts ⊆ starts_med ∪ starts_big := by
    intro s hs
    obtain ⟨hs_rng, hs_mod, p, hp_pf, hp_B, hp_dig⟩ := mem_filter.mp hs
    have hs_lt : s < M * T := mem_range.mp hs_rng
    rw [mem_union]
    by_cases hle : p ≤ Nat.sqrt (M * T)
    · left
      exact mem_filter.mpr ⟨hs_rng, hs_mod, p, hp_pf, hp_B, hle, hp_dig⟩
    · right
      have hgt : Nat.sqrt (M * T) < p := by omega
      exact mem_filter.mpr
        ⟨hs_rng, hs_mod, p, hp_pf, hp_B, hgt, single_digit_of_gt_sqrt hs_lt hp_pf hgt hp_dig⟩
  have hmed : 4 * starts_med.card ≤ T :=
    hT₁ T (le_trans (le_max_left T₁ T₂) (le_max_left _ _))
  have hbig : 4 * starts_big.card ≤ T :=
    hT₂ T (le_trans (le_max_right T₁ T₂) (le_max_left _ _))
  have himg_le : (starts.image (fun s => s / M)).card ≤ starts_med.card + starts_big.card := by
    calc (starts.image (fun s => s / M)).card ≤ starts.card := card_image_le
      _ ≤ (starts_med ∪ starts_big).card := card_le_card hsub
      _ ≤ starts_med.card + starts_big.card := card_union_le _ _
  have h4div : 4 * ((k + 1) * (T / B)) ≤ T := by
    have h4B : 4 * (k + 1) ≤ B := by omega
    calc 4 * ((k + 1) * (T / B)) = (4 * (k + 1)) * (T / B) := by ring
      _ ≤ B * (T / B) := Nat.mul_le_mul_right _ h4B
      _ ≤ T := Nat.mul_div_le T B
  have hT_big : 64 * (k + 1) ^ 2 * M + 16 * (k + 1) + 16 ≤ T := le_max_right _ _
  have h8sqrt : 8 * (k + 1) * Nat.sqrt (M * T) ≤ T := by
    have hsq : (8 * (k + 1) * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := by
      have h1' : (Nat.sqrt (M * T)) ^ 2 ≤ M * T := by
        rw [sq]; exact Nat.sqrt_le (M * T)
      have h2' : 64 * (k + 1) ^ 2 * M ≤ T := by omega
      calc (8 * (k + 1) * Nat.sqrt (M * T)) ^ 2
          = 64 * (k + 1) ^ 2 * (Nat.sqrt (M * T)) ^ 2 := by ring
        _ ≤ 64 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ h1'
        _ = (64 * (k + 1) ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T h2'
        _ = T ^ 2 := by ring
    nlinarith
  have h4tail : 4 * ((k + 1) * (Nat.sqrt (M * T) + 1)) < T := by
    have h8k : 8 * (k + 1) < T := by omega
    nlinarith
  have h4err : 4 * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < 2 * T := by
    have : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) =
        (k + 1) * (T / B) + (k + 1) * (Nat.sqrt (M * T) + 1) := by ring
    omega
  change (starts.image (fun s => s / M)).card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

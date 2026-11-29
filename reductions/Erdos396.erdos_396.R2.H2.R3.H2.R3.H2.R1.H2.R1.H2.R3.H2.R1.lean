import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3

/-!
Reduce `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2`
that `j = 1` never fires for `p > 2k + 2`):
1. Set `B = 4 * (k + 1) * C` and `T ≥ max (4 * M * B^2) (2 * B)` to eliminate `Nat.sqrt (M * T)`
   and `T / B`, reducing `(k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card` to `T < 2 * C * G.card`.
2. Prove by explicit `biUnion` counting (`bad_large_prime_card_le`) that at most
   `3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card` values `t ∈ range T` have some
   `M * (t + 1) - 1 - i` (`i ≤ k`) divisible by a large prime `M * T < 4 * p`.
3. Discharge `N < p ^ 2 ∧ p ^ 2 ≤ 2 * N` automatically at `j = 2` (since `N % p ^ 2 = N`).
4. Decouple into medium-prime carry density (`H1`, free of `Nat.sqrt` and `T / B`) and the pure
   prime-counting bound `A * π(X) ≤ X` for large `X` (`H2`, unconditional by PNT).
-/

-- Credit: @LordMike
-- Port of reductions/Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R1.lean by @scott-cmd11 (PR #67820) onto the identical hypothesis statement Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R3.H2.

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1

open Finset
open scoped Classical

private lemma sqrt_add_one_le_div {M B T : ℕ} (hB : 1 ≤ B) (hT1 : 4 * M * B ^ 2 ≤ T)
    (hT2 : 2 * B ≤ T) : Nat.sqrt (M * T) + 1 ≤ T / B := by
  have h2B_pos : 0 < 2 * B := by omega
  have h1 : 1 ≤ T / (2 * B) := Nat.div_pos hT2 h2B_pos
  have hsq : Nat.sqrt (M * T) ≤ T / (2 * B) := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt']
    have hmod : T < 2 * B * (T / (2 * B) + 1) := by
      have := Nat.div_add_mod T (2 * B)
      have := Nat.mod_lt T h2B_pos
      nlinarith
    have hmul : 4 * B ^ 2 * (M * T) ≤ T * T := by nlinarith
    have hsq2 : T * T < (2 * B * (T / (2 * B) + 1)) * (2 * B * (T / (2 * B) + 1)) :=
      Nat.mul_lt_mul'' hmod hmod
    have hrew : (2 * B * (T / (2 * B) + 1)) * (2 * B * (T / (2 * B) + 1)) =
        4 * B ^ 2 * ((T / (2 * B) + 1) ^ 2) := by ring
    rw [hrew] at hsq2
    have hlt : 4 * B ^ 2 * (M * T) < 4 * B ^ 2 * ((T / (2 * B) + 1) ^ 2) := lt_of_le_of_lt hmul hsq2
    exact (Nat.mul_lt_mul_left (by positivity)).mp hlt
  have h2 : 2 * (T / (2 * B)) ≤ T / B := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hdiv := Nat.div_mul_le_self T (2 * B)
    linarith
  omega

private lemma bad_large_prime_card_le {k M T : ℕ} (hM : k + 1 < M) :
    ((range T).filter (fun t =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < 4 * p ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
    3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card := by
  let Bad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < 4 * p ∧ p ∣ M * (t + 1) - 1 - i)
  let Pr := (range (M * T)).filter Nat.Prime
  have hsub : Bad ⊆ Pr.biUnion (fun p => (Icc 1 3).biUnion
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))) := by
    intro t ht
    simp only [Bad, mem_filter, mem_range] at ht
    rcases ht with ⟨htT, i, hik, p, hp, h4p, hpdvd⟩
    obtain ⟨q, hq⟩ := hpdvd
    have hMpos : 0 < M := by omega
    have hMT_ge : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hMt1 : k + 2 ≤ M * (t + 1) := by nlinarith
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hq3 : q ≤ 3 := by
      have hlt : p * q < 4 * p := by omega
      have : p * q < p * 4 := by rwa [Nat.mul_comm 4 p] at hlt
      have := (Nat.mul_lt_mul_left hp.pos).mp this
      omega
    have hpMT : p < M * T := by
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
      omega
    have heq_t : (p * q + 1 + i) / M - 1 = t := by
      have heq : p * q + 1 + i = M * (t + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left (t + 1) hMpos]
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr hpMT, hp⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨q, mem_Icc.mpr ⟨hq1, hq3⟩, ?_⟩
    rw [mem_image]
    exact ⟨i, mem_range.mpr (by omega), heq_t⟩
  calc Bad.card
      ≤ (Pr.biUnion (fun p => (Icc 1 3).biUnion
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)))).card :=
        card_le_card hsub
    _ ≤ ∑ p ∈ Pr, ((Icc 1 3).biUnion
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ Pr, 3 * (k + 1) := by
        apply sum_le_sum
        intro p _
        calc ((Icc 1 3).biUnion
              (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card
            ≤ ∑ q ∈ Icc 1 3, ((range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)).card :=
              card_biUnion_le
          _ ≤ ∑ _q ∈ Icc 1 3, (k + 1) := by
              apply sum_le_sum
              intro q _
              exact le_trans card_image_le (by simp)
          _ = 3 * (k + 1) := by simp
    _ = 3 * (k + 1) * Pr.card := by simp [Nat.mul_comm]

def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 2 ≤ C ∧
    ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 4 * (k + 1) * C) →
      ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ, S ⊆ range T ∧ T < C * S.card ∧
        ∀ t ∈ S,
          let N := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T → ∀ i ≤ k,
            p ∣ N - i →
            (N < p ^ 2 ∧ p ^ 2 ≤ 2 * N) ∨ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (N % p ^ j)

def H2 : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((range X).filter Nat.Prime).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨C, hC2, hM⟩ := h1 k
  let B := 4 * (k + 1) * C
  have hBge : 2 * k + 2 ≤ B := by simp only [B]; nlinarith
  refine ⟨B, hBge, ?_⟩
  intro M hMgt hMsmooth
  have hApos : 1 ≤ 6 * (k + 1) * C * M :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  obtain ⟨X₀, hX₀⟩ := h2 (6 * (k + 1) * C * M) hApos
  let T₀ := max (max (4 * M * B ^ 2) (2 * B)) (X₀ + 1)
  obtain ⟨T, hTge, S, hST, hScard, hSprop⟩ := hM M hMgt hMsmooth T₀
  let Bad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < 4 * p ∧ p ∣ M * (t + 1) - 1 - i)
  let G := S \ Bad
  have hT_sqrt : 4 * M * B ^ 2 ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTge
  have hT_2B : 2 * B ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTge
  have hMT_X0 : X₀ ≤ M * T := by
    have hT_X0 : X₀ + 1 ≤ T := le_trans (le_max_right _ _) hTge
    have hM1 : 1 ≤ M := by omega
    nlinarith
  have hBad_bound : 2 * C * Bad.card ≤ T := by
    have h1 := bad_large_prime_card_le (T := T) hMgt
    have h2 := hX₀ (M * T) hMT_X0
    have hmul : M * (2 * C * Bad.card) ≤ M * T := by
      calc M * (2 * C * Bad.card)
          ≤ M * (2 * C * (3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card)) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_left (2 * C) h1)
        _ = 6 * (k + 1) * C * M * ((range (M * T)).filter Nat.Prime).card := by ring
        _ ≤ M * T := h2
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < M)
  have hS_split : S.card ≤ G.card + Bad.card := by
    have hu : S ⊆ G ∪ Bad := by
      intro x hx
      by_cases hxb : x ∈ Bad
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hG_lin : T < 2 * C * G.card := by
    have hmul : 2 * C * S.card ≤ 2 * C * G.card + 2 * C * Bad.card := by
      calc 2 * C * S.card ≤ 2 * C * (G.card + Bad.card) := Nat.mul_le_mul_left (2 * C) hS_split
        _ = 2 * C * G.card + 2 * C * Bad.card := Nat.mul_add (2 * C) G.card Bad.card
    have h2Scard : 2 * T < 2 * C * S.card := by nlinarith
    omega
  have hG_final : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card := by
    have hsq : Nat.sqrt (M * T) + 1 ≤ T / B := sqrt_add_one_le_div (by omega) hT_sqrt hT_2B
    have hstep1 : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ≤ 2 * (k + 1) * (T / B) := by
      have : T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B) := by omega
      calc (k + 1) * (T / B + Nat.sqrt (M * T) + 1)
          ≤ (k + 1) * (2 * (T / B)) := Nat.mul_le_mul_left (k + 1) this
        _ = 2 * (k + 1) * (T / B) := by ring
    have hstep2 : B * (2 * (k + 1) * (T / B)) < B * G.card := by
      have hdiv : B * (T / B) ≤ T := Nat.mul_div_le T B
      have hB_eq : B * G.card = 2 * (k + 1) * (2 * C * G.card) := by
        simp only [B]
        ring
      have hlhs : B * (2 * (k + 1) * (T / B)) ≤ 2 * (k + 1) * T := by
        calc B * (2 * (k + 1) * (T / B))
            = 2 * (k + 1) * (B * (T / B)) := by ring
          _ ≤ 2 * (k + 1) * T := Nat.mul_le_mul_left (2 * (k + 1)) hdiv
      have hrhs : 2 * (k + 1) * T < 2 * (k + 1) * (2 * C * G.card) :=
        Nat.mul_lt_mul_of_pos_left hG_lin (by omega)
      omega
    have hlt := (Nat.mul_lt_mul_left (by omega : 0 < B)).mp hstep2
    omega
  refine ⟨T, G, Subset.trans sdiff_subset hST, hG_final, ?_⟩
  intro t htG p hp hBp i hik hmod
  have hpdvd : p ∣ M * (t + 1) - 1 - i := by
    have hdm := Nat.div_add_mod (M * (t + 1) - 1) p
    rw [hmod] at hdm
    exact ⟨(M * (t + 1) - 1) / p, by omega⟩
  rw [mem_sdiff] at htG
  rcases htG with ⟨htS, htBad⟩
  have h4p : 4 * p ≤ M * T := by
    by_contra hgt
    apply htBad
    simp only [Bad, mem_filter]
    exact ⟨hST htS, i, hik, p, hp, by omega, hpdvd⟩
  rcases hSprop t htS p hp hBp h4p i hik hpdvd with ⟨hNlt, h2N⟩ | ⟨j, hj2, hjc⟩
  · refine ⟨2, by decide, ?_⟩
    rw [Nat.mod_eq_of_lt hNlt]
    exact h2N
  · exact ⟨j, by omega, hjc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1

import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1_H2_R2
import Mathlib

-- Proof of Erdos101.erdos_101.R8.H2.R1.H2.R2.H1
-- Credit: @joffewilliam

/-!
# Proof of Constant-Factor Dyadic Degree Bucketing on 4-Partite Polar-Line Cores

Original proof of `OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R2.H1`:

1. **Constant dyadic scale count (`K = Nat.ceil (1 / δ) + 1`)**: since `1 / δ < K < 2 ^ K`,
   for `0 < |P|` every vertex `x ∈ P0` with `δ * |P| ≤ deg_{U'}(x) ≤ |P|` lies in a unique
   dyadic bucket `B k = {x ∈ P0 | 2 ^ k * (δ * |P|) ≤ deg_{U'}(x) < 2 ^ (k + 1) * (δ * |P|)}`
   for some `k ∈ Finset.range K`.
2. **Exact incidence partition and pigeonhole**: since every `u ∈ U'` meets `P0` in a unique point,
   `∑_{x ∈ P0} deg_{U'}(x) = |U'| ≥ δ * |P|^2`. Averaging the sum of degrees across the `K` buckets
   yields `k < K` with `∑_{x ∈ B k} deg_{U'}(x) ≥ (δ / K) * |P|^2`.
3. **Preserved degrees on the induced line subfamily**: letting
   `U'' = {u ∈ U' | ∃ x ∈ B k, u · x = 1}`, unique intersection of `u` with `P0` guarantees
   `deg_{U''}(x) = deg_{U'}(x) ∈ [D, 2 * D)` for all `x ∈ B k` (`D = 2 ^ k * δ * |P|`),
   `|U''| = ∑_{x ∈ B k} deg_{U'}(x) ≥ (δ / K) * |P|^2`, `|B k| * D ≥ (δ / (2 * K)) * |P|^2`,
   `D ≤ |P|`, and `|B k| ≥ (δ / (2 * K)) * |P|`.
-/

namespace OMA.Proof_Erdos101_R8_H2_R1_H2_R2_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma sum_deg_eq_card_of_unique {P0 U' : Finset ℝ²}
    (huniq : ∀ u ∈ U', (P0.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 1) :
    ∑ x ∈ P0, (U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card = U'.card := by
  calc
    ∑ x ∈ P0, (U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card
        = ∑ u ∈ U', (P0.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _u ∈ U', 1 := Finset.sum_congr rfl huniq
    _ = U'.card := by simp

lemma exists_dyadic_index {a x : ℝ} (_ha : 0 < a) (hax : a ≤ x) :
    ∀ K : ℕ, x < (2 : ℝ) ^ K * a →
      ∃ k < K, (2 : ℝ) ^ k * a ≤ x ∧ x < (2 : ℝ) ^ (k + 1) * a := by
  intro K
  induction K with
  | zero =>
    intro hlt
    simp only [pow_zero, one_mul] at hlt
    linarith
  | succ K ih =>
    intro hlt
    by_cases hmid : x < (2 : ℝ) ^ K * a
    · obtain ⟨k, hk, hlo, hhi⟩ := ih hmid
      exact ⟨k, by omega, hlo, hhi⟩
    · exact ⟨K, Nat.lt_succ_self K, not_lt.mp hmid, hlt⟩

lemma exists_heavy_bucket {K : ℕ} (hK : 0 < K) (f : ℕ → ℝ) {S : ℝ}
    (hsum : S ≤ ∑ k ∈ Finset.range K, f k) :
    ∃ k < K, S / (K : ℝ) ≤ f k := by
  by_contra h
  push Not at h
  have hlt : ∑ k ∈ Finset.range K, f k < ∑ _k ∈ Finset.range K, (S / (K : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
    intro k hk
    exact h k (Finset.mem_range.mp hk)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hconst : ∑ _k ∈ Finset.range K, (S / (K : ℝ)) = S := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hKpos]
  linarith

end OMA.Proof_Erdos101_R8_H2_R1_H2_R2_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R2.H1 := by
  intro δ hδ _
  set K : ℕ := Nat.ceil (1 / δ) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hKRpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  refine ⟨δ / (2 * (K : ℝ)), by positivity, ?_⟩
  intro P P0 U' hP0P huniq hdeg hU'card
  by_cases hPempty : P.card = 0
  · refine ⟨∅, ∅, 0, Finset.empty_subset _, Finset.empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPempty]; simp
    · rw [hPempty]; simp
    · rw [hPempty]; simp
    · rw [hPempty]; simp
    · rw [hPempty]; simp
    · intro u hu; simp at hu
    · intro x hx; simp at hx
  · have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hPempty)
    set a : ℝ := δ * (P.card : ℝ)
    have ha : 0 < a := mul_pos hδ hPpos
    have hK_lt_pow : (P.card : ℝ) < (2 : ℝ) ^ K * a := by
      have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
      have h2 : 1 / δ < (K : ℝ) := by
        dsimp only [K]
        push_cast
        linarith
      have h3N : K < 2 ^ K := Nat.lt_two_pow_self
      have h3 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast h3N
      have h4 : 1 < (2 : ℝ) ^ K * δ := by
        have hlt : 1 / δ < (2 : ℝ) ^ K := h2.trans h3
        exact (div_lt_iff₀ hδ).mp hlt
      dsimp only [a]
      nlinarith
    let deg : ℝ² → ℕ := fun x => (U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card
    let B : ℕ → Finset ℝ² := fun k =>
      P0.filter (fun x => (2 : ℝ) ^ k * a ≤ (deg x : ℝ) ∧ (deg x : ℝ) < (2 : ℝ) ^ (k + 1) * a)
    have hcov : P0 ⊆ (Finset.range K).biUnion B := by
      intro x hx
      have hlo : a ≤ (deg x : ℝ) := (hdeg x hx).1
      have hhi : (deg x : ℝ) < (2 : ℝ) ^ K * a := by
        have hleP : (deg x : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr (hdeg x hx).2
        exact hleP.trans_lt hK_lt_pow
      obtain ⟨k, hk, h1, h2⟩ :=
        OMA.Proof_Erdos101_R8_H2_R1_H2_R2_H1.exists_dyadic_index ha hlo K hhi
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
    have hdisj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, lo1, hi1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, lo2, hi2⟩ := Finset.mem_filter.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : (2 : ℝ) ^ (k1 + 1) ≤ (2 : ℝ) ^ k2 :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have : (2 : ℝ) ^ (k1 + 1) * a ≤ (2 : ℝ) ^ k2 * a := mul_le_mul_of_nonneg_right hpow (le_of_lt ha)
        linarith
      · have hpow : (2 : ℝ) ^ (k2 + 1) ≤ (2 : ℝ) ^ k1 :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have : (2 : ℝ) ^ (k2 + 1) * a ≤ (2 : ℝ) ^ k1 * a := mul_le_mul_of_nonneg_right hpow (le_of_lt ha)
        linarith
    have hP0_eq : (Finset.range K).biUnion B = P0 :=
      Finset.Subset.antisymm
        (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ P0) hcov
    have hsum_all : (U'.card : ℝ) = ∑ k ∈ Finset.range K, ∑ x ∈ B k, (deg x : ℝ) := by
      have hnat : U'.card = ∑ k ∈ Finset.range K, ∑ x ∈ B k, deg x := by
        rw [← OMA.Proof_Erdos101_R8_H2_R1_H2_R2_H1.sum_deg_eq_card_of_unique huniq,
          ← hP0_eq, Finset.sum_biUnion hdisj]
      simp_rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hsum_ge : δ * (P.card : ℝ) ^ 2 ≤ ∑ k ∈ Finset.range K, ∑ x ∈ B k, (deg x : ℝ) := by
      linarith
    obtain ⟨k, hk, hheavy⟩ :=
      OMA.Proof_Erdos101_R8_H2_R1_H2_R2_H1.exists_heavy_bucket hKpos
        (fun k => ∑ x ∈ B k, (deg x : ℝ)) hsum_ge
    set Bk := B k
    set D : ℝ := (2 : ℝ) ^ k * a
    set U'' : Finset ℝ² := U'.filter (fun u => ∃ x ∈ Bk, u 0 * x 0 + u 1 * x 1 = 1)
    have hBk_sub : Bk ⊆ P0 := Finset.filter_subset _ P0
    have hU''_sub : U'' ⊆ U' := Finset.filter_subset _ U'
    have hdeg_same : ∀ x ∈ Bk,
        U''.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1) =
        U'.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1) := by
      intro x hx
      ext u
      simp only [U'', Finset.mem_filter]
      constructor
      · rintro ⟨⟨hu, _⟩, hinc⟩; exact ⟨hu, hinc⟩
      · rintro ⟨hu, hinc⟩; exact ⟨⟨hu, x, hx, hinc⟩, hinc⟩
    have hU''_eq_sum : (U''.card : ℝ) = ∑ x ∈ Bk, (deg x : ℝ) := by
      have huniq_Bk : ∀ u ∈ U'', (Bk.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card = 1 := by
        intro u hu
        obtain ⟨huU', x0, hx0, hinc0⟩ := Finset.mem_filter.mp hu
        have hge1 : 1 ≤ (Bk.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card :=
          Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0, hinc0⟩⟩
        have hle1 : (Bk.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card ≤ 1 := by
          calc
            (Bk.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card
                ≤ (P0.filter (fun x => u 0 * x 0 + u 1 * x 1 = 1)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hBk_sub)
            _ = 1 := huniq u huU'
        omega
      have hnat : ∑ x ∈ Bk, deg x = U''.card := by
        calc
          ∑ x ∈ Bk, deg x
              = ∑ x ∈ Bk, (U''.filter (fun u => u 0 * x 0 + u 1 * x 1 = 1)).card :=
            Finset.sum_congr rfl fun x hx => by rw [hdeg_same x hx]
          _ = U''.card :=
            OMA.Proof_Erdos101_R8_H2_R1_H2_R2_H1.sum_deg_eq_card_of_unique huniq_Bk
      rw [← Nat.cast_sum]
      exact_mod_cast hnat.symm
    have hBk_ne : Bk ≠ ∅ := by
      intro hempty
      have h0 : ∑ x ∈ Bk, (deg x : ℝ) = 0 := by rw [hempty]; simp
      have hpos : 0 < δ * (P.card : ℝ) ^ 2 / (K : ℝ) := by positivity
      have hheavy' : δ * (P.card : ℝ) ^ 2 / (K : ℝ) ≤ ∑ x ∈ Bk, (deg x : ℝ) := hheavy
      linarith
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBk_ne
    have hDlo : δ * (P.card : ℝ) ≤ D := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      dsimp only [D, a]
      nlinarith
    have hDhi : D ≤ (P.card : ℝ) := by
      have hlo0 : D ≤ (deg x₀ : ℝ) := (Finset.mem_filter.mp hx₀).2.1
      have hhi0 : (deg x₀ : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr (hdeg x₀ (hBk_sub hx₀)).2
      exact hlo0.trans hhi0
    have hsum_le_2D : ∑ x ∈ Bk, (deg x : ℝ) ≤ (Bk.card : ℝ) * (2 * D) := by
      calc
        ∑ x ∈ Bk, (deg x : ℝ) ≤ ∑ _x ∈ Bk, (2 * D) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hlt := (Finset.mem_filter.mp hx).2.2
          have h2pow : (2 : ℝ) ^ (k + 1) * a = 2 * D := by dsimp only [D]; ring
          linarith
        _ = (Bk.card : ℝ) * (2 * D) := by simp
    have hBD : (δ / (2 * (K : ℝ))) * (P.card : ℝ) ^ 2 ≤ (Bk.card : ℝ) * D := by
      have h1 : δ * (P.card : ℝ) ^ 2 / (K : ℝ) ≤ (Bk.card : ℝ) * (2 * D) := hheavy.trans hsum_le_2D
      have heq : (δ / (2 * (K : ℝ))) * (P.card : ℝ) ^ 2 = (δ * (P.card : ℝ) ^ 2 / (K : ℝ)) / 2 := by
        field_simp [ne_of_gt hKRpos]
      linarith
    have hU''ge : (δ / (2 * (K : ℝ))) * (P.card : ℝ) ^ 2 ≤ (U''.card : ℝ) := by
      have hpos : 0 ≤ δ * (P.card : ℝ) ^ 2 / (K : ℝ) := by positivity
      have heq : (δ / (2 * (K : ℝ))) * (P.card : ℝ) ^ 2 = (δ * (P.card : ℝ) ^ 2 / (K : ℝ)) / 2 := by
        field_simp [ne_of_gt hKRpos]
      have hheavy' : δ * (P.card : ℝ) ^ 2 / (K : ℝ) ≤ (U''.card : ℝ) := by
        rw [hU''_eq_sum]; exact hheavy
      linarith
    have hBcard : (δ / (2 * (K : ℝ))) * (P.card : ℝ) ≤ (Bk.card : ℝ) := by
      have hmul : (Bk.card : ℝ) * D ≤ (Bk.card : ℝ) * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_left hDhi (Nat.cast_nonneg _)
      have htrans : (δ / (2 * (K : ℝ))) * (P.card : ℝ) ^ 2 ≤ (Bk.card : ℝ) * (P.card : ℝ) :=
        hBD.trans hmul
      nlinarith
    refine ⟨Bk, U'', D, hBk_sub, hU''_sub, hDlo, hDhi, hBcard, hBD, hU''ge, ?_, ?_⟩
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro x hx
      rw [hdeg_same x hx]
      have hmem := (Finset.mem_filter.mp hx).2
      have h2pow : (2 : ℝ) ^ (k + 1) * a = 2 * D := by dsimp only [D]; ring
      exact ⟨hmem.1, h2pow ▸ hmem.2⟩

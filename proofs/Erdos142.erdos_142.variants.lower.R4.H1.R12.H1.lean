import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12

/-!
# Shorter proof of `Erdos142.erdos_142.variants.lower.R4.H1.R12.H1`
-/

open Erdos142

private lemma r_bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} :=
  ⟨N, by rintro n ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS⟩

private lemma r_attained (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hne : {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n}.Nonempty :=
    ⟨0, ∅, by simp, fun t ht h => by
      have h0 : t = ∅ := by simpa using ht
      subst h0; have := h.card; simp at this; simp [← this], by simp⟩
  obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem hne (r_bdd k N)
  exact ⟨S, hS, hf, hc⟩

private lemma pow4_le {i j : ℕ} (h : i < j) : 4 * 4 ^ i ≤ 4 ^ j := by
  calc 4 * 4 ^ i = 4 ^ (i + 1) := by ring
    _ ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) h

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H1 := by
  intro k hk
  choose S hS1 hS2 hS3 using fun j => r_attained k (4 ^ j)
  have hrg : ∀ j s, s ∈ S j → 4 * 4 ^ j < 4 * 4 ^ j + s ∧ 4 * 4 ^ j + s ≤ 5 * 4 ^ j := fun j s hs => by
    have := Finset.mem_Icc.mp (hS1 j hs); omega
  have htrip : ∀ {i0 i1 i2 s0 s1 s2 d : ℕ}, 0 < d → s0 ∈ S i0 → s1 ∈ S i1 → s2 ∈ S i2 →
      4 * 4 ^ i0 + s0 + d = 4 * 4 ^ i1 + s1 → 4 * 4 ^ i1 + s1 + d = 4 * 4 ^ i2 + s2 →
      i0 = i1 ∧ i1 = i2 := by
    intro i0 i1 i2 s0 s1 s2 d hd h0 h1 h2 e1 e2
    have r0 := hrg i0 s0 h0; have r1 := hrg i1 s1 h1; have r2 := hrg i2 s2 h2
    have h12 : i1 = i2 := by
      rcases Nat.lt_trichotomy i1 i2 with h | h | h
      · have := pow4_le h; omega
      · exact h
      · have := pow4_le h; omega
    subst h12
    have h01 : i0 = i1 := by
      rcases Nat.lt_trichotomy i0 i1 with h | h | h
      · have := pow4_le h; omega
      · exact h
      · have := pow4_le h; omega
    exact ⟨h01, rfl⟩
  refine ⟨{x | ∃ j, ∃ s ∈ S j, x = 4 * 4 ^ j + s}, ?_, ?_⟩
  · rintro ⟨a, d, hd, h⟩
    obtain ⟨j0, s0, hs0, ha0⟩ := h 0 (by omega)
    simp only [zero_mul, add_zero] at ha0
    have hall : ∀ i, i < k → ∃ s ∈ S j0, a + i * d = 4 * 4 ^ j0 + s := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases i with _ | _ | m
        · exact ⟨s0, hs0, by simpa using ha0⟩
        · obtain ⟨j1, s1, hs1, ha1⟩ := h 1 (by omega)
          obtain ⟨j2, s2, hs2, ha2⟩ := h 2 (by omega)
          have ⟨e1, _⟩ := htrip hd hs0 hs1 hs2 (by omega) (by omega)
          subst e1; exact ⟨s1, hs1, ha1⟩
        · obtain ⟨sm, hsm, ham⟩ := ih m (by omega) (by omega)
          obtain ⟨sm1, hsm1, ham1⟩ := ih (m + 1) (by omega) (by omega)
          obtain ⟨j2, s2, hs2, ha2⟩ := h (m + 2) hi
          have ⟨_, e2⟩ := htrip hd hsm hsm1 hs2 (by linarith) (by linarith)
          subst e2; exact ⟨s2, hs2, ha2⟩
    have hinj : Function.Injective (fun n : ℕ => s0 + n * d) := fun x y hxy =>
      Nat.eq_of_mul_eq_mul_right hd (by simpa using hxy)
    have hset : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), s0 + n • d = x} =
        ((Finset.range k).image (fun n => s0 + n * d) : Set ℕ) := by
      ext x; simp [smul_eq_mul]
    have h1 := hS2 j0 {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), s0 + n • d = x} (by
      rintro x ⟨n, hn, rfl⟩
      obtain ⟨s, hs, e⟩ := hall n (by exact_mod_cast hn)
      have : s0 + n * d = s := by omega
      simpa [smul_eq_mul, this] using hs) ⟨s0, d, by
        show Set.encard _ = _
        rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range], rfl⟩
    have : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain ⟨T, hT1, -, hT3⟩ := r_attained k 0
      have : T = ∅ := by simpa using hT1
      rw [← hT3, this]; simp
    · let j := Nat.log 4 N + 1
      have h1 : N ≤ 4 ^ j := (Nat.lt_pow_succ_log_self (by decide) N).le
      have h2 : 4 ^ j ≤ 4 * N := by have := Nat.pow_log_le_self 4 hN.ne'; rw [pow_succ]; omega
      obtain ⟨T, hT1, hT2, hT3⟩ := r_attained k N
      have h3 : r k N ≤ r k (4 ^ j) := by
        rw [← hT3]; exact le_csSup (r_bdd k (4 ^ j)) ⟨T, hT1.trans (Finset.Icc_subset_Icc_right h1), hT2, rfl⟩
      have h4 := Set.ncard_le_ncard (s := (((S j).image (fun s => 4 * 4 ^ j + s) : Finset ℕ) : Set ℕ))
        (t := {x | ∃ j, ∃ s ∈ S j, x = 4 * 4 ^ j + s} ∩ Set.Icc 1 (20 * N)) (by
          intro x hx
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          have := Finset.mem_Icc.mp (hS1 j hs)
          exact ⟨⟨j, s, hs, rfl⟩, by constructor <;> omega⟩) ((Set.finite_Icc 1 (20 * N)).inter_of_right _)
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun x y h => by simpa using h), hS3 j] at h4
      exact h3.trans h4

import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1
import Mathlib
namespace OMAProof75795H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H1 := by
  intro η hη
  refine ⟨min (η / 2) (η ^ 2 / 8), lt_min (by linarith) (by positivity), ⌈64 / η ^ 2⌉₊ + 1, ?_⟩
  intro X _ S A B hN hAS hBS F hF E hE hdense
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hN hdense ⊢
  have hη2 : 0 < η ^ 2 := by positivity
  have hnbig : 64 < η ^ 2 * n := by
    have h1 : ((⌈64 / η ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h1
    have h2 : 64 / η ^ 2 < n := by linarith [Nat.le_ceil (64 / η ^ 2)]
    have h3 : 64 / η ^ 2 * η ^ 2 < n * η ^ 2 := mul_lt_mul_of_pos_right h2 hη2
    have e : 64 / η ^ 2 * η ^ 2 = 64 := by field_simp
    linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : η ^ 2 * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη2.le h
    linarith
  have hAn : (A.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_card hAS
  have hBn : (B.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_card hBS
  obtain ⟨deg, hdeg⟩ : ∃ deg : X → ℕ, ∀ z, deg z = (A.filter (fun y => (y, z) ∈ E)).card :=
    ⟨_, fun _ => rfl⟩
  -- total degree
  have hsumE : ∑ z ∈ B, deg z = E.card := by
    simp only [hdeg, Finset.card_filter]
    rw [← Finset.sum_product_right (s := A) (t := B) (f := fun p => if p ∈ E then 1 else 0),
      ← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Finset X, B1 = B.filter (fun z => η * n / 2 ≤ (deg z : ℝ)) := ⟨_, rfl⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun z => η * n / 2 ≤ (deg z : ℝ)) deg
  rw [← hB1, hsumE] at hsplit
  have hlowdeg : ((∑ z ∈ B.filter (fun z => ¬ η * n / 2 ≤ (deg z : ℝ)), deg z : ℕ) : ℝ) ≤
      n * (η * n / 2) := by
    push_cast
    calc ∑ z ∈ B.filter (fun z => ¬ η * n / 2 ≤ (deg z : ℝ)), (deg z : ℝ)
        ≤ ∑ _z ∈ B.filter (fun z => ¬ η * n / 2 ≤ (deg z : ℝ)), η * n / 2 := by
          apply Finset.sum_le_sum
          intro z hz
          exact (not_le.mp (Finset.mem_filter.mp hz).2).le
      _ = (B.filter (fun z => ¬ η * n / 2 ≤ (deg z : ℝ))).card * (η * n / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (η * n / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hBn
  have hD : η * (n : ℝ) ^ 2 / 2 ≤ ((∑ z ∈ B1, deg z : ℕ) : ℝ) := by
    have h1 : (E.card : ℝ) = ((∑ z ∈ B1, deg z : ℕ) : ℝ) +
        ((∑ z ∈ B.filter (fun z => ¬ η * n / 2 ≤ (deg z : ℝ)), deg z : ℕ) : ℝ) := by
      exact_mod_cast hsplit.symm
    have e : (n : ℝ) * (η * n / 2) = η * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  -- Cauchy-Schwarz
  have hB1n : (B1.card : ℝ) ≤ n :=
    le_trans (by rw [hB1]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hBn
  have hCS : (((∑ z ∈ B1, deg z : ℕ) : ℝ)) ^ 2 ≤ n * ∑ z ∈ B1, ((deg z : ℝ)) ^ 2 := by
    push_cast
    refine le_trans (sq_sum_le_card_mul_sum_sq (s := B1) (f := fun z => (deg z : ℝ))) ?_
    apply mul_le_mul_of_nonneg_right hB1n
    exact Finset.sum_nonneg (fun z _ => sq_nonneg _)
  -- squares count pairs
  obtain ⟨c, hc⟩ : ∃ c : X × X → ℕ, ∀ p, c p = (B1.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card :=
    ⟨_, fun _ => rfl⟩
  have hsq : ∑ z ∈ B1, deg z ^ 2 = ∑ p ∈ A ×ˢ A, c p := by
    have h1 : ∀ z, deg z ^ 2 = ((A ×ˢ A).filter (fun p => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card := by
      intro z
      rw [hdeg, sq, ← Finset.card_product]
      congr 1
      ext p
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    simp only [h1, hc, Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨G, hG⟩ : ∃ G : Finset (X × X), G = (A ×ˢ A).filter (fun p => p.2 ∉ F p.1) := ⟨_, rfl⟩
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p => p.2 ∉ F p.1) c
  rw [← hG] at hsplit2
  have hcB : ∀ p, (c p : ℝ) ≤ n := fun p => by
    rw [hc]; exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hB1n
  have hbadcard : (((A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1)).card : ℝ) ≤ 4 * n := by
    have hsub : (A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1) ⊆ A.biUnion (fun a => (F a).image (fun b => (a, b))) := by
      intro p hp
      obtain ⟨hpA, hpF⟩ := Finset.mem_filter.mp hp
      push Not at hpF
      rw [Finset.mem_biUnion]
      exact ⟨p.1, (Finset.mem_product.mp hpA).1, Finset.mem_image.mpr ⟨p.2, hpF, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ a ∈ A, ((F a).image (fun b => (a, b))).card ≤ ∑ _a ∈ A, 4 :=
      Finset.sum_le_sum (fun a ha => Finset.card_image_le.trans (hF a ha))
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : ((A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1)).card ≤ A.card * 4 := h1.trans h2
    have h4 : (((A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1)).card : ℝ) ≤ A.card * 4 := by exact_mod_cast h3
    linarith
  have hbad : ((∑ p ∈ (A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1), c p : ℕ) : ℝ) ≤ 4 * n * n := by
    push_cast
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1), (c p : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1), (n : ℝ) := Finset.sum_le_sum (fun p _ => hcB p)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * n * n := mul_le_mul_of_nonneg_right hbadcard hn0.le
  have hGcard : (G.card : ℝ) ≤ n * n := by
    have h1 : G.card ≤ (A ×ˢ A).card := by rw [hG]; exact Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1
    have h2 : (G.card : ℝ) ≤ A.card * A.card := by exact_mod_cast h1
    nlinarith
  have hex : ∃ p ∈ G, η ^ 2 / 8 * n ≤ (c p : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hGs : ((∑ p ∈ G, c p : ℕ) : ℝ) ≤ n * n * (η ^ 2 / 8 * n) := by
      push_cast
      calc ∑ p ∈ G, (c p : ℝ) ≤ ∑ _p ∈ G, η ^ 2 / 8 * n := Finset.sum_le_sum (fun p hp => (hcon p hp).le)
        _ = G.card * (η ^ 2 / 8 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * n * (η ^ 2 / 8 * n) := mul_le_mul_of_nonneg_right hGcard (by positivity)
    have hQ2 : ∑ z ∈ B1, ((deg z : ℝ)) ^ 2 ≤ n * n * (η ^ 2 / 8 * n) + 4 * n * n := by
      have e1 : ∑ z ∈ B1, ((deg z : ℝ)) ^ 2 = ((∑ z ∈ B1, deg z ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      have e2 : ((∑ z ∈ B1, deg z ^ 2 : ℕ) : ℝ) = ((∑ p ∈ G, c p : ℕ) : ℝ) +
          ((∑ p ∈ (A ×ˢ A).filter (fun p => ¬ p.2 ∉ F p.1), c p : ℕ) : ℝ) := by
        rw [hsq]; exact_mod_cast hsplit2.symm
      linarith
    have hD2 : (η * (n : ℝ) ^ 2 / 2) ^ 2 ≤ (((∑ z ∈ B1, deg z : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD 2
    have h5 : (η * (n : ℝ) ^ 2 / 2) ^ 2 ≤ n * (n * n * (η ^ 2 / 8 * n) + 4 * n * n) :=
      hD2.trans (hCS.trans (mul_le_mul_of_nonneg_left hQ2 hn0.le))
    have h6 : (n : ℝ) ^ 3 * (η ^ 2 * n - 32) ≤ (n : ℝ) ^ 3 * 0 := by
      have e1 : (η * (n : ℝ) ^ 2 / 2) ^ 2 = η ^ 2 * (n : ℝ) ^ 4 / 4 := by ring
      have e2 : (n : ℝ) * (n * n * (η ^ 2 / 8 * n) + 4 * n * n) = η ^ 2 * (n : ℝ) ^ 4 / 8 + 4 * (n : ℝ) ^ 3 := by ring
      have e3 : (n : ℝ) ^ 3 * (η ^ 2 * n - 32) = 8 * (η ^ 2 * (n : ℝ) ^ 4 / 8) - 32 * (n : ℝ) ^ 3 := by ring
      rw [e1, e2] at h5
      rw [e3, mul_zero]
      linarith
    have h7 := le_of_mul_le_mul_left h6 (pow_pos hn0 3)
    linarith
  obtain ⟨p, hpG, hpc⟩ := hex
  obtain ⟨hpAA, hpF⟩ := Finset.mem_filter.mp (hG ▸ hpG)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpAA
  refine ⟨p.1, ha, p.2, hb, hpF, B1.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E),
    fun z hz => (by rw [hB1] at hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1), ?_, ?_⟩
  · rw [← hc]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le) hpc
  · intro z hz
    obtain ⟨hzB1, hz1, hz2⟩ := Finset.mem_filter.mp hz
    refine ⟨hz1, hz2, ?_⟩
    have hzd := (Finset.mem_filter.mp (hB1 ▸ hzB1)).2
    rw [hdeg] at hzd
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le) (by linarith)

end OMAProof75795H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H1 := OMAProof75795H1.main

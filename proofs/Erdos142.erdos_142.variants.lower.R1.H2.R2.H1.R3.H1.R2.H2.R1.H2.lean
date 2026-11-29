import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1

namespace OMA.S142emb

theorem card_le_maxCard (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro n ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hfree, rfl⟩

theorem diff_ne_zero (k : ℕ) (hk : 2 ≤ k) (t : Set ℕ) (a d : ℕ)
    (hc : ENat.card t = (k : ℕ∞))
    (heq : t = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}) : d ≠ 0 := by
  rintro rfl
  have hsub : t ⊆ {a} := by
    intro y hy
    rw [heq] at hy
    obtain ⟨n, _, rfl⟩ := hy
    simp
  have h1 : t.encard ≤ 1 := by
    have h0 := Set.encard_le_encard hsub
    rwa [Set.encard_singleton] at h0
  have h2 : (k : ℕ∞) ≤ 1 := by
    rw [← hc]
    exact h1
  have h3 : k ≤ 1 := by exact_mod_cast h2
  omega

end OMA.S142emb

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1.H2 := by
  intro k p hk hp E hE
  haveI : NeZero p := ⟨by omega⟩
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    apply ZMod.val_injective p
    simpa using hxy
  rw [← hcard]
  apply OMA.S142emb.card_le_maxCard
  · intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨x, _, rfl⟩ := hn
    rw [Finset.mem_Icc]
    have hlt := ZMod.val_lt x
    omega
  · intro t ht hAP
    exfalso
    apply hE
    obtain ⟨a, d, hc, heq⟩ := hAP
    have hmem : ∀ i : ℕ, i < k → ∃ x ∈ E, x.val + 1 = a + i * d := by
      intro i hi
      have h1 : a + i • d ∈ t := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, rfl⟩
      have h2 := ht h1
      rw [Finset.mem_coe, Finset.mem_image] at h2
      simpa [smul_eq_mul] using h2
    have hd0 : d ≠ 0 := OMA.S142emb.diff_ne_zero k hk t a d hc heq
    obtain ⟨x0, _, hx0⟩ := hmem 0 (by omega)
    obtain ⟨x1, _, hx1⟩ := hmem 1 (by omega)
    have hlt1 := ZMod.val_lt x1
    have ha : 1 ≤ a := by omega
    have hdp : d < p := by omega
    have hd' : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd', ?_⟩
    intro i hi
    obtain ⟨x, hx, hxv⟩ := hmem i hi
    have hx' : x.val = (a - 1) + i * d := by omega
    have hxe : x = ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      rw [← ZMod.natCast_zmod_val x, hx', Nat.cast_add, Nat.cast_mul]
    rw [← hxe]
    exact hx

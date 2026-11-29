import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2

/-!
# Shorter proof of `Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H1`
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2.H1 := by
  intro k N p hk hp S hS hfree
  have : NeZero p := ⟨by omega⟩
  have hlt : ∀ x ∈ S, x < p := fun x hx => by have := (Finset.mem_Icc.mp (hS hx)).2; omega
  refine ⟨S.image (Nat.cast : ℕ → ZMod p), Finset.card_image_of_injOn fun x hx y hy hxy => ?_, ?_⟩
  · have h1 := ZMod.val_cast_of_lt (hlt x hx)
    have h2 := ZMod.val_cast_of_lt (hlt y hy)
    rw [← h1, ← h2, hxy]
  · rintro ⟨a, d, hd, hmem⟩
    choose! x hxS hxe using fun i hi => Finset.mem_image.mp (hmem i hi)
    have hbd : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
    set δ : ℤ := (x 1 : ℤ) - x 0
    have hform : ∀ i, i < k → (x i : ℤ) = x 0 + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hz : (((x (i + 1) : ℤ) - x i - δ : ℤ) : ZMod p) = 0 := by
          push_cast [δ]
          rw [hxe (i + 1) hi, hxe i (by omega), hxe 1 (by omega), hxe 0 (by omega)]
          push_cast; ring
        have b1 := hbd (i + 1) hi; have b2 := hbd i (by omega)
        have b3 := hbd 1 (by omega); have b4 := hbd 0 (by omega)
        have hstep := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
          (abs_lt.mpr ⟨by omega, by omega⟩)
        have := ih (by omega)
        push_cast; linarith
    have hδ0 : δ ≠ 0 := fun h0 => hd <| by
      have h10 : x 1 = x 0 := by omega
      have e1 := hxe 1 (by omega); have e0 := hxe 0 (by omega)
      rw [h10, e0] at e1; simpa using e1
    apply hfree
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos
    · refine ⟨x (k - 1), (-δ).toNat, by omega, fun i hi => ?_⟩
      have h1 := hform (k - 1 - i) (by omega); have h2 := hform (k - 1) (by omega)
      have heq : x (k - 1) + i * (-δ).toNat = x (k - 1 - i) := by
        have ht : ((-δ).toNat : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
        have hki : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
        exact_mod_cast (by push_cast; rw [ht, h1, h2, hki]; ring : ((x (k - 1) + i * (-δ).toNat : ℕ) : ℤ) = x (k - 1 - i))
      rw [heq]; exact hxS _ (by omega)
    · refine ⟨x 0, δ.toNat, by omega, fun i hi => ?_⟩
      have h1 := hform i hi
      have heq : x 0 + i * δ.toNat = x i := by
        have ht : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (by push_cast; rw [ht, h1] : ((x 0 + i * δ.toNat : ℕ) : ℤ) = x i)
      rw [heq]; exact hxS i hi

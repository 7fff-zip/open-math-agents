import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1

/-!
# Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H1

Reduce a `k`-AP-free set `S ⊆ [1, N]` modulo a prime `p > 2 N`. The map is injective because
`p > N`. Suppose the image contains a progression `a + i d` with `d ≠ 0`, and let `x i ∈ S` be
the term with residue `a + i d`. Each gap `x (i+1) - x i` is congruent to `x 1 - x 0` modulo `p`.
The two gaps differ by less than `2 N < p` in absolute value, so they are equal integers `δ`, and
`δ ≠ 0` because `d ≠ 0`. Hence `x i = x 0 + i δ`. Reading the progression forwards (`δ > 0`) or
backwards (`δ < 0`) gives a `k`-term progression in `S`, which is a contradiction.
-/

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1
-- Credit: @SulkBash

namespace Erdos142RevLift

theorem rev_lift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hlt : ∀ x ∈ S, x < p := fun x hx => by
    have := (Finset.mem_Icc.mp (hS hx)).2; omega
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have h1 := ZMod.val_cast_of_lt (hlt x hx)
    have h2 := ZMod.val_cast_of_lt (hlt y hy)
    simp only at hxy
    rw [← h1, ← h2, hxy]
  · rintro ⟨a, d, hd, hmem⟩
    have hx : ∀ i, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
      intro i hi
      obtain ⟨x, hxS, hxe⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, hxS, hxe⟩
    choose! x hxS hxe using hx
    have hbd : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
    set δ : ℤ := (x 1 : ℤ) - x 0 with hδ
    have hstep : ∀ i, i + 1 < k → (x (i+1) : ℤ) - x i = δ := by
      intro i hi
      have hz : (((x (i+1) : ℤ) - x i - δ : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hδ]; push_cast
        rw [hxe (i+1) hi, hxe i (by omega), hxe 1 (by omega), hxe 0 (by omega)]
        push_cast; ring
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have b1 := hbd (i+1) hi; have b2 := hbd i (by omega)
      have b3 := hbd 1 (by omega); have b4 := hbd 0 (by omega)
      have habs : |((x (i+1) : ℤ) - x i - δ)| < (p : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hdvd habs
      linarith
    have hform : ∀ i, i < k → (x i : ℤ) = x 0 + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hstep i hi
        have := ih (by omega)
        push_cast; linarith
    have hδ0 : δ ≠ 0 := by
      intro h0
      apply hd
      have h10 : x 1 = x 0 := by omega
      have e1 := hxe 1 (by omega)
      have e0 := hxe 0 (by omega)
      rw [h10, e0] at e1
      simpa using e1
    apply hfree
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos
    · refine ⟨x (k-1), (-δ).toNat, by omega, ?_⟩
      intro i hi
      have hidx : k - 1 - i < k := by omega
      have h1 := hform (k-1-i) hidx
      have h2 := hform (k-1) (by omega)
      have : x (k-1) + i * (-δ).toNat = x (k-1-i) := by
        have ht : ((-δ).toNat : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
        have : ((x (k-1) + i * (-δ).toNat : ℕ) : ℤ) = (x (k-1-i) : ℤ) := by
          push_cast; rw [ht, h1, h2]
          have : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
          rw [this]; ring
        exact_mod_cast this
      rw [this]; exact hxS _ hidx
    · refine ⟨x 0, δ.toNat, by omega, ?_⟩
      intro i hi
      have h1 := hform i hi
      have : x 0 + i * δ.toNat = x i := by
        have ht : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg (by omega)
        have : ((x 0 + i * δ.toNat : ℕ) : ℤ) = (x i : ℤ) := by
          push_cast; rw [ht, h1]
        exact_mod_cast this
      rw [this]; exact hxS i hi

end Erdos142RevLift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1.H1 :=
  fun k N p hk hp S hS hfree => Erdos142RevLift.rev_lift k N p hk hp S hS hfree

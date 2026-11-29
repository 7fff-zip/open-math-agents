import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R2_H3_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R2.H1.R2.H3.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R2.H1.R2.H3.R1
-- Credit: @C3lly91

namespace OMA.GrokModLift

/-- Two naturals below `p` that agree in `ZMod p` are equal. -/
lemma nat_eq_of_cast_eq {p u v : ℕ} (hu : u < p) (hv : v < p)
    (h : (u : ZMod p) = (v : ZMod p)) : u = v := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h

/-- Lift a residue progression to an integer progression. -/
theorem lift (k N p : ℕ) (hk : 3 ≤ k) (hpN : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (a d : ZMod p) (hd : d ≠ 0)
    (hmem : ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p))) :
    ∃ a' d' : ℕ, 0 < d' ∧ ∀ i < k, a' + i * d' ∈ S := by
  have hex : ∀ i : ℕ, i < k → ∃ x, x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hmem i hi)
    exact ⟨x, hx, hxe⟩
  choose! x hxS hxe using hex
  have hle : ∀ i, i < k → x i ≤ N := fun i hi => (Finset.mem_Icc.1 (hS (hxS i hi))).2
  -- consecutive triples are integer progressions
  have htri : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    apply nat_eq_of_cast_eq (p := p)
    · have := hle i (by omega); have := hle (i + 2) hi; omega
    · have := hle (i + 1) (by omega); omega
    · push_cast
      rw [hxe i (by omega), hxe (i + 2) hi, hxe (i + 1) (by omega)]
      push_cast
      ring
  set e : ℤ := (x 1 : ℤ) - x 0 with he
  have hform : ∀ i, i + 1 < k → ((x i : ℤ) = x 0 + i * e ∧ (x (i + 1) : ℤ) = x 0 + (i + 1) * e) := by
    intro i
    induction i with
    | zero => intro _; constructor <;> simp [he]
    | succ n ih =>
      intro hn
      obtain ⟨_, h2⟩ := ih (by omega)
      refine ⟨by push_cast; exact h2, ?_⟩
      have h3 := htri n (by omega)
      have h3' : (x n : ℤ) + x (n + 2) = 2 * x (n + 1) := by exact_mod_cast h3
      have h1 := (ih (by omega)).1
      push_cast
      have : (x (n + 1 + 1) : ℤ) = x (n + 2) := rfl
      rw [this]
      linear_combination h3' - h1 + 2 * h2
  have hx : ∀ i, i < k → (x i : ℤ) = x 0 + i * e := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · exact (hform i h).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [(hform j (by omega)).2, Nat.cast_succ]
  have hne : e ≠ 0 := by
    intro h0
    have h01 : x 1 = x 0 := by omega
    have e1 := hxe 1 (by omega)
    have e0 := hxe 0 (by omega)
    rw [h01, e0] at e1
    simp at e1
    exact hd e1
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨x (k - 1), (-e).toNat, by omega, ?_⟩
    intro i hi
    have hj : x (k - 1 - i) = x (k - 1) + i * (-e).toNat := by
      have h1 := hx (k - 1 - i) (by omega)
      have h2 := hx (k - 1) (by omega)
      have ht : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
      have : ((x (k - 1 - i) : ℕ) : ℤ) = ((x (k - 1) + i * (-e).toNat : ℕ) : ℤ) := by
        push_cast
        rw [ht, h1, h2]
        have : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
        rw [this]; ring
      exact_mod_cast this
    rw [← hj]
    exact hxS _ (by omega)
  · refine ⟨x 0, e.toNat, by omega, ?_⟩
    intro i hi
    have hj : x i = x 0 + i * e.toNat := by
      have h1 := hx i hi
      have ht : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
      have : ((x i : ℕ) : ℤ) = ((x 0 + i * e.toNat : ℕ) : ℤ) := by
        push_cast
        rw [ht, h1]
      exact_mod_cast this
    rw [← hj]
    exact hxS i hi

end OMA.GrokModLift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2_H1_R2_H3_R1.H2 := by
  intro k N p hk _hp hpN S hS hfree
  rintro ⟨a, d, hd, hmem⟩
  exact hfree (OMA.GrokModLift.lift k N p hk hpN S hS a d hd hmem)

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5

/-! Count each uniform layer inside a cover by containers with few progressions,
then absorb the multiplicity of the cover by enlarging the binomial coefficient. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1

open scoped Classical

/-- Cover the independent sets of the progression hypergraph by few containers.
At this stopping point the allowed fraction of progressions is of order
one over the square root of the side length. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ B : ℕ, ∀ n : ℕ, 2 ≤ n →
    let N := (2*n)^k
    let m := (2*n)^(k-1)
    let edges (D : Finset ℕ) := ((D ×ˢ D).filter fun p =>
      p.1 < p.2 ∧ ∀ i < k, p.1 + i * (p.2 - p.1) ∈ D).card
    ∃ F : Finset (Finset ℕ), F.card < B^m ∧
      (∀ D ∈ F, D ⊆ Finset.Icc 1 N ∧ edges D ≤ N * m * (2*n).sqrt) ∧
      ∀ S ⊆ Finset.Icc 1 N, (S : Set ℕ).IsAPOfLengthFree k → ∃ D ∈ F, S ⊆ D

/-- Quantitative supersaturation at the container stopping point.
The first two terms uniquely specify an increasing progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ n : ℕ, 2 ≤ n →
      let N := (2*n)^k
      let m := (2*n)^(k-1)
      let edges (D : Finset ℕ) := ((D ×ˢ D).filter fun p =>
        p.1 < p.2 ∧ ∀ i < k, p.1 + i * (p.2 - p.1) ∈ D).card
      ∃ a : ℕ, (a : ℝ) ≤ C * n * Real.exp (-c * Real.log (n : ℝ) ^ ε) ∧
        ∀ D ⊆ Finset.Icc 1 N, edges D ≤ N * m * (2*n).sqrt → D.card ≤ a^k

private lemma absorb_count (B v m : ℕ) (hm : m ≤ v) :
    B^m * v.choose m ≤ ((B+1)*v).choose m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  calc
    m.factorial * (B^m * v.choose m) = B^m * v.descFactorial m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ac_rfl
    _ ≤ B^m * v^m := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow v m)
    _ = (B*v)^m := (mul_pow ..).symm
    _ ≤ (((B+1)*v+1-m)^m) := Nat.pow_le_pow_left (by rw [Nat.add_mul]; omega) _
    _ ≤ ((B+1)*v).descFactorial m := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5.H2 := by
  intro containers sparse k hk
  obtain ⟨B, cover⟩ := containers k hk
  obtain ⟨C, c, ε, hC, hc, hε, bound⟩ := sparse k hk
  refine ⟨((B : ℝ)+1)*C, c, ε, by positivity, hc, hε, ?_⟩
  intro n hn
  let N := (2*n)^k
  let m := (2*n)^(k-1)
  obtain ⟨F, hF, hedges, hcover⟩ := cover n hn
  obtain ⟨a, ha, hsize⟩ := bound n hn
  refine ⟨(B+1)*a, ?_, ?_⟩
  · push_cast
    calc
      _ ≤ ((B : ℝ)+1) * (C*n*Real.exp (-c * Real.log (n : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  let I := Finset.Icc 1 N
  let free := (I.powersetCard m).filter fun S => (S : Set ℕ).IsAPOfLengthFree k
  change free.card < (((B+1)*a+1)^k).choose m
  let covered := F.biUnion (fun D => D.powersetCard m)
  have hsub : free ⊆ covered.image (fun S : Finset ℕ => (S : Set ℕ)) := by
    intro U hU
    obtain ⟨hUm, hfree⟩ := Finset.mem_filter.mp hU
    simp only [bind, pure, Finset.mem_sup, Finset.mem_singleton] at hUm
    obtain ⟨S, hS, rfl⟩ := hUm
    obtain ⟨hSI, hcard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨D, hD, hSD⟩ := hcover S hSI hfree
    exact Finset.mem_image.mpr ⟨S, Finset.mem_biUnion.mpr
      ⟨D, hD, Finset.mem_powersetCard.mpr ⟨hSD, hcard⟩⟩, rfl⟩
  have hcount : free.card ≤ F.card * (a^k).choose m := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    apply Finset.card_biUnion_le_card_mul
    intro D hD
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose m (hsize D (hedges D hD).1 (hedges D hD).2)
  have hmN : m ≤ N := Nat.pow_le_pow_right (by omega : 0 < 2*n) (Nat.sub_le k 1)
  have hsqrt : 0 < (2*n).sqrt := Nat.sqrt_pos.mpr (by omega)
  let J := Finset.Icc 1 m
  have hJ : J.card = m := by simp [J, Nat.card_Icc]
  have hm : m ≤ a^k := by
    rw [← hJ]
    apply hsize J (Finset.Icc_subset_Icc_right hmN)
    calc
      _ ≤ (J ×ˢ J).card := Finset.card_filter_le _ _
      _ = m*m := by rw [Finset.card_product, hJ]
      _ ≤ N*m := Nat.mul_le_mul_right _ hmN
      _ ≤ _ := Nat.le_mul_of_pos_right _ hsqrt
  have hp : (B+1)*a^k ≤ (((B+1)*a+1)^k) := calc
    _ ≤ (B+1)^k * a^k := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : k ≠ 0) _)
    _ = ((B+1)*a)^k := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  exact hcount.trans_lt ((Nat.mul_lt_mul_of_pos_right hF (Nat.choose_pos hm)).trans_le
    ((absorb_count B (a^k) m hm).trans (Nat.choose_le_choose m hp)))

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42

/-!
Place an extremizer from each scale in a disjoint interval. Its reciprocal mass
bounds the extremal density at that scale from below, up to a factor of five.
The densities therefore form a summable decreasing sequence.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- The reciprocal series of a set avoiding a fixed odd progression length converges. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ A : Set ℕ, A.IsAPOfLengthFree k →
    Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹))

/-- One progression-free set can contain translated extremizers at every power of four. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧
    ∀ j : ℕ, ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (4 ^ j) ∧ B.card = r k (4 ^ j) ∧
      (↑(B.map (addLeftEmbedding (4 * 4 ^ j))) : Set ℕ) ⊆ A

lemma summable_block_density {k : ℕ} {A : Set ℕ}
    (hs : Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹)))
    (hblocks : ∀ j : ℕ, ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (4 ^ j) ∧
      B.card = r k (4 ^ j) ∧ (↑(B.map (addLeftEmbedding (4 * 4 ^ j))) : Set ℕ) ⊆ A) :
    Summable (fun j : ℕ => (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  classical
  choose B hB hc hin using hblocks
  let f := A.indicator (fun x : ℕ => (x : ℝ)⁻¹)
  have hf (x : ℕ) : 0 ≤ f x := Set.indicator_nonneg (fun i _ => by positivity) x
  apply summable_of_sum_range_le (c := 5 * ∑' x, f x) (fun _ => by positivity)
  intro n
  let I := Finset.range n
  let T (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
  have hb (j : ℕ) : (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤ 5 * ∑ x ∈ T j, f x := by
    have h := shiftBlock_reciprocal_lower (hB j)
    rw [hc j, mul_comm (5 : ℝ), ← div_div] at h
    rw [mul_comm (5 : ℝ)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mp
    refine h.trans_eq (Finset.sum_congr rfl fun x hx => ?_)
    exact (Set.indicator_of_mem (hin j hx) (fun n : ℕ => (n : ℝ)⁻¹)).symm
  calc
    _ ≤ ∑ j ∈ I, 5 * ∑ x ∈ T j, f x := Finset.sum_le_sum fun j _ => hb j
    _ = 5 * ∑ x ∈ I.biUnion T, f x := by
      rw [Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun x _ => hf x) (by norm_num)

lemma weighted_decay {u : ℕ → ℝ} (hu : Antitone u) (hs : Summable u)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j : ℕ in atTop, (j : ℝ) * u j ≤ δ := by
  obtain ⟨s, htail⟩ := summable_iff_vanishing_norm.mp hs (δ / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * (s.sup id + 1))] with j hj
  let m := j / 2
  let I := Finset.Ico m j
  have hd : Disjoint I s := by
    apply Finset.disjoint_left.mpr
    intro x hx hxs
    have hxlo : j / 2 ≤ x := (Finset.mem_Ico.mp hx).1
    have hxhi : x ≤ s.sup id := Finset.le_sup (f := id) hxs
    omega
  have hbound := (Real.le_norm_self _).trans (htail I hd).le
  have hsum : (I.card : ℝ) * u j ≤ ∑ x ∈ I, u x := by
    simpa using (Finset.sum_le_sum (s := I) (f := fun _ => u j) (g := u)
      fun x hx => hu (Finset.mem_Ico.mp hx).2.le)
  have hjcard : j ≤ 2 * I.card := by
    simp only [I, Nat.card_Ico, m]
    omega
  by_cases hp : 0 ≤ u j
  · have hc : (j : ℝ) ≤ 2 * (I.card : ℝ) := by exact_mod_cast hjcard
    linarith [mul_le_mul_of_nonneg_right hc hp, hsum.trans hbound]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hp)).trans hδ.le

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42.H1 := by
  intro hrec hpack k hk hodd
  obtain ⟨A, hfree, hblocks⟩ := hpack k hk hodd
  have hs := summable_block_density (hrec k hk hodd A hfree) hblocks
  exact littleO_of_blockDensity (by omega) (weighted_decay (blockDensity_antitone (by omega)) hs)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2

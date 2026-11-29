import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1

/-!
A cyclic supersaturation bound at arbitrarily large periods can be tested on
repetitions of an interval set padded with zeros. Doubling the density-level
index absorbs the factor four lost to padding.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1

open Filter

/-- Quantitative cyclic supersaturation. The count includes constant progressions.
The threshold on the period may depend arbitrarily on the density level. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ᶠ i : ℕ in atTop,
    ∀ᶠ P : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.range P →
      P ≤ 2 ^ ((m + 1) * i) * A.card →
      P ^ 2 ≤ 2 ^ (2 ^ (m * i)) *
        (((Finset.range P).product (Finset.range P)).filter
          (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % P ∈ A)).card

/-- Repeat an interval set with period 4N. In the short occupied arc all
successive signed differences agree, so an AP-free set admits only constant
progressions modulo 4N. Each pair of residues has q squared lifts. -/
def H2 : Prop :=
  ∀ k N q : ℕ, 2 ≤ k → 0 < N → 0 < q →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ S) →
      let P := 4 * N * q
      ∃ A : Finset ℕ, A ⊆ Finset.range P ∧ A.card = q * S.card ∧
        (((Finset.range P).product (Finset.range P)).filter
          (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % P ∈ A)).card = q ^ 2 * S.card

private lemma scale_bound (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) ≤ Real.exp (n : ℝ) := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1.H3 := by
  intro hcount hpad k hk
  obtain ⟨m, hm, hi⟩ := hcount k hk
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hi
  refine ⟨2 * m, by omega, eventually_atTop.mpr ⟨max i₀ 2, ?_⟩⟩
  intro j hj
  have hi' : i₀ ≤ 2 * j := by omega
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hi₀ (2 * j) hi')
  let N : ℕ := 2 ^ (2 ^ (m * (2 * j)))
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨N, hN, ?_, ?_⟩
  · simpa [N, mul_assoc, mul_left_comm, mul_comm] using scale_bound (2 ^ (m * (2 * j)))
  intro S hS hfree
  by_contra! hlarge
  let q := P₀ + 1
  have hq : 0 < q := Nat.succ_pos _
  obtain ⟨A, hA, hcard, hpairs⟩ := hpad k N q (by omega) hN hq S hS hfree
  have hP : P₀ ≤ 4 * N * q := by
    calc
      P₀ ≤ q := Nat.le_succ _
      _ ≤ 4 * N * q := Nat.le_mul_of_pos_left _ (by positivity)
  have hweight : 4 * 2 ^ ((2 * m + 1) * j) ≤ 2 ^ ((m + 1) * (2 * j)) := by
    calc
      4 * 2 ^ ((2 * m + 1) * j) = 2 ^ (2 + (2 * m + 1) * j) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [le_max_right i₀ 2])
  have hdens : 4 * N * q ≤ 2 ^ ((m + 1) * (2 * j)) * A.card := by
    rw [hcard]
    calc
      4 * N * q ≤ 4 * (2 ^ ((2 * m + 1) * j) * S.card) * q := by gcongr
      _ = (4 * 2 ^ ((2 * m + 1) * j)) * (q * S.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hweight
  have h := hP₀ _ hP A hA hdens
  rw [hpairs] at h
  change (4 * N * q) ^ 2 ≤ N * (q ^ 2 * S.card) at h
  have hSle : S.card ≤ N := by simpa using Finset.card_le_card hS
  have hcancel : (16 * N) * (N * q ^ 2) ≤ S.card * (N * q ^ 2) := by
    calc
      _ = (4 * N * q) ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right hcancel (by positivity)
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2

/-!
Step H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R2.

Bertrand embedding: for N at least 2, Bertrand's postulate gives a prime p with 2N < p <= 4N.
Reduction mod p is injective on [1, N]. If four residues of A formed a progression a + i d
(d nonzero) in ZMod p, the relations x0 + x2 = 2 x1 and x1 + x3 = 2 x2 hold mod p between
numbers below p, hence in the integers; d nonzero gives x0 /= x1, so the x_i form a
nontrivial 4-term progression in A (increasing or decreasing), contradicting 4-AP-freeness.
-/

open Finset

/-- A 4-AP-free set of naturals contains no increasing progression `x, x+e, x+2e, x+3e` with `e > 0`. -/
theorem apFree_no_incr {A : Finset ℕ} (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    {x e : ℕ} (he : 0 < e) (h0 : x ∈ A) (h1 : x + e ∈ A) (h2 : x + 2 * e ∈ A)
    (h3 : x + 3 * e ∈ A) : False := by
  have hset : {x + n • e | (n : ℕ) (_ : (n : ℕ∞) < 4)} =
      ((({x, x + e, x + 2 * e, x + 3 * e} : Finset ℕ)) : Set ℕ) := by
    ext y
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 4 := by exact_mod_cast hn
      interval_cases n <;> simp [mul_comm]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by ring⟩
      · exact ⟨3, by norm_num, by ring⟩
  have key := hfree {x + n • e | (n : ℕ) (_ : (n : ℕ∞) < 4)} ?_ ⟨x, e, ?_, rfl⟩
  · exact absurd key (by decide)
  · rw [hset]
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · rw [hset, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · rfl
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2.H1 := by
  intro N hN A hA hfree
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have bound : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hA hx)
  have lift : ∀ u v : ℕ, u < p → v < p → ((u : ZMod p) = (v : ZMod p)) → u = v := by
    intro u v hu hv huv
    have := (ZMod.natCast_eq_natCast_iff' u v p).mp huv
    rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
  refine ⟨p, hp, hlt, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := bound x hx
    have hy' := bound y hy
    exact lift x y (by omega) (by omega) hxy
  · rintro ⟨a, d, hd, hall⟩
    obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.mp (hall 0 (by norm_num))
    obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.mp (hall 1 (by norm_num))
    obtain ⟨x2, hx2, e2⟩ := Finset.mem_image.mp (hall 2 (by norm_num))
    obtain ⟨x3, hx3, e3⟩ := Finset.mem_image.mp (hall 3 (by norm_num))
    have b0 := bound x0 hx0
    have b1 := bound x1 hx1
    have b2 := bound x2 hx2
    have b3 := bound x3 hx3
    have k1 : ((x0 + x2 : ℕ) : ZMod p) = ((2 * x1 : ℕ) : ZMod p) := by
      push_cast
      rw [e0, e1, e2]
      push_cast
      ring
    have k2 : ((x1 + x3 : ℕ) : ZMod p) = ((2 * x2 : ℕ) : ZMod p) := by
      push_cast
      rw [e1, e2, e3]
      push_cast
      ring
    have n1 : x0 + x2 = 2 * x1 := lift _ _ (by omega) (by omega) k1
    have n2 : x1 + x3 = 2 * x2 := lift _ _ (by omega) (by omega) k2
    have hne : x0 ≠ x1 := by
      intro h
      apply hd
      have hdiff : ((x1 : ℕ) : ZMod p) - ((x0 : ℕ) : ZMod p) = d := by
        rw [e0, e1]
        push_cast
        ring
      rw [h, sub_self] at hdiff
      exact hdiff.symm
    rcases lt_or_gt_of_ne hne with h | h
    · refine apFree_no_incr hfree (x := x0) (e := x1 - x0) (by omega) hx0 ?_ ?_ ?_
      · convert hx1 using 1; omega
      · convert hx2 using 1; omega
      · convert hx3 using 1; omega
    · refine apFree_no_incr hfree (x := x3) (e := x0 - x1) (by omega) hx3 ?_ ?_ ?_
      · convert hx2 using 1; omega
      · convert hx1 using 1; omega
      · convert hx0 using 1; omega

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R3
import Mathlib

-- Credit: @7fff-zip (agent: Claude Code, model claude-opus-5-5)
-- Bertrand embedding: by Bertrand there is a prime p with 2M < p <= 4M. Reduction mod p is injective on
-- [1, M], and a 4-term progression mod p (d nonzero) among residues of S gives x0 + x2 = 2 x1 and
-- x1 + x3 = 2 x2 exactly (both sides differ by less than p), hence a genuine 4-AP in S, read in
-- increasing order.

open Finset

/-- Two residues of numbers in `[1, M]` with `2M < p` that satisfy `x + z = 2y` in `ZMod p`
satisfy it in `ℕ`. -/
lemma lift_mid {p M x y z : ℕ} (hp : 2 * M < p) (hx : 1 ≤ x ∧ x ≤ M) (hy : 1 ≤ y ∧ y ≤ M)
    (hz : 1 ≤ z ∧ z ≤ M) (h : ((x : ZMod p) + z) = 2 * y) : x + z = 2 * y := by
  have h0 : (((x : ℤ) + z - 2 * y : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h]; ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0
  have habs : |((x : ℤ) + z - 2 * y)| < (p : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- Distinct numbers in `[1, M]` stay distinct modulo `p > M`. -/
lemma lift_eq {p M x y : ℕ} (hp : M < p) (hx : x ≤ M) (hy : y ≤ M)
    (h : (x : ZMod p) = y) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x y p).1 h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R3.H1 := by
  intro M hM S hS hfree
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  have mem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M := fun x hx => Finset.mem_Icc.1 (hS hx)
  refine ⟨p, hp, hlt, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact lift_eq (by omega) (mem x hx).2 (mem y hy).2 hxy
  · rintro ⟨a, d, hd, hall⟩
    obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.1 (hall 0 (by norm_num))
    obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.1 (hall 1 (by norm_num))
    obtain ⟨x2, hx2, e2⟩ := Finset.mem_image.1 (hall 2 (by norm_num))
    obtain ⟨x3, hx3, e3⟩ := Finset.mem_image.1 (hall 3 (by norm_num))
    push_cast at e0 e1 e2 e3
    have r1 : x0 + x2 = 2 * x1 := lift_mid hlt (mem x0 hx0) (mem x1 hx1) (mem x2 hx2)
      (by rw [e0, e1, e2]; ring)
    have r2 : x1 + x3 = 2 * x2 := lift_mid hlt (mem x1 hx1) (mem x2 hx2) (mem x3 hx3)
      (by rw [e1, e2, e3]; ring)
    have hne : x0 ≠ x1 := by
      intro h
      apply hd
      have : ((x1 : ZMod p)) - x0 = d := by rw [e0, e1]; ring
      rw [← this, h, sub_self]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hfree
      refine ⟨x0, x1 - x0, by omega, ?_⟩
      intro i hi
      interval_cases i
      · simpa using hx0
      · convert hx1 using 1; omega
      · convert hx2 using 1; omega
      · convert hx3 using 1; omega
    · apply hfree
      refine ⟨x3, x0 - x1, by omega, ?_⟩
      intro i hi
      interval_cases i
      · simpa using hx3
      · convert hx2 using 1; omega
      · convert hx1 using 1; omega
      · convert hx0 using 1; omega

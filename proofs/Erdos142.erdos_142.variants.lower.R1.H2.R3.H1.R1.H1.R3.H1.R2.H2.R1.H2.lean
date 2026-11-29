import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R2.H2.R1
-- Credit: @futurum-dev

/-! Rectification. Lift the terms of a progression a + i d of the image to elements x_i of S and put D = val d,
0 < D < p. Then x_(i+1) = x_i + D or x_(i+1) + p = x_i + D; as 1 <= x_i <= N and p > 2N, the first alternative
forces D < N and the second D > N, so the same one holds at every index. The lifts form an integer progression of
step D, or a decreasing one of step p - D, which is reversed. -/

namespace OMA142Rect

lemma rect_seq (x : ℕ → ℕ) (k N M D : ℕ) (_hk : 2 ≤ k) (hM : 2 * N ≤ M) (hD : 0 < D) (hDM : D < M)
    (hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N)
    (hstep : ∀ i, i + 1 < k → x (i + 1) = x i + D ∨ x (i + 1) + M = x i + D) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, ∃ j < k, b + i * e = x j := by
  rcases Nat.lt_or_ge D N with hdN | hdN
  · refine ⟨x 0, D, hD, ?_⟩
    have key : ∀ i, i < k → x i = x 0 + i * D := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h0 := ih (by omega)
        have h1 := hx i (by omega)
        have h2 := hx (i + 1) hi
        rw [Nat.succ_mul]
        rcases hstep i hi with e | e
        · omega
        · exfalso; omega
    intro i hi
    exact ⟨i, hi, (key i hi).symm⟩
  · refine ⟨x (k - 1), M - D, by omega, ?_⟩
    have key : ∀ j, j < k → x (k - 1 - j) = x (k - 1) + j * (M - D) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h0 := ih (by omega)
        have h1 := hx (k - 1 - (j + 1)) (by omega)
        have h2 := hx (k - 1 - j) (by omega)
        have e := hstep (k - 1 - (j + 1)) (by omega)
        have e3 : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        rw [e3] at e
        rw [Nat.succ_mul]
        rcases e with e | e
        · exfalso; omega
        · omega
    intro i hi
    exact ⟨k - 1 - i, by omega, (key i hi).symm⟩

end OMA142Rect

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1.H2 := by
  intro k N p hk hp hpN S hS hno
  classical
  have : NeZero p := ⟨by omega⟩
  rintro ⟨a, d, hd, hmem⟩
  let x : ℕ → ℕ := fun i => if hi : i < k then (Finset.mem_image.mp (hmem i hi)).choose else 0
  have hx_spec (i : ℕ) (hi : i < k) : x i ∈ S ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    simpa only [x, dif_pos hi] using (Finset.mem_image.mp (hmem i hi)).choose_spec
  have hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hx_spec i hi).1)
  have hD : 0 < d.val := (ZMod.val_pos).2 hd
  have hDp : d.val < p := ZMod.val_lt d
  have hstep : ∀ i, i + 1 < k → x (i + 1) = x i + d.val ∨ x (i + 1) + p = x i + d.val := by
    intro i hi
    have h0 := (hx_spec i (by omega)).2
    have h1 := (hx_spec (i + 1) hi).2
    have hc : ((x (i + 1) : ℕ) : ZMod p) = ((x i + d.val : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, h1, h0]
      push_cast
      ring
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hc
    have b1 := hx (i + 1) hi
    have b0 := hx i (by omega)
    rw [Nat.mod_eq_of_lt (by omega : x (i + 1) < p)] at hm
    rcases Nat.lt_or_ge (x i + d.val) p with h2 | h2
    · left; rw [hm]; exact Nat.mod_eq_of_lt h2
    · right
      rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hm
      omega
  obtain ⟨b, e, he, hbe⟩ := OMA142Rect.rect_seq x k N p d.val (by omega) (by omega) hD hDp hx hstep
  refine hno ⟨b, e, he, fun i hi => ?_⟩
  obtain ⟨j, hj, hje⟩ := hbe i hi
  rw [hje]; exact (hx_spec j hj).1

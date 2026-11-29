import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R48.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R48.H1.R2
-- Credit: @futurum-dev

/-! Rectification. With D = val d, consecutive values satisfy f (i+1) = f i + D or f (i+1) + p = f i + D;
since 1 <= f i <= N and p > 2N the same alternative holds at every index, so the values contain an integer
progression b + i e (i < k, e > 0) (increasing with step D, or the reversed sequence with step p - D).
This progression has k elements inside the range of f, which has at most k elements, so they coincide. -/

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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2.H2 := by
  classical
  intro k N p hk hNp a d hd f hf hmod
  haveI : NeZero p := ⟨by omega⟩
  let x : ℕ → ℕ := fun i => if h : i < k then f ⟨i, h⟩ else 0
  have hxf : ∀ i (h : i < k), x i = f ⟨i, h⟩ := fun i h => dif_pos h
  have hD : 0 < d.val := (ZMod.val_pos).2 hd
  have hDM : d.val < p := ZMod.val_lt d
  have hx : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := by
    intro i hi
    rw [hxf i hi]
    exact Finset.mem_Icc.1 (hf _)
  have hstep : ∀ i, i + 1 < k → x (i + 1) = x i + d.val ∨ x (i + 1) + p = x i + d.val := by
    intro i hi
    have hi0 : i < k := by omega
    have h1 : (f ⟨i + 1, hi⟩ : ZMod p) = a + ((i + 1 : ℕ) : ZMod p) * d := hmod ⟨i + 1, hi⟩
    have h0 : (f ⟨i, hi0⟩ : ZMod p) = a + ((i : ℕ) : ZMod p) * d := hmod ⟨i, hi0⟩
    have hcast : ((x (i + 1) : ℕ) : ZMod p) = ((x i + d.val : ℕ) : ZMod p) := by
      rw [hxf (i + 1) hi, hxf i hi0, Nat.cast_add, h1, h0, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    have b1 := hx (i + 1) hi
    have b0 := hx i hi0
    have m1 : x (i + 1) % p = x (i + 1) := Nat.mod_eq_of_lt (by omega)
    rw [m1] at hcast
    rcases Nat.lt_or_ge (x i + d.val) p with hlt | hge
    · left
      rw [Nat.mod_eq_of_lt hlt] at hcast
      exact hcast
    · right
      have hm : (x i + d.val) % p = x i + d.val - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨b, e, he, hbe⟩ :=
    OMA142Rect.rect_seq x k N p d.val (by omega) (by omega) hD hDM hx hstep
  let T : Finset ℕ := (Finset.range k).image (fun i => b + i * e)
  have hTcard : T.card = k := by
    simp only [T]
    rw [Finset.card_image_of_injective _
      (fun i j hij => Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel hij)), Finset.card_range]
  have hTsub : T ⊆ Finset.univ.image f := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj, hbj⟩ := hbe i (Finset.mem_range.1 hi)
    rw [hbj, hxf j hj]
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hle : (Finset.univ.image f).card ≤ T.card := by
    rw [hTcard]
    exact Finset.card_image_le.trans (by simp)
  have hTeq : T = Finset.univ.image f := Finset.eq_of_subset_of_card_le hTsub hle
  have hrange : Set.range f = ((T : Finset ℕ) : Set ℕ) := by
    rw [hTeq]; simp
  rw [hrange]
  have hT : ((T : Finset ℕ) : Set ℕ) = {b + n • e | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext y; simp [T]
  exact ⟨b, e, by simp [hTcard], hT⟩

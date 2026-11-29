import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R42.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H1.R2
-- Credit: @futurum-dev

/-! Let B j be an extremal progression-free subset of [1, 4^j] and let A be the union of the blocks
4 * 4^j + B j, which lie in (4 * 4^j, 5 * 4^j]. If u, u + d, u + 2d are in A (d > 0) and u + 2d is in
block j, then u + d is in block j (a lower block would force d > u + d) and then u > 3 * 4^j is in block j
too. So a progression of length at least 3 in A lies in a single block, contradicting that B j is
progression-free.

Source: the lemmas A.af and A.em below (no explicit progression; existence of an extremal set) are taken
from the merged proof file proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this
repository, by that file's author. -/

namespace A

open Erdos142 Finset

lemma af {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

lemma em {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, empty_subset _, (af hk).2 ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

end A

namespace OMA142Blocks

open Erdos142 Finset

/-- The block of index j. -/
def Blk (B : ℕ → Finset ℕ) (j : ℕ) : Set ℕ := {x | ∃ b ∈ B j, x = 4 * 4 ^ j + b}

lemma blk_bounds {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j)) {j x : ℕ}
    (hx : x ∈ Blk B j) : 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
  obtain ⟨b, hb, rfl⟩ := hx
  have := Finset.mem_Icc.1 (hB j hb)
  omega

lemma pow_step {i j : ℕ} (h : i < j) : 4 * 4 ^ i ≤ 4 ^ j := by
  have h1 : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
  have h2 : 4 ^ (i + 1) = 4 ^ i * 4 := pow_succ 4 i
  omega

lemma blk_order {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j)) {i j x y : ℕ}
    (hx : x ∈ Blk B i) (hy : y ∈ Blk B j) (hxy : x ≤ y) : i ≤ j := by
  by_contra h
  have h1 := pow_step (not_le.1 h)
  have h2 := blk_bounds hB hx
  have h3 := blk_bounds hB hy
  omega

lemma triple {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j)) {u d j : ℕ} (hd : 0 < d)
    (h0 : ∃ i, u ∈ Blk B i) (h1 : ∃ i, u + d ∈ Blk B i) (h2 : u + 2 * d ∈ Blk B j) :
    u ∈ Blk B j ∧ u + d ∈ Blk B j := by
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨j0, hj0⟩ := h0
  have b2 := blk_bounds hB h2
  have b1 := blk_bounds hB hj1
  have b0 := blk_bounds hB hj0
  have o1 : j1 ≤ j := blk_order hB hj1 h2 (by omega)
  have e1 : j1 = j := by
    rcases Nat.lt_or_ge j1 j with hlt | hge
    · have := pow_step hlt
      omega
    · omega
  subst e1
  have o0 : j0 ≤ j1 := blk_order hB hj0 hj1 (by omega)
  have e0 : j0 = j1 := by
    rcases Nat.lt_or_ge j0 j1 with hlt | hge
    · have := pow_step hlt
      omega
    · omega
  subst e0
  exact ⟨hj0, hj1⟩

lemma chain {B : ℕ → Finset ℕ} (hB : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j)) {d j : ℕ} (hd : 0 < d) :
    ∀ n a : ℕ, (∀ i ≤ n + 2, ∃ l, a + i * d ∈ Blk B l) → a + (n + 2) * d ∈ Blk B j →
      ∀ i ≤ n + 2, a + i * d ∈ Blk B j := by
  intro n
  induction n with
  | zero =>
    intro a hall htop i hi
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have ht : a + 2 * d ∈ Blk B j := by simpa using htop
    obtain ⟨t0, t1⟩ := triple hB hd h0 h1 ht
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa using t0
    · simpa using t1
    · exact ht
  | succ n ih =>
    intro a hall htop i hi
    have hshift : ∀ i ≤ n + 2, a + d + i * d = a + (i + 1) * d := by
      intro i _; ring
    have hrest : ∀ i ≤ n + 2, a + d + i * d ∈ Blk B j := by
      apply ih (a + d)
      · intro i hi
        rw [hshift i hi]
        exact hall (i + 1) (by omega)
      · rw [hshift (n + 2) le_rfl]
        exact htop
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have h0 := hall 0 (by omega)
      have h1 := hall 1 (by omega)
      simp only [zero_mul, add_zero, one_mul] at h0 h1 ⊢
      have ht : a + 2 * d ∈ Blk B j := by
        have := hrest 1 (by omega)
        have e : a + d + 1 * d = a + 2 * d := by ring
        rwa [e] at this
      exact (triple hB hd h0 h1 ht).1
    · have := hrest (i - 1) (by omega)
      rw [hshift (i - 1) (by omega)] at this
      have e : i - 1 + 1 = i := by omega
      rwa [e] at this

end OMA142Blocks

open OMA142Blocks in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2.H2 := by
  intro k hk _
  have hk1 : 1 < k := by omega
  choose B hBsub hBfree hBcard using fun j : ℕ => A.em hk1 (4 ^ j)
  refine ⟨{x | ∃ j, x ∈ Blk B j}, ?_, ?_⟩
  · rw [A.af hk1]
    rintro ⟨a, d, hd, hall⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
    obtain ⟨j, hj⟩ := hall (n + 2) (by omega)
    have hall' : ∀ i ≤ n + 2, ∃ l, a + i * d ∈ Blk B l := by
      intro i hi
      have hi' : i < n + 3 := by omega
      exact hall i hi'
    have hch := chain hBsub hd n a hall' hj
    have h0 := hch 0 (by omega)
    have b0 := blk_bounds hBsub h0
    simp only [zero_mul, add_zero] at b0
    have hfree := hBfree j
    rw [A.af hk1] at hfree
    refine hfree ⟨a - 4 * 4 ^ j, d, hd, fun i hi => ?_⟩
    obtain ⟨b, hb, e⟩ := hch i (by omega)
    have eb : a - 4 * 4 ^ j + i * d = b := by omega
    rw [eb]
    exact Finset.mem_coe.2 hb
  · intro j
    refine ⟨B j, hBsub j, (hBcard j).symm, ?_⟩
    intro x hx
    rw [Finset.mem_coe, Finset.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨j, b, hb, rfl⟩

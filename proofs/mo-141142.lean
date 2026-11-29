import OMAStatements.S_mo_141142
import Mathlib

namespace OMA.MO141142

open OMA.S_mo_141142

private theorem mem_pattern_cast (k a : ℕ) (ha : a < k - 1) :
    (a : ZMod (2 * k)) ∈ pattern k :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ha))

private theorem card_pattern (k : ℕ) (hk : 3 ≤ k) : (pattern k).card = k := by
  have hne : (k : ZMod (2 * k)) ∉
      (Finset.range (k - 1)).image (fun i : ℕ => (i : ZMod (2 * k))) := by
    intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    have hal := Finset.mem_range.mp ha
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (show a < 2 * k by omega),
      ZMod.val_natCast_of_lt (show k < 2 * k by omega)] at hv
    omega
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod (2 * k))) (Finset.range (k - 1) : Set ℕ) := by
    intro i hi j hj he
    have hil := Finset.mem_range.mp hi
    have hjl := Finset.mem_range.mp hj
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (show i < 2 * k by omega),
      ZMod.val_natCast_of_lt (show j < 2 * k by omega)] at hv
  unfold pattern
  rw [Finset.card_insert_of_notMem hne, Finset.card_image_of_injOn hinj, Finset.card_range]
  omega

private theorem all_differences (k : ℕ) (hk : 3 ≤ k) (d : ZMod (2 * k)) :
    ∃ u ∈ pattern k, ∃ v ∈ pattern k, v - u = d := by
  let : NeZero (2 * k) := ⟨by omega⟩
  have hsmall (a : ℕ) (ha : a ≤ k) :
      ∃ u ∈ pattern k, ∃ v ∈ pattern k, v - u = (a : ZMod (2 * k)) := by
    by_cases h0 : a = 0
    · subst a
      exact ⟨0, by simpa using mem_pattern_cast k 0 (by omega),
        0, by simpa using mem_pattern_cast k 0 (by omega), by simp⟩
    by_cases h1 : a = 1
    · subst a
      exact ⟨0, by simpa using mem_pattern_cast k 0 (by omega),
        1, by simpa using mem_pattern_cast k 1 (by omega), by simp⟩
    refine ⟨(k - a : ℕ), mem_pattern_cast k (k - a) (by omega), k, Finset.mem_insert_self _ _, ?_⟩
    rw [Nat.cast_sub ha]
    ring
  by_cases hd : d.val ≤ k
  · simpa only [ZMod.natCast_zmod_val] using hsmall d.val hd
  · have hlt := ZMod.val_lt d
    let m := 2 * k - d.val
    obtain ⟨u, hu, v, hv, he⟩ := hsmall m (by dsimp [m]; omega)
    have hsum : (m : ZMod (2 * k)) + d = 0 := by
      calc
        _ = ((m + d.val : ℕ) : ZMod (2 * k)) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
        _ = 0 := by rw [show m + d.val = 2 * k by dsimp [m]; omega, ZMod.natCast_self]
    refine ⟨v, hv, u, hu, ?_⟩
    rw [← neg_sub, he]
    linear_combination -hsum

private theorem main : ∀ k : ℕ, 3 ≤ k →
    (∀ a : ZMod (2 * k), (edge k a).card = k) ∧
    (∀ a b : ZMod (2 * k), edge k (a + b) = (edge k a).image (fun x => b + x)) ∧
    (∀ u v : ZMod (2 * k), ∃ a, u ∈ edge k a ∧ v ∈ edge k a) ∧
    (∀ a b : ZMod (2 * k), ∃ v, v ∈ edge k a ∧ v ∈ edge k b) ∧
    ¬ ∃ M : Finset (ZMod (2 * k)),
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (edge k a) (edge k b)) ∧
      (∀ v : ZMod (2 * k), ∃ a ∈ M, v ∈ edge k a) := by
  intro k hk
  let : NeZero (2 * k) := ⟨by omega⟩
  have hcard (a : ZMod (2 * k)) : (edge k a).card = k := by
    unfold edge
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_pattern k hk]
  have htrans (a b : ZMod (2 * k)) :
      edge k (a + b) = (edge k a).image (fun x => b + x) := by
    unfold edge
    rw [Finset.image_image]
    congr 1
    funext x
    change (a + b) + x = b + (a + x)
    abel
  have hcommon (u v : ZMod (2 * k)) : ∃ a, u ∈ edge k a ∧ v ∈ edge k a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := all_differences k hk (v - u)
    refine ⟨u - x, Finset.mem_image.mpr ⟨x, hx, by abel⟩, Finset.mem_image.mpr ⟨y, hy, ?_⟩⟩
    linear_combination hxy
  have hmeet (a b : ZMod (2 * k)) : ∃ v, v ∈ edge k a ∧ v ∈ edge k b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := all_differences k hk (b - a)
    refine ⟨a + y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨x, hx, ?_⟩⟩
    linear_combination -hxy
  refine ⟨hcard, htrans, hcommon, hmeet, ?_⟩
  rintro ⟨M, hdisjoint, hcover⟩
  obtain ⟨a, ha, _⟩ := hcover 0
  have hall (v : ZMod (2 * k)) : v ∈ edge k a := by
    obtain ⟨b, hb, hv⟩ := hcover v
    have he : b = a := by
      by_contra hne
      obtain ⟨w, hw₁, hw₂⟩ := hmeet b a
      exact (Finset.disjoint_left.mp (hdisjoint b hb a ha hne)) hw₁ hw₂
    simpa [he] using hv
  have hsub : (Finset.univ : Finset (ZMod (2 * k))) ⊆ edge k a := fun v _ => hall v
  have hle := Finset.card_le_card hsub
  rw [hcard a, Finset.card_univ, ZMod.card] at hle
  omega

end OMA.MO141142

theorem OMA.solution : type_of% @OMA.S_mo_141142.main := OMA.MO141142.main

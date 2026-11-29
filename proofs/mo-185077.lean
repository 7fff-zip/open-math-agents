import OMAStatements.S_mo_185077
import Mathlib

open OMA.S_mo_185077

namespace Proof_mo_185077

theorem main : ∀ (P : Finset ℚ) (n : ℕ) (xs : List ℚ), (sums xs).Nodup →
    ∏ j ∈ Finset.range n, (P.card - 4^(xs.length+j)) ≤ goodDraws P xs n := by
  intro P n
  induction n with
  | zero => intro xs h; simp [goodDraws,h]
  | succ n ih =>
    intro xs h
    let S := (sums xs).toFinset
    let D : Finset ℚ := (S ×ˢ S).image fun yz => yz.1 - yz.2
    have hS : S.card ≤ 2^xs.length := by
      simpa [S,sums] using (List.toFinset_card_le (sums xs))
    have hD : D.card ≤ 4^xs.length := calc
      D.card ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card*S.card := Finset.card_product _ _
      _ ≤ (2^xs.length)*(2^xs.length) := Nat.mul_le_mul hS hS
      _ = 4^xs.length := by rw [← mul_pow]; rfl
    have hcnt : P.card - 4^xs.length ≤ (P \ D).card := by
      have : P.card ≤ (P \ D).card + D.card := Finset.card_le_card_sdiff_add_card
      omega
    have safe (x : ℚ) (hx : x ∉ D) : (sums (x::xs)).Nodup := by
      have split : sums (x::xs) = sums xs ++ (sums xs).map (x+·) := by
        simp [sums,List.map_map,Function.comp_def]
      rw [split,List.nodup_append']
      refine ⟨h,h.map (fun _ _ eq => add_left_cancel eq),?_⟩
      intro y hy hy'
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hy'
      apply hx
      refine Finset.mem_image.mpr ⟨(y,z),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
      · simpa [S] using hy
      · simpa [S] using hz
      · dsimp
        linarith
    let T := ∏ j ∈ Finset.range n, (P.card-4^(xs.length+(j+1)))
    rw [Finset.prod_range_succ', Nat.add_zero,goodDraws]
    change T*(P.card-4^xs.length) ≤ _
    calc
      _ ≤ T*(P \ D).card := Nat.mul_le_mul_left _ hcnt
      _ = ∑ _x ∈ P \ D, T := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ P \ D, goodDraws P (x::xs) n := by
        apply Finset.sum_le_sum
        intro x hx
        simpa [T,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ih (x::xs) (safe x (Finset.mem_sdiff.mp hx).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset

end Proof_mo_185077

theorem OMA.solution : type_of% @OMA.S_mo_185077.main := Proof_mo_185077.main

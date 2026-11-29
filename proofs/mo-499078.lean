import OMAStatements.S_mo_499078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499078.main := by
  intro 𝕜 X Y J _ _ _ _ _ _ _ _ _ _ _ f ι _ _ p _ hsep k _ hk hbound x y hxy
  by_contra hne
  obtain ⟨j, hj⟩ := hsep x y hne
  change f x + ι x = f y + ι y at hxy
  have hd : f x - f y = -(ι x - ι y) := by
    rw [neg_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm, add_left_comm, add_assoc] using hxy
  have h := hbound j x y
  rw [hd, map_neg_eq_map] at h
  nlinarith

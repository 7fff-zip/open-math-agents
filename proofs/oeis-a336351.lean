import OMAStatements.S_oeis_a336351
import Mathlib

/-!
# OEIS A336351: a cyclic arrangement of {1, ..., 240}

The statement says that for every positive `k` divisible by `6` there is no cyclic arrangement of
`{1, ..., k}` in which every three neighbors can be reordered into an arithmetic progression.
This file refutes it with an explicit arrangement for `k = 240`, checked below by the kernel:
`arr` lists the arrangement and `pos` lists the position of each value.

Remark (not verified in Lean): a computer search found no such arrangement for
`k = 6, 12, ..., 234`.
-/

namespace A336351K240

/-- The arrangement, read cyclically: position `i` holds `arr[i % 240]`. -/
def arr : List ℕ :=
  [1, 5, 9, 13, 11, 15, 7, 23, 39, 31, 35, 27, 43, 59, 75, 67, 71, 69, 73, 65, 57, 49, 53, 51,
   55, 47, 63, 79, 95, 87, 91, 83, 99, 115, 107, 111, 103, 119, 135, 151, 143, 159, 175, 167,
   183, 199, 191, 195, 187, 179, 171, 163, 155, 147, 139, 131, 123, 127, 125, 126, 124, 128,
   120, 112, 104, 96, 88, 80, 84, 76, 92, 108, 100, 116, 132, 148, 164, 156, 160, 158, 162,
   154, 170, 186, 178, 194, 210, 202, 218, 234, 226, 230, 222, 238, 206, 174, 190, 182, 198,
   166, 134, 150, 118, 86, 102, 94, 110, 78, 46, 62, 54, 58, 50, 42, 34, 38, 30, 22, 26, 24,
   28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 70, 74, 66, 82, 98, 90, 106, 122, 114, 130,
   146, 138, 142, 140, 144, 136, 152, 168, 184, 176, 180, 172, 188, 204, 196, 200, 192, 208,
   224, 240, 232, 236, 228, 220, 212, 216, 214, 215, 213, 217, 221, 225, 229, 233, 237, 235,
   239, 231, 223, 227, 219, 211, 203, 207, 205, 209, 201, 193, 197, 189, 181, 185, 177, 169,
   173, 165, 157, 161, 153, 145, 149, 141, 133, 137, 129, 121, 113, 117, 109, 101, 105, 97, 89,
   81, 85, 77, 93, 61, 29, 45, 37, 41, 33, 25, 17, 21, 19, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2,
   3]

/-- The inverse table: `pos[v]` is the position of the value `v + 1` in `arr`. -/
def pos : List ℕ :=
  [0, 238, 239, 237, 1, 236, 6, 235, 2, 234, 4, 233, 3, 232, 5, 231, 226, 230, 228, 229, 227,
   117, 7, 119, 225, 118, 11, 120, 220, 116, 9, 121, 224, 114, 10, 122, 222, 115, 8, 123, 223,
   113, 12, 124, 221, 108, 25, 125, 21, 112, 23, 126, 22, 110, 24, 127, 20, 111, 13, 128, 219,
   109, 26, 129, 19, 134, 15, 130, 17, 132, 16, 131, 18, 133, 14, 69, 217, 107, 27, 67, 215,
   135, 31, 68, 216, 103, 29, 66, 214, 137, 30, 70, 218, 105, 28, 65, 213, 136, 32, 72, 211,
   104, 36, 64, 212, 138, 34, 71, 210, 106, 35, 63, 208, 140, 33, 73, 209, 102, 37, 62, 207,
   139, 56, 60, 58, 59, 57, 61, 206, 141, 55, 74, 204, 100, 38, 147, 205, 143, 54, 145, 203,
   144, 40, 146, 201, 142, 53, 75, 202, 101, 39, 148, 200, 81, 52, 77, 198, 79, 41, 78, 199,
   80, 51, 76, 197, 99, 43, 149, 195, 82, 50, 153, 196, 95, 42, 151, 194, 84, 49, 152, 192, 97,
   44, 150, 193, 83, 48, 154, 191, 96, 46, 158, 189, 85, 47, 156, 190, 98, 45, 157, 188, 87,
   184, 155, 186, 94, 185, 159, 187, 86, 183, 166, 170, 168, 169, 167, 171, 88, 182, 165, 172,
   92, 180, 160, 173, 90, 181, 164, 174, 91, 179, 162, 175, 89, 177, 163, 176, 93, 178, 161]

/-- The `240`-periodic function encoding the arrangement. -/
def f (i : ℕ) : ℕ := arr.getD (i % 240) 0

set_option maxRecDepth 100000 in
lemma arr_range : ∀ r < 240, 1 ≤ arr.getD r 0 ∧ arr.getD r 0 ≤ 240 := by
  decide

set_option maxRecDepth 100000 in
lemma arr_pos : ∀ v < 240, pos.getD v 0 < 240 ∧ arr.getD (pos.getD v 0) 0 = v + 1 := by
  decide

set_option maxRecDepth 100000 in
lemma arr_ap : ∀ r < 240,
    2 * arr.getD r 0 = arr.getD ((r + 1) % 240) 0 + arr.getD ((r + 2) % 240) 0 ∨
    2 * arr.getD ((r + 1) % 240) 0 = arr.getD r 0 + arr.getD ((r + 2) % 240) 0 ∨
    2 * arr.getD ((r + 2) % 240) 0 = arr.getD r 0 + arr.getD ((r + 1) % 240) 0 := by
  decide

lemma f_period (i : ℕ) : f (i + 240) = f i := by
  unfold f
  rw [Nat.add_mod_right]

lemma f_image : (Finset.range 240).image f = Finset.Icc 1 240 := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr2 : r < 240 := Finset.mem_range.mp hr
    have h := arr_range r hr2
    unfold f
    rw [Nat.mod_eq_of_lt hr2]
    exact Finset.mem_Icc.mpr h
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    have hv : x - 1 < 240 := by omega
    obtain ⟨hp, he⟩ := arr_pos (x - 1) hv
    refine Finset.mem_image.mpr ⟨pos.getD (x - 1) 0, Finset.mem_range.mpr hp, ?_⟩
    unfold f
    rw [Nat.mod_eq_of_lt hp, he]
    omega

lemma f_ap (i : ℕ) : OMA.S_oeis_a336351.IsAPTriple (f i) (f (i + 1)) (f (i + 2)) := by
  have hr : i % 240 < 240 := Nat.mod_lt _ (by norm_num)
  have h1 : (i + 1) % 240 = (i % 240 + 1) % 240 := by omega
  have h2 : (i + 2) % 240 = (i % 240 + 2) % 240 := by omega
  unfold OMA.S_oeis_a336351.IsAPTriple f
  rw [h1, h2]
  exact arr_ap (i % 240) hr

lemma good : OMA.S_oeis_a336351.GoodArrangement 240 f := by
  unfold OMA.S_oeis_a336351.GoodArrangement
  exact ⟨f_period, f_image, f_ap⟩

end A336351K240

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336351.main) := by
  intro h
  exact h 240 (by norm_num) (by norm_num) ⟨A336351K240.f, A336351K240.good⟩

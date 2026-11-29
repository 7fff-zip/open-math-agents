import OMAStatements.S_oeis_a257705
import Mathlib

/-!
Disproof. In the formalized Rule 1, Step 1 takes `h ∈ Ioo (1 - a) 0`, so the new term `a + h` is
`> 1`. Step 2 adds a natural number `h ≥ 0`, so it never lowers `a`. Hence, starting from
`a(1) = 2`, every term is `≥ 2` and `1` is never reached. But the `0 < a1` clause claims the range
is all positive integers.

(This rests on the strict lower bound `1 - a(k) < h` used in the statement. Under the bound
`-a(k) < h` of the entry's program, `a(k) + h = 1` is allowed and this argument does not apply.)
-/

namespace OMA.P257705

open OMA.S_oeis_a257705

lemma step_ge (L : List (ℤ × ℤ)) (hL : 2 ≤ L.headI.1) : 2 ≤ (step L).1 := by
  unfold step
  simp only
  split_ifs with hS
  · have hm := Finset.max'_mem _ hS
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    omega
  · exact le_add_of_le_of_nonneg hL (Nat.cast_nonneg _)

lemma head_ge : ∀ n, 2 ≤ (hist 2 0 n).headI.1
  | 0 => by simp [hist]
  | n + 1 => by
    simp only [hist, List.headI_cons]
    exact step_ge _ (head_ge n)

end OMA.P257705

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257705.main) := by
  intro h
  have hr := ((h 2 0).2.1 (by norm_num)).2
  have h1 : (1 : ℤ) ∈ Set.range (OMA.S_oeis_a257705.A 2 0) := by rw [hr]; norm_num
  obtain ⟨n, hn⟩ := h1
  have := OMA.P257705.head_ge n
  unfold OMA.S_oeis_a257705.A at hn
  omega

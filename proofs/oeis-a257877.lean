import OMAStatements.S_oeis_a257877
import Mathlib

/-!
Disproof. In the formalized Rule 1, Step 1 takes `h ∈ Ioo (1 - a) 0`, so the new term `a + h` is
`> 1`. Step 2 adds a natural number `h ≥ 0`, so it never lowers `a`. Hence, starting from
`a(1) = 2`, every term is `≥ 2` and `1` is never reached. But for `a1 ≠ 0` the claimed range is
`Set.Ici 1`.

(This rests on the strict lower bound `1 - a(k) < h` used in the statement. Under the bound
`-a(k) < h` of the entry's program, `a(k) + h = 1` is allowed and this argument does not apply.)
-/

namespace OMA.P257877

open OMA.S_oeis_a257877

lemma next_ge (L : List (ℤ × ℤ)) (hL : 2 ≤ (L.headD (0, 0)).1) : 2 ≤ (next L).1 := by
  unfold next
  simp only
  split_ifs with hS
  · have hm := Finset.max'_mem _ hS
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    omega
  · exact le_add_of_le_of_nonneg hL (Nat.cast_nonneg _)

lemma head_ge : ∀ n, 2 ≤ ((states 2 0 n).headD (0, 0)).1
  | 0 => by simp [states]
  | n + 1 => by
    simp only [states, List.headD_cons]
    exact next_ge _ (head_ge n)

end OMA.P257877

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257877.main) := by
  intro h
  have hr := ((h 2 0).1).2
  rw [if_neg (by norm_num)] at hr
  have h1 : (1 : ℤ) ∈ Set.range (OMA.S_oeis_a257877.aSeq 2 0) := by rw [hr]; simp
  obtain ⟨n, hn⟩ := h1
  have := OMA.P257877.head_ge n
  unfold OMA.S_oeis_a257877.aSeq at hn
  omega

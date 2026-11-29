import OMAStatements.S_oeis_a257878
import Mathlib

/-!
Disproof. In the formalized Rule 1, Step 1 takes `h ∈ Ioo (1 - a) 0`, so the new term `a + h` is
`> 1`. Step 2 adds a natural number `h ≥ 0`, so it never lowers `a`. Hence, starting from
`a(1) = 2`, every term is `≥ 2` and `1` is never reached. But the `0 < a1` clause claims the range
is all positive integers.

(This rests on the strict lower bound `1 - a(k) < h` used in the statement. Under the bound
`-a(k) < h` of the entry's program, `a(k) + h = 1` is allowed and this argument does not apply.)
-/

namespace OMA.P257878

open OMA.S_oeis_a257878

lemma nextH_ge (A D : Finset ℤ) (a : ℤ) (ha : 2 ≤ a) : 2 ≤ a + nextH A D a := by
  unfold nextH
  split_ifs with hS
  · have hm := Finset.max'_mem _ hS
    generalize (negCands A D a).max' hS = x at hm ⊢
    simp only [negCands, Finset.mem_filter, Finset.mem_Ioo] at hm
    omega
  · exact le_add_of_le_of_nonneg ha (Nat.cast_nonneg _)

lemma a_ge : ∀ n, 2 ≤ (st 2 0 n).2.2.1
  | 0 => by simp [st]
  | n + 1 => by
    simp only [st]
    exact nextH_ge _ _ _ (a_ge n)

end OMA.P257878

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257878.main) := by
  intro h
  have hr := (h 2 0 (by norm_num)).2.2.1 (by norm_num)
  have h1 : (1 : ℤ) ∈ Set.range (OMA.S_oeis_a257878.aSeq 2 0) := by rw [hr]; norm_num
  obtain ⟨n, hn⟩ := h1
  have := OMA.P257878.a_ge n
  unfold OMA.S_oeis_a257878.aSeq at hn
  omega

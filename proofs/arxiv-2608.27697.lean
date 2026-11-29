import OMAStatements.S_arxiv_2608_27697

open OMA.S_arxiv_2608_27697

private lemma two_tri (k : ℕ) : 2 * tri k = (k : ℤ) * (k + 1) := by
  unfold tri
  exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma tri_lt {i j : ℕ} (h : i < j) : tri i < tri j := by
  have : (i : ℤ) < j := by exact_mod_cast h
  nlinarith [two_tri i, two_tri j]

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27697.main := by
  refine ⟨?_, fun n hn a b ⟨_, _, r, hr⟩ => ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ =>
        (tri (m + 1), tri (m + 5), tri (4 * (m + 1) ^ 2 + 20 * (m + 1) + 8)))
      (fun i j h => by
        have h1 : tri (i + 1) = tri (j + 1) := congrArg Prod.fst h
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (tri_lt (Nat.succ_lt_succ hlt)).ne h1
        · exact (tri_lt (Nat.succ_lt_succ hlt)).ne' h1)
      fun k => ?_
    set m := k + 1
    have hm : (1 : ℤ) ≤ m := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have ha := two_tri m
    have hb := two_tri (m + 4)
    have hc := two_tri (4 * m ^ 2 + 20 * m + 8)
    push_cast at hb hc
    have s0 : 0 < tri m := by nlinarith
    have s1 : tri m < tri (m + 4) := tri_lt (by omega)
    have s2 : tri (m + 4) < tri (4 * m ^ 2 + 20 * m + 8) := tri_lt (by nlinarith)
    refine ⟨m, m + 4, 4 * m ^ 2 + 20 * m + 8,
      ⟨s0, s0.trans s1, (s0.trans s1).trans s2, s1.ne, (s1.trans s2).ne, s2.ne,
        ⟨tri m + 2 * m + 1, ?_⟩, ⟨2 * m ^ 3 + 11 * m ^ 2 + 9 * m + 1, ?_⟩,
        ⟨2 * m ^ 3 + 19 * m ^ 2 + 49 * m + 19, ?_⟩⟩, rfl⟩
    · have : tri (m + 4) = tri m + 4 * m + 10 := by linarith
      rw [this]; linear_combination 4 * ha
    · have : 4 * (tri m * tri (4 * m ^ 2 + 20 * m + 8) + 1) =
          4 * ((2 * (m : ℤ) ^ 3 + 11 * m ^ 2 + 9 * m + 1) *
            (2 * m ^ 3 + 11 * m ^ 2 + 9 * m + 1)) := by
        linear_combination (2 * tri (4 * m ^ 2 + 20 * m + 8)) * ha + ((m : ℤ) * (m + 1)) * hc
      linarith
    · have : 4 * (tri (m + 4) * tri (4 * m ^ 2 + 20 * m + 8) + 1) =
          4 * ((2 * (m : ℤ) ^ 3 + 19 * m ^ 2 + 49 * m + 19) *
            (2 * m ^ 3 + 19 * m ^ 2 + 49 * m + 19)) := by
        linear_combination (2 * tri (4 * m ^ 2 + 20 * m + 8)) * hb +
          (((m : ℤ) + 4) * (m + 4 + 1)) * hc
      linarith
  · have h4 : (a : ℤ) * (a + 1) * (b * (b + 1)) + 4 * n = (2 * r) ^ 2 := by
      linear_combination 4 * hr - (2 * tri b) * two_tri a - (a : ℤ) * (a + 1) * two_tri b
    have hm := congrArg (Int.cast : ℤ → ZMod 9) h4
    push_cast at hm
    have hn9 : (n : ZMod 9) = 2 ∨ (n : ZMod 9) = 5 := by
      rw [← ZMod.intCast_mod n 9]
      rcases hn with h | h <;> simp [h]
    have hdec : ∀ x y s : ZMod 9, ∀ c : ZMod 9, (c = 2 ∨ c = 5) →
        x * (x + 1) * (y * (y + 1)) + 4 * c ≠ s ^ 2 := by decide
    exact hdec a b (2 * r) n hn9 hm

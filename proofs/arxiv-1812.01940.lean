import OMAStatements.S_arxiv_1812_01940

namespace OMA.Arxiv181201940Proof

open OMA.S_arxiv_1812_01940

/-- All triples with at least two points in `{1, 2, 3}`, plus `{0, 4, 5}`. -/
def Hw : Finset (Finset (Fin 6)) :=
  {{1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4},
    {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}}

lemma Hw_card : Hw.card = 11 := by decide

lemma Hw_unif : ∀ e ∈ Hw, e.card = 3 := by decide

/-- Indicator of `{1, 2, 3}`. -/
def ind (x : Fin 6) : ℕ := if 1 ≤ x.val ∧ x.val ≤ 3 then 1 else 0

lemma ind_le (x : Fin 6) : ind x ≤ 1 := by
  unfold ind; split <;> omega

lemma window_ind : ∀ x y z : Fin 6, [x, y, z].toFinset ∈ Hw → ind x + ind y + ind z ≠ 1 := by
  decide

lemma sum_ind (l : List (Fin 6)) (hl : l.Nodup) (hlen : l.length = 6) :
    (l.map ind).sum = 3 := by
  have h1 : l.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hl, hlen, Fintype.card_fin]
  rw [← List.sum_toFinset _ hl, h1]
  decide

lemma forest_count {α : Type*} (P : List (List α)) (h : ∀ p ∈ P, 3 ≤ p.length) :
    (P.map (fun p => p.length + 1 - 3)).sum + 2 * P.length = P.flatten.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hp := h p (by simp)
    have := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.length_append]
    omega

lemma list_six {α : Type*} (p : List α) (h : p.length = 6) :
    ∃ a b c d e f, p = [a, b, c, d, e, f] := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, p⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, e, f, rfl⟩

lemma no_ham (a b c d e f : Fin 6) (hnd : [a, b, c, d, e, f].Nodup)
    (hw : ∀ w ∈ windows 3 [a, b, c, d, e, f], w ∈ Hw) : False := by
  have hwin : windows 3 [a, b, c, d, e, f] =
      [[a, b, c].toFinset, [b, c, d].toFinset, [c, d, e].toFinset, [d, e, f].toFinset] := rfl
  rw [hwin] at hw
  have h1 := window_ind a b c (hw _ (by simp))
  have h2 := window_ind b c d (hw _ (by simp))
  have h3 := window_ind c d e (hw _ (by simp))
  have h4 := window_ind d e f (hw _ (by simp))
  have hs := sum_ind _ hnd rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
  have := ind_le a; have := ind_le b; have := ind_le c
  have := ind_le d; have := ind_le e; have := ind_le f
  omega

lemma not_contains : ¬ ContainsForest 3 4 Hw := by
  rintro ⟨P, hnd, hlen, hsum, hwin⟩
  have hL : P.flatten.length ≤ 6 := by
    simpa using hnd.length_le_card
  have hc := forest_count P hlen
  rcases P with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp at hsum
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
    have hp6 : p.length = 6 := by
      have := hlen p (by simp)
      omega
    have hpn : p.Nodup := by simpa using hnd
    have hpw := hwin p (by simp)
    obtain ⟨a, b, c, d, e, f, rfl⟩ := list_six p hp6
    exact no_ham a b c d e f hpn hpw
  · simp only [List.length_cons] at hc
    omega

lemma ex_ge : 11 ≤ ex 3 6 4 := by
  have hb : BddAbove {m : ℕ | ∃ H : Finset (Finset (Fin 6)), (∀ e ∈ H, e.card = 3) ∧
      ¬ ContainsForest 3 4 H ∧ H.card = m} := by
    refine ⟨Fintype.card (Finset (Fin 6)), ?_⟩
    rintro m ⟨H, -, -, rfl⟩
    exact Finset.card_le_univ H
  exact le_csSup hb ⟨Hw, Hw_unif, not_contains, Hw_card⟩

end OMA.Arxiv181201940Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_01940.main) := by
  intro h
  have h1 := h 3 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := OMA.Arxiv181201940Proof.ex_ge
  rw [h1] at h2
  exact absurd h2 (by decide)

import OMAStatements.S_oeis_a289009
import Mathlib

/-!
# A289009 (as formalized): the band fails at n = 33

The pair map of the statement sends the pair 11 to the empty word and stops there. Iterate 6 of
`[0, 0]` is a 32-letter list `L` containing 11 at its end, and `step L = L`. So every later
iterate is `L`, and `seq k = 0` for k ≥ 33. The set of k with `seq k = 1` lies in [1, 32], so
`a 33 = Nat.nth _ 32 = 0`. Then `m - a(33)/33 = m ≥ 1.75`, contradicting `m - a(33)/33 < 0`.
-/

namespace OMA.P289009

open OMA.S_oeis_a289009

/-- The stationary iterate. -/
def L : List ℕ :=
  [0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1]

lemma iter6 : step^[6] [0, 0] = L := by decide

lemma stepL : step L = L := by decide

lemma iter_ge (k : ℕ) (hk : 6 ≤ k) : step^[k] [0, 0] = L := by
  induction k, hk using Nat.le_induction with
  | base => exact iter6
  | succ k _ ih => rw [Function.iterate_succ_apply', ih, stepL]

lemma seq_zero (k : ℕ) (hk : 33 ≤ k) : seq k = 0 := by
  unfold seq
  rw [iter_ge k (by omega)]
  have hl : L.length = 32 := rfl
  apply List.getD_eq_default
  rw [hl]
  omega

lemma sub : Set.ofPred (fun k => 1 ≤ k ∧ seq k = 1) ⊆ Set.Icc 1 32 := by
  intro k hk
  obtain ⟨h1, h2⟩ := hk
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  rw [seq_zero k (by omega)] at h2
  exact absurd h2 (by norm_num)

end OMA.P289009

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289009.main) := by
  intro h
  obtain ⟨m, hm1, -, -, hb⟩ := h
  have hf : (Set.ofPred (fun k => 1 ≤ k ∧ OMA.S_oeis_a289009.seq k = 1)).Finite :=
    (Set.finite_Icc 1 32).subset OMA.P289009.sub
  have hcard : hf.toFinset.card ≤ 32 := by
    have hs : hf.toFinset ⊆ Finset.Icc 1 32 := by
      intro k hk
      rw [Set.Finite.mem_toFinset] at hk
      have := OMA.P289009.sub hk
      simpa using this
    simpa using Finset.card_le_card hs
  have ha : OMA.S_oeis_a289009.a 33 = 0 := by
    show Nat.nth _ 32 = 0
    exact Nat.nth_of_card_le hf (by omega)
  have h33 := (hb 33 (by norm_num)).2
  rw [ha] at h33
  norm_num at h33
  linarith

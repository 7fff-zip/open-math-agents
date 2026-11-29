import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic

/-!
The existing 16-label certificate isolates three possible witnesses when
there is a negative five-set and no positive five-set. A negative six-set
gives a witness directly. For the remaining (4,4) and (5,3) shapes, the
four subgoals separate the possible central packets.
-/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-- The central packet is all negative. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = false ∧ g 7 8 9 = false) → joined 4 4 ∨ joined 5 3

/-- The central packet is all positive. -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) → joined 4 4 ∨ joined 5 3

/-- Exactly one central sign differs from the other three. -/
def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 ≠ g 7 8 9 ∧ g 6 7 9 = g 6 8 9) → joined 4 4 ∨ joined 5 3

/-- The central packet consists of two signs of each type. -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 ≠ g 7 8 9 ∧ g 6 7 9 ≠ g 6 8 9) → joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2.H2 := by
  classical
  intro c1 c2 c3 c4 g
  dsimp only
  intro packet noPositive hasNegative
  let monoSix : Prop := ∃ A : Finset (Fin 16), A.card = 6 ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → g a b c = false
  by_cases six : monoSix
  · obtain ⟨A, size, turns⟩ := six
    have nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
    let lo := A.min' nonempty
    let hi := A.max' nonempty
    have hl : lo ∈ A := A.min'_mem nonempty
    have hh : hi ∈ A := A.max'_mem nonempty
    have bounds (x : Fin 16) (hx : x ∈ A) : lo ≤ x ∧ x ≤ hi :=
      ⟨A.min'_le x hx, A.le_max' x hx⟩
    have ord : lo < hi := by
      by_contra! rev
      have small : A ⊆ {lo} := by
        intro x hx
        obtain ⟨h1, h2⟩ := bounds x hx
        exact Finset.mem_singleton.mpr (le_antisymm (h2.trans rev) h1)
      have := Finset.card_le_card small
      simp only [Finset.card_singleton] at this
      omega
    refine ⟨lo, hi, A, {lo, hi}, ord, hl, by simp, hh, by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx
      apply bounds x
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hl
        · exact hh
    · intro a ha b hb c hc ab bc _
      exact turns a ha b hb c hc ab bc
    · intro a ha b hb c hc ab bc _
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        omega
    · simp [ord.ne, size]
  · let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
        (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
    let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
    have witness : joined 4 4 ∨ joined 5 3 := by
      by_cases ends : g 6 7 8 = g 7 8 9
      · rcases Bool.eq_false_or_eq_true (g 6 7 8) with first | first
        · exact c2 g packet noPositive hasNegative six ⟨first, ends.symm.trans first⟩
        · exact c1 g packet noPositive hasNegative six ⟨first, ends.symm.trans first⟩
      · by_cases middles : g 6 7 9 = g 6 8 9
        · exact c3 g packet noPositive hasNegative six ⟨ends, middles⟩
        · exact c4 g packet noPositive hasNegative six ⟨ends, middles⟩
    dsimp only [joined] at witness
    rcases witness with ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, neg, pos, ca, cb⟩ |
                        ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, neg, pos, ca, cb⟩ <;>
      exact ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, neg, pos, by omega⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1

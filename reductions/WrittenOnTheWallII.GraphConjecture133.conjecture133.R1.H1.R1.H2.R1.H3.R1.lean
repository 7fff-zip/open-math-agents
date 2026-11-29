import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1

/-!
Separate the short-path graphs dominated by an induced nine-cycle
from the remaining radius-at-least-three, gap-at-least-four step.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.radius.toNat + 4 ≤ G.path →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i))) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.radius.toNat + 4 ≤ G.path →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    ¬ (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i))) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 α instF instD instN G hc h4 hr hp hgap hlo hdegree
  by_cases h : (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i)))
  · exact h1 G hc h4 hr hp hgap hlo hdegree h
  · exact h2 G hc h4 hr hp hgap hlo hdegree h

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1

import OMAReductions.R_Green14_W_3_15_R1_H2_R1
import Mathlib

/-! Split the remaining first-red positions after a red midpoint (blue endpoint). -/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (r : Fin 217 → Bool) (p : Nat), 109 ≤ p → p ≤ 112 →
    r 108 = true → r (Fin.ofNat 217 p) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < p → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ (r : Fin 217 → Bool) (p : Nat), 113 ≤ p → p ≤ 116 →
    r 108 = true → r (Fin.ofNat 217 p) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < p → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ (r : Fin 217 → Bool) (p : Nat), 117 ≤ p → p ≤ 119 →
    r 108 = true → r (Fin.ofNat 217 p) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < p → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ (r : Fin 217 → Bool) (p : Nat), (p = 121 ∨ p = 123) →
    r 108 = true → r (Fin.ofNat 217 p) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < p → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1.H3 := by
  classical
  intro group1 group2 group3 group4 r midpoint not120 not122 noRed noBlue
  have any : ∃ p : Nat, 109 ≤ p ∧ p ≤ 123 ∧ r (Fin.ofNat 217 p) = true := by
    by_contra! allBlue
    apply noBlue 109 1 (by decide) (by decide)
    intro t
    have tb := t.isLt
    apply Bool.eq_false_of_not_eq_true
    exact allBlue ((109 : Fin 217).val + t.val * (1 : Fin 217).val)
      (by change 109 ≤ 109 + t.val * 1; omega) (by change 109 + t.val * 1 ≤ 123; omega)
  let p := Nat.find any
  obtain ⟨low, high, picked⟩ : 109 ≤ p ∧ p ≤ 123 ∧ r (Fin.ofNat 217 p) = true :=
    Nat.find_spec any
  have earlier : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false := by
    intro i afterMid beforeRed
    apply Bool.eq_false_of_not_eq_true
    intro red
    have index : Fin.ofNat 217 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact Nat.find_min any beforeRed ⟨by omega, by omega, index.symm ▸ red⟩
  have ne120 : p ≠ 120 := by
    intro is120
    rw [is120] at picked earlier
    exact not120 ⟨picked, earlier⟩
  have ne122 : p ≠ 122 := by
    intro is122
    rw [is122] at picked earlier
    exact not122 ⟨picked, earlier⟩
  by_cases upTo112 : p ≤ 112
  · exact group1 r p low upTo112 midpoint picked earlier noRed noBlue
  by_cases upTo116 : p ≤ 116
  · exact group2 r p (by omega) upTo116 midpoint picked earlier noRed noBlue
  by_cases upTo119 : p ≤ 119
  · exact group3 r p (by omega) upTo119 midpoint picked earlier noRed noBlue
  exact group4 r p (by omega) midpoint picked earlier noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1

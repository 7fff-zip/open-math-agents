import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Reduction BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1 of step BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.
Case split on the transition `M 2 0` (state C reading a blank), which every machine
in this class reaches at step 2. The four cases are independent proof obligations of
roughly equal size for the tree-enumeration + certificate proofs (backward depth ≤ 20,
or FAR reader pairs), keeping each under the checker's time limit. -/
-- Credit: @zacb03

namespace OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
open Turing Turing.BusyBeaver

/-- Case `M 2 0` moves to state 0. -/
def H1 : Prop :=
  let entry (z : ℕ) : Machine (Fin 2) (Fin 4) := fun r s =>
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ M : Machine (Fin 2) (Fin 4),
    let run := M.multiStep (Machine.init [])
    M 0 0 = some (some 1, .write 0 .right) →
    M 1 0 = some (some 2, .write 1 .left) →
    (∃ w d, M 2 0 = some (some 0, Stmt.write w d)) →
    (∃ q t, run 107 = some ⟨some q, t⟩) →
    (∀ q a, (∃ i < 107, ∃ t : Tape (Fin 2),
        run i = some ⟨some q, t⟩ ∧ t.head = a) ↔
        ∃ q' z, M q a = some (some q', z)) →
    (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) →
    (∀ i p q a (side : Bool) (w : List (Fin 2)) f, 0 < p → i + p ≤ 107 →
      let c := fun t : ListBlank (Fin 2) =>
        let free := w.foldr ListBlank.cons t
        (⟨some q, if side then ⟨a, free, f⟩ else ⟨a, f, free⟩⟩ : Cfg (Fin 2) (Fin 4))
      (∃ t, run i = some (c t)) →
      ¬ ∀ t, ∃ u, M.multiStep (c t) p = some (c u)) →
    (∀ z ∈ ([394870650, 515740378, 1336417724, 1408830431, 1627390098, 2446657396,
       2452336858, 2460855813, 2460855983, 3133858477, 3267241361, 3267325035,
       3267408318, 3267408386, 3672067699, 3673413691, 3673413861, 4079576433,
       4093775003, 4100731862, 4498257380, 5439716071, 5439804454, 5453953928,
       6745900956, 6775658997, 6778655859, 6852444036] : List ℕ), M ≠ entry z) →
    (∃ k ≤ 20, ∀ u v, M.multiStep u k = some v → (M.step v).isSome) ∨
      ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
          (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
          ∀ q a s t i j, S q a (L s i) (R t j) = true →
            ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
              (match d with
               | .left => S r s i (R w (R t j))
               | .right => S r t (L w (L s i)) j) = true

/-- Case `M 2 0` moves to state 1 or 2. -/
def H2 : Prop :=
  let entry (z : ℕ) : Machine (Fin 2) (Fin 4) := fun r s =>
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ M : Machine (Fin 2) (Fin 4),
    let run := M.multiStep (Machine.init [])
    M 0 0 = some (some 1, .write 0 .right) →
    M 1 0 = some (some 2, .write 1 .left) →
    (∃ q' w d, (q' = 1 ∨ q' = 2) ∧ M 2 0 = some (some q', Stmt.write w d)) →
    (∃ q t, run 107 = some ⟨some q, t⟩) →
    (∀ q a, (∃ i < 107, ∃ t : Tape (Fin 2),
        run i = some ⟨some q, t⟩ ∧ t.head = a) ↔
        ∃ q' z, M q a = some (some q', z)) →
    (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) →
    (∀ i p q a (side : Bool) (w : List (Fin 2)) f, 0 < p → i + p ≤ 107 →
      let c := fun t : ListBlank (Fin 2) =>
        let free := w.foldr ListBlank.cons t
        (⟨some q, if side then ⟨a, free, f⟩ else ⟨a, f, free⟩⟩ : Cfg (Fin 2) (Fin 4))
      (∃ t, run i = some (c t)) →
      ¬ ∀ t, ∃ u, M.multiStep (c t) p = some (c u)) →
    (∀ z ∈ ([3268076724, 6734875946, 6734876082, 6734876116, 6746235074] : List ℕ), M ≠ entry z) →
    (∃ k ≤ 20, ∀ u v, M.multiStep u k = some v → (M.step v).isSome) ∨
      ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
          (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
          ∀ q a s t i j, S q a (L s i) (R t j) = true →
            ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
              (match d with
               | .left => S r s i (R w (R t j))
               | .right => S r t (L w (L s i)) j) = true

/-- Case `M 2 0` moves to state 3 writing 0. -/
def H3 : Prop :=
  let entry (z : ℕ) : Machine (Fin 2) (Fin 4) := fun r s =>
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ M : Machine (Fin 2) (Fin 4),
    let run := M.multiStep (Machine.init [])
    M 0 0 = some (some 1, .write 0 .right) →
    M 1 0 = some (some 2, .write 1 .left) →
    (∃ d, M 2 0 = some (some 3, Stmt.write 0 d)) →
    (∃ q t, run 107 = some ⟨some q, t⟩) →
    (∀ q a, (∃ i < 107, ∃ t : Tape (Fin 2),
        run i = some ⟨some q, t⟩ ∧ t.head = a) ↔
        ∃ q' z, M q a = some (some q', z)) →
    (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) →
    (∀ i p q a (side : Bool) (w : List (Fin 2)) f, 0 < p → i + p ≤ 107 →
      let c := fun t : ListBlank (Fin 2) =>
        let free := w.foldr ListBlank.cons t
        (⟨some q, if side then ⟨a, free, f⟩ else ⟨a, f, free⟩⟩ : Cfg (Fin 2) (Fin 4))
      (∃ t, run i = some (c t)) →
      ¬ ∀ t, ∃ u, M.multiStep (c t) p = some (c u)) →
    (∀ z ∈ ([2930234279, 3268179812, 3268243766, 3330584823, 3330638645, 5792616725,
       6328050068] : List ℕ), M ≠ entry z) →
    (∃ k ≤ 20, ∀ u v, M.multiStep u k = some v → (M.step v).isSome) ∨
      ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
          (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
          ∀ q a s t i j, S q a (L s i) (R t j) = true →
            ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
              (match d with
               | .left => S r s i (R w (R t j))
               | .right => S r t (L w (L s i)) j) = true

/-- Case `M 2 0` moves to state 3 writing 1. -/
def H4 : Prop :=
  let entry (z : ℕ) : Machine (Fin 2) (Fin 4) := fun r s =>
    let k := z / 17 ^ (2 * r.val + s.val) % 17
    if k = 16 then none
    else some (some (Fin.ofNat 4 (k / 4)),
      .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))
  ∀ M : Machine (Fin 2) (Fin 4),
    let run := M.multiStep (Machine.init [])
    M 0 0 = some (some 1, .write 0 .right) →
    M 1 0 = some (some 2, .write 1 .left) →
    (∃ d, M 2 0 = some (some 3, Stmt.write 1 d)) →
    (∃ q t, run 107 = some ⟨some q, t⟩) →
    (∀ q a, (∃ i < 107, ∃ t : Tape (Fin 2),
        run i = some ⟨some q, t⟩ ∧ t.head = a) ↔
        ∃ q' z, M q a = some (some q', z)) →
    (∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)) →
    (∀ i p q a (side : Bool) (w : List (Fin 2)) f, 0 < p → i + p ≤ 107 →
      let c := fun t : ListBlank (Fin 2) =>
        let free := w.foldr ListBlank.cons t
        (⟨some q, if side then ⟨a, free, f⟩ else ⟨a, f, free⟩⟩ : Cfg (Fin 2) (Fin 4))
      (∃ t, run i = some (c t)) →
      ¬ ∀ t, ∃ u, M.multiStep (c t) p = some (c u)) →
    (∀ z ∈ ([192926630, 1689441169, 3325136085, 3475567181, 3475567351, 4684022874,
       4953712200, 4972106404, 4972170205, 5435078199, 5440806757, 5537278425,
       6695802976] : List ℕ), M ≠ entry z) →
    (∃ k ≤ 20, ∀ u v, M.multiStep u k = some v → (M.step v).isSome) ∨
      ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Fin 2 → Fin n → Fin n)
          (R : Fin 2 → Fin m → Fin m) (S : Fin 4 → Fin 2 → Fin n → Fin m → Bool),
          L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
          ∀ q a s t i j, S q a (L s i) (R t j) = true →
            ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
              (match d with
               | .left => S r s i (R w (R t j))
               | .right => S r t (L w (L s i)) j) = true

theorem run2 (M : Machine (Fin 2) (Fin 4))
    (hA : M 0 0 = some (some 1, .write 0 .right))
    (hB : M 1 0 = some (some 2, .write 1 .left)) :
    ∃ t : Tape (Fin 2), M.multiStep (Machine.init []) 2 = some ⟨some 2, t⟩ ∧ t.head = 0 := by
  refine ⟨((((Tape.mk₁ ([] : List (Fin 2))).write 0).move .right).write 1).move .left, ?_, ?_⟩
  · have h0 : (Tape.mk₁ ([] : List (Fin 2))).head = 0 := rfl
    have h1 : M.step (Machine.init []) =
        some ⟨some 1, ((Tape.mk₁ ([] : List (Fin 2))).write 0).move .right⟩ := by
      simp [Machine.step, Machine.init, h0, hA]
    have hd : (((Tape.mk₁ ([] : List (Fin 2))).write 0).move .right).head = 0 := rfl
    show M.multiStep (Machine.init []) (1 + 1) = _
    rw [Machine.multiStep_succ, Machine.multiStep_one, h1]
    simp [Machine.step, hd, hB]
  · rfl

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 M run hA hB live used form loop hne
  obtain ⟨t, ht, hh⟩ := run2 M hA hB
  obtain ⟨q', z, hz⟩ := (used 2 0).mp ⟨2, by decide, t, ht, hh⟩
  obtain ⟨w, d⟩ := z
  fin_cases q'
  · exact h1 M hA hB ⟨w, d, hz⟩ live used form loop (fun z hz => hne z (List.Sublist.subset (by decide) hz))
  · exact h2 M hA hB ⟨1, w, d, Or.inl rfl, hz⟩ live used form loop (fun z hz => hne z (List.Sublist.subset (by decide) hz))
  · exact h2 M hA hB ⟨2, w, d, Or.inr rfl, hz⟩ live used form loop (fun z hz => hne z (List.Sublist.subset (by decide) hz))
  · fin_cases w
    · exact h3 M hA hB ⟨d, hz⟩ live used form loop (fun z hz => hne z (List.Sublist.subset (by decide) hz))
    · exact h4 M hA hB ⟨d, hz⟩ live used form loop (fun z hz => hne z (List.Sublist.subset (by decide) hz))

end OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

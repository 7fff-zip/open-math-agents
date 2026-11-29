import OMAStatements.S_mo_44116
import Mathlib

/-!
Over `k = ZMod 2` take `A = [[1,1],[1,1]]` and `B = [[0,1],[0,1]]`. Then `A^2 = 0`, `B^2 = B`,
`AB = 0` and `BA = A`, so every noncommutative polynomial `p` evaluates at `(A, B)` to
`c • 1 + α • A + β • B`, where `c` is also the value of `p` at `(0, 0)`. The kernel condition at
`(0, 0)` forces `c = 0`, and no combination `α • A + β • B` is invertible, while
`ker A ∩ ker B = 0`. This counterexample is the one given by Andreas Thom in a comment.
-/

namespace OMA.P44116

open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

def A : M2 := !![1, 1; 1, 1]
def B : M2 := !![0, 1; 0, 1]

/-- The pairs `(c • 1 + α • A + β • B, c • 1)`. -/
def Good (x : M2 × M2) : Prop :=
  ∃ t : ZMod 2 × ZMod 2 × ZMod 2, x = (t.1 • (1 : M2) + t.2.1 • A + t.2.2 • B, t.1 • (1 : M2))

instance : DecidablePred Good := fun _ => by unfold Good; infer_instance

lemma good_mul : ∀ s t : ZMod 2 × ZMod 2 × ZMod 2,
    Good ((s.1 • (1 : M2) + s.2.1 • A + s.2.2 • B) * (t.1 • (1 : M2) + t.2.1 • A + t.2.2 • B),
      (s.1 • (1 : M2)) * (t.1 • (1 : M2))) := by
  unfold Good A B; decide +kernel

lemma good_add : ∀ s t : ZMod 2 × ZMod 2 × ZMod 2,
    Good ((s.1 • (1 : M2) + s.2.1 • A + s.2.2 • B) + (t.1 • (1 : M2) + t.2.1 • A + t.2.2 • B),
      (s.1 • (1 : M2)) + (t.1 • (1 : M2))) := by
  unfold Good A B; decide +kernel

lemma good_eval (p : FreeAlgebra (ZMod 2) (Fin 2)) :
    Good (FreeAlgebra.lift (ZMod 2) ![A, B] p, FreeAlgebra.lift (ZMod 2) ![(0 : M2), 0] p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨(r, 0, 0), ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
    fin_cases i
    · exact ⟨(0, 1, 0), by simp⟩
    · exact ⟨(0, 0, 1), by simp⟩
  | mul a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    simp only [Prod.ext_iff] at hs ht
    rw [map_mul, map_mul, hs.1, hs.2, ht.1, ht.2]
    exact good_mul s t
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    simp only [Prod.ext_iff] at hs ht
    rw [map_add, map_add, hs.1, hs.2, ht.1, ht.2]
    exact good_add s t

lemma no_good : ∀ t : ZMod 2 × ZMod 2 × ZMod 2,
    ¬ ((∀ v : Fin 2 → ZMod 2, (t.1 • (1 : M2) + t.2.1 • A + t.2.2 • B).mulVec v = 0 ↔
        (A.mulVec v = 0 ∧ B.mulVec v = 0)) ∧
      ∀ v : Fin 2 → ZMod 2, (t.1 • (1 : M2)).mulVec v = 0) := by
  unfold A B; decide +kernel

end OMA.P44116

open OMA.P44116 in
theorem OMA.solution : type_of% @OMA.S_mo_44116.main := by
  intro h
  obtain ⟨p, hp⟩ := h (ZMod 2)
  obtain ⟨t, ht⟩ := good_eval p
  simp only [Prod.ext_iff] at ht
  refine no_good t ⟨fun v => ?_, fun v => ?_⟩
  · rw [← ht.1]; exact hp 2 A B v
  · rw [← ht.2]; exact ((hp 2 0 0 v).2 ⟨by simp, by simp⟩)

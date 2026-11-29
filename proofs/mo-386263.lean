import OMAStatements.S_mo_386263
import Mathlib

namespace MO386263

open OMA.S_mo_386263

/-- A finite digraph has no directed cycle iff every nonempty vertex set contains a vertex with
no arc entering it from inside the set. -/
lemma acyclic_iff {α : Type} [Fintype α] (R : α → α → Prop) :
    (¬ ∃ v, Relation.TransGen R v v) ↔
      ∀ T : Finset α, T.Nonempty → ∃ v ∈ T, ∀ u ∈ T, ¬ R u v := by
  classical
  constructor
  · intro h T hT
    have : IsTrans α (Relation.TransGen R) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
    have : Std.Irrefl (Relation.TransGen R) := ⟨fun a ha => h ⟨a, ha⟩⟩
    have wf := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen R)
    obtain ⟨v, hv, hmin⟩ := wf.has_min (↑T : Set α) (Finset.coe_nonempty.mpr hT)
    exact ⟨v, hv, fun u hu hr => hmin u hu (Relation.TransGen.single hr)⟩
  · rintro h ⟨v, hv⟩
    obtain ⟨u, hu, hsrc⟩ := h (Finset.univ.filter
      (fun u => Relation.TransGen R v u ∧ Relation.TransGen R u v)) ⟨v, by simp [hv]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨u', hvu', hu'u⟩ := Relation.TransGen.tail'_iff.mp hu.1
    exact hsrc u' (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Relation.TransGen.trans_left hv hvu', Relation.TransGen.head hu'u hu.2⟩) hu'u

abbrev C := Fin 4 × Fin 3

/-- The counterexample of the accepted answer: the triangular bipyramid with equator `014` and
apices `2, 3`, edges `12, 14, 34` doubled, black faces `012, 124, 134, 034`. -/
def tri : Fin 4 → Fin 3 → Fin (4 + 1) := ![![0, 2, 1], ![1, 2, 4], ![1, 4, 3], ![0, 3, 4]]

def rotFun : C → C := fun c =>
  (![![((3 : Fin 4), (0 : Fin 3)), (1, 1), (1, 0)], ![(2, 0), (0, 1), (3, 2)],
    ![(0, 2), (1, 2), (3, 1)], ![(0, 0), (2, 2), (2, 1)]] : Fin 4 → Fin 3 → C) c.1 c.2

lemma rotFun_bij : Function.Bijective rotFun := by decide

noncomputable def rot : Equiv.Perm C := Equiv.ofBijective rotFun rotFun_bij

lemma rot_apply (c : C) : rot c = rotFun c := rfl

def wFun : C → Fin (4 + 1) := fun c =>
  (![![0, 1, 2], ![1, 0, 3], ![3, 4, 2], ![2, 4, 0]] : Fin 4 → Fin 3 → Fin (4 + 1)) c.1 c.2

lemma rot_pow_apply (k : ℕ) (c : C) : (rot ^ k) c = rotFun^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, rot_apply, Function.iterate_succ_apply]

def phiFun : C → C := fun c => rotFun (c.1, c.2 + 1)

lemma phi_apply (c : C) : (rot * next 4) c = phiFun c := by
  rw [Equiv.Perm.mul_apply, rot_apply]
  revert c
  decide

lemma phi_pow_apply (k : ℕ) (c : C) : ((rot * next 4) ^ k) c = phiFun^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, phi_apply, Function.iterate_succ_apply]

lemma planar : IsPlanarCheckerboard 4 tri rot := by
  refine ⟨by decide, by decide, fun c => ?_, fun c d hcd => ?_, fun v => ?_, ⟨wFun, by decide,
    fun c => ?_, fun c d hcd => ?_⟩⟩
  · rw [rot_apply]; revert c; decide
  · have key : ∀ c d : C, tail tri c = tail tri d → ∃ k : Fin 3, rotFun^[k] c = d := by decide
    obtain ⟨k, hk⟩ := key c d hcd
    exact ⟨k, by rw [rot_pow_apply]; exact hk⟩
  · have e : ∀ c : C, (fun a b => ∃ c, (tail tri c = a ∧ head tri c = b) ∨
        (tail tri c = b ∧ head tri c = a)) (tail tri c) (head tri c) :=
      fun c => ⟨c, Or.inl ⟨rfl, rfl⟩⟩
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single (e (0, 0))).tail (e (0, 1))
    · exact Relation.ReflTransGen.single (e (0, 0))
    · exact Relation.ReflTransGen.single (e (3, 0))
    · exact (Relation.ReflTransGen.single (e (0, 0))).tail (e (1, 1))
  · rw [phi_apply]; revert c; decide
  · have key : ∀ c d : C, wFun c = wFun d → ∃ k : Fin 4, phiFun^[k] c = d := by decide
    obtain ⟨k, hk⟩ := key c d hcd
    exact ⟨k, by rw [phi_pow_apply]; exact hk⟩

def P' (S : Finset C) : Prop :=
  (∀ v : Fin (4 + 1), v ≠ 0 → (S.filter (fun c => head tri c = v)).card = 1) ∧
  (∀ T : Finset (Fin (4 + 1)), T.Nonempty → ∃ v ∈ T, ∀ u ∈ T,
    ¬ ∃ c ∈ S, tail tri c = u ∧ head tri c = v)

instance : DecidablePred P' := fun S => by unfold P'; infer_instance

lemma tree_iff (S : Finset C) : IsRootedTree tri S ↔ P' S := by
  unfold IsRootedTree P'
  rw [acyclic_iff]
  exact and_comm

set_option maxRecDepth 100000 in
lemma count_P' : (Finset.univ.filter P').card = 16 := by decide +kernel

lemma count : Nat.card {S : Finset C // IsRootedTree tri S} = 16 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight tree_iff), Nat.card_eq_fintype_card,
    Fintype.card_subtype, count_P']

theorem disproof : ¬ (type_of% @OMA.S_mo_386263.main) := by
  intro h
  have := h 4 (by decide) tri rot planar
  rw [count] at this
  exact absurd this (by decide)

end MO386263

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386263.main) := MO386263.disproof

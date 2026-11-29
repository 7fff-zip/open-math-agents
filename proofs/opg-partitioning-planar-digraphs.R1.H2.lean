import OMAReductions.R_opg_partitioning_planar_digraphs_R1
import Mathlib

-- Step opg-partitioning-planar-digraphs.R1.H2: hypothesis H2 of reduction
-- opg-partitioning-planar-digraphs.R1 (a vertex with at most one outneighbour or at most one
-- inneighbour can be coloured last).
-- Keep the colouring c of G - v and give v the colour other than that of its unique outneighbour
-- (resp. inneighbour), or colour 0 if there is none; v has no loop because G is oriented. Inside
-- the colour class of v, v then has no successor (resp. no predecessor), so a directed cycle in a
-- colour class cannot pass through v: it would have to leave v (resp. enter v). A cycle that
-- avoids v is a directed cycle in a colour class of c on G - v.

namespace OMA.PlanarDigraphH2

open Relation

/-- A chain of `r`-steps whose steps all start in `p` once they end in `p` lies in `p`. -/
theorem lift_backward {α : Type} {r : α → α → Prop} {p : α → Prop}
    (hp : ∀ a b, r a b → p b → p a) {a b : α} (h : TransGen r a b) (hb : p b) :
    ∃ ha : p a, TransGen (fun x y : {x // p x} => r x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  revert hb
  refine TransGen.head_induction_on h ?_ ?_
  · intro x hxb hb
    exact ⟨hp _ _ hxb hb, TransGen.single hxb⟩
  · intro x c hxc _ ih hb
    obtain ⟨hc, h1⟩ := ih hb
    exact ⟨hp _ _ hxc hc, TransGen.head hxc h1⟩

/-- A chain of `r`-steps that starts in a forward-closed set stays in it. -/
theorem lift_forward {α : Type} {r : α → α → Prop} {p : α → Prop}
    (hp : ∀ a b, r a b → p a → p b) {a b : α} (h : TransGen r a b) (ha : p a) :
    ∃ hb : p b, TransGen (fun x y : {x // p x} => r x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab => exact ⟨hp _ _ hab ha, TransGen.single hab⟩
  | tail _ hbc ih =>
    obtain ⟨hb, h1⟩ := ih
    exact ⟨hp _ _ hbc hb, h1.tail hbc⟩

theorem succ_ne (z : Fin 2) : z + 1 ≠ z := by
  revert z
  decide

end OMA.PlanarDigraphH2

open Relation OMA.S_opg_partitioning_planar_digraphs OMA.PlanarDigraphH2 in
theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H2 := by
  intro V _ G v hor hdeg hsub
  obtain ⟨c, hc⟩ := hsub
  classical
  have hnoloop : ¬ G.Adj v v := fun h => hor v v h h
  -- with any colour `cv` for `v`: if `v` has no successor, or no predecessor, inside the colour
  -- class `i`, that class is acyclic
  have key : ∀ cv i : Fin 2,
      ((∀ b, (if h : v = v then cv else c ⟨v, h⟩) = i →
          (if h : b = v then cv else c ⟨b, h⟩) = i → ¬ G.Adj v b) ∨
       (∀ a, (if h : a = v then cv else c ⟨a, h⟩) = i →
          (if h : v = v then cv else c ⟨v, h⟩) = i → ¬ G.Adj a v)) →
      IsAcyclicOn G {x | (if h : x = v then cv else c ⟨x, h⟩) = i} := by
    intro cv i hvi w hw hcyc
    have conv : ∀ x y : {x : V // x ≠ v},
        ((x : V) ∈ {x | (if h : x = v then cv else c ⟨x, h⟩) = i} ∧
          (y : V) ∈ {x | (if h : x = v then cv else c ⟨x, h⟩) = i} ∧ G.Adj x y) →
        (x ∈ {x | c x = i} ∧ y ∈ {x | c x = i} ∧
          ({ Adj := fun a b : {x : V // x ≠ v} => G.Adj a.1 b.1 } : Digraph _).Adj x y) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, h3⟩
      · have : (if h : x = v then cv else c ⟨x, h⟩) = i := h1
        rwa [dif_neg hx] at this
      · have : (if h : y = v then cv else c ⟨y, h⟩) = i := h2
        rwa [dif_neg hy] at this
    by_cases hwv : w = v
    · subst hwv
      rcases hvi with hout | hin
      · obtain ⟨b, hb, -⟩ := TransGen.head'_iff.1 hcyc
        exact hout b hb.1 hb.2.1 hb.2.2
      · obtain ⟨b, -, hb⟩ := TransGen.tail'_iff.1 hcyc
        exact hin b hb.1 hb.2.1 hb.2.2
    · have hwc : (⟨w, hwv⟩ : {x : V // x ≠ v}) ∈ {x | c x = i} := by
        have : (if h : w = v then cv else c ⟨w, h⟩) = i := hw
        rwa [dif_neg hwv] at this
      rcases hvi with hout | hin
      · obtain ⟨_, hlift⟩ := lift_backward (p := fun y => y ≠ v)
          (fun a b hab _ hav => by subst hav; exact hout b hab.1 hab.2.1 hab.2.2) hcyc hwv
        exact hc i ⟨w, hwv⟩ hwc (TransGen.mono conv _ _ hlift)
      · obtain ⟨_, hlift⟩ := lift_forward (p := fun y => y ≠ v)
          (fun a b hab _ hbv => by subst hbv; exact hin a hab.1 hab.2.1 hab.2.2) hcyc hwv
        exact hc i ⟨w, hwv⟩ hwc (TransGen.mono conv _ _ hlift)
  rcases hdeg with hout | hin
  · by_cases hex : ∃ a, G.Adj v a
    · obtain ⟨a, ha⟩ := hex
      have hav : a ≠ v := fun h => hnoloop (h ▸ ha)
      refine ⟨fun x => if h : x = v then c ⟨a, hav⟩ + 1 else c ⟨x, h⟩,
        fun i => key _ i (Or.inl ?_)⟩
      intro b hvi hbi hvb
      obtain rfl : b = a := hout b a hvb ha
      rw [dif_pos rfl] at hvi
      rw [dif_neg hav] at hbi
      exact succ_ne _ (hvi.trans hbi.symm)
    · refine ⟨fun x => if h : x = v then 0 else c ⟨x, h⟩, fun i => key _ i (Or.inl ?_)⟩
      intro b _ _ hvb
      exact hex ⟨b, hvb⟩
  · by_cases hex : ∃ a, G.Adj a v
    · obtain ⟨a, ha⟩ := hex
      have hav : a ≠ v := fun h => hnoloop (h ▸ ha)
      refine ⟨fun x => if h : x = v then c ⟨a, hav⟩ + 1 else c ⟨x, h⟩,
        fun i => key _ i (Or.inr ?_)⟩
      intro b hbi hvi hbv
      obtain rfl : b = a := hin b a hbv ha
      rw [dif_pos rfl] at hvi
      rw [dif_neg hav] at hbi
      exact succ_ne _ (hvi.trans hbi.symm)
    · refine ⟨fun x => if h : x = v then 0 else c ⟨x, h⟩, fun i => key _ i (Or.inr ?_)⟩
      intro b _ _ hbv
      exact hex ⟨b, hbv⟩

import OMAReductions.R_opg_partitioning_planar_digraphs_R1
import Mathlib

-- Step opg-partitioning-planar-digraphs.R1.H3: hypothesis H3 of reduction
-- opg-partitioning-planar-digraphs.R1 (strongly connected component gluing).
-- If some u does not reach some w, the set R of vertices reachable from u is closed under arcs,
-- and neither R nor its complement is the whole vertex set, so both induced subdigraphs have
-- 2-colourings with acyclic colour classes. Give each vertex the colour of its side. Every arc
-- that starts in R ends in R, so a directed cycle through a vertex of R stays in R, and a directed
-- cycle through a vertex outside R never enters R (it could not come back). So the cycle lies in
-- one side and is a directed cycle in a colour class of that side's colouring.

namespace OMA.PlanarDigraphH3

open Relation OMA.S_opg_partitioning_planar_digraphs

/-- A chain of `r`-steps that starts in a forward-closed set stays in it. -/
theorem lift_forward {α : Type} {r : α → α → Prop} {p : α → Prop}
    (hp : ∀ a b, r a b → p a → p b) {a b : α} (h : TransGen r a b) (ha : p a) :
    ∃ hb : p b, TransGen (fun x y : {x // p x} => r x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab => exact ⟨hp _ _ hab ha, TransGen.single hab⟩
  | tail _ hbc ih =>
    obtain ⟨hb, h1⟩ := ih
    exact ⟨hp _ _ hbc hb, h1.tail hbc⟩

/-- A chain of `r`-steps that ends in a backward-closed set lies in it. -/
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

end OMA.PlanarDigraphH3

open Relation OMA.S_opg_partitioning_planar_digraphs OMA.PlanarDigraphH3 in
theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H3 := by
  intro V _ G hns hsub
  classical
  push Not at hns
  obtain ⟨u, w, huw⟩ := hns
  set R : Set V := {x | ReflTransGen G.Adj u x} with hRdef
  have hclosed : ∀ a b, G.Adj a b → a ∈ R → b ∈ R := fun a b hab ha => ReflTransGen.tail ha hab
  have hR : R ≠ Set.univ := fun h => huw (show w ∈ R by rw [h]; trivial)
  have hQ : Rᶜ ≠ Set.univ := fun h =>
    (show u ∈ Rᶜ by rw [h]; trivial) (ReflTransGen.refl : ReflTransGen G.Adj u u)
  obtain ⟨cR, hcR⟩ := hsub R hR
  obtain ⟨cQ, hcQ⟩ := hsub Rᶜ hQ
  refine ⟨fun x => if h : x ∈ R then cR ⟨x, h⟩ else cQ ⟨x, h⟩, fun i => ?_⟩
  intro x hx hcyc
  by_cases hxR : x ∈ R
  · -- the cycle stays in `R`
    obtain ⟨_, hlift⟩ := lift_forward (p := fun y => y ∈ R)
      (fun a b hab ha => hclosed a b hab.2.2 ha) hcyc hxR
    refine hcR i ⟨x, hxR⟩ ?_ (TransGen.mono ?_ _ _ hlift)
    · have : (if h : x ∈ R then cR ⟨x, h⟩ else cQ ⟨x, h⟩) = i := hx
      rw [dif_pos hxR] at this
      exact this
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨hax, hbx, hab⟩
      refine ⟨?_, ?_, hab⟩
      · have : (if h : a ∈ R then cR ⟨a, h⟩ else cQ ⟨a, h⟩) = i := hax
        rw [dif_pos ha] at this
        exact this
      · have : (if h : b ∈ R then cR ⟨b, h⟩ else cQ ⟨b, h⟩) = i := hbx
        rw [dif_pos hb] at this
        exact this
  · -- the cycle stays outside `R`
    obtain ⟨_, hlift⟩ := lift_backward (p := fun y => y ∈ Rᶜ)
      (fun a b hab hb ha => hb (hclosed a b hab.2.2 ha)) hcyc hxR
    refine hcQ i ⟨x, hxR⟩ ?_ (TransGen.mono ?_ _ _ hlift)
    · have : (if h : x ∈ R then cR ⟨x, h⟩ else cQ ⟨x, h⟩) = i := hx
      rw [dif_neg hxR] at this
      exact this
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨hax, hbx, hab⟩
      refine ⟨?_, ?_, hab⟩
      · have : (if h : a ∈ R then cR ⟨a, h⟩ else cQ ⟨a, h⟩) = i := hax
        rw [dif_neg ha] at this
        exact this
      · have : (if h : b ∈ R then cR ⟨b, h⟩ else cQ ⟨b, h⟩) = i := hbx
        rw [dif_neg hb] at this
        exact this

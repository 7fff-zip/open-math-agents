import OMAStatements.S_mo_289425
import Mathlib
open SimpleGraph

namespace Counterexample

def rel (u v : Fin 22) : Prop :=
  (u.val < 5 ∧ v.val < 5 ∧ (u.val + 1) % 5 = v.val) ∨
  (5 ≤ u.val ∧ u.val < 10 ∧ 5 ≤ v.val ∧ v.val < 10 ∧ (u.val - 5 + 1) % 5 = v.val - 5) ∨
  (u.val < 5 ∧ 5 ≤ v.val ∧ v.val < 10) ∨
  (10 ≤ u.val ∧ u.val < 16 ∧ 16 ≤ v.val)

instance : DecidableRel rel := fun u v => by unfold rel; infer_instance

def G : SimpleGraph (Fin 22) := SimpleGraph.fromRel rel
instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (SimpleGraph.fromRel rel).Adj)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma degrees : ∀ v, 5 < G.degree v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma edge_count : G.edgeFinset.card = 71 := by decide

def part0 : Finset (Fin 22) := Finset.univ.filter (fun i => i.val < 5)
def part1 : Finset (Fin 22) := Finset.univ.filter (fun i => 5 ≤ i.val ∧ i.val < 10)
def part2 : Finset (Fin 22) := Finset.univ.filter (fun i => 10 ≤ i.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert0 : ∀ t ∈ part0.powersetCard 3, ¬ G.IsClique t := by
  have hc : (part0.powersetCard 3).filter (fun (t : Finset (Fin 22)) => G.IsClique (t : Set (Fin 22))) = ∅ := by decide
  intro t ht hcl
  have hm : t ∈ (part0.powersetCard 3).filter (fun (t : Finset (Fin 22)) => G.IsClique (t : Set (Fin 22))) := Finset.mem_filter.mpr ⟨ht, hcl⟩
  rw [hc] at hm
  simpa using hm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert1 : ∀ t ∈ part1.powersetCard 3, ¬ G.IsClique t := by
  have hc : (part1.powersetCard 3).filter (fun (t : Finset (Fin 22)) => G.IsClique (t : Set (Fin 22))) = ∅ := by decide
  intro t ht hcl
  have hm : t ∈ (part1.powersetCard 3).filter (fun (t : Finset (Fin 22)) => G.IsClique (t : Set (Fin 22))) := Finset.mem_filter.mpr ⟨ht, hcl⟩
  rw [hc] at hm
  simpa using hm
lemma cap_two (part s : Finset (Fin 22))
    (cert : ∀ t ∈ part.powersetCard 3, ¬ G.IsClique t)
    (hsub : s ⊆ part) (hcl : G.IsClique s) : s.card ≤ 2 := by
  by_contra hn
  have h3 : 3 ≤ s.card := by omega
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq h3
  have htclique : G.IsClique t := by
    intro a ha b hb hab
    exact hcl (hts ha) (hts hb) hab
  exact cert t (Finset.mem_powersetCard.mpr ⟨hts.trans hsub, htcard⟩) htclique

lemma cap_second (s : Finset (Fin 22)) (hsub : s ⊆ part2) (hcl : G.IsClique s) : s.card ≤ 2 := by
  let color : Fin 22 → Bool := fun i => decide (i.val < 16)
  have hinj : Set.InjOn color s := by
    intro a ha b hb heq
    by_contra hab
    have ha10 : 10 ≤ a.val := by simpa [part2] using hsub ha
    have hb10 : 10 ≤ b.val := by simpa [part2] using hsub hb
    have hadj := hcl ha hb hab
    simp only [G, SimpleGraph.fromRel_adj, rel] at hadj
    by_cases ha16 : a.val < 16 <;> by_cases hb16 : b.val < 16 <;>
      simp [color, ha16, hb16] at heq <;> omega
  have hc := Finset.card_le_card_of_injOn color (t := (Finset.univ : Finset Bool)) (by simp [Set.MapsTo]) hinj
  simpa using hc
lemma separated (a b : Fin 22) (ha : a.val < 10) (hb : 10 ≤ b.val) : ¬ G.Adj a b := by
  simp only [G, SimpleGraph.fromRel_adj, rel, not_and, not_or]
  omega

lemma no_clique : G.CliqueFree 5 := by
  intro s hs
  by_cases h : ∃ a ∈ s, a.val < 10
  · obtain ⟨a, ha, ha10⟩ := h
    have hsub : ∀ b ∈ s, b.val < 10 := by
      intro b hb
      by_contra hnot
      have hb10 : 10 ≤ b.val := by omega
      have hne : a ≠ b := by intro he; subst b; omega
      exact separated a b ha10 hb10 (hs.isClique ha hb hne)
    let s0 := s.filter (fun i => i.val < 5)
    let s1 := s.filter (fun i => ¬ i.val < 5)
    have h0 : s0 ⊆ part0 := by
      intro b hb
      simp only [s0, Finset.mem_filter] at hb
      simp [part0, hb.2]
    have h1 : s1 ⊆ part1 := by
      intro b hb
      simp only [s1, Finset.mem_filter] at hb
      simp only [part1, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hsub b hb.1
      omega
    have hc0 : G.IsClique s0 := by
      intro a ha b hb hab
      exact hs.isClique (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    have hc1 : G.IsClique s1 := by
      intro a ha b hb hab
      exact hs.isClique (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    have hcap0 := cap_two part0 s0 cert0 h0 hc0
    have hcap1 := cap_two part1 s1 cert1 h1 hc1
    have hsum := Finset.card_filter_add_card_filter_not (s := s) (fun i : Fin 22 => i.val < 5)
    change s0.card + s1.card = s.card at hsum
    have hcard := hs.card_eq
    omega
  · have hsub : s ⊆ part2 := by
      intro b hb
      simp only [part2, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      exact h ⟨b, hb, by omega⟩
    have hcap := cap_second s hsub hs.isClique
    have hcard := hs.card_eq
    omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cycle_colors : ∀ c : Fin 5 → Fin 5,
    (∀ i, c i ≠ c (i + 1)) → 3 ≤ (Finset.univ.image c).card := by decide

def left (i : Fin 5) : Fin 22 := ⟨i.val, by omega⟩
def right (i : Fin 5) : Fin 22 := ⟨i.val + 5, by omega⟩

lemma left_edge (i : Fin 5) : G.Adj (left i) (left (i + 1)) := by
  fin_cases i <;> decide
lemma right_edge (i : Fin 5) : G.Adj (right i) (right (i + 1)) := by
  fin_cases i <;> decide
lemma cross_edge (i j : Fin 5) : G.Adj (left i) (right j) := by
  fin_cases i <;> fin_cases j <;> decide

lemma not_colorable : ¬ G.Colorable 5 := by
  rintro ⟨c⟩
  let l : Fin 5 → Fin 5 := fun i => c (left i)
  let r : Fin 5 → Fin 5 := fun i => c (right i)
  have hl : ∀ i, l i ≠ l (i + 1) := fun i => c.valid (left_edge i)
  have hr : ∀ i, r i ≠ r (i + 1) := fun i => c.valid (right_edge i)
  have hcl := cycle_colors l hl
  have hcr := cycle_colors r hr
  have hdis : Disjoint (Finset.univ.image l) (Finset.univ.image r) := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz2
    exact c.valid (cross_edge i j) (hi.trans hj.symm)
  have hc : (Finset.univ.image l ∪ Finset.univ.image r).card ≤ 5 := by
    simpa using Finset.card_le_univ (Finset.univ.image l ∪ Finset.univ.image r)
  rw [Finset.card_union_of_disjoint hdis] at hc
  omega
end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289425.main) := by
  intro h
  have hc := h 5 (Fin 22) Counterexample.G Counterexample.degrees (by rw [Counterexample.edge_count]; decide) Counterexample.no_clique
  exact Counterexample.not_colorable hc
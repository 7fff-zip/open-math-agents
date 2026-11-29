import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Reduction of the Triangle-Free Leaf (`R1.H2.R1.H2.R1.H1`) to `girth = 4` and `κ(G) ≥ 5`

Eliminates three major regimes of the triangle-free nonbipartite leaf `R1.H2.R1.H2.R1.H1`:
1. `5 ≤ G.girth` for all `3 ≤ vertexConnectivity G` (double-star bound `2 * κ ≤ tree ≤ κ + 2`).
2. `vertexConnectivity G = 3` for all finite graphs and any girth (induced `C₅` decomposition).
3. `vertexConnectivity G = 4` for all finite graphs and any girth (induced `C₅` decomposition,
   `P₃`/`P₄` double counting, and 7-vertex induced tree obstructions for `R ≠ ∅`).

Splits the remaining `G.girth = 4` and `5 ≤ vertexConnectivity G` case into:
- `H1`: `G.girth = 4` and `vertexConnectivity G = 5`
- `H2`: `G.girth = 4` and `6 ≤ vertexConnectivity G`
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

private theorem induced_p6_bound {x0 x1 x2 x3 x4 x5 : V}
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3)
    (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5)
    (hn02 : ¬ G.Adj x0 x2) (hn03 : ¬ G.Adj x0 x3) (hn04 : ¬ G.Adj x0 x4) (hn05 : ¬ G.Adj x0 x5)
    (hn13 : ¬ G.Adj x1 x3) (hn14 : ¬ G.Adj x1 x4) (hn15 : ¬ G.Adj x1 x5)
    (hn24 : ¬ G.Adj x2 x4) (hn25 : ¬ G.Adj x2 x5) (hn35 : ¬ G.Adj x3 x5)
    (hne02 : x0 ≠ x2) (hne03 : x0 ≠ x3) (hne04 : x0 ≠ x4) (hne05 : x0 ≠ x5)
    (hne13 : x1 ≠ x3) (hne14 : x1 ≠ x4) (hne15 : x1 ≠ x5)
    (hne24 : x2 ≠ x4) (hne25 : x2 ≠ x5) (hne35 : x3 ≠ x5) :
    6 ≤ largestInducedTreeSize G := by
  have h4 := induced_p4_isTree h23 h34 h45 hn24 hn25 hn35 hne24 hne25 hne35
  have h1m : x1 ∉ ({x2, x3, x4, x5} : Finset V) := by
    simp [h12.ne, hne13, hne14, hne15]
  have h5 := h4.induce_insert_of_unique_adj h1m (mem_insert_self x2 _) h12 (by
    intro y hy h1y
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn13 h1y).elim
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn14 h1y).elim
    · rw [mem_singleton.mp hy] at h1y
      exact (hn15 h1y).elim)
  have h0m : x0 ∉ ({x1, x2, x3, x4, x5} : Finset V) := by
    simp [h01.ne, hne02, hne03, hne04, hne05]
  have h6 := h5.induce_insert_of_unique_adj h0m (mem_insert_self x1 _) h01 (by
    intro y hy h0y
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn02 h0y).elim
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn03 h0y).elim
    rcases mem_insert.mp hy with rfl | hy
    · exact (hn04 h0y).elim
    · rw [mem_singleton.mp hy] at h0y
      exact (hn05 h0y).elim)
  have hcard : ({x0, x1, x2, x3, x4, x5} : Finset V).card = 6 := by
    rw [card_insert_of_notMem h0m, card_insert_of_notMem h1m,
      card_insert_of_notMem (by simp [h23.ne, hne24, hne25]),
      card_insert_of_notMem (by simp [h34.ne, hne35]),
      card_insert_of_notMem (by simp [h45.ne]), card_singleton]
  have hle := card_le_largestInducedTreeSize h6
  omega

omit [Fintype V] in
private theorem exists_induced_c5 (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨a, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ e _ hde p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ f _ hef p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [b, c, d, e, a].Nodup := by
                simpa using hp.support_nodup
              let v : Fin 5 → V := ![a, b, c, d, e]
              have hinj : Function.Injective v := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
                  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd; tauto)
              have hadj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
                intro i
                fin_cases i
                · exact hab
                · exact hbc
                · exact hcd
                · exact hde
                · exact hef
              have hno_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
                intro i hadj
                have h1 := hadj_succ i
                have h2 : G.Adj (v (i + 1)) (v (i + 2)) :=
                  (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hadj_succ (i + 1)
                have htri : G.IsNClique 3 {v i, v (i + 1), v (i + 2)} := by
                  refine ⟨?_, ?_⟩
                  · intro x hx y hy hne
                    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
                    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                    · exact (hne rfl).elim
                    · exact h1
                    · exact hadj
                    · exact h1.symm
                    · exact (hne rfl).elim
                    · exact h2
                    · exact hadj.symm
                    · exact h2.symm
                    · exact (hne rfl).elim
                  · have hne01 : v i ≠ v (i + 1) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    have hne02 : v i ≠ v (i + 2) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    have hne12 : v (i + 1) ≠ v (i + 2) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    rw [card_insert_of_notMem (by simp [hne01, hne02]),
                      card_insert_of_notMem (by simp [hne12]), card_singleton]
                exact htf {v i, v (i + 1), v (i + 2)} htri
              refine ⟨v, hinj, fun i j => ?_⟩
              constructor
              · intro h
                by_contra hnot
                fin_cases i <;> fin_cases j <;> simp at hnot <;>
                  first
                  | exact h.ne rfl
                  | exact hno_two 0 h
                  | exact hno_two 1 h
                  | exact hno_two 2 h
                  | exact hno_two 3 h
                  | exact hno_two 4 h
                  | exact hno_two 0 h.symm
                  | exact hno_two 1 h.symm
                  | exact hno_two 2 h.symm
                  | exact hno_two 3 h.symm
                  | exact hno_two 4 h.symm
              · rintro (rfl | rfl)
                · exact hadj_succ i
                · exact (hadj_succ j).symm

private theorem tf_kappa_three_false [DecidableRel G.Adj]
    (hG : G.Connected)
    (hk : vertexConnectivity G = 3)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    False := by
  classical
  have ht5 : largestInducedTreeSize G ≤ 5 := by omega
  have ha5 : 5 ≤ G.indepNum := by omega
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_induced_c5 htf h5
  let Vc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
  let Wc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i
  let R : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, ¬ G.Adj x (v j)
  have hv_mem_Vc (i : Fin 5) : v i ∈ Vc i := by
    simp only [Vc, mem_filter, mem_univ, true_and]
    intro j
    rw [hv_adj i j]
    revert i j; decide
  have hpart (x : V) : (∃ i, x ∈ Vc i) ∨ (∃ i, x ∈ Wc i) ∨ x ∈ R := by
    have hno_adj (i : Fin 5) : ¬ (G.Adj x (v i) ∧ G.Adj x (v (i + 1))) := by
      rintro ⟨h1, h2⟩
      have h3 : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      have htri : G.IsNClique 3 {x, v i, v (i + 1)} := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hne
          simp only [mem_coe, mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact h1
          · exact h2
          · exact h1.symm
          · exact (hne rfl).elim
          · exact h3
          · exact h2.symm
          · exact h3.symm
          · exact (hne rfl).elim
        · rw [card_insert_of_notMem (by simp [h1.ne, h2.ne]),
            card_insert_of_notMem (by simp [h3.ne]), card_singleton]
      exact htf _ htri
    by_cases h0 : G.Adj x (v 0) <;> by_cases h1 : G.Adj x (v 1) <;>
      by_cases h2 : G.Adj x (v 2) <;> by_cases h3 : G.Adj x (v 3) <;>
      by_cases h4 : G.Adj x (v 4)
    all_goals
      try (exfalso; exact hno_adj 0 ⟨h0, h1⟩)
      try (exfalso; exact hno_adj 1 ⟨h1, h2⟩)
      try (exfalso; exact hno_adj 2 ⟨h2, h3⟩)
      try (exfalso; exact hno_adj 3 ⟨h3, h4⟩)
      try (exfalso; exact hno_adj 4 ⟨h4, h0⟩)
    · left; refine ⟨1, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨4, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨0, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨2, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨0, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4] <;> decide
    · right; left; refine ⟨1, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · left; refine ⟨3, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨2, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨3, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; left; refine ⟨4, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
    · right; right; refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
      fin_cases j <;> simp [h0, h1, h2, h3, h4]
  have hVc_ind (i : Fin 5) : G.IsIndepSet (Vc i : Set V) := by
    intro x hx y hy hne hxy
    have hx' : G.Adj x (v (i - 1)) := ((mem_filter.mp hx).2 (i - 1)).mpr (Or.inl rfl)
    have hy' : G.Adj y (v (i - 1)) := ((mem_filter.mp hy).2 (i - 1)).mpr (Or.inl rfl)
    exact isIndepSet_neighborSet_of_triangleFree G htf (v (i - 1)) hx'.symm hy'.symm hne hxy
  have hVc_pair (i : Fin 5) : (Vc (i - 1)).card + (Vc (i + 2)).card ≤ 3 := by
    let B : Finset V := {v i, v (i + 1)}
    have hBi : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
    have hBtree : (G.induce (B : Set V)).IsTree := induced_p2_isTree hBi
    have hBcard : B.card = 2 := by
      rw [card_insert_of_notMem (by simp [hBi.ne]), card_singleton]
    have hSB : Disjoint (Vc (i - 1)) B := by
      refine Finset.disjoint_left.mpr fun x hx hxB => ?_
      have hx' := (mem_filter.mp hx).2
      rcases mem_insert.mp hxB with rfl | hxB
      · exact ((hx' i).mpr (Or.inr (by fin_cases i <;> decide))).ne rfl
      · rw [mem_singleton.mp hxB] at hx'
        have h2 := (hv_adj (i + 1) (i - 2)).mp ((hx' (i - 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        exact absurd h2 (by fin_cases i <;> decide)
    have hTB : Disjoint (Vc (i + 2)) B := by
      refine Finset.disjoint_left.mpr fun x hx hxB => ?_
      have hx' := (mem_filter.mp hx).2
      rcases mem_insert.mp hxB with rfl | hxB
      · have h2 := (hv_adj i (i + 3)).mp ((hx' (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)))
        exact absurd h2 (by fin_cases i <;> decide)
      · rw [mem_singleton.mp hxB] at hx'
        exact ((hx' (i + 1)).mpr (Or.inl (by fin_cases i <;> decide))).ne rfl
    have hST : ∀ x ∈ Vc (i - 1), ∀ y ∈ Vc (i + 2), x ≠ y ∧ ¬ G.Adj x y := by
      intro x hx y hy
      have hx3 : G.Adj x (v (i + 3)) :=
        ((mem_filter.mp hx).2 (i + 3)).mpr (Or.inl (by fin_cases i <;> decide))
      have hy3 : G.Adj y (v (i + 3)) :=
        ((mem_filter.mp hy).2 (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))
      have hne : x ≠ y := by
        rintro rfl
        have hxi : G.Adj x (v i) := ((mem_filter.mp hx).2 i).mpr (Or.inr (by fin_cases i <;> decide))
        exact absurd (((mem_filter.mp hy).2 i).mp hxi) (by fin_cases i <;> decide)
      exact ⟨hne, isIndepSet_neighborSet_of_triangleFree G htf (v (i + 3)) hx3.symm hy3.symm hne⟩
    have hSa : ∀ x ∈ Vc (i - 1), G.Adj x (v i) := fun x hx =>
      ((mem_filter.mp hx).2 i).mpr (Or.inr (by fin_cases i <;> decide))
    have hTa : ∀ y ∈ Vc (i + 2), G.Adj y (v (i + 1)) := fun y hy =>
      ((mem_filter.mp hy).2 (i + 1)).mpr (Or.inl (by fin_cases i <;> decide))
    have hSu : ∀ x ∈ Vc (i - 1), ∀ y ∈ B, G.Adj x y → y = v i := by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · rw [mem_singleton.mp hy] at hxy
        exact absurd (((mem_filter.mp hx).2 (i + 1)).mp hxy) (by fin_cases i <;> decide)
    have hTv : ∀ x ∈ Vc (i + 2), ∀ y ∈ B, G.Adj x y → y = v (i + 1) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl | hy
      · exact absurd (((mem_filter.mp hx).2 i).mp hxy) (by fin_cases i <;> decide)
      · exact mem_singleton.mp hy
    have hle := leaf_sets_on_induced_tree B (Vc (i - 1)) (Vc (i + 2)) (v i) (v (i + 1))
      hBtree (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      hSB hTB (hVc_ind (i - 1)) (hVc_ind (i + 2)) hST hSa hTa hSu hTv
    omega
  have hVc_sum : ∑ j : Fin 5, (Vc j).card ≤ 7 := by
    have h0 : (Vc 4).card + (Vc 2).card ≤ 3 := hVc_pair 0
    have h1 : (Vc 0).card + (Vc 3).card ≤ 3 := hVc_pair 1
    have h2 : (Vc 1).card + (Vc 4).card ≤ 3 := hVc_pair 2
    have h3 : (Vc 2).card + (Vc 0).card ≤ 3 := hVc_pair 3
    have h4 : (Vc 3).card + (Vc 1).card ≤ 3 := hVc_pair 4
    simp only [Fin.sum_univ_five]
    omega
  let Vextra : Finset V := (univ : Finset (Fin 5)).biUnion fun j => (Vc j).erase (v j)
  have hVextra_card : Vextra.card ≤ 2 := by
    have h1 : Vextra.card ≤ ∑ j : Fin 5, ((Vc j).erase (v j)).card := card_biUnion_le
    have h2 : ∑ j : Fin 5, ((Vc j).erase (v j)).card = (∑ j : Fin 5, (Vc j).card) - 5 := by
      have hpos (j : Fin 5) : 1 ≤ (Vc j).card := card_pos.mpr ⟨v j, hv_mem_Vc j⟩
      have heq (j : Fin 5) : ((Vc j).erase (v j)).card = (Vc j).card - 1 :=
        card_erase_of_mem (hv_mem_Vc j)
      simp only [Fin.sum_univ_five, heq]
      have := hpos 0; have := hpos 1; have := hpos 2; have := hpos 3; have := hpos 4
      omega
    omega
  have hno_RW (r u : V) (i : Fin 5) (hr : r ∈ R) (hu : u ∈ Wc i) : ¬ G.Adj r u := by
    intro hru
    have hrn := (mem_filter.mp hr).2
    have hun := (mem_filter.mp hu).2
    have hne_rv (j : Fin 5) : r ≠ v j := by
      rintro rfl
      exact hrn (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
    have hne_uv (j : Fin 5) : u ≠ v j := by
      rintro rfl
      have h1 := (hun (j - 1)).mp ((hv_adj j (j - 1)).mpr (Or.inr (by fin_cases j <;> decide)))
      have h2 := (hun (j + 1)).mp ((hv_adj j (j + 1)).mpr (Or.inl rfl))
      exact absurd (h1.trans h2.symm) (by fin_cases j <;> decide)
    have hp6 := induced_p6_bound hru ((hun i).mpr rfl)
      ((hv_adj i (i + 1)).mpr (Or.inl rfl))
      ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
      ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
      (hrn i) (hrn (i + 1)) (hrn (i + 2)) (hrn (i + 3))
      (fun h => absurd ((hun (i + 1)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hun (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hun (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
      (hne_rv i) (hne_rv (i + 1)) (hne_rv (i + 2)) (hne_rv (i + 3))
      (hne_uv (i + 1)) (hne_uv (i + 2)) (hne_uv (i + 3))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    omega
  have hR_empty : R = ∅ := by
    by_contra hRne
    have hRnon : R.Nonempty := nonempty_iff_ne_empty.mpr hRne
    have hRuniv : R ≠ univ := by
      intro he
      have hv0R : v 0 ∈ R := he ▸ mem_univ (v 0)
      exact (mem_filter.mp hv0R).2 1 ((hv_adj 0 1).mpr (Or.inl rfl))
    obtain ⟨u, huR, r, hrR, hur⟩ := hG.exists_adj_finset_compl hRnon hRuniv
    have hu_Vc : ∃ i, u ∈ Vc i := by
      rcases hpart u with h | ⟨i, hi⟩ | h
      · exact h
      · exact (hno_RW r u i hrR hi hur.symm).elim
      · exact (huR h).elim
    obtain ⟨i, hui⟩ := hu_Vc
    have hsub : G.neighborFinset r ⊆ Vextra := by
      intro x hx
      have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp hx
      have hx_not_R : x ∉ R := by
        intro hxR
        have hrn := (mem_filter.mp hrR).2
        have hxn := (mem_filter.mp hxR).2
        have hun := (mem_filter.mp hui).2
        have hxu : ¬ G.Adj x u :=
          isIndepSet_neighborSet_of_triangleFree G htf r hrx hur.symm
            (fun h => huR (h ▸ hxR))
        have hne_xv (j : Fin 5) : x ≠ v j := by
          rintro rfl; exact hxn (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
        have hne_rv (j : Fin 5) : r ≠ v j := by
          rintro rfl; exact hrn (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
        have hne_uv (j : Fin 5) (hj : j ≠ i) : u ≠ v j := by
          rintro rfl
          have h1' := (hun (j - 1)).mp ((hv_adj j (j - 1)).mpr (Or.inr (by fin_cases j <;> decide)))
          have h2' := (hun (j + 1)).mp ((hv_adj j (j + 1)).mpr (Or.inl rfl))
          exact absurd (And.intro hj (And.intro h1' h2')) (by fin_cases i <;> fin_cases j <;> decide)
        have hp6 := induced_p6_bound hrx.symm hur.symm
          ((hun (i - 1)).mpr (Or.inl rfl))
          ((hv_adj (i - 1) (i - 2)).mpr (Or.inr (by fin_cases i <;> decide)))
          ((hv_adj (i - 2) (i - 3)).mpr (Or.inr (by fin_cases i <;> decide)))
          hxu (hxn (i - 1)) (hxn (i - 2)) (hxn (i - 3))
          (hrn (i - 1)) (hrn (i - 2)) (hrn (i - 3))
          (fun h => absurd ((hun (i - 2)).mp h) (by fin_cases i <;> decide))
          (fun h => absurd ((hun (i - 3)).mp h) (by fin_cases i <;> decide))
          (fun h => absurd ((hv_adj (i - 1) (i - 3)).mp h) (by fin_cases i <;> decide))
          (fun h => huR (h ▸ hxR))
          (hne_xv (i - 1)) (hne_xv (i - 2)) (hne_xv (i - 3))
          (hne_rv (i - 1)) (hne_rv (i - 2)) (hne_rv (i - 3))
          (hne_uv (i - 2) (by fin_cases i <;> decide))
          (hne_uv (i - 3) (by fin_cases i <;> decide))
          (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        omega
      rcases hpart x with ⟨j, hxj⟩ | ⟨j, hxj⟩ | hxR
      · refine mem_biUnion.mpr ⟨j, mem_univ j, mem_erase.mpr ⟨?_, hxj⟩⟩
        rintro rfl
        exact (mem_filter.mp hrR).2 j hrx
      · exact (hno_RW r x j hrR hxj hrx).elim
      · exact (hx_not_R hxR).elim
    have hdeg := connectivity_le_neighbor_card (G := G) r
    have hle := card_le_card hsub
    omega
  obtain ⟨I, hImax⟩ := G.maximumIndepSet_exists
  have hIcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hImax
  have hIind : G.IsIndepSet (I : Set V) := hImax.isIndepSet
  let C5 : Finset V := univ.image v
  let I' : Finset V := I \ C5
  have hIC5 : (I ∩ C5).card ≤ 2 := by
    let idx : Finset (Fin 5) := univ.filter fun i => v i ∈ I
    have hmap : idx.image v = I ∩ C5 := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, C5, idx]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
      · rintro ⟨hxI, i, rfl⟩; exact ⟨i, hxI, rfl⟩
    rw [← hmap, card_image_of_injective _ hv_inj]
    have hno_adj (i : Fin 5) : ¬ (i ∈ idx ∧ i + 1 ∈ idx) := by
      rintro ⟨h1, h2⟩
      have h1' : v i ∈ I := (mem_filter.mp h1).2
      have h2' : v (i + 1) ∈ I := (mem_filter.mp h2).2
      have hadj : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      exact hIind h1' h2' hadj.ne hadj
    by_cases h0 : (0 : Fin 5) ∈ idx <;> by_cases h1 : (1 : Fin 5) ∈ idx <;>
      by_cases h2 : (2 : Fin 5) ∈ idx <;> by_cases h3 : (3 : Fin 5) ∈ idx <;>
      by_cases h4 : (4 : Fin 5) ∈ idx
    all_goals
      try (exfalso; exact hno_adj 0 ⟨h0, h1⟩)
      try (exfalso; exact hno_adj 1 ⟨h1, h2⟩)
      try (exfalso; exact hno_adj 2 ⟨h2, h3⟩)
      try (exfalso; exact hno_adj 3 ⟨h3, h4⟩)
      try (exfalso; exact hno_adj 4 ⟨h4, h0⟩)
    all_goals
      have hsub : idx.card = ∑ i : Fin 5, if i ∈ idx then 1 else 0 := by
        simp
      rw [hsub, Fin.sum_univ_five]
      simp [h0, h1, h2, h3, h4]
  let Li (i : Fin 5) : Finset V :=
    I'.filter fun x =>
      x ∈ Vc i ∨ x ∈ Vc (i + 3) ∨
      x ∈ Wc i ∨ x ∈ Wc (i + 1) ∨ x ∈ Wc (i + 2) ∨ x ∈ Wc (i + 3)
  have hLi_card (i : Fin 5) : (Li i).card ≤ 1 := by
    let P : Finset V := {v i, v (i + 1), v (i + 2), v (i + 3)}
    have hPtree : (G.induce (P : Set V)).IsTree :=
      induced_p4_isTree
        ((hv_adj i (i + 1)).mpr (Or.inl rfl))
        ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have hPcard : P.card = 4 := by
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_singleton]
            exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
        card_singleton]
    have hdis : Disjoint (Li i) P := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      have hxI' : x ∈ I' := (mem_filter.mp hx).1
      have hxNotC5 : x ∉ C5 := (mem_sdiff.mp hxI').2
      apply hxNotC5
      simp only [P, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have hLi_ind : G.IsIndepSet (Li i : Set V) :=
      hIind.mono (fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1)
    have huniq : ∀ x ∈ Li i, ∃ w ∈ P, G.Adj x w ∧ ∀ y ∈ P, G.Adj x y → y = w := by
      intro x hx
      have hcond := (mem_filter.mp hx).2
      rcases hcond with h | h | h | h | h | h
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), mem_insert_of_mem (mem_insert_self _ _),
          (hx' (i + 1)).mpr (Or.inr rfl), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact absurd ((hx' i).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hx' (i + 2)).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hx' (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
          (hx' (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact absurd ((hx' i).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hx' (i + 1)).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hx' (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v i, mem_insert_self _ _, (hx' i).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), mem_insert_of_mem (mem_insert_self _ _),
          (hx' (i + 1)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
          (hx' (i + 2)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 3),
          mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
          (hx' (i + 3)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
    have htree := tree_add_unique_leaves P (Li i) hPtree hdis hLi_ind huniq
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hPcard] at hle
    omega
  have hI'_card : I'.card ≤ 2 := by
    have hsum_le : ∑ i : Fin 5, (Li i).card ≤ 5 := by
      calc ∑ i : Fin 5, (Li i).card
          ≤ ∑ _i : Fin 5, 1 := sum_le_sum fun i _ => hLi_card i
        _ = 5 := by simp
    have hdouble : 2 * I'.card ≤ ∑ i : Fin 5, (Li i).card := by
      have hrewrite : ∑ i : Fin 5, (Li i).card =
          ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ Li i).card := by
        calc ∑ i : Fin 5, (Li i).card
            = ∑ i : Fin 5, ∑ x ∈ Li i, 1 := by simp_rw [card_eq_sum_ones]
          _ = ∑ i : Fin 5, ∑ x ∈ I', if x ∈ Li i then 1 else 0 := by
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_filter]
              refine sum_congr ?_ fun _ _ => rfl
              ext x; simp only [mem_filter]
              exact ⟨fun hx => ⟨(mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
          _ = ∑ x ∈ I', ∑ i : Fin 5, if x ∈ Li i then 1 else 0 := sum_comm
          _ = ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ Li i).card := by
              refine sum_congr rfl fun x _ => ?_
              rw [← sum_filter, card_eq_sum_ones]
      rw [hrewrite]
      calc 2 * I'.card = ∑ _x ∈ I', 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ Li i).card := by
          refine sum_le_sum fun x hx => ?_
          rcases hpart x with ⟨j, hxj⟩ | ⟨j, hxj⟩ | hxR
          · have h1 : j ∈ univ.filter fun i : Fin 5 => x ∈ Li i :=
              mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inl hxj⟩⟩
            have h2 : j + 2 ∈ univ.filter fun i : Fin 5 => x ∈ Li i := by
              refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inr (Or.inl ?_)⟩⟩
              have heq : (j + 2) + 3 = j := by fin_cases j <;> decide
              rwa [heq]
            have hne : j ≠ j + 2 := by fin_cases j <;> decide
            have hsub : ({j, j + 2} : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ Li i := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha
              · exact h1
              · rw [mem_singleton.mp ha]; exact h2
            calc 2 = ({j, j + 2} : Finset (Fin 5)).card := by
                  rw [card_insert_of_notMem (by simp [hne]), card_singleton]
              _ ≤ _ := card_le_card hsub
          · have h1 : j ∈ univ.filter fun i : Fin 5 => x ∈ Li i :=
              mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inr (Or.inr (Or.inl hxj))⟩⟩
            have h2 : j - 1 ∈ univ.filter fun i : Fin 5 => x ∈ Li i := by
              refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩⟩
              have heq : (j - 1) + 1 = j := by fin_cases j <;> decide
              rwa [heq]
            have hne : j ≠ j - 1 := by fin_cases j <;> decide
            have hsub : ({j, j - 1} : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ Li i := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha
              · exact h1
              · rw [mem_singleton.mp ha]; exact h2
            calc 2 = ({j, j - 1} : Finset (Fin 5)).card := by
                  rw [card_insert_of_notMem (by simp [hne]), card_singleton]
              _ ≤ _ := card_le_card hsub
          · rw [hR_empty] at hxR; exact (notMem_empty x hxR).elim
    omega
  have hsplit : I.card = (I \ C5).card + (I ∩ C5).card := (card_sdiff_add_card_inter I C5).symm
  change I.card = I'.card + (I ∩ C5).card at hsplit
  omega

omit [Fintype V] [DecidableEq V] in
/-- A triangle-free graph containing a 5-cycle has girth `4` or `≥ 5`. -/
private theorem girth_eq_four_or_ge_five
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    G.girth = 4 ∨ 5 ≤ G.girth := by
  obtain ⟨a, p, hp, _⟩ := h5
  have hnotAcyc : ¬ G.IsAcyclic := fun h => h p hp
  have h3 : 3 ≤ G.girth := G.three_le_girth hnotAcyc
  by_cases hg3 : G.girth = 3
  · exfalso
    obtain ⟨x, q, hq, hqlen⟩ := G.exists_girth_eq_length.mpr hnotAcyc
    have hqlen : q.length = 3 := by omega
    cases q with
    | nil => simp at hqlen
    | @cons _ y _ hxy q1 =>
      cases q1 with
      | nil => simp at hqlen
      | @cons _ z _ hyz q2 =>
        cases q2 with
        | nil => simp at hqlen
        | @cons _ w _ hzw q3 =>
          cases q3 with
          | cons _ _ => simp at hqlen
          | nil =>
            exact isIndepSet_neighborSet_of_triangleFree G htf x hxy hzw.symm hyz.ne hyz
  · omega

/-- Any triangle-free graph with `3 ≤ κ(G)`, `largestInducedTreeSize G - 2 ≤ κ(G)`,
a 5-cycle, and `5 ≤ G.girth` is vacuous: any edge gives a double-star induced tree of size
`deg(u) + deg(v) ≥ 2 * κ(G) > κ(G) + 2`. -/
private theorem tf_girth_ge_five_false [DecidableRel G.Adj]
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5)
    (hg5 : 5 ≤ G.girth) : False := by
  classical
  obtain ⟨v, _, hv_adj⟩ := exists_induced_c5 htf h5
  let u := v 0
  let w := v 1
  have huw : G.Adj u w := (hv_adj 0 1).mpr (Or.inl rfl)
  let P : Finset V := {u, w}
  have hPtree : (G.induce (P : Set V)).IsTree := by
    have hPcard : P.card = 2 := by
      rw [card_insert_of_notMem (by simp [huw.ne]), card_singleton]
    have hconn : (G.induce (P : Set V)).Connected := by
      have : Nonempty ↥(P : Set V) := ⟨⟨u, mem_insert_self _ _⟩⟩
      refine Connected.mk fun x y => ?_
      have hx : x.val = u ∨ x.val = w := by simpa [P] using x.property
      have hy : y.val = u ∨ y.val = w := by simpa [P] using y.property
      let xu : ↥(P : Set V) := ⟨u, mem_insert_self _ _⟩
      let xw : ↥(P : Set V) := ⟨w, mem_insert_of_mem (mem_singleton_self _)⟩
      have hadj : (G.induce (P : Set V)).Adj xu xw := huw
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
      · have h1 : x = xu := Subtype.ext hx
        have h2 : y = xw := Subtype.ext hy
        rw [h1, h2]; exact hadj.reachable
      · have h1 : x = xw := Subtype.ext hx
        have h2 : y = xu := Subtype.ext hy
        rw [h1, h2]; exact hadj.symm.reachable
      · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
    have hacyc : (G.induce (P : Set V)).IsAcyclic := by
      intro x p hp
      have h3 := hp.three_le_length
      have hlen : p.support.tail.length ≤ Fintype.card ↥(P : Set V) :=
        List.Nodup.length_le_card hp.support_nodup
      have hcard_coe : Fintype.card ↥(P : Set V) = 2 := by
        simpa [Fintype.card_coe] using hPcard
      have htail : p.support.tail.length = p.length := by
        rw [List.length_tail, Walk.length_support]; omega
      omega
    exact ⟨hconn, hacyc⟩
  let Lu : Finset V := (G.neighborFinset u).erase w
  let Lw : Finset V := (G.neighborFinset w).erase u
  let L : Finset V := Lu ∪ Lw
  have hdis_LuLw : Disjoint Lu Lw := by
    refine Finset.disjoint_left.mpr fun x hxu hxw => ?_
    have h1 : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2
    have h2 : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2
    exact isIndepSet_neighborSet_of_triangleFree G htf u huw h1 h2.ne h2
  have hdis_LP : Disjoint L P := by
    refine Finset.disjoint_left.mpr fun x hx hxP => ?_
    simp only [P, mem_insert, mem_singleton] at hxP
    rcases mem_union.mp hx with hxu | hxw
    · rcases hxP with rfl | rfl
      · exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (mem_erase.mp hxu).2)
      · exact (mem_erase.mp hxu).1 rfl
    · rcases hxP with rfl | rfl
      · exact (mem_erase.mp hxw).1 rfl
      · exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (mem_erase.mp hxw).2)
  have hLind : G.IsIndepSet (L : Set V) := by
    intro x hx y hy hne hxy
    have hx' : x ∈ L := hx
    have hy' : y ∈ L := hy
    rcases mem_union.mp hx' with hxu | hxw <;> rcases mem_union.mp hy' with hyu | hyw
    · exact isIndepSet_neighborSet_of_triangleFree G htf u
        ((G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2)
        ((G.mem_neighborFinset u y).mp (mem_erase.mp hyu).2) hne hxy
    · have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2
      have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (mem_erase.mp hyw).2
      have hxw_ne : x ≠ w := (mem_erase.mp hxu).1
      have hyu_ne : y ≠ u := (mem_erase.mp hyw).1
      let q : G.Walk u u := .cons hux (.cons hxy (.cons hwy.symm (.cons huw.symm .nil)))
      have hq : q.IsCycle := by
        apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
        refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 4; decide⟩
        change [x, y, w, u].Nodup
        simp [hne, hxw_ne, hux.ne.symm, hwy.ne.symm, hyu_ne, huw.ne.symm]
      have hle : G.girth ≤ 4 := G.girth_le_length hq
      omega
    · have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2
      have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (mem_erase.mp hyu).2
      have hxu_ne : x ≠ u := (mem_erase.mp hxw).1
      have hyw_ne : y ≠ w := (mem_erase.mp hyu).1
      let q : G.Walk u u := .cons huy (.cons hxy.symm (.cons hwx.symm (.cons huw.symm .nil)))
      have hq : q.IsCycle := by
        apply (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
        refine ⟨Walk.IsPath.mk' ?_, by change 3 ≤ 4; decide⟩
        change [y, x, w, u].Nodup
        simp [hne.symm, hyw_ne, huy.ne.symm, hwx.ne.symm, hxu_ne, huw.ne.symm]
      have hle : G.girth ≤ 4 := G.girth_le_length hq
      omega
    · exact isIndepSet_neighborSet_of_triangleFree G htf w
        ((G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2)
        ((G.mem_neighborFinset w y).mp (mem_erase.mp hyw).2) hne hxy
  have huniq : ∀ x ∈ L, ∃ z ∈ P, G.Adj x z ∧ ∀ y ∈ P, G.Adj x y → y = z := by
    intro x hx
    rcases mem_union.mp hx with hxu | hxw
    · have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_erase.mp hxu).2
      refine ⟨u, mem_insert_self _ _, hux.symm, fun y hy hxy => ?_⟩
      simp only [P, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · rfl
      · exact (isIndepSet_neighborSet_of_triangleFree G htf u huw hux hxy.ne.symm hxy.symm).elim
    · have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (mem_erase.mp hxw).2
      refine ⟨w, mem_insert_of_mem (mem_singleton_self _), hwx.symm, fun y hy hxy => ?_⟩
      simp only [P, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (isIndepSet_neighborSet_of_triangleFree G htf w huw.symm hwx hxy.ne.symm hxy.symm).elim
      · rfl
  have htree := tree_add_unique_leaves P L hPtree hdis_LP hLind huniq
  have hle := card_le_largestInducedTreeSize htree
  have hPcard : P.card = 2 := by
    rw [card_insert_of_notMem (by simp [huw.ne]), card_singleton]
  have hLu : Lu.card + 1 = (G.neighborFinset u).card :=
    card_erase_add_one ((G.mem_neighborFinset u w).mpr huw)
  have hLw : Lw.card + 1 = (G.neighborFinset w).card :=
    card_erase_add_one ((G.mem_neighborFinset w u).mpr huw.symm)
  have hdu := connectivity_le_neighbor_card (G := G) u
  have hdw := connectivity_le_neighbor_card (G := G) w
  rw [card_union_of_disjoint hdis_LP.symm, card_union_of_disjoint hdis_LuLw, hPcard] at hle
  omega

omit [Fintype V] in
private theorem induced_p3_isTree {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c)
    (hne_ac : a ≠ c) :
    (G.induce ({a, b, c} : Set V)).IsTree := by
  classical
  have hP2 : (G.induce (({a, b} : Finset V) : Set V)).IsTree := by
    have hcard : ({a, b} : Finset V).card = 2 := by
      rw [card_insert_of_notMem (by simp [hab.ne]), card_singleton]
    have hconn : (G.induce (({a, b} : Finset V) : Set V)).Connected := by
      have : Nonempty ↥(({a, b} : Finset V) : Set V) := ⟨⟨a, mem_insert_self _ _⟩⟩
      refine Connected.mk fun x y => ?_
      have hx : x.val = a ∨ x.val = b := by simpa using x.property
      have hy : y.val = a ∨ y.val = b := by simpa using y.property
      let xa : ↥(({a, b} : Finset V) : Set V) := ⟨a, mem_insert_self _ _⟩
      let xb : ↥(({a, b} : Finset V) : Set V) := ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩
      have he : (G.induce (({a, b} : Finset V) : Set V)).Adj xa xb := hab
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
      · rw [show x = xa from Subtype.ext hx, show y = xb from Subtype.ext hy]; exact he.reachable
      · rw [show x = xb from Subtype.ext hx, show y = xa from Subtype.ext hy]; exact he.symm.reachable
      · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
    have hacyc : (G.induce (({a, b} : Finset V) : Set V)).IsAcyclic := by
      intro x p hp
      have h3 := hp.three_le_length
      have hlen : p.support.tail.length ≤ Fintype.card ↥(({a, b} : Finset V) : Set V) :=
        List.Nodup.length_le_card hp.support_nodup
      have hcard_coe : Fintype.card ↥(({a, b} : Finset V) : Set V) = 2 := by
        simpa [Fintype.card_coe] using hcard
      have htail : p.support.tail.length = p.length := by
        rw [List.length_tail, Walk.length_support]; omega
      omega
    exact ⟨hconn, hacyc⟩
  have hdis : Disjoint ({c} : Finset V) ({a, b} : Finset V) := by
    simp [hne_ac.symm, hbc.ne.symm]
  have hind : G.IsIndepSet (({c} : Finset V) : Set V) := by
    intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
  have huniq : ∀ x ∈ ({c} : Finset V), ∃ w ∈ ({a, b} : Finset V), G.Adj x w ∧
      ∀ y ∈ ({a, b} : Finset V), G.Adj x y → y = w := by
    intro x hx; rw [mem_singleton.mp hx]
    refine ⟨b, mem_insert_of_mem (mem_singleton_self _), hbc.symm, fun y hy hcy => ?_⟩
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (hac hcy.symm).elim
    · rfl
  have h := tree_add_unique_leaves ({a, b} : Finset V) ({c} : Finset V) hP2 hdis hind huniq
  have heq : (({a, b} ∪ {c} : Finset V) : Set V) = {a, b, c} := by
    ext x; simp
  rwa [heq] at h

omit [Fintype V] in
private theorem induced_p5_isTree {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hae : ¬ G.Adj a e)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hce : ¬ G.Adj c e)
    (hne_ac : a ≠ c) (hne_ad : a ≠ d) (hne_ae : a ≠ e)
    (hne_bd : b ≠ d) (hne_be : b ≠ e) (hne_ce : c ≠ e) :
    (G.induce ({a, b, c, d, e} : Set V)).IsTree := by
  classical
  have hP4 : (G.induce (({a, b, c, d} : Finset V) : Set V)).IsTree :=
    induced_p4_isTree hab hbc hcd hac had hbd hne_ac hne_ad hne_bd
  have hdis : Disjoint ({e} : Finset V) ({a, b, c, d} : Finset V) := by
    simp [hne_ae.symm, hne_be.symm, hne_ce.symm, hde.ne.symm]
  have hind : G.IsIndepSet (({e} : Finset V) : Set V) := by
    intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
  have huniq : ∀ x ∈ ({e} : Finset V), ∃ w ∈ ({a, b, c, d} : Finset V), G.Adj x w ∧
      ∀ y ∈ ({a, b, c, d} : Finset V), G.Adj x y → y = w := by
    intro x hx; rw [mem_singleton.mp hx]
    refine ⟨d, by simp, hde.symm, fun y hy hey => ?_⟩
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact (hae hey.symm).elim
    · exact (hbe hey.symm).elim
    · exact (hce hey.symm).elim
    · rfl
  have h := tree_add_unique_leaves ({a, b, c, d} : Finset V) ({e} : Finset V) hP4 hdis hind huniq
  have heq : (({a, b, c, d} ∪ {e} : Finset V) : Set V) = {a, b, c, d, e} := by
    ext x; simp
  rwa [heq] at h


omit [Fintype V] in
private theorem induced_p6_isTree {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hae : ¬ G.Adj a e) (haf : ¬ G.Adj a f)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hbf : ¬ G.Adj b f)
    (hce : ¬ G.Adj c e) (hcf : ¬ G.Adj c f) (hdf : ¬ G.Adj d f)
    (hne_ac : a ≠ c) (hne_ad : a ≠ d) (hne_ae : a ≠ e) (hne_af : a ≠ f)
    (hne_bd : b ≠ d) (hne_be : b ≠ e) (hne_bf : b ≠ f)
    (hne_ce : c ≠ e) (hne_cf : c ≠ f) (hne_df : d ≠ f) :
    (G.induce ({a, b, c, d, e, f} : Set V)).IsTree := by
  classical
  have hP5 : (G.induce (({a, b, c, d, e} : Finset V) : Set V)).IsTree := by
    have h := induced_p5_isTree hab hbc hcd hde hac had hae hbd hbe hce
      hne_ac hne_ad hne_ae hne_bd hne_be hne_ce
    have heq : (({a, b, c, d, e} : Finset V) : Set V) = {a, b, c, d, e} := by ext x; simp
    rwa [heq]
  have hdis : Disjoint ({f} : Finset V) ({a, b, c, d, e} : Finset V) := by
    simp [hne_af.symm, hne_bf.symm, hne_cf.symm, hne_df.symm, hef.ne.symm]
  have hind : G.IsIndepSet (({f} : Finset V) : Set V) := by
    intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim
  have huniq : ∀ x ∈ ({f} : Finset V), ∃ w ∈ ({a, b, c, d, e} : Finset V), G.Adj x w ∧
      ∀ y ∈ ({a, b, c, d, e} : Finset V), G.Adj x y → y = w := by
    intro x hx; rw [mem_singleton.mp hx]
    refine ⟨e, by simp, hef.symm, fun y hy hfy => ?_⟩
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact (haf hfy.symm).elim
    · exact (hbf hfy.symm).elim
    · exact (hcf hfy.symm).elim
    · exact (hdf hfy.symm).elim
    · rfl
  have h := tree_add_unique_leaves ({a, b, c, d, e} : Finset V) ({f} : Finset V) hP5 hdis hind huniq
  have heq : (({a, b, c, d, e} ∪ {f} : Finset V) : Set V) = {a, b, c, d, e, f} := by
    ext x; simp
  rwa [heq] at h

private theorem deg_le_of_triangleFree [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ k + 2) (x : V) :
    (G.neighborFinset x).card ≤ k + 1 := by
  classical
  have hP : (G.induce (({x} : Finset V) : Set V)).IsTree := by
    have hconn : (G.induce (({x} : Finset V) : Set V)).Connected := by
      have : Nonempty ↥(({x} : Finset V) : Set V) := ⟨⟨x, mem_singleton_self _⟩⟩
      refine Connected.mk fun a b => ?_
      have ha : a.val = x := by simpa using a.property
      have hb : b.val = x := by simpa using b.property
      exact (Subtype.ext (ha.trans hb.symm)) ▸ Reachable.refl _
    have hacyc : (G.induce (({x} : Finset V) : Set V)).IsAcyclic := by
      intro a p hp
      have h3 := hp.three_le_length
      have hlen : p.support.tail.length ≤ Fintype.card ↥(({x} : Finset V) : Set V) :=
        List.Nodup.length_le_card hp.support_nodup
      have hcard_coe : Fintype.card ↥(({x} : Finset V) : Set V) = 1 := by simp
      have htail : p.support.tail.length = p.length := by
        rw [List.length_tail, Walk.length_support]; omega
      omega
    exact ⟨hconn, hacyc⟩
  have hdis : Disjoint (G.neighborFinset x) ({x} : Finset V) := by
    simp
  have hind : G.IsIndepSet ((G.neighborFinset x : Finset V) : Set V) := by
    intro a ha b hb hne
    exact isIndepSet_neighborSet_of_triangleFree G htf x
      ((G.mem_neighborFinset x a).mp ha) ((G.mem_neighborFinset x b).mp hb) hne
  have huniq : ∀ a ∈ G.neighborFinset x, ∃ w ∈ ({x} : Finset V), G.Adj a w ∧
      ∀ y ∈ ({x} : Finset V), G.Adj a y → y = w := by
    intro a ha
    exact ⟨x, mem_singleton_self _, ((G.mem_neighborFinset x a).mp ha).symm,
      fun y hy _ => mem_singleton.mp hy⟩
  have htree := tree_add_unique_leaves ({x} : Finset V) (G.neighborFinset x) hP hdis hind huniq
  have hle := card_le_largestInducedTreeSize htree
  rw [card_union_of_disjoint hdis.symm, card_singleton] at hle
  omega

omit [Fintype V] in
/-- Any independent set intersects an induced 5-cycle in at most 2 vertices; if it
intersects in 2 vertices, they are at distance 2 along the cycle. -/
private theorem c5_inter_card_le_two {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I : Finset V} (hIind : G.IsIndepSet (I : Set V)) :
    (I ∩ univ.image v).card ≤ 2 ∧
    ((I ∩ univ.image v).card = 2 → ∃ j : Fin 5, v j ∈ I ∧ v (j + 2) ∈ I) := by
  classical
  let C5 : Finset V := univ.image v
  let idx : Finset (Fin 5) := univ.filter fun i => v i ∈ I
  have hmap : idx.image v = I ∩ C5 := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, C5, idx]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
    · rintro ⟨hxI, i, rfl⟩; exact ⟨i, hxI, rfl⟩
  rw [← hmap, card_image_of_injective _ hv_inj]
  have hno_adj (i : Fin 5) : ¬ (i ∈ idx ∧ i + 1 ∈ idx) := by
    rintro ⟨h1, h2⟩
    have h1' : v i ∈ I := (mem_filter.mp h1).2
    have h2' : v (i + 1) ∈ I := (mem_filter.mp h2).2
    have hadj : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
    exact hIind h1' h2' hadj.ne hadj
  have hsub : idx.card = ∑ i : Fin 5, if i ∈ idx then 1 else 0 := by simp
  by_cases h0 : (0 : Fin 5) ∈ idx <;> by_cases h1 : (1 : Fin 5) ∈ idx <;>
    by_cases h2 : (2 : Fin 5) ∈ idx <;> by_cases h3 : (3 : Fin 5) ∈ idx <;>
    by_cases h4 : (4 : Fin 5) ∈ idx
  all_goals
    try (exfalso; exact hno_adj 0 ⟨h0, h1⟩)
    try (exfalso; exact hno_adj 1 ⟨h1, h2⟩)
    try (exfalso; exact hno_adj 2 ⟨h2, h3⟩)
    try (exfalso; exact hno_adj 3 ⟨h3, h4⟩)
    try (exfalso; exact hno_adj 4 ⟨h4, h0⟩)
  all_goals
    have hcard : idx.card = (if (0 : Fin 5) ∈ idx then 1 else 0) +
        (if (1 : Fin 5) ∈ idx then 1 else 0) + (if (2 : Fin 5) ∈ idx then 1 else 0) +
        (if (3 : Fin 5) ∈ idx then 1 else 0) + (if (4 : Fin 5) ∈ idx then 1 else 0) := by
      rw [hsub, Fin.sum_univ_five]
    simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hcard
    refine ⟨by omega, fun h2eq => by
      first
      | omega
      | exact ⟨0, (mem_filter.mp h0).2, (mem_filter.mp h2).2⟩
      | exact ⟨1, (mem_filter.mp h1).2, (mem_filter.mp h3).2⟩
      | exact ⟨2, (mem_filter.mp h2).2, (mem_filter.mp h4).2⟩
      | exact ⟨3, (mem_filter.mp h3).2, (mem_filter.mp h0).2⟩
      | exact ⟨4, (mem_filter.mp h4).2, (mem_filter.mp h1).2⟩⟩

/-- For `largestInducedTreeSize G ≤ 6`, any independent set `I' ⊆ (⋃ Vc i) ∪ (⋃ Wc i)` disjoint
from `C5` satisfies `2 * |I' ∩ V| + 4 * |I' ∩ W| ≤ 10` and `4 * |I' ∩ V| + 3 * |I' ∩ W| ≤ 15`. -/
private theorem c5_p3_p4_counts [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {I' : Finset V} (hI'ind : G.IsIndepSet (I' : Set V))
    (hI'dis : Disjoint I' (univ.image v))
    (hI'cov : ∀ x ∈ I',
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1) ∨
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i)) :
    let Vc (i : Fin 5) : Finset V :=
      univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
    let Wc (i : Fin 5) : Finset V :=
      univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i
    let Iv : Finset V := I'.filter fun x => ∃ i : Fin 5, x ∈ Vc i
    let Iw : Finset V := I'.filter fun x => ∃ i : Fin 5, x ∈ Wc i
    Iv.card + Iw.card = I'.card ∧
    2 * Iv.card + 4 * Iw.card ≤ 10 ∧
    4 * Iv.card + 3 * Iw.card ≤ 15 := by
  classical
  let C5 : Finset V := univ.image v
  let Vc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
  let Wc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i
  let Iv : Finset V := I'.filter fun x => ∃ i : Fin 5, x ∈ Vc i
  let Iw : Finset V := I'.filter fun x => ∃ i : Fin 5, x ∈ Wc i
  have hdisVW : Disjoint Iv Iw := by
    refine Finset.disjoint_left.mpr fun x hxv hxw => ?_
    obtain ⟨i, hi⟩ := (mem_filter.mp hxv).2
    obtain ⟨j, hj⟩ := (mem_filter.mp hxw).2
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have h1 : i - 1 = j := (hj' (i - 1)).mp ((hi' (i - 1)).mpr (Or.inl rfl))
    have h2 : i + 1 = j := (hj' (i + 1)).mp ((hi' (i + 1)).mpr (Or.inr rfl))
    have h3 : i - 1 = i + 1 := h1.trans h2.symm
    revert h3; fin_cases i <;> decide
  have hunion : Iv ∪ Iw = I' := by
    ext x
    simp only [mem_union, mem_filter, Iv, Iw, Vc, Wc, mem_univ, true_and]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hI'cov x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hsum_card : Iv.card + Iw.card = I'.card := by
    rw [← card_union_of_disjoint hdisVW, hunion]
  -- P4 bound: for each i, at most 2 vertices of I' have unique neighbor on {v i, v(i+1), v(i+2), v(i+3)}
  let L4 (i : Fin 5) : Finset V :=
    I'.filter fun x =>
      x ∈ Vc i ∨ x ∈ Vc (i + 3) ∨
      x ∈ Wc i ∨ x ∈ Wc (i + 1) ∨ x ∈ Wc (i + 2) ∨ x ∈ Wc (i + 3)
  have hL4_card (i : Fin 5) : (L4 i).card ≤ 2 := by
    let P : Finset V := {v i, v (i + 1), v (i + 2), v (i + 3)}
    have hPtree : (G.induce (P : Set V)).IsTree :=
      induced_p4_isTree
        ((hv_adj i (i + 1)).mpr (Or.inl rfl))
        ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have hPcard : P.card = 4 := by
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_singleton]
            exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
        card_singleton]
    have hdis : Disjoint (L4 i) P := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      have hxI' : x ∈ I' := (mem_filter.mp hx).1
      apply Finset.disjoint_left.mp hI'dis hxI'
      simp only [P, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have hL4_ind : G.IsIndepSet (L4 i : Set V) :=
      hI'ind.mono (fun x hx => (mem_filter.mp hx).1)
    have huniq : ∀ x ∈ L4 i, ∃ w ∈ P, G.Adj x w ∧ ∀ y ∈ P, G.Adj x y → y = w := by
      intro x hx
      rcases (mem_filter.mp hx).2 with h | h | h | h | h | h
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), by simp [P], (hx' (i + 1)).mpr (Or.inr rfl), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), by simp [P],
          (hx' (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v i, by simp [P], (hx' i).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), by simp [P], (hx' (i + 1)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), by simp [P], (hx' (i + 2)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 3), by simp [P], (hx' (i + 3)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
    have htree := tree_add_unique_leaves P (L4 i) hPtree hdis hL4_ind huniq
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hPcard] at hle
    omega
  have hP4_bound : 2 * Iv.card + 4 * Iw.card ≤ 10 := by
    have hsum_le : ∑ i : Fin 5, (L4 i).card ≤ 10 := by
      calc ∑ i : Fin 5, (L4 i).card ≤ ∑ _i : Fin 5, 2 := sum_le_sum fun i _ => hL4_card i
        _ = 10 := by simp
    have hrew : ∑ i : Fin 5, (L4 i).card =
        ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ L4 i).card := by
      calc ∑ i : Fin 5, (L4 i).card
          = ∑ i : Fin 5, ∑ x ∈ L4 i, 1 := by simp_rw [card_eq_sum_ones]
        _ = ∑ i : Fin 5, ∑ x ∈ I', if x ∈ L4 i then 1 else 0 := by
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext x; simp only [mem_filter]
            exact ⟨fun hx => ⟨(mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
        _ = ∑ x ∈ I', ∑ i : Fin 5, if x ∈ L4 i then 1 else 0 := sum_comm
        _ = ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ L4 i).card := by
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
    have hsplit : ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ L4 i).card =
        (∑ x ∈ Iv, (univ.filter fun i : Fin 5 => x ∈ L4 i).card) +
        (∑ x ∈ Iw, (univ.filter fun i : Fin 5 => x ∈ L4 i).card) := by
      rw [← sum_union hdisVW, hunion]
    have hIv : 2 * Iv.card ≤ ∑ x ∈ Iv, (univ.filter fun i : Fin 5 => x ∈ L4 i).card := by
      calc 2 * Iv.card = ∑ _x ∈ Iv, 2 := by simp [mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hxI' : x ∈ I' := (mem_filter.mp hx).1
          obtain ⟨j, hxj⟩ := (mem_filter.mp hx).2
          have h1 : j ∈ univ.filter fun i : Fin 5 => x ∈ L4 i :=
            mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', Or.inl hxj⟩⟩
          have h2 : j + 2 ∈ univ.filter fun i : Fin 5 => x ∈ L4 i := by
            refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', Or.inr (Or.inl ?_)⟩⟩
            have heq : (j + 2) + 3 = j := by fin_cases j <;> decide
            rwa [heq]
          have hne : j ≠ j + 2 := by fin_cases j <;> decide
          have hsub : ({j, j + 2} : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ L4 i := by
            intro a ha; rcases mem_insert.mp ha with rfl | ha
            · exact h1
            · rw [mem_singleton.mp ha]; exact h2
          calc 2 = ({j, j + 2} : Finset (Fin 5)).card := by
                rw [card_insert_of_notMem (by simp [hne]), card_singleton]
            _ ≤ _ := card_le_card hsub
    have hIw : 4 * Iw.card ≤ ∑ x ∈ Iw, (univ.filter fun i : Fin 5 => x ∈ L4 i).card := by
      calc 4 * Iw.card = ∑ _x ∈ Iw, 4 := by simp [mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hxI' : x ∈ I' := (mem_filter.mp hx).1
          obtain ⟨j, hxj⟩ := (mem_filter.mp hx).2
          have hsub : (univ.erase (j + 1) : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ L4 i := by
            intro i hi
            have hne : i ≠ j + 1 := (mem_erase.mp hi).1
            refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', ?_⟩⟩
            have hcases : i = j ∨ i + 1 = j ∨ i + 2 = j ∨ i + 3 = j := by
              revert hne; fin_cases i <;> fin_cases j <;> decide
            rcases hcases with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl hxj))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hxj)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hxj))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxj))))
          calc 4 = (univ.erase (j + 1) : Finset (Fin 5)).card := by simp
            _ ≤ _ := card_le_card hsub
    omega
  -- P3 bound: for each i, at most 3 vertices of I' have unique neighbor on {v i, v(i+1), v(i+2)}
  let L3 (i : Fin 5) : Finset V :=
    I'.filter fun x =>
      x ∈ Vc i ∨ x ∈ Vc (i + 2) ∨ x ∈ Vc (i + 3) ∨ x ∈ Vc (i + 4) ∨
      x ∈ Wc i ∨ x ∈ Wc (i + 1) ∨ x ∈ Wc (i + 2)
  have hL3_card (i : Fin 5) : (L3 i).card ≤ 3 := by
    let P : Finset V := {v i, v (i + 1), v (i + 2)}
    have hPtree : (G.induce (P : Set V)).IsTree := by
      have h := induced_p3_isTree
        ((hv_adj i (i + 1)).mpr (Or.inl rfl))
        ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      have heq : (P : Set V) = {v i, v (i + 1), v (i + 2)} := by ext x; simp [P]
      rwa [heq]
    have hPcard : P.card = 3 := by
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
              fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
            simp only [mem_singleton]
            exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
        card_singleton]
    have hdis : Disjoint (L3 i) P := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      have hxI' : x ∈ I' := (mem_filter.mp hx).1
      apply Finset.disjoint_left.mp hI'dis hxI'
      simp only [P, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    have hL3_ind : G.IsIndepSet (L3 i : Set V) :=
      hI'ind.mono (fun x hx => (mem_filter.mp hx).1)
    have huniq : ∀ x ∈ L3 i, ∃ w ∈ P, G.Adj x w ∧ ∀ y ∈ P, G.Adj x y → y = w := by
      intro x hx
      rcases (mem_filter.mp hx).2 with h | h | h | h | h | h | h
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), by simp [P], (hx' (i + 1)).mpr (Or.inr rfl), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), by simp [P],
          (hx' (i + 1)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), by simp [P],
          (hx' (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v i, by simp [P],
          (hx' i).mpr (Or.inr (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v i, by simp [P], (hx' i).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 1), by simp [P], (hx' (i + 1)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
      · have hx' := (mem_filter.mp h).2
        refine ⟨v (i + 2), by simp [P], (hx' (i + 2)).mpr rfl, fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;>
          first | rfl | exact absurd ((hx' _).mp hxy) (by fin_cases i <;> decide)
    have htree := tree_add_unique_leaves P (L3 i) hPtree hdis hL3_ind huniq
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hPcard] at hle
    omega
  have hP3_bound : 4 * Iv.card + 3 * Iw.card ≤ 15 := by
    have hsum_le : ∑ i : Fin 5, (L3 i).card ≤ 15 := by
      calc ∑ i : Fin 5, (L3 i).card ≤ ∑ _i : Fin 5, 3 := sum_le_sum fun i _ => hL3_card i
        _ = 15 := by simp
    have hrew : ∑ i : Fin 5, (L3 i).card =
        ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ L3 i).card := by
      calc ∑ i : Fin 5, (L3 i).card
          = ∑ i : Fin 5, ∑ x ∈ L3 i, 1 := by simp_rw [card_eq_sum_ones]
        _ = ∑ i : Fin 5, ∑ x ∈ I', if x ∈ L3 i then 1 else 0 := by
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext x; simp only [mem_filter]
            exact ⟨fun hx => ⟨(mem_filter.mp hx).1, hx⟩, fun hx => hx.2⟩
        _ = ∑ x ∈ I', ∑ i : Fin 5, if x ∈ L3 i then 1 else 0 := sum_comm
        _ = ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ L3 i).card := by
            refine sum_congr rfl fun x _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
    have hsplit : ∑ x ∈ I', (univ.filter fun i : Fin 5 => x ∈ L3 i).card =
        (∑ x ∈ Iv, (univ.filter fun i : Fin 5 => x ∈ L3 i).card) +
        (∑ x ∈ Iw, (univ.filter fun i : Fin 5 => x ∈ L3 i).card) := by
      rw [← sum_union hdisVW, hunion]
    have hIv : 4 * Iv.card ≤ ∑ x ∈ Iv, (univ.filter fun i : Fin 5 => x ∈ L3 i).card := by
      calc 4 * Iv.card = ∑ _x ∈ Iv, 4 := by simp [mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hxI' : x ∈ I' := (mem_filter.mp hx).1
          obtain ⟨j, hxj⟩ := (mem_filter.mp hx).2
          have hsub : (univ.erase (j - 1) : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ L3 i := by
            intro i hi
            have hne : i ≠ j - 1 := (mem_erase.mp hi).1
            refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', ?_⟩⟩
            have hcases : i = j ∨ i + 2 = j ∨ i + 3 = j ∨ i + 4 = j := by
              revert hne; fin_cases i <;> fin_cases j <;> decide
            rcases hcases with rfl | rfl | rfl | rfl
            · exact Or.inl hxj
            · exact Or.inr (Or.inl hxj)
            · exact Or.inr (Or.inr (Or.inl hxj))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hxj)))
          calc 4 = (univ.erase (j - 1) : Finset (Fin 5)).card := by simp
            _ ≤ _ := card_le_card hsub
    have hIw : 3 * Iw.card ≤ ∑ x ∈ Iw, (univ.filter fun i : Fin 5 => x ∈ L3 i).card := by
      calc 3 * Iw.card = ∑ _x ∈ Iw, 3 := by simp [mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hxI' : x ∈ I' := (mem_filter.mp hx).1
          obtain ⟨j, hxj⟩ := (mem_filter.mp hx).2
          have h1 : j ∈ univ.filter fun i : Fin 5 => x ∈ L3 i :=
            mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hxj))))⟩⟩
          have h2 : j - 1 ∈ univ.filter fun i : Fin 5 => x ∈ L3 i := by
            refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩⟩
            have heq : (j - 1) + 1 = j := by fin_cases j <;> decide
            rwa [heq]
          have h3 : j - 2 ∈ univ.filter fun i : Fin 5 => x ∈ L3 i := by
            refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hxI', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))⟩⟩
            have heq : (j - 2) + 2 = j := by fin_cases j <;> decide
            rwa [heq]
          have hsub : ({j, j - 1, j - 2} : Finset (Fin 5)) ⊆ univ.filter fun i => x ∈ L3 i := by
            intro a ha
            simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3
          have hcard3 : ({j, j - 1, j - 2} : Finset (Fin 5)).card = 3 := by
            rw [card_insert_of_notMem (by
                  simp only [mem_insert, mem_singleton, not_or]
                  exact ⟨by fin_cases j <;> decide, by fin_cases j <;> decide⟩),
              card_insert_of_notMem (by
        simp only [mem_singleton]
        fin_cases j <;> decide),
              card_singleton]
          calc 3 = ({j, j - 1, j - 2} : Finset (Fin 5)).card := hcard3.symm
            _ ≤ _ := card_le_card hsub
    omega
  exact ⟨hsum_card, hP4_bound, hP3_bound⟩

/-- Case 1 of `κ = 4`: if `I` is an independent set of size `≥ 6` with `I ∩ R = ∅`,
contradiction (covers `R = ∅` as well as `I ∩ R = ∅` in Case 3). -/
private theorem tf_kappa_four_no_R_in_I [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hVc_pair : ∀ i : Fin 5,
      (univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = (i - 1) - 1 ∨ j = (i - 1) + 1).card +
      (univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = (i + 2) - 1 ∨ j = (i + 2) + 1).card ≤ 4)
    {I : Finset V} (hIind : G.IsIndepSet (I : Set V)) (hI6 : 6 ≤ I.card)
    (hIcov : ∀ x ∈ I,
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1) ∨
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i)) : False := by
  classical
  let C5 : Finset V := univ.image v
  let Vc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
  let I' : Finset V := I \ C5
  obtain ⟨hC5_le, hC5_two⟩ := c5_inter_card_le_two hv_inj hv_adj hIind
  change (I ∩ C5).card ≤ 2 at hC5_le
  change (I ∩ C5).card = 2 → _ at hC5_two
  have hsplit : I.card = I'.card + (I ∩ C5).card := (card_sdiff_add_card_inter I C5).symm
  have hI'dis : Disjoint I' C5 := disjoint_sdiff_self_left
  have hI'ind : G.IsIndepSet (I' : Set V) := hIind.mono (fun x hx => (mem_sdiff.mp hx).1)
  have hI'cov : ∀ x ∈ I',
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1) ∨
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i) :=
    fun x hx => hIcov x (mem_sdiff.mp hx).1
  obtain ⟨hsum, hP4, hP3⟩ := c5_p3_p4_counts ht6 hv_inj hv_adj hI'ind hI'dis hI'cov
  let Iv : Finset V := I'.filter fun x => ∃ i : Fin 5, x ∈ Vc i
  change Iv.card + _ = I'.card at hsum
  change 2 * Iv.card + 4 * _ ≤ 10 at hP4
  change 4 * Iv.card + 3 * _ ≤ 15 at hP3
  have hIv3 : Iv.card = 3 := by omega
  have hC5_eq2 : (I ∩ C5).card = 2 := by omega
  obtain ⟨j, hvj, hvj2⟩ := hC5_two hC5_eq2
  have hsub : Iv ⊆ (Vc j).erase (v j) ∪ (Vc (j + 2)).erase (v (j + 2)) := by
    intro x hx
    have hxI' : x ∈ I' := (mem_filter.mp hx).1
    have hxI : x ∈ I := (mem_sdiff.mp hxI').1
    have hxNotC5 : x ∉ C5 := (mem_sdiff.mp hxI').2
    obtain ⟨m, hxm⟩ := (mem_filter.mp hx).2
    have hxm' := (mem_filter.mp hxm).2
    have hne_j1 : m ≠ j + 1 := by
      rintro rfl
      have hadj : G.Adj x (v j) := (hxm' j).mpr (Or.inl (by fin_cases j <;> decide))
      exact hIind hxI hvj hadj.ne hadj
    have hne_j3 : m ≠ j + 3 := by
      rintro rfl
      have hadj : G.Adj x (v (j + 2)) := (hxm' (j + 2)).mpr (Or.inl (by fin_cases j <;> decide))
      exact hIind hxI hvj2 hadj.ne hadj
    have hne_j4 : m ≠ j + 4 := by
      rintro rfl
      have hadj : G.Adj x (v j) := (hxm' j).mpr (Or.inr (by fin_cases j <;> decide))
      exact hIind hxI hvj hadj.ne hadj
    have hcases : m = j ∨ m = j + 2 := by
      revert hne_j1 hne_j3 hne_j4; fin_cases j <;> fin_cases m <;> decide
    rcases hcases with rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hxNotC5 (h ▸ mem_image.mpr ⟨m, mem_univ _, rfl⟩), hxm⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hxNotC5 (h ▸ mem_image.mpr ⟨j + 2, mem_univ _, rfl⟩), hxm⟩)
  have hv_mem (i : Fin 5) : v i ∈ Vc i := by
    refine mem_filter.mpr ⟨mem_univ _, fun l => ?_⟩
    rw [hv_adj i l]
    fin_cases i <;> fin_cases l <;> decide
  have hle_sum : Iv.card ≤ ((Vc j).erase (v j)).card + ((Vc (j + 2)).erase (v (j + 2))).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have he1 : ((Vc j).erase (v j)).card + 1 = (Vc j).card := card_erase_add_one (hv_mem j)
  have he2 : ((Vc (j + 2)).erase (v (j + 2))).card + 1 = (Vc (j + 2)).card := card_erase_add_one (hv_mem (j + 2))
  have hpair := hVc_pair (j + 1)
  have hj1 : (j + 1) - 1 = j := by fin_cases j <;> decide
  have hj2 : (j + 1) + 2 = j + 3 := by fin_cases j <;> decide
  -- Wait: hVc_pair (j + 1) gives |Vc j| + |Vc (j + 3)| ≤ 4; for |Vc j| + |Vc (j + 2)| ≤ 4 use i = j + 4!
  have hpair' := hVc_pair (j + 4)
  have ha1 : (j + 4) - 1 = j + 3 := by fin_cases j <;> decide
  -- Check: for i = j + 1: i - 1 = j, i + 2 = j + 3. For i = j + 3: i - 1 = j + 2, i + 2 = j!
  have hpair'' := hVc_pair (j + 3)
  have hb1 : (j + 3) - 1 = j + 2 := by fin_cases j <;> decide
  have hb2 : (j + 3) + 2 = j := by fin_cases j <;> decide
  change (Vc ((j + 3) - 1)).card + (Vc ((j + 3) + 2)).card ≤ 4 at hpair''
  rw [hb1, hb2] at hpair''
  omega

omit [Fintype V] [DecidableEq V] in
private theorem wc_ne_v {v : Fin 5 → V}
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {x : V} {m : Fin 5} (hx : ∀ j : Fin 5, G.Adj x (v j) ↔ j = m) (k : Fin 5) :
    x ≠ v k := by
  intro h; subst h
  have h1 : k + 1 = m := (hx (k + 1)).mp ((hv_adj k (k + 1)).mpr (Or.inl rfl))
  have h2 : k - 1 = m := (hx (k - 1)).mp ((hv_adj k (k - 1)).mpr (Or.inr (by fin_cases k <;> decide)))
  have h3 : k + 1 = k - 1 := h1.trans h2.symm
  revert h3; fin_cases k <;> decide

/-- Case 2 of `κ = 4`: if `r ∈ R` is adjacent to some `w ∈ Wc i`, contradiction. -/
private theorem tf_kappa_four_R_adj_W [DecidableRel G.Adj]
    (hk4 : vertexConnectivity G = 4) (ht6 : largestInducedTreeSize G ≤ 6)
    (htf : G.CliqueFree 3)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hpart : ∀ x : V,
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1) ∨
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i) ∨
      (∀ j : Fin 5, ¬ G.Adj x (v j)))
    (i : Fin 5) (r w : V)
    (hr : ∀ j : Fin 5, ¬ G.Adj r (v j))
    (hw : ∀ j : Fin 5, G.Adj w (v j) ↔ j = i)
    (hrw : G.Adj r w) : False := by
  classical
  have hr_ne_v (j : Fin 5) : r ≠ v j := by
    intro h; subst h; exact hr (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
  have hw_ne_v (j : Fin 5) : w ≠ v j := by
    intro h; subst h
    have h1 : j + 1 = i := (hw (j + 1)).mp ((hv_adj j (j + 1)).mpr (Or.inl rfl))
    have h2 : j - 1 = i := (hw (j - 1)).mp ((hv_adj j (j - 1)).mpr (Or.inr (by fin_cases j <;> decide)))
    have h3 : j + 1 = j - 1 := h1.trans h2.symm
    revert h3; fin_cases j <;> decide
  have hP6_plus : (G.induce (({r, w, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) : Set V)).IsTree := by
    have h := induced_p6_isTree hrw ((hw i).mpr rfl)
      ((hv_adj i (i + 1)).mpr (Or.inl rfl))
      ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
      ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
      (hr i) (hr (i + 1)) (hr (i + 2)) (hr (i + 3))
      (fun h => absurd ((hw (i + 1)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
      (hr_ne_v i) (hr_ne_v (i + 1)) (hr_ne_v (i + 2)) (hr_ne_v (i + 3))
      (hw_ne_v (i + 1)) (hw_ne_v (i + 2)) (hw_ne_v (i + 3))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have heq : (({r, w, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) : Set V) =
        {r, w, v i, v (i + 1), v (i + 2), v (i + 3)} := by ext x; simp
    rwa [heq]
  have hP6_minus : (G.induce (({r, w, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V) : Set V)).IsTree := by
    have h := induced_p6_isTree hrw ((hw i).mpr rfl)
      ((hv_adj i (i + 4)).mpr (Or.inr (by fin_cases i <;> decide)))
      ((hv_adj (i + 4) (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)))
      ((hv_adj (i + 3) (i + 2)).mpr (Or.inr (by fin_cases i <;> decide)))
      (hr i) (hr (i + 4)) (hr (i + 3)) (hr (i + 2))
      (fun h => absurd ((hw (i + 4)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj (i + 4) (i + 2)).mp h) (by fin_cases i <;> decide))
      (hr_ne_v i) (hr_ne_v (i + 4)) (hr_ne_v (i + 3)) (hr_ne_v (i + 2))
      (hw_ne_v (i + 4)) (hw_ne_v (i + 3)) (hw_ne_v (i + 2))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have heq : (({r, w, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V) : Set V) =
        {r, w, v i, v (i + 4), v (i + 3), v (i + 2)} := by ext x; simp
    rwa [heq]
  have hP6_plus_card : ({r, w, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V).card = 6 := by
    rw [card_insert_of_notMem (by simp [hrw.ne, hr_ne_v]),
      card_insert_of_notMem (by simp [hw_ne_v]),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
      card_singleton]
  have hP6_minus_card : ({r, w, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V).card = 6 := by
    rw [card_insert_of_notMem (by simp [hrw.ne, hr_ne_v]),
      card_insert_of_notMem (by simp [hw_ne_v]),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
      card_singleton]
  -- Helper: no vertex outside a 6-vertex induced tree can have a unique neighbor on it
  have hno_uniq6 : ∀ (P : Finset V), (G.induce (P : Set V)).IsTree → P.card = 6 →
      ∀ x ∉ P, ∀ z ∈ P, G.Adj x z → (∀ y ∈ P, G.Adj x y → y = z) → False := by
    intro P hPt hPc x hxP z hz hxz huniq
    have hdis : Disjoint ({x} : Finset V) P := by simp [hxP]
    have hind : G.IsIndepSet (({x} : Finset V) : Set V) := by
      intro a ha b hb hne; simp at ha hb; exact (hne (ha.trans hb.symm)).elim
    have htree := tree_add_unique_leaves P ({x} : Finset V) hPt hdis hind
      (fun a ha => by rw [mem_singleton.mp ha]; exact ⟨z, hz, hxz, huniq⟩)
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hPc, card_singleton] at hle
    omega
  -- Now classify every x ∈ (G.neighborFinset r).erase w
  let Nr : Finset V := (G.neighborFinset r).erase w
  have hNr_not_w (x : V) (hx : x ∈ Nr) : ¬ G.Adj x w := by
    have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (mem_erase.mp hx).2
    exact fun hxw => isIndepSet_neighborSet_of_triangleFree G htf r hrx hrw (mem_erase.mp hx).1 hxw
  have hNr_not_R (x : V) (hx : x ∈ Nr) : ¬ (∀ j : Fin 5, ¬ G.Adj x (v j)) := by
    intro hxR
    have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (mem_erase.mp hx).2
    have hxNotP : x ∉ ({r, w, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨hrx.ne.symm, (mem_erase.mp hx).1, ?_, ?_, ?_, ?_⟩
      all_goals (intro h; subst h; exact hxR (_ + 1) ((hv_adj _ _).mpr (Or.inl rfl)))
    refine hno_uniq6 _ hP6_plus hP6_plus_card x hxNotP r (by simp) hrx.symm fun y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (hNr_not_w x hx hxy).elim
    · exact (hxR i hxy).elim
    · exact (hxR (i + 1) hxy).elim
    · exact (hxR (i + 2) hxy).elim
    · exact (hxR (i + 3) hxy).elim
  have hNr_not_W1 (x : V) (hx : x ∈ Nr) : ¬ (∀ j : Fin 5, G.Adj x (v j) ↔ j = i + 1) := by
    intro hxW
    have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (mem_erase.mp hx).2
    have hxNotP : x ∉ ({r, w, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hrx.ne.symm, (mem_erase.mp hx).1,
        wc_ne_v hv_adj hxW _, wc_ne_v hv_adj hxW _, wc_ne_v hv_adj hxW _, wc_ne_v hv_adj hxW _⟩
    refine hno_uniq6 _ hP6_minus hP6_minus_card x hxNotP r (by simp) hrx.symm fun y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (hNr_not_w x hx hxy).elim
    · exact absurd ((hxW i).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hxW (i + 4)).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hxW (i + 3)).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hxW (i + 2)).mp hxy) (by fin_cases i <;> decide)
  have hNr_not_W4 (x : V) (hx : x ∈ Nr) : ¬ (∀ j : Fin 5, G.Adj x (v j) ↔ j = i + 4) := by
    intro hxW
    have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (mem_erase.mp hx).2
    have hxNotP : x ∉ ({r, w, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hrx.ne.symm, (mem_erase.mp hx).1,
        wc_ne_v hv_adj hxW _, wc_ne_v hv_adj hxW _, wc_ne_v hv_adj hxW _, wc_ne_v hv_adj hxW _⟩
    refine hno_uniq6 _ hP6_plus hP6_plus_card x hxNotP r (by simp) hrx.symm fun y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (hNr_not_w x hx hxy).elim
    · exact absurd ((hxW i).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hxW (i + 1)).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hxW (i + 2)).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hxW (i + 3)).mp hxy) (by fin_cases i <;> decide)
  -- Crucially: Nr cannot hit Vc (i + 1) or Vc (i + 4) (7-vertex tree {w, r, c, v(i+1), v(i+2), v(i+3), v(i+4)}!)
  have hNr_not_V1 (c : V) (hc : c ∈ Nr) :
      ¬ (∀ j : Fin 5, G.Adj c (v j) ↔ j = (i + 1) - 1 ∨ j = (i + 1) + 1) := by
    intro hcV
    have hrc : G.Adj r c := (G.mem_neighborFinset r c).mp (mem_erase.mp hc).2
    have hcw : ¬ G.Adj c w := hNr_not_w c hc
    have hc_ne_v (j : Fin 5) : c ≠ v j := fun h => hr j (h ▸ hrc)
    have hP6 : (G.induce (({w, r, c, v (i + 2), v (i + 3), v (i + 4)} : Finset V) : Set V)).IsTree := by
      have h := induced_p6_isTree hrw.symm hrc
        ((hcV (i + 2)).mpr (Or.inr (by fin_cases i <;> decide)))
        ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 3) (i + 4)).mpr (Or.inl (by fin_cases i <;> decide)))
        (fun h => hcw h.symm)
        (fun h => absurd ((hw (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hw (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hw (i + 4)).mp h) (by fin_cases i <;> decide))
        (hr (i + 2)) (hr (i + 3)) (hr (i + 4))
        (fun h => absurd ((hcV (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hcV (i + 4)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 2) (i + 4)).mp h) (by fin_cases i <;> decide))
        (mem_erase.mp hc).1.symm (hw_ne_v (i + 2)) (hw_ne_v (i + 3)) (hw_ne_v (i + 4))
        (hr_ne_v (i + 2)) (hr_ne_v (i + 3)) (hr_ne_v (i + 4))
        (hc_ne_v (i + 3)) (hc_ne_v (i + 4))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      have heq : (({w, r, c, v (i + 2), v (i + 3), v (i + 4)} : Finset V) : Set V) =
          {w, r, c, v (i + 2), v (i + 3), v (i + 4)} := by ext x; simp
      rwa [heq]
    have hP6c : ({w, r, c, v (i + 2), v (i + 3), v (i + 4)} : Finset V).card = 6 := by
      rw [card_insert_of_notMem (by simp [hrw.ne.symm, (mem_erase.mp hc).1.symm, hw_ne_v]),
        card_insert_of_notMem (by simp [hrc.ne, hr_ne_v]),
        card_insert_of_notMem (by simp [hc_ne_v]),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
            fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
          simp only [mem_singleton]
          exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
        card_singleton]
    have hv1_not : v (i + 1) ∉ ({w, r, c, v (i + 2), v (i + 3), v (i + 4)} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hw_ne_v (i + 1)).symm, (hr_ne_v (i + 1)).symm, (hc_ne_v (i + 1)).symm,
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩
    refine hno_uniq6 _ hP6 hP6c (v (i + 1)) hv1_not (v (i + 2)) (by simp)
      ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide))) fun y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((hw (i + 1)).mp hxy.symm) (by fin_cases i <;> decide)
    · exact (hr (i + 1) hxy.symm).elim
    · exact absurd ((hcV (i + 1)).mp hxy.symm) (by fin_cases i <;> decide)
    · rfl
    · exact absurd ((hv_adj (i + 1) (i + 3)).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hv_adj (i + 1) (i + 4)).mp hxy) (by fin_cases i <;> decide)
  have hNr_not_V4 (c : V) (hc : c ∈ Nr) :
      ¬ (∀ j : Fin 5, G.Adj c (v j) ↔ j = (i + 4) - 1 ∨ j = (i + 4) + 1) := by
    intro hcV
    have hrc : G.Adj r c := (G.mem_neighborFinset r c).mp (mem_erase.mp hc).2
    have hcw : ¬ G.Adj c w := hNr_not_w c hc
    have hc_ne_v (j : Fin 5) : c ≠ v j := fun h => hr j (h ▸ hrc)
    have hP6 : (G.induce (({w, r, c, v (i + 3), v (i + 2), v (i + 1)} : Finset V) : Set V)).IsTree := by
      have h := induced_p6_isTree hrw.symm hrc
        ((hcV (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 3) (i + 2)).mpr (Or.inr (by fin_cases i <;> decide)))
        ((hv_adj (i + 2) (i + 1)).mpr (Or.inr (by fin_cases i <;> decide)))
        (fun h => hcw h.symm)
        (fun h => absurd ((hw (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hw (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hw (i + 1)).mp h) (by fin_cases i <;> decide))
        (hr (i + 3)) (hr (i + 2)) (hr (i + 1))
        (fun h => absurd ((hcV (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hcV (i + 1)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 3) (i + 1)).mp h) (by fin_cases i <;> decide))
        (mem_erase.mp hc).1.symm (hw_ne_v (i + 3)) (hw_ne_v (i + 2)) (hw_ne_v (i + 1))
        (hr_ne_v (i + 3)) (hr_ne_v (i + 2)) (hr_ne_v (i + 1))
        (hc_ne_v (i + 2)) (hc_ne_v (i + 1))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      have heq : (({w, r, c, v (i + 3), v (i + 2), v (i + 1)} : Finset V) : Set V) =
          {w, r, c, v (i + 3), v (i + 2), v (i + 1)} := by ext x; simp
      rwa [heq]
    have hP6c : ({w, r, c, v (i + 3), v (i + 2), v (i + 1)} : Finset V).card = 6 := by
      rw [card_insert_of_notMem (by simp [hrw.ne.symm, (mem_erase.mp hc).1.symm, hw_ne_v]),
        card_insert_of_notMem (by simp [hrc.ne, hr_ne_v]),
        card_insert_of_notMem (by simp [hc_ne_v]),
        card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
            fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
        card_insert_of_notMem (by
          simp only [mem_singleton]
          exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
        card_singleton]
    have hv4_not : v (i + 4) ∉ ({w, r, c, v (i + 3), v (i + 2), v (i + 1)} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hw_ne_v (i + 4)).symm, (hr_ne_v (i + 4)).symm, (hc_ne_v (i + 4)).symm,
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩
    refine hno_uniq6 _ hP6 hP6c (v (i + 4)) hv4_not (v (i + 3)) (by simp)
      ((hv_adj (i + 4) (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))) fun y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((hw (i + 4)).mp hxy.symm) (by fin_cases i <;> decide)
    · exact (hr (i + 4) hxy.symm).elim
    · exact absurd ((hcV (i + 4)).mp hxy.symm) (by fin_cases i <;> decide)
    · rfl
    · exact absurd ((hv_adj (i + 4) (i + 2)).mp hxy) (by fin_cases i <;> decide)
    · exact absurd ((hv_adj (i + 4) (i + 1)).mp hxy) (by fin_cases i <;> decide)
  -- Now split Nr into Lplus (unique neighbor on P5+ = {w, v i, v(i+1), v(i+2), v(i+3)})
  -- and Lminus (unique neighbor on P5- = {w, v i, v(i+4), v(i+3), v(i+2)}).
  -- Every x ∈ Nr belongs to Lplus ∪ Lminus, and |Lplus| ≤ 1, |Lminus| ≤ 1, so |Nr| ≤ 2!
  let P5p : Finset V := {w, v i, v (i + 1), v (i + 2), v (i + 3)}
  let P5m : Finset V := {w, v i, v (i + 4), v (i + 3), v (i + 2)}
  have hP5p_tree : (G.induce (P5p : Set V)).IsTree := by
    have h := induced_p5_isTree ((hw i).mpr rfl)
      ((hv_adj i (i + 1)).mpr (Or.inl rfl))
      ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
      ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
      (fun h => absurd ((hw (i + 1)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
      (hw_ne_v (i + 1)) (hw_ne_v (i + 2)) (hw_ne_v (i + 3))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have heq : (P5p : Set V) = {w, v i, v (i + 1), v (i + 2), v (i + 3)} := by ext x; simp [P5p]
    rwa [heq]
  have hP5m_tree : (G.induce (P5m : Set V)).IsTree := by
    have h := induced_p5_isTree ((hw i).mpr rfl)
      ((hv_adj i (i + 4)).mpr (Or.inr (by fin_cases i <;> decide)))
      ((hv_adj (i + 4) (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)))
      ((hv_adj (i + 3) (i + 2)).mpr (Or.inr (by fin_cases i <;> decide)))
      (fun h => absurd ((hw (i + 4)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hw (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 3)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj i (i + 2)).mp h) (by fin_cases i <;> decide))
      (fun h => absurd ((hv_adj (i + 4) (i + 2)).mp h) (by fin_cases i <;> decide))
      (hw_ne_v (i + 4)) (hw_ne_v (i + 3)) (hw_ne_v (i + 2))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
    have heq : (P5m : Set V) = {w, v i, v (i + 4), v (i + 3), v (i + 2)} := by ext x; simp [P5m]
    rwa [heq]
  have hP5p_card : P5p.card = 5 := by
    rw [card_insert_of_notMem (by simp [hw_ne_v]),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
      card_singleton]
  have hP5m_card : P5m.card = 5 := by
    rw [card_insert_of_notMem (by simp [hw_ne_v]),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
      card_singleton]
  let Lp : Finset V := Nr.filter fun x => ∃ z ∈ P5p, G.Adj x z ∧ ∀ y ∈ P5p, G.Adj x y → y = z
  let Lm : Finset V := Nr.filter fun x => ∃ z ∈ P5m, G.Adj x z ∧ ∀ y ∈ P5m, G.Adj x y → y = z
  have hNr_ind : G.IsIndepSet (Nr : Set V) := by
    intro x hx y hy hne
    exact isIndepSet_neighborSet_of_triangleFree G htf r
      ((G.mem_neighborFinset r x).mp (mem_erase.mp hx).2)
      ((G.mem_neighborFinset r y).mp (mem_erase.mp hy).2) hne
  have hLp_le : Lp.card ≤ 1 := by
    have hdis : Disjoint Lp P5p := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      have hxNr : x ∈ Nr := (mem_filter.mp hx).1
      have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (mem_erase.mp hxNr).2
      simp only [P5p, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl | rfl
      · exact (mem_erase.mp hxNr).1 rfl
      · exact hr i hrx
      · exact hr (i + 1) hrx
      · exact hr (i + 2) hrx
      · exact hr (i + 3) hrx
    have htree := tree_add_unique_leaves P5p Lp hP5p_tree hdis
      (hNr_ind.mono fun x hx => (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hP5p_card] at hle
    omega
  have hLm_le : Lm.card ≤ 1 := by
    have hdis : Disjoint Lm P5m := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      have hxNr : x ∈ Nr := (mem_filter.mp hx).1
      have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp (mem_erase.mp hxNr).2
      simp only [P5m, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl | rfl
      · exact (mem_erase.mp hxNr).1 rfl
      · exact hr i hrx
      · exact hr (i + 4) hrx
      · exact hr (i + 3) hrx
      · exact hr (i + 2) hrx
    have htree := tree_add_unique_leaves P5m Lm hP5m_tree hdis
      (hNr_ind.mono fun x hx => (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hP5m_card] at hle
    omega
  have hNr_sub : Nr ⊆ Lp ∪ Lm := by
    intro x hx
    rcases hpart x with ⟨m, hxm⟩ | ⟨m, hxm⟩ | hxR
    · have hm : m = i ∨ m = i + 2 ∨ m = i + 3 := by
        have h1 : m ≠ i + 1 := fun h => hNr_not_V1 x hx (h ▸ hxm)
        have h4 : m ≠ i + 4 := fun h => hNr_not_V4 x hx (h ▸ hxm)
        revert h1 h4; fin_cases i <;> fin_cases m <;> decide
      rcases hm with rfl | rfl | rfl
      · refine mem_union_left _ (mem_filter.mpr ⟨hx, v (m + 1), by simp [P5p],
          (hxm (m + 1)).mpr (Or.inr rfl), fun y hy hxy => ?_⟩)
        simp only [P5p, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (hNr_not_w x hx hxy).elim
        · exact absurd ((hxm m).mp hxy) (by fin_cases m <;> decide)
        · rfl
        · exact absurd ((hxm (m + 2)).mp hxy) (by fin_cases m <;> decide)
        · exact absurd ((hxm (m + 3)).mp hxy) (by fin_cases m <;> decide)
      · refine mem_union_right _ (mem_filter.mpr ⟨hx, v (i + 3), by simp [P5m],
          (hxm (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩)
        simp only [P5m, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (hNr_not_w x hx hxy).elim
        · exact absurd ((hxm i).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hxm (i + 4)).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hxm (i + 2)).mp hxy) (by fin_cases i <;> decide)
      · refine mem_union_left _ (mem_filter.mpr ⟨hx, v (i + 2), by simp [P5p],
          (hxm (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩)
        simp only [P5p, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (hNr_not_w x hx hxy).elim
        · exact absurd ((hxm i).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hxm (i + 1)).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hxm (i + 3)).mp hxy) (by fin_cases i <;> decide)
    · have hm : m = i ∨ m = i + 2 ∨ m = i + 3 := by
        have h1 : m ≠ i + 1 := fun h => hNr_not_W1 x hx (h ▸ hxm)
        have h4 : m ≠ i + 4 := fun h => hNr_not_W4 x hx (h ▸ hxm)
        revert h1 h4; fin_cases i <;> fin_cases m <;> decide
      rcases hm with rfl | rfl | rfl
      · refine mem_union_left _ (mem_filter.mpr ⟨hx, v m, by simp [P5p],
          (hxm m).mpr rfl, fun y hy hxy => ?_⟩)
        simp only [P5p, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (hNr_not_w x hx hxy).elim
        · rfl
        · exact absurd ((hxm (m + 1)).mp hxy) (by fin_cases m <;> decide)
        · exact absurd ((hxm (m + 2)).mp hxy) (by fin_cases m <;> decide)
        · exact absurd ((hxm (m + 3)).mp hxy) (by fin_cases m <;> decide)
      · refine mem_union_left _ (mem_filter.mpr ⟨hx, v (i + 2), by simp [P5p],
          (hxm (i + 2)).mpr rfl, fun y hy hxy => ?_⟩)
        simp only [P5p, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (hNr_not_w x hx hxy).elim
        · exact absurd ((hxm i).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hxm (i + 1)).mp hxy) (by fin_cases i <;> decide)
        · rfl
        · exact absurd ((hxm (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · refine mem_union_left _ (mem_filter.mpr ⟨hx, v (i + 3), by simp [P5p],
          (hxm (i + 3)).mpr rfl, fun y hy hxy => ?_⟩)
        simp only [P5p, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact (hNr_not_w x hx hxy).elim
        · exact absurd ((hxm i).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hxm (i + 1)).mp hxy) (by fin_cases i <;> decide)
        · exact absurd ((hxm (i + 2)).mp hxy) (by fin_cases i <;> decide)
        · rfl
    · exact (hNr_not_R x hx hxR).elim
  have hNr_le : Nr.card ≤ 2 := (card_le_card hNr_sub).trans ((card_union_le _ _).trans (by omega))
  have hdeg_r := connectivity_le_neighbor_card (G := G) r
  have herase : Nr.card + 1 = (G.neighborFinset r).card :=
    card_erase_add_one ((G.mem_neighborFinset r w).mpr hrw)
  omega

set_option maxHeartbeats 800000 in
/-- Case 3 of `κ = 4`: `R` is nonempty and has no edges to any `Wc i`. -/
private theorem tf_kappa_four_R_no_adj_W [DecidableRel G.Adj]
    (hG : G.Connected) (hk4 : vertexConnectivity G = 4)
    (halpha : 6 ≤ G.indepNum) (ht6 : largestInducedTreeSize G ≤ 6)
    (htf : G.CliqueFree 3)
    {v : Fin 5 → V} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hpart : ∀ x : V,
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1) ∨
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i) ∨
      (∀ j : Fin 5, ¬ G.Adj x (v j)))
    (hVc_pair : ∀ i : Fin 5,
      (univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = (i - 1) - 1 ∨ j = (i - 1) + 1).card +
      (univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = (i + 2) - 1 ∨ j = (i + 2) + 1).card ≤ 4)
    (hR_ne : (univ.filter fun x => ∀ j : Fin 5, ¬ G.Adj x (v j)).Nonempty)
    (hno_RW : ∀ r w : V, ∀ i : Fin 5,
      (∀ j : Fin 5, ¬ G.Adj r (v j)) → (∀ j : Fin 5, G.Adj w (v j) ↔ j = i) → ¬ G.Adj r w) :
    False := by
  classical
  let C5 : Finset V := univ.image v
  let Vc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
  let Wc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i
  let R : Finset V := univ.filter fun x => ∀ j : Fin 5, ¬ G.Adj x (v j)
  let Vextra : Finset V := univ.biUnion fun i => (Vc i).erase (v i)
  have hv_mem (i : Fin 5) : v i ∈ Vc i := by
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
    rw [hv_adj i j]; fin_cases i <;> fin_cases j <;> decide
  have hVc_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (Vc i) (Vc j) := by
    intro i j hne
    refine Finset.disjoint_left.mpr fun x hi hj => ?_
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have h1 : i - 1 = j - 1 ∨ i - 1 = j + 1 := (hj' (i - 1)).mp ((hi' (i - 1)).mpr (Or.inl rfl))
    have h2 : i + 1 = j - 1 ∨ i + 1 = j + 1 := (hj' (i + 1)).mp ((hi' (i + 1)).mpr (Or.inr rfl))
    revert hne h1 h2; fin_cases i <;> fin_cases j <;> decide
  have hr_ne_v {r : V} (hr : r ∈ R) (j : Fin 5) : r ≠ v j := by
    intro h; subst h; exact (mem_filter.mp hr).2 (j + 1) ((hv_adj j (j + 1)).mpr (Or.inl rfl))
  have hu_ne_v {u : V} {i : Fin 5} (hu : u ∈ (Vc i).erase (v i)) (j : Fin 5) : u ≠ v j := by
    intro h; subst h
    have hne : j ≠ i := fun he => (mem_erase.mp hu).1 (congrArg v he)
    have hmem := (mem_erase.mp hu).2
    exact Finset.disjoint_left.mp (hVc_disj j i hne) (hv_mem j) hmem
  -- Helper: T6 = {r, u, v i, v(i+1), v(i+2), v(i+3)} is an induced tree of size 6 for r ∈ R, u ∈ Vc i \ {v i}, r ~ u
  have hT6_plus : ∀ r ∈ R, ∀ i : Fin 5, ∀ u ∈ (Vc i).erase (v i), G.Adj r u →
      (G.induce (({r, u, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) : Set V)).IsTree ∧
      ({r, u, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V).card = 6 := by
    intro r hr i u hu hru
    have hr' := (mem_filter.mp hr).2
    have hu' := (mem_filter.mp (mem_erase.mp hu).2).2
    have hP5 : (G.induce (({r, u, v (i + 1), v (i + 2), v (i + 3)} : Finset V) : Set V)).IsTree := by
      have h := induced_p5_isTree hru ((hu' (i + 1)).mpr (Or.inr rfl))
        ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 2) (i + 3)).mpr (Or.inl (by fin_cases i <;> decide)))
        (hr' (i + 1)) (hr' (i + 2)) (hr' (i + 3))
        (fun h => absurd ((hu' (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hu' (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 1) (i + 3)).mp h) (by fin_cases i <;> decide))
        (hr_ne_v hr (i + 1)) (hr_ne_v hr (i + 2)) (hr_ne_v hr (i + 3))
        (hu_ne_v hu (i + 2)) (hu_ne_v hu (i + 3))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      have heq : (({r, u, v (i + 1), v (i + 2), v (i + 3)} : Finset V) : Set V) =
          {r, u, v (i + 1), v (i + 2), v (i + 3)} := by ext x; simp
      rwa [heq]
    have hdis : Disjoint ({v i} : Finset V) ({r, u, v (i + 1), v (i + 2), v (i + 3)} : Finset V) := by
      simp only [disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      exact ⟨(hr_ne_v hr i).symm, (hu_ne_v hu i).symm,
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩
    have hind : G.IsIndepSet (({v i} : Finset V) : Set V) := by
      intro a ha b hb hne; simp at ha hb; exact (hne (ha.trans hb.symm)).elim
    have huniq : ∀ x ∈ ({v i} : Finset V), ∃ w ∈ ({r, u, v (i + 1), v (i + 2), v (i + 3)} : Finset V),
        G.Adj x w ∧ ∀ y ∈ ({r, u, v (i + 1), v (i + 2), v (i + 3)} : Finset V), G.Adj x y → y = w := by
      intro x hx; rw [mem_singleton.mp hx]
      refine ⟨v (i + 1), by simp, (hv_adj i (i + 1)).mpr (Or.inl rfl), fun y hy hxy => ?_⟩
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact (hr' i hxy.symm).elim
      · exact absurd ((hu' i).mp hxy.symm) (by fin_cases i <;> decide)
      · rfl
      · exact absurd ((hv_adj i (i + 2)).mp hxy) (by fin_cases i <;> decide)
      · exact absurd ((hv_adj i (i + 3)).mp hxy) (by fin_cases i <;> decide)
    have htree := tree_add_unique_leaves _ _ hP5 hdis hind huniq
    have heq : (({r, u, v (i + 1), v (i + 2), v (i + 3)} ∪ {v i} : Finset V) : Set V) =
        ({r, u, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) := by
      ext x; simp; tauto
    rw [heq] at htree
    refine ⟨htree, ?_⟩
    rw [card_insert_of_notMem (by simp [hru.ne, hr_ne_v hr]),
      card_insert_of_notMem (by simp [hu_ne_v hu]),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
      card_singleton]
  -- Symmetrically T6_minus = {r, u, v i, v(i+4), v(i+3), v(i+2)}
  have hT6_minus : ∀ r ∈ R, ∀ i : Fin 5, ∀ u ∈ (Vc i).erase (v i), G.Adj r u →
      (G.induce (({r, u, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V) : Set V)).IsTree ∧
      ({r, u, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V).card = 6 := by
    intro r hr i u hu hru
    have hr' := (mem_filter.mp hr).2
    have hu' := (mem_filter.mp (mem_erase.mp hu).2).2
    have hP5 : (G.induce (({r, u, v (i + 4), v (i + 3), v (i + 2)} : Finset V) : Set V)).IsTree := by
      have h := induced_p5_isTree hru ((hu' (i + 4)).mpr (Or.inl (by fin_cases i <;> decide)))
        ((hv_adj (i + 4) (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)))
        ((hv_adj (i + 3) (i + 2)).mpr (Or.inr (by fin_cases i <;> decide)))
        (hr' (i + 4)) (hr' (i + 3)) (hr' (i + 2))
        (fun h => absurd ((hu' (i + 3)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hu' (i + 2)).mp h) (by fin_cases i <;> decide))
        (fun h => absurd ((hv_adj (i + 4) (i + 2)).mp h) (by fin_cases i <;> decide))
        (hr_ne_v hr (i + 4)) (hr_ne_v hr (i + 3)) (hr_ne_v hr (i + 2))
        (hu_ne_v hu (i + 3)) (hu_ne_v hu (i + 2))
        (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      have heq : (({r, u, v (i + 4), v (i + 3), v (i + 2)} : Finset V) : Set V) =
          {r, u, v (i + 4), v (i + 3), v (i + 2)} := by ext x; simp
      rwa [heq]
    have hdis : Disjoint ({v i} : Finset V) ({r, u, v (i + 4), v (i + 3), v (i + 2)} : Finset V) := by
      simp only [disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      exact ⟨(hr_ne_v hr i).symm, (hu_ne_v hu i).symm,
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
        fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩
    have hind : G.IsIndepSet (({v i} : Finset V) : Set V) := by
      intro a ha b hb hne; simp at ha hb; exact (hne (ha.trans hb.symm)).elim
    have huniq : ∀ x ∈ ({v i} : Finset V), ∃ w ∈ ({r, u, v (i + 4), v (i + 3), v (i + 2)} : Finset V),
        G.Adj x w ∧ ∀ y ∈ ({r, u, v (i + 4), v (i + 3), v (i + 2)} : Finset V), G.Adj x y → y = w := by
      intro x hx; rw [mem_singleton.mp hx]
      refine ⟨v (i + 4), by simp, (hv_adj i (i + 4)).mpr (Or.inr (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact (hr' i hxy.symm).elim
      · exact absurd ((hu' i).mp hxy.symm) (by fin_cases i <;> decide)
      · rfl
      · exact absurd ((hv_adj i (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · exact absurd ((hv_adj i (i + 2)).mp hxy) (by fin_cases i <;> decide)
    have htree := tree_add_unique_leaves _ _ hP5 hdis hind huniq
    have heq : (({r, u, v (i + 4), v (i + 3), v (i + 2)} ∪ {v i} : Finset V) : Set V) =
        ({r, u, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V) := by
      ext x; simp; tauto
    rw [heq] at htree
    refine ⟨htree, ?_⟩
    rw [card_insert_of_notMem (by simp [hru.ne, hr_ne_v hr]),
      card_insert_of_notMem (by simp [hu_ne_v hu]),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => absurd (hv_inj h) (by fin_cases i <;> decide),
          fun h => absurd (hv_inj h) (by fin_cases i <;> decide)⟩),
      card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases i <;> decide)),
      card_singleton]
  have hno_uniq6 : ∀ (P : Finset V), (G.induce (P : Set V)).IsTree → P.card = 6 →
      ∀ x ∉ P, ∀ z ∈ P, G.Adj x z → (∀ y ∈ P, G.Adj x y → y = z) → False := by
    intro P hPt hPc x hxP z hz hxz huniq
    have hdis : Disjoint ({x} : Finset V) P := by simp [hxP]
    have hind : G.IsIndepSet (({x} : Finset V) : Set V) := by
      intro a ha b hb hne; simp at ha hb; exact (hne (ha.trans hb.symm)).elim
    have htree := tree_add_unique_leaves P ({x} : Finset V) hPt hdis hind
      (fun a ha => by rw [mem_singleton.mp ha]; exact ⟨z, hz, hxz, huniq⟩)
    have hle := card_le_largestInducedTreeSize htree
    rw [card_union_of_disjoint hdis.symm, hPc, card_singleton] at hle
    omega
  -- Step 1: Any r ∈ R adjacent to u ∈ Vextra has NO neighbor in R
  have hno_RR_of_adj : ∀ r ∈ R, ∀ u ∈ Vextra, G.Adj r u → ∀ r' ∈ R, ¬ G.Adj r r' := by
    intro r hr u hu hru r' hr' hrr'
    obtain ⟨i, _, hui⟩ := mem_biUnion.mp hu
    obtain ⟨hT, hTc⟩ := hT6_plus r hr i u hui hru
    have hr'_not : r' ∉ ({r, u, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨hrr'.ne.symm, fun h => ?_, hr_ne_v hr' i, hr_ne_v hr' (i + 1), hr_ne_v hr' (i + 2), hr_ne_v hr' (i + 3)⟩
      subst h
      have hu' := (mem_filter.mp (mem_erase.mp hui).2).2
      exact (mem_filter.mp hr').2 (i + 1) ((hu' (i + 1)).mpr (Or.inr rfl))
    refine hno_uniq6 _ hT hTc r' hr'_not r (by simp) hrr'.symm fun y hy hr'y => ?_
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (isIndepSet_neighborSet_of_triangleFree G htf r hrr' hru hr'y.ne hr'y).elim
    · exact ((mem_filter.mp hr').2 i hr'y).elim
    · exact ((mem_filter.mp hr').2 (i + 1) hr'y).elim
    · exact ((mem_filter.mp hr').2 (i + 2) hr'y).elim
    · exact ((mem_filter.mp hr').2 (i + 3) hr'y).elim
  -- Step 2: Every r ∈ R has N(r) ⊆ Vextra (and R is an independent set!)
  have hR_ind_and_sub : ∀ r ∈ R, G.neighborFinset r ⊆ Vextra := by
    let Radj : Finset V := R.filter fun r => ∃ u ∈ Vextra, G.Adj r u
    have hR_eq : R \ Radj = ∅ := by
      by_contra hne
      obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hreach := (G.reachable_iff_reflTransGen r0 (v 0)).mp (hG r0 (v 0))
      have hv0_not : v 0 ∉ R \ Radj := fun h => hr_ne_v (mem_sdiff.mp h).1 0 rfl
      have hinv : ∀ x, Relation.ReflTransGen G.Adj r0 x → x ∈ R \ Radj := by
        intro x hrx
        induction hrx with
        | refl => exact hr0
        | @tail a b _ hxy ih =>
          have haR : a ∈ R := (mem_sdiff.mp ih).1
          have haNot : a ∉ Radj := (mem_sdiff.mp ih).2
          have hbR : b ∈ R := by
            rcases hpart b with ⟨m, hbm⟩ | ⟨m, hbm⟩ | hbR
            · have hb_ne : b ≠ v m := fun h => (mem_filter.mp haR).2 m (h ▸ hxy)
              have hbV : b ∈ Vextra := mem_biUnion.mpr ⟨m, mem_univ _, mem_erase.mpr ⟨hb_ne, mem_filter.mpr ⟨mem_univ _, hbm⟩⟩⟩
              exact (haNot (mem_filter.mpr ⟨haR, b, hbV, hxy⟩)).elim
            · exact (hno_RW a b m (mem_filter.mp haR).2 hbm hxy).elim
            · exact mem_filter.mpr ⟨mem_univ _, hbR⟩
          refine mem_sdiff.mpr ⟨hbR, fun hbAdj => ?_⟩
          obtain ⟨u, hu, hbu⟩ := (mem_filter.mp hbAdj).2
          exact hno_RR_of_adj b hbR u hu hbu a haR hxy.symm
      exact hv0_not (hinv (v 0) hreach)
    intro r hr x hx
    have hrx : G.Adj r x := (G.mem_neighborFinset r x).mp hx
    have hrAdj : r ∈ Radj := by
      by_contra hnot
      have : r ∈ R \ Radj := mem_sdiff.mpr ⟨hr, hnot⟩
      rw [hR_eq] at this; exact notMem_empty r this
    obtain ⟨u, hu, hru⟩ := (mem_filter.mp hrAdj).2
    rcases hpart x with ⟨m, hxm⟩ | ⟨m, hxm⟩ | hxR
    · have hx_ne : x ≠ v m := fun h => (mem_filter.mp hr).2 m (h ▸ hrx)
      exact mem_biUnion.mpr ⟨m, mem_univ _, mem_erase.mpr ⟨hx_ne, mem_filter.mpr ⟨mem_univ _, hxm⟩⟩⟩
    · exact (hno_RW r x m (mem_filter.mp hr).2 hxm hrx).elim
    · exact (hno_RR_of_adj r hr u hu hru x (mem_filter.mpr ⟨mem_univ _, hxR⟩) hrx).elim
  -- Step 3: If r ∈ R is adj to u ∈ Vc i \ {v i}, then Wc (i + 1) = ∅ and Wc (i + 4) = ∅
  have hW_empty_of_adj : ∀ r ∈ R, ∀ i : Fin 5, ∀ u ∈ (Vc i).erase (v i), G.Adj r u →
      Wc (i + 1) = ∅ ∧ Wc (i + 4) = ∅ := by
    intro r hr i u hu hru
    have hu' := (mem_filter.mp (mem_erase.mp hu).2).2
    constructor
    · by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hx' := (mem_filter.mp hx).2
      obtain ⟨hT, hTc⟩ := hT6_plus r hr i u hu hru
      have hxr : ¬ G.Adj x r := fun h => hno_RW r x (i + 1) (mem_filter.mp hr).2 hx' h.symm
      have hxu : ¬ G.Adj x u := fun h =>
        isIndepSet_neighborSet_of_triangleFree G htf (v (i + 1))
          ((hx' (i + 1)).mpr rfl).symm ((hu' (i + 1)).mpr (Or.inr rfl)).symm h.ne h
      have hxNot : x ∉ ({r, u, v i, v (i + 1), v (i + 2), v (i + 3)} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => (mem_filter.mp hr).2 (i + 1) (h ▸ (hx' (i + 1)).mpr rfl),
          fun h => absurd ((hx' (i - 1)).mp (h ▸ (hu' (i - 1)).mpr (Or.inl rfl))) (by fin_cases i <;> decide),
          wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _⟩
      refine hno_uniq6 _ hT hTc x hxNot (v (i + 1)) (by simp) ((hx' (i + 1)).mpr rfl) fun y hy hxy => ?_
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hxr hxy).elim
      · exact (hxu hxy).elim
      · exact absurd ((hx' i).mp hxy) (by fin_cases i <;> decide)
      · rfl
      · exact absurd ((hx' (i + 2)).mp hxy) (by fin_cases i <;> decide)
      · exact absurd ((hx' (i + 3)).mp hxy) (by fin_cases i <;> decide)
    · by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hx' := (mem_filter.mp hx).2
      obtain ⟨hT, hTc⟩ := hT6_minus r hr i u hu hru
      have hxr : ¬ G.Adj x r := fun h => hno_RW r x (i + 4) (mem_filter.mp hr).2 hx' h.symm
      have hxu : ¬ G.Adj x u := fun h =>
        isIndepSet_neighborSet_of_triangleFree G htf (v (i + 4))
          ((hx' (i + 4)).mpr rfl).symm ((hu' (i + 4)).mpr (Or.inl (by fin_cases i <;> decide))).symm h.ne h
      have hxNot : x ∉ ({r, u, v i, v (i + 4), v (i + 3), v (i + 2)} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => (mem_filter.mp hr).2 (i + 4) (h ▸ (hx' (i + 4)).mpr rfl),
          fun h => absurd ((hx' (i + 1)).mp (h ▸ (hu' (i + 1)).mpr (Or.inr rfl))) (by fin_cases i <;> decide),
          wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _⟩
      refine hno_uniq6 _ hT hTc x hxNot (v (i + 4)) (by simp) ((hx' (i + 4)).mpr rfl) fun y hy hxy => ?_
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hxr hxy).elim
      · exact (hxu hxy).elim
      · exact absurd ((hx' i).mp hxy) (by fin_cases i <;> decide)
      · rfl
      · exact absurd ((hx' (i + 3)).mp hxy) (by fin_cases i <;> decide)
      · exact absurd ((hx' (i + 2)).mp hxy) (by fin_cases i <;> decide)
  -- Helper: deg(v j) = |Vc(j-1)| + |Vc(j+1)| + |Wc j|
  have hdeg_vi (j : Fin 5) : (G.neighborFinset (v j)).card = (Vc (j - 1)).card + (Vc (j + 1)).card + (Wc j).card := by
    have heq : G.neighborFinset (v j) = Vc (j - 1) ∪ Vc (j + 1) ∪ Wc j := by
      ext x
      simp only [G.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and, Vc, Wc]
      constructor
      · intro hxv
        rcases hpart x with ⟨m, hxm⟩ | ⟨m, hxm⟩ | hxR
        · have hjm := (hxm j).mp hxv.symm
          have hcases : m = j - 1 ∨ m = j + 1 := by
            revert hjm; fin_cases j <;> fin_cases m <;> decide
          rcases hcases with rfl | rfl
          · exact Or.inl (Or.inl hxm)
          · exact Or.inl (Or.inr hxm)
        · have hjm : j = m := (hxm j).mp hxv.symm
          subst hjm; exact Or.inr hxm
        · exact (hxR j hxv.symm).elim
      · rintro ((h | h) | h)
        · exact ((h j).mpr (Or.inr (by fin_cases j <;> decide))).symm
        · exact ((h j).mpr (Or.inl (by fin_cases j <;> decide))).symm
        · exact ((h j).mpr rfl).symm
    have hd1 : Disjoint (Vc (j - 1)) (Vc (j + 1)) := hVc_disj (j - 1) (j + 1) (by fin_cases j <;> decide)
    have hd2 : Disjoint (Vc (j - 1) ∪ Vc (j + 1)) (Wc j) := by
      refine Finset.disjoint_left.mpr fun x hx hxw => ?_
      have hxw' := (mem_filter.mp hxw).2
      rcases mem_union.mp hx with h | h
      · have h' := (mem_filter.mp h).2
        have h1 : (j - 1) - 1 = j := (hxw' ((j - 1) - 1)).mp ((h' ((j - 1) - 1)).mpr (Or.inl rfl))
        revert h1; fin_cases j <;> decide
      · have h' := (mem_filter.mp h).2
        have h1 : (j + 1) + 1 = j := (hxw' ((j + 1) + 1)).mp ((h' ((j + 1) + 1)).mpr (Or.inr rfl))
        revert h1; fin_cases j <;> decide
    rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  -- Pick r0 ∈ R
  obtain ⟨r0, hr0⟩ := hR_ne
  -- Split on whether all Wc j are empty or some Wc j is nonempty
  by_cases hWall : ∀ j : Fin 5, Wc j = ∅
  · -- Subcase 3a: all Wc j = ∅ => |Vc j| = 2 for all j, |Vextra| = 5, |R| ≤ 3
    have hVc_sum4 (j : Fin 5) : (Vc (j - 1)).card + (Vc (j + 1)).card = 4 := by
      have hd := connectivity_le_neighbor_card (G := G) (v j)
      rw [hdeg_vi j, hWall j, card_empty, add_zero] at hd
      have hp := hVc_pair (j + 3)
      have ha1 : (j + 3) - 1 = j + 2 := by fin_cases j <;> decide
      -- wait: we want (j - 1) and (j + 1): for i = j + 4, i - 1 = j + 3, i + 2 = j + 1; for i = j + 2, i - 1 = j + 1, i + 2 = j + 4 = j - 1!
      have hp2 := hVc_pair (j + 2)
      have hb1 : (j + 2) - 1 = j + 1 := by fin_cases j <;> decide
      have hb2 : (j + 2) + 2 = j - 1 := by fin_cases j <;> decide
      change (Vc ((j + 2) - 1)).card + (Vc ((j + 2) + 2)).card ≤ 4 at hp2
      rw [hb1, hb2] at hp2
      omega
    have hVc2 (j : Fin 5) : (Vc j).card = 2 := by
      have h0 : (Vc 4).card + (Vc 1).card = 4 := hVc_sum4 0
      have h1 : (Vc 0).card + (Vc 2).card = 4 := hVc_sum4 1
      have h2 : (Vc 1).card + (Vc 3).card = 4 := hVc_sum4 2
      have h3 : (Vc 2).card + (Vc 4).card = 4 := hVc_sum4 3
      have h4 : (Vc 3).card + (Vc 0).card = 4 := hVc_sum4 4
      fin_cases j
      · exact show (Vc 0).card = 2 by omega
      · exact show (Vc 1).card = 2 by omega
      · exact show (Vc 2).card = 2 by omega
      · exact show (Vc 3).card = 2 by omega
      · exact show (Vc 4).card = 2 by omega
    have hVextra_card : Vextra.card = 5 := by
      rw [card_biUnion (fun a _ b _ hab =>
        (hVc_disj a b hab).mono (erase_subset _ _) (erase_subset _ _))]
      have he (j : Fin 5) : ((Vc j).erase (v j)).card = 1 := by
        have := card_erase_add_one (hv_mem j); have := hVc2 j; omega
      simp [he]
    have hu_R_le3 : ∀ u ∈ Vextra, (G.neighborFinset u ∩ R).card ≤ 3 := by
      intro u hu
      obtain ⟨m, _, hum⟩ := mem_biUnion.mp hu
      have hum' := (mem_filter.mp (mem_erase.mp hum).2).2
      have hdeg_le : (G.neighborFinset u).card ≤ 5 := deg_le_of_triangleFree htf (by omega) u
      have hdis : Disjoint (G.neighborFinset u ∩ R) ({v (m - 1), v (m + 1)} : Finset V) := by
        refine Finset.disjoint_left.mpr fun x hx hx2 => ?_
        have hxR : x ∈ R := (mem_inter.mp hx).2
        simp only [mem_insert, mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact hr_ne_v hxR (m - 1) rfl
        · exact hr_ne_v hxR (m + 1) rfl
      have hsub : (G.neighborFinset u ∩ R) ∪ {v (m - 1), v (m + 1)} ⊆ G.neighborFinset u := by
        refine union_subset inter_subset_left fun x hx => ?_
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset u _).mpr ((hum' (m - 1)).mpr (Or.inl rfl))
        · exact (G.mem_neighborFinset u _).mpr ((hum' (m + 1)).mpr (Or.inr rfl))
      have hcard2 : ({v (m - 1), v (m + 1)} : Finset V).card = 2 := by
        rw [card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases m <;> decide)),
          card_singleton]
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdis, hcard2] at hle
      omega
    have hdouble : ∑ r ∈ R, (G.neighborFinset r).card = ∑ u ∈ Vextra, (G.neighborFinset u ∩ R).card := by
      calc ∑ r ∈ R, (G.neighborFinset r).card
          = ∑ r ∈ R, (G.neighborFinset r ∩ Vextra).card := by
            refine sum_congr rfl fun r hr => ?_
            rw [inter_eq_left.mpr (hR_ind_and_sub r hr)]
        _ = ∑ r ∈ R, ∑ u ∈ Vextra, if G.Adj r u then 1 else 0 := by
            refine sum_congr rfl fun r _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
            refine sum_congr ?_ fun _ _ => rfl
            ext u; simp [G.mem_neighborFinset, and_comm]
        _ = ∑ u ∈ Vextra, ∑ r ∈ R, if G.Adj r u then 1 else 0 := sum_comm
        _ = ∑ u ∈ Vextra, (G.neighborFinset u ∩ R).card := by
            refine sum_congr rfl fun u _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
            refine sum_congr ?_ fun _ _ => rfl
            ext r; simp [G.mem_neighborFinset, adj_comm, and_comm]
    have hsum_lo : 4 * R.card ≤ ∑ r ∈ R, (G.neighborFinset r).card := by
      calc 4 * R.card = ∑ _r ∈ R, 4 := by simp [mul_comm]
        _ ≤ ∑ r ∈ R, (G.neighborFinset r).card :=
          sum_le_sum fun r _ => by have := connectivity_le_neighbor_card (G := G) r; omega
    have hsum_hi : ∑ u ∈ Vextra, (G.neighborFinset u ∩ R).card ≤ 15 := by
      calc ∑ u ∈ Vextra, (G.neighborFinset u ∩ R).card
          ≤ ∑ _u ∈ Vextra, 3 := sum_le_sum fun u hu => hu_R_le3 u hu
        _ = 15 := by simp [hVextra_card]
    have hR_le3 : R.card ≤ 3 := by omega
    -- Now take maximum independent set I of size ≥ 6
    obtain ⟨I, hImax⟩ := G.maximumIndepSet_exists
    have hIcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hImax
    have hIind : G.IsIndepSet (I : Set V) := hImax.isIndepSet
    have hI6 : 6 ≤ I.card := by omega
    -- Partition I into I ∩ C5, I ∩ Vextra, I ∩ R (since all Wc = ∅)
    have hI_part : I = (I ∩ C5) ∪ (I ∩ Vextra) ∪ (I ∩ R) := by
      ext x
      simp only [mem_union, mem_inter]
      constructor
      · intro hx
        rcases hpart x with ⟨m, hxm⟩ | ⟨m, hxm⟩ | hxR
        · by_cases hxv : x = v m
          · exact Or.inl (Or.inl ⟨hx, hxv ▸ mem_image.mpr ⟨m, mem_univ _, rfl⟩⟩)
          · exact Or.inl (Or.inr ⟨hx, mem_biUnion.mpr ⟨m, mem_univ _, mem_erase.mpr ⟨hxv, mem_filter.mpr ⟨mem_univ _, hxm⟩⟩⟩⟩)
        · have : x ∈ Wc m := mem_filter.mpr ⟨mem_univ _, hxm⟩
          rw [hWall m] at this; exact (notMem_empty x this).elim
        · exact Or.inr ⟨hx, mem_filter.mpr ⟨mem_univ _, hxR⟩⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hI_le_sum : I.card ≤ (I ∩ C5).card + (I ∩ Vextra).card + (I ∩ R).card := by
      calc I.card = ((I ∩ C5) ∪ (I ∩ Vextra) ∪ (I ∩ R)).card := by rw [← hI_part]
        _ ≤ ((I ∩ C5) ∪ (I ∩ Vextra)).card + (I ∩ R).card := card_union_le _ _
        _ ≤ (I ∩ C5).card + (I ∩ Vextra).card + (I ∩ R).card := by have := card_union_le (I ∩ C5) (I ∩ Vextra); omega
    have hC5_le2 : (I ∩ C5).card ≤ 2 := (c5_inter_card_le_two hv_inj hv_adj hIind).1
    by_cases hIR0 : (I ∩ R).card = 0
    · refine tf_kappa_four_no_R_in_I ht6 hv_inj hv_adj hVc_pair hIind hI6 fun x hx => ?_
      rcases hpart x with h | h | hxR
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hxIR : x ∈ I ∩ R := mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, hxR⟩⟩
        have hpos : 0 < (I ∩ R).card := card_pos.mpr ⟨x, hxIR⟩
        omega
    · obtain ⟨r1, hr1⟩ := card_pos.mp (Nat.pos_of_ne_zero hIR0)
      have hr1I : r1 ∈ I := (mem_inter.mp hr1).1
      have hr1R : r1 ∈ R := (mem_inter.mp hr1).2
      have hdis_IV : Disjoint (I ∩ Vextra) (G.neighborFinset r1) := by
        refine Finset.disjoint_left.mpr fun u hu hru => ?_
        have huI : u ∈ I := (mem_inter.mp hu).1
        have hadj : G.Adj r1 u := (G.mem_neighborFinset r1 u).mp hru
        exact hIind hr1I huI hadj.ne hadj
      have hsub_V : (I ∩ Vextra) ∪ G.neighborFinset r1 ⊆ Vextra :=
        union_subset inter_subset_right (hR_ind_and_sub r1 hr1R)
      have hIV_le1 : (I ∩ Vextra).card ≤ 1 := by
        have hle := card_le_card hsub_V
        rw [card_union_of_disjoint hdis_IV, hVextra_card] at hle
        have hd := connectivity_le_neighbor_card (G := G) r1
        omega
      have hIR_le3 : (I ∩ R).card ≤ 3 := (card_le_card inter_subset_right).trans hR_le3
      by_cases hIR3 : (I ∩ R).card = 3
      · have hR_eq3 : R.card = 3 := by
          have := card_le_card (inter_subset_right (s₁ := I) (s₂ := R)); omega
        have hR_sub_I : R ⊆ I := by
          have heq : I ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
          intro r hr; exact (mem_inter.mp (heq ▸ hr)).1
        -- Show I ∩ Vextra = ∅
        have hIV0 : (I ∩ Vextra).card = 0 := by
          by_contra hne
          obtain ⟨u0, hu0⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
          have hu0I : u0 ∈ I := (mem_inter.mp hu0).1
          have hu0V : u0 ∈ Vextra := (mem_inter.mp hu0).2
          have hu0_R0 : (G.neighborFinset u0 ∩ R).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro r hr
            have hru : G.Adj u0 r := (G.mem_neighborFinset u0 r).mp (mem_inter.mp hr).1
            exact hIind hu0I (hR_sub_I (mem_inter.mp hr).2) hru.ne hru
          have hsum_erase : ∑ u ∈ Vextra.erase u0, (G.neighborFinset u ∩ R).card =
              ∑ u ∈ Vextra, (G.neighborFinset u ∩ R).card := by
            rw [← add_sum_erase _ _ hu0V, hu0_R0, zero_add]
          have hsum_eq12 : ∑ u ∈ Vextra.erase u0, (G.neighborFinset u ∩ R).card = 12 := by
            have hhi : ∑ u ∈ Vextra.erase u0, (G.neighborFinset u ∩ R).card ≤ 12 := by
              calc ∑ u ∈ Vextra.erase u0, (G.neighborFinset u ∩ R).card
                  ≤ ∑ _u ∈ Vextra.erase u0, 3 := sum_le_sum fun u hu => hu_R_le3 u (mem_erase.mp hu).2
                _ = 3 * (Vextra.erase u0).card := by simp [mul_comm]
                _ = 12 := by have := card_erase_add_one hu0V; omega
            omega
          -- Therefore every w ∈ Vextra.erase u0 has 3 neighbors in R, hence deg(w) = 5 is already full (3 in R + 2 on C5), so w !~ u0!
          have hw_not_adj : ∀ w ∈ Vextra.erase u0, ¬ G.Adj u0 w := by
            intro w hw hu0w
            have hwV : w ∈ Vextra := (mem_erase.mp hw).2
            have hw3 : (G.neighborFinset w ∩ R).card = 3 := by
              by_contra hne3
              have hlt : (G.neighborFinset w ∩ R).card < 3 := by have := hu_R_le3 w hwV; omega
              have hlt_sum : ∑ u ∈ Vextra.erase u0, (G.neighborFinset u ∩ R).card <
                  ∑ _u ∈ Vextra.erase u0, 3 :=
                sum_lt_sum (fun u hu => hu_R_le3 u (mem_erase.mp hu).2) ⟨w, hw, hlt⟩
              have h12 : ∑ _u ∈ Vextra.erase u0, 3 = 12 := by
                have := card_erase_add_one hu0V; simp [mul_comm]; omega
              omega
            obtain ⟨m, _, hwm⟩ := mem_biUnion.mp hwV
            have hwm' := (mem_filter.mp (mem_erase.mp hwm).2).2
            have hdeg_le : (G.neighborFinset w).card ≤ 5 := deg_le_of_triangleFree htf (by omega) w
            have hu0_notR : u0 ∉ R := by
              obtain ⟨m0, _, hm0⟩ := mem_biUnion.mp hu0V
              intro h; exact (mem_filter.mp h).2 (m0 + 1) ((mem_filter.mp (mem_erase.mp hm0).2).2 (m0 + 1) |>.mpr (Or.inr rfl))
            have hS3 : ({u0, v (m - 1), v (m + 1)} : Finset V).card = 3 := by
              obtain ⟨m0, _, hm0⟩ := mem_biUnion.mp hu0V
              rw [card_insert_of_notMem (by simp [hu_ne_v hm0]),
                card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases m <;> decide)),
                card_singleton]
            have hdis : Disjoint (G.neighborFinset w ∩ R) ({u0, v (m - 1), v (m + 1)} : Finset V) := by
              refine Finset.disjoint_left.mpr fun x hx hx3 => ?_
              have hxR : x ∈ R := (mem_inter.mp hx).2
              simp only [mem_insert, mem_singleton] at hx3
              rcases hx3 with rfl | rfl | rfl
              · exact hu0_notR hxR
              · exact hr_ne_v hxR (m - 1) rfl
              · exact hr_ne_v hxR (m + 1) rfl
            have hsub : (G.neighborFinset w ∩ R) ∪ {u0, v (m - 1), v (m + 1)} ⊆ G.neighborFinset w := by
              refine union_subset inter_subset_left fun x hx => ?_
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact (G.mem_neighborFinset w x).mpr hu0w.symm
              · exact (G.mem_neighborFinset w _).mpr ((hwm' (m - 1)).mpr (Or.inl rfl))
              · exact (G.mem_neighborFinset w _).mpr ((hwm' (m + 1)).mpr (Or.inr rfl))
            have hle := card_le_card hsub
            rw [card_union_of_disjoint hdis, hw3, hS3] at hle
            omega
          -- Now u0 has no neighbors in R, no neighbors in Wc (all empty), no neighbors in Vextra => only 2 neighbors on C5!
          obtain ⟨m0, _, hm0⟩ := mem_biUnion.mp hu0V
          have hm0' := (mem_filter.mp (mem_erase.mp hm0).2).2
          have hu0_sub : G.neighborFinset u0 ⊆ {v (m0 - 1), v (m0 + 1)} := by
            intro x hx
            have hux : G.Adj u0 x := (G.mem_neighborFinset u0 x).mp hx
            rcases hpart x with ⟨m, hxm⟩ | ⟨m, hxm⟩ | hxR
            · by_cases hxv : x = v m
              · subst hxv
                rcases (hm0' m).mp hux with rfl | rfl <;> simp
              · exfalso
                have hxV : x ∈ Vextra := mem_biUnion.mpr ⟨m, mem_univ _, mem_erase.mpr ⟨hxv, mem_filter.mpr ⟨mem_univ _, hxm⟩⟩⟩
                exact hw_not_adj x (mem_erase.mpr ⟨hux.ne.symm, hxV⟩) hux
            · have : x ∈ Wc m := mem_filter.mpr ⟨mem_univ _, hxm⟩
              rw [hWall m] at this; exact (notMem_empty x this).elim
            · exfalso
              have hxI : x ∈ G.neighborFinset u0 ∩ R := mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, hxR⟩⟩
              have hpos : 0 < (G.neighborFinset u0 ∩ R).card := card_pos.mpr ⟨x, hxI⟩
              omega
          have hle2 : (G.neighborFinset u0).card ≤ 2 := (card_le_card hu0_sub).trans (card_le_two)
          have hd := connectivity_le_neighbor_card (G := G) u0
          omega
        omega
      · omega
  · -- Subcase 3b: ∃ j, (Wc j).Nonempty
    push Not at hWall
    obtain ⟨j, hj_ne⟩ := hWall
    -- r0 cannot have any neighbor in Vc (j - 1) \ {v (j - 1)} or Vc (j + 1) \ {v (j + 1)}
    have hr0_no_jm1 : ∀ u ∈ (Vc (j - 1)).erase (v (j - 1)), ¬ G.Adj r0 u := by
      intro u hu hru
      have h := (hW_empty_of_adj r0 hr0 (j - 1) u hu hru).1
      have heq : (j - 1) + 1 = j := by fin_cases j <;> decide
      rw [heq] at h; exact hj_ne.ne_empty h
    have hr0_no_jp1 : ∀ u ∈ (Vc (j + 1)).erase (v (j + 1)), ¬ G.Adj r0 u := by
      intro u hu hru
      have h := (hW_empty_of_adj r0 hr0 (j + 1) u hu hru).2
      have heq : (j + 1) + 4 = j := by fin_cases j <;> decide
      rw [heq] at h; exact hj_ne.ne_empty h
    -- So N(r0) ⊆ (Vc j).erase (v j) ∪ (Vc (j+2)).erase (v (j+2)) ∪ (Vc (j+3)).erase (v (j+3))
    have hr0_sub : G.neighborFinset r0 ⊆
        (Vc j).erase (v j) ∪ (Vc (j + 2)).erase (v (j + 2)) ∪ (Vc (j + 3)).erase (v (j + 3)) := by
      intro u hu
      have hru : G.Adj r0 u := (G.mem_neighborFinset r0 u).mp hu
      have huV : u ∈ Vextra := hR_ind_and_sub r0 hr0 hu
      obtain ⟨m, _, hum⟩ := mem_biUnion.mp huV
      have hm1 : m ≠ j - 1 := fun h => hr0_no_jm1 u (h ▸ hum) hru
      have hm2 : m ≠ j + 1 := fun h => hr0_no_jp1 u (h ▸ hum) hru
      have hcases : m = j ∨ m = j + 2 ∨ m = j + 3 := by
        revert hm1 hm2; fin_cases j <;> fin_cases m <;> decide
      rcases hcases with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hum)
      · exact mem_union_left _ (mem_union_right _ hum)
      · exact mem_union_right _ hum
    have he_pair : ∀ m : Fin 5, ((Vc (m - 1)).erase (v (m - 1))).card + ((Vc (m + 2)).erase (v (m + 2))).card ≤ 2 := by
      intro m
      have h1 := card_erase_add_one (hv_mem (m - 1))
      have h2 := card_erase_add_one (hv_mem (m + 2))
      have hp := hVc_pair m
      change (Vc (m - 1)).card + (Vc (m + 2)).card ≤ 4 at hp
      omega
    have h4_le : 4 ≤ ((Vc j).erase (v j)).card + ((Vc (j + 2)).erase (v (j + 2))).card +
        ((Vc (j + 3)).erase (v (j + 3))).card := by
      have hd := connectivity_le_neighbor_card (G := G) r0
      have hle := card_le_card hr0_sub
      have hu1 := card_union_le ((Vc j).erase (v j) ∪ (Vc (j + 2)).erase (v (j + 2))) ((Vc (j + 3)).erase (v (j + 3)))
      have hu2 := card_union_le ((Vc j).erase (v j)) ((Vc (j + 2)).erase (v (j + 2)))
      omega
    have hp_j_j2 : ((Vc j).erase (v j)).card + ((Vc (j + 2)).erase (v (j + 2))).card ≤ 2 := by
      have h := he_pair (j + 3)
      have a1 : (j + 3) - 1 = j + 2 := by fin_cases j <;> decide
      have a2 : (j + 3) + 2 = j := by fin_cases j <;> decide
      rw [a1, a2] at h; omega
    have hp_j_j3 : ((Vc j).erase (v j)).card + ((Vc (j + 3)).erase (v (j + 3))).card ≤ 2 := by
      have h := he_pair (j + 1)
      have a1 : (j + 1) - 1 = j := by fin_cases j <;> decide
      have a2 : (j + 1) + 2 = j + 3 := by fin_cases j <;> decide
      rw [a1, a2] at h; omega
    have hp_j2_j4 : ((Vc (j + 2)).erase (v (j + 2))).card + ((Vc (j + 4)).erase (v (j + 4))).card ≤ 2 := by
      have h := he_pair j
      have a1 : j - 1 = j + 4 := by fin_cases j <;> decide
      rw [a1] at h; omega
    have hp_j3_j1 : ((Vc (j + 3)).erase (v (j + 3))).card + ((Vc (j + 1)).erase (v (j + 1))).card ≤ 2 := by
      have h := he_pair (j + 4)
      have a1 : (j + 4) - 1 = j + 3 := by fin_cases j <;> decide
      have a2 : (j + 4) + 2 = j + 1 := by fin_cases j <;> decide
      rw [a1, a2] at h; omega
    have he_j0 : ((Vc j).erase (v j)).card = 0 := by omega
    have he_j2 : ((Vc (j + 2)).erase (v (j + 2))).card = 2 := by omega
    have he_j3 : ((Vc (j + 3)).erase (v (j + 3))).card = 2 := by omega
    have he_j1 : ((Vc (j + 1)).erase (v (j + 1))).card = 0 := by omega
    have he_j4 : ((Vc (j + 4)).erase (v (j + 4))).card = 0 := by omega
    have hVextra_eq : Vextra = (Vc (j + 2)).erase (v (j + 2)) ∪ (Vc (j + 3)).erase (v (j + 3)) := by
      ext x
      simp only [Vextra, mem_biUnion, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨m, hm⟩
        have hcases : m = j ∨ m = j + 1 ∨ m = j + 2 ∨ m = j + 3 ∨ m = j + 4 := by
          fin_cases j <;> fin_cases m <;> decide
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · rw [card_eq_zero.mp he_j0] at hm; exact (notMem_empty x hm).elim
        · rw [card_eq_zero.mp he_j1] at hm; exact (notMem_empty x hm).elim
        · exact Or.inl hm
        · exact Or.inr hm
        · rw [card_eq_zero.mp he_j4] at hm; exact (notMem_empty x hm).elim
      · rintro (h | h)
        · exact ⟨j + 2, h⟩
        · exact ⟨j + 3, h⟩
    have hVextra_card4 : Vextra.card = 4 := by
      rw [hVextra_eq, card_union_of_disjoint
        ((hVc_disj (j + 2) (j + 3) (by fin_cases j <;> decide)).mono (erase_subset _ _) (erase_subset _ _))]
      omega
    -- Every r ∈ R has N(r) = Vextra (since N(r) ⊆ Vextra and |N(r)| ≥ 4 = |Vextra|)
    have hR_all_Vextra : ∀ r ∈ R, G.neighborFinset r = Vextra := by
      intro r hr
      exact eq_of_subset_of_card_le (hR_ind_and_sub r hr)
        (by have := connectivity_le_neighbor_card (G := G) r; omega)
    -- All Wc m for m ≠ j are empty!
    have hW_other_empty : ∀ m : Fin 5, m ≠ j → Wc m = ∅ := by
      obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < ((Vc (j + 2)).erase (v (j + 2))).card)
      obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < ((Vc (j + 3)).erase (v (j + 3))).card)
      have hru2 : G.Adj r0 u2 := (G.mem_neighborFinset r0 u2).mp
        (by rw [hR_all_Vextra r0 hr0, hVextra_eq]; exact mem_union_left _ hu2)
      have hru3 : G.Adj r0 u3 := (G.mem_neighborFinset r0 u3).mp
        (by rw [hR_all_Vextra r0 hr0, hVextra_eq]; exact mem_union_right _ hu3)
      have h2 := hW_empty_of_adj r0 hr0 (j + 2) u2 hu2 hru2
      have h3 := hW_empty_of_adj r0 hr0 (j + 3) u3 hu3 hru3
      intro m hmj
      have hcases : m = (j + 2) + 1 ∨ m = (j + 2) + 4 ∨ m = (j + 3) + 1 ∨ m = (j + 3) + 4 := by
        revert hmj; fin_cases j <;> fin_cases m <;> decide
      rcases hcases with rfl | rfl | rfl | rfl
      · exact h2.1
      · exact h2.2
      · exact h3.1
      · exact h3.2
    -- |Wc j| ≥ 2 from deg(v j) ≥ 4
    have hWj_ge2 : 2 ≤ (Wc j).card := by
      have hd := connectivity_le_neighbor_card (G := G) (v j)
      rw [hdeg_vi j] at hd
      have h1 := card_erase_add_one (hv_mem (j - 1))
      have h2 := card_erase_add_one (hv_mem (j + 1))
      have ha1 : j - 1 = j + 4 := by fin_cases j <;> decide
      rw [ha1] at h1 hd
      omega
    -- Every x ∈ Wc j is adjacent to every u ∈ Vextra!
    have hWj_adj_Vextra : ∀ x ∈ Wc j, ∀ u ∈ Vextra, G.Adj x u := by
      intro x hx u hu
      have hx' := (mem_filter.mp hx).2
      have hxr0 : ¬ G.Adj x r0 := fun h => hno_RW r0 x j (mem_filter.mp hr0).2 hx' h.symm
      have hru : G.Adj r0 u := (G.mem_neighborFinset r0 u).mp (by rw [hR_all_Vextra r0 hr0]; exact hu)
      by_contra hnot
      rw [hVextra_eq] at hu
      rcases mem_union.mp hu with hu2 | hu3
      · obtain ⟨hT, hTc⟩ := hT6_plus r0 hr0 (j + 2) u hu2 hru
        have hvj_eq : (j + 2) + 3 = j := by fin_cases j <;> decide
        have hxNot : x ∉ ({r0, u, v (j + 2), v ((j + 2) + 1), v ((j + 2) + 2), v ((j + 2) + 3)} : Finset V) := by
          simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h => (mem_filter.mp hr0).2 j (h ▸ (hx' j).mpr rfl),
            fun h => by
              have hu' := (mem_filter.mp (mem_erase.mp hu2).2).2
              exact absurd ((hx' ((j + 2) + 1)).mp (h ▸ (hu' ((j + 2) + 1)).mpr (Or.inr rfl))) (by fin_cases j <;> decide),
            wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _⟩
        refine hno_uniq6 _ hT hTc x hxNot (v ((j + 2) + 3)) (by simp)
          ((hx' ((j + 2) + 3)).mpr hvj_eq) fun y hy hxy => ?_
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hxr0 hxy).elim
        · exact (hnot hxy).elim
        · exact absurd ((hx' (j + 2)).mp hxy) (by fin_cases j <;> decide)
        · exact absurd ((hx' ((j + 2) + 1)).mp hxy) (by fin_cases j <;> decide)
        · exact absurd ((hx' ((j + 2) + 2)).mp hxy) (by fin_cases j <;> decide)
        · rfl
      · obtain ⟨hT, hTc⟩ := hT6_minus r0 hr0 (j + 3) u hu3 hru
        have hvj_eq : (j + 3) + 2 = j := by fin_cases j <;> decide
        have hxNot : x ∉ ({r0, u, v (j + 3), v ((j + 3) + 4), v ((j + 3) + 3), v ((j + 3) + 2)} : Finset V) := by
          simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h => (mem_filter.mp hr0).2 j (h ▸ (hx' j).mpr rfl),
            fun h => by
              have hu' := (mem_filter.mp (mem_erase.mp hu3).2).2
              exact absurd ((hx' ((j + 3) + 1)).mp (h ▸ (hu' ((j + 3) + 1)).mpr (Or.inr rfl))) (by fin_cases j <;> decide),
            wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _, wc_ne_v hv_adj hx' _⟩
        refine hno_uniq6 _ hT hTc x hxNot (v ((j + 3) + 2)) (by simp)
          ((hx' ((j + 3) + 2)).mpr hvj_eq) fun y hy hxy => ?_
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hxr0 hxy).elim
        · exact (hnot hxy).elim
        · exact absurd ((hx' (j + 3)).mp hxy) (by fin_cases j <;> decide)
        · exact absurd ((hx' ((j + 3) + 4)).mp hxy) (by fin_cases j <;> decide)
        · exact absurd ((hx' ((j + 3) + 3)).mp hxy) (by fin_cases j <;> decide)
        · rfl
    -- Pick u0 ∈ Vc (j+2) \ {v(j+2)} ⊆ Vextra: 2 + |Wc j| + |R| ≤ deg(u0) ≤ 5 => |Wc j| = 2, |R| = 1
    obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < ((Vc (j + 2)).erase (v (j + 2))).card)
    have hu0V : u0 ∈ Vextra := by rw [hVextra_eq]; exact mem_union_left _ hu0
    have hu0' := (mem_filter.mp (mem_erase.mp hu0).2).2
    have hdeg_u0 : (G.neighborFinset u0).card ≤ 5 := deg_le_of_triangleFree htf (by omega) u0
    have hdis_RW : Disjoint R (Wc j) := by
      refine Finset.disjoint_left.mpr fun x hxr hxw => ?_
      exact (mem_filter.mp hxr).2 j ((mem_filter.mp hxw).2 j |>.mpr rfl)
    have hdis_C2 : Disjoint (R ∪ Wc j) ({v ((j + 2) - 1), v ((j + 2) + 1)} : Finset V) := by
      refine Finset.disjoint_left.mpr fun x hx hx2 => ?_
      simp only [mem_insert, mem_singleton] at hx2
      rcases mem_union.mp hx with hxr | hxw
      · rcases hx2 with rfl | rfl
        · exact hr_ne_v hxr _ rfl
        · exact hr_ne_v hxr _ rfl
      · have hxw' := (mem_filter.mp hxw).2
        rcases hx2 with rfl | rfl
        · exact wc_ne_v hv_adj hxw' _ rfl
        · exact wc_ne_v hv_adj hxw' _ rfl
    have hsub_u0 : (R ∪ Wc j) ∪ {v ((j + 2) - 1), v ((j + 2) + 1)} ⊆ G.neighborFinset u0 := by
      refine union_subset (union_subset ?_ ?_) ?_
      · intro r hr
        exact (G.mem_neighborFinset u0 r).mpr
          (((G.mem_neighborFinset r u0).mp (by rw [hR_all_Vextra r hr]; exact hu0V)).symm)
      · intro x hx
        exact (G.mem_neighborFinset u0 x).mpr (hWj_adj_Vextra x hx u0 hu0V).symm
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (G.mem_neighborFinset u0 _).mpr ((hu0' ((j + 2) - 1)).mpr (Or.inl rfl))
        · exact (G.mem_neighborFinset u0 _).mpr ((hu0' ((j + 2) + 1)).mpr (Or.inr rfl))
    have hcard2 : ({v ((j + 2) - 1), v ((j + 2) + 1)} : Finset V).card = 2 := by
      rw [card_insert_of_notMem (by
        simp only [mem_singleton]
        exact fun h => absurd (hv_inj h) (by fin_cases j <;> decide)),
        card_singleton]
    have hle5 := card_le_card hsub_u0
    rw [card_union_of_disjoint hdis_C2, card_union_of_disjoint hdis_RW, hcard2] at hle5
    have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨r0, hr0⟩
    have hWj_eq2 : (Wc j).card = 2 := by omega
    have hR_eq1 : R.card = 1 := by omega
    -- Now take maximum independent set I of size ≥ 6
    obtain ⟨I, hImax⟩ := G.maximumIndepSet_exists
    have hIcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hImax
    have hIind : G.IsIndepSet (I : Set V) := hImax.isIndepSet
    have hI6 : 6 ≤ I.card := by omega
    by_cases hIV : (I ∩ Vextra).Nonempty
    · obtain ⟨u1, hu1⟩ := hIV
      have hu1I : u1 ∈ I := (mem_inter.mp hu1).1
      have hu1V : u1 ∈ Vextra := (mem_inter.mp hu1).2
      refine tf_kappa_four_no_R_in_I ht6 hv_inj hv_adj hVc_pair hIind hI6 fun x hx => ?_
      rcases hpart x with h | h | hxR
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hxR' : x ∈ R := mem_filter.mpr ⟨mem_univ _, hxR⟩
        have hadj : G.Adj x u1 := (G.mem_neighborFinset x u1).mp (by rw [hR_all_Vextra x hxR']; exact hu1V)
        exact hIind hx hu1I hadj.ne hadj
    · rw [Finset.not_nonempty_iff_eq_empty] at hIV
      have hI_sub : I ⊆ (I ∩ C5) ∪ Wc j ∪ R := by
        intro x hx
        rcases hpart x with ⟨m, hxm⟩ | ⟨m, hxm⟩ | hxR
        · by_cases hxv : x = v m
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxv ▸ mem_image.mpr ⟨m, mem_univ _, rfl⟩⟩))
          · exfalso
            have hxV : x ∈ Vextra := mem_biUnion.mpr ⟨m, mem_univ _, mem_erase.mpr ⟨hxv, mem_filter.mpr ⟨mem_univ _, hxm⟩⟩⟩
            have : x ∈ I ∩ Vextra := mem_inter.mpr ⟨hx, hxV⟩
            rw [hIV] at this; exact notMem_empty x this
        · have hxm' : x ∈ Wc m := mem_filter.mpr ⟨mem_univ _, hxm⟩
          by_cases hmj : m = j
          · subst hmj; exact mem_union_left _ (mem_union_right _ hxm')
          · rw [hW_other_empty m hmj] at hxm'; exact (notMem_empty x hxm').elim
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxR⟩)
      have hC5_le2 : (I ∩ C5).card ≤ 2 := (c5_inter_card_le_two hv_inj hv_adj hIind).1
      have hle := card_le_card hI_sub
      have hu1 := card_union_le ((I ∩ C5) ∪ Wc j) R
      have hu2 := card_union_le (I ∩ C5) (Wc j)
      omega

/-- Any triangle-free graph with `κ(G) = 4`, `α(G) ≥ 6`, `largestInducedTreeSize G ≤ 6`,
and a 5-cycle is vacuous (for all finite graphs and any girth). -/
private theorem tf_kappa_four_false [DecidableRel G.Adj]
    (hG : G.Connected) (hk4 : vertexConnectivity G = 4)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) : False := by
  classical
  have ht6 : largestInducedTreeSize G ≤ 6 := by omega
  have halpha6 : 6 ≤ G.indepNum := by omega
  obtain ⟨v, hv_inj, hv_adj⟩ := exists_induced_c5 htf h5
  let Vc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1
  let Wc (i : Fin 5) : Finset V :=
    univ.filter fun x => ∀ j : Fin 5, G.Adj x (v j) ↔ j = i
  let R : Finset V := univ.filter fun x => ∀ j : Fin 5, ¬ G.Adj x (v j)
  have hpart : ∀ x : V,
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i - 1 ∨ j = i + 1) ∨
      (∃ i : Fin 5, ∀ j : Fin 5, G.Adj x (v j) ↔ j = i) ∨
      (∀ j : Fin 5, ¬ G.Adj x (v j)) := by
    intro x
    have hno_adj (i : Fin 5) : ¬ (G.Adj x (v i) ∧ G.Adj x (v (i + 1))) := by
      rintro ⟨h1, h2⟩
      have he : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      exact isIndepSet_neighborSet_of_triangleFree G htf x h1 h2 he.ne he
    by_cases h0 : G.Adj x (v 0) <;> by_cases h1 : G.Adj x (v 1) <;>
      by_cases h2 : G.Adj x (v 2) <;> by_cases h3 : G.Adj x (v 3) <;>
      by_cases h4 : G.Adj x (v 4)
    all_goals
      try (exfalso; exact hno_adj 0 ⟨h0, h1⟩)
      try (exfalso; exact hno_adj 1 ⟨h1, h2⟩)
      try (exfalso; exact hno_adj 2 ⟨h2, h3⟩)
      try (exfalso; exact hno_adj 3 ⟨h3, h4⟩)
      try (exfalso; exact hno_adj 4 ⟨h4, h0⟩)
    · exact Or.inl ⟨1, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩
    · exact Or.inl ⟨4, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩
    · exact Or.inr (Or.inl ⟨0, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩)
    · exact Or.inl ⟨2, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩
    · exact Or.inl ⟨0, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
    · exact Or.inr (Or.inl ⟨1, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩)
    · exact Or.inl ⟨3, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩
    · exact Or.inr (Or.inl ⟨2, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩)
    · exact Or.inr (Or.inl ⟨3, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩)
    · exact Or.inr (Or.inl ⟨4, fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4]⟩)
    · exact Or.inr (Or.inr fun j => by fin_cases j <;> simp [h0, h1, h2, h3, h4])
  have hVc_ind (i : Fin 5) : G.IsIndepSet (Vc i : Set V) := by
    intro x hx y hy hne
    have hx' : G.Adj (v (i - 1)) x := ((mem_filter.mp hx).2 (i - 1) |>.mpr (Or.inl rfl)).symm
    have hy' : G.Adj (v (i - 1)) y := ((mem_filter.mp hy).2 (i - 1) |>.mpr (Or.inl rfl)).symm
    exact isIndepSet_neighborSet_of_triangleFree G htf (v (i - 1)) hx' hy' hne
  have hVc_pair (i : Fin 5) : (Vc (i - 1)).card + (Vc (i + 2)).card ≤ 4 := by
    let P : Finset V := {v i, v (i + 1)}
    let L : Finset V := Vc (i - 1) ∪ Vc (i + 2)
    have hPtree : (G.induce (P : Set V)).IsTree := by
      have hadj : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      have hPcard : P.card = 2 := by
        rw [card_insert_of_notMem (by simp [hadj.ne]), card_singleton]
      have hconn : (G.induce (P : Set V)).Connected := by
        have : Nonempty ↥(P : Set V) := ⟨⟨v i, mem_insert_self _ _⟩⟩
        refine Connected.mk fun x y => ?_
        have hx : x.val = v i ∨ x.val = v (i + 1) := by simpa [P] using x.property
        have hy : y.val = v i ∨ y.val = v (i + 1) := by simpa [P] using y.property
        let xi : ↥(P : Set V) := ⟨v i, mem_insert_self _ _⟩
        let x1 : ↥(P : Set V) := ⟨v (i + 1), mem_insert_of_mem (mem_singleton_self _)⟩
        have he : (G.induce (P : Set V)).Adj xi x1 := hadj
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
        · rw [show x = xi from Subtype.ext hx, show y = x1 from Subtype.ext hy]; exact he.reachable
        · rw [show x = x1 from Subtype.ext hx, show y = xi from Subtype.ext hy]; exact he.symm.reachable
        · exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
      have hacyc : (G.induce (P : Set V)).IsAcyclic := by
        intro x p hp
        have h3 := hp.three_le_length
        have hlen : p.support.tail.length ≤ Fintype.card ↥(P : Set V) :=
          List.Nodup.length_le_card hp.support_nodup
        have hcard_coe : Fintype.card ↥(P : Set V) = 2 := by
          simpa [Fintype.card_coe] using hPcard
        have htail : p.support.tail.length = p.length := by
          rw [List.length_tail, Walk.length_support]; omega
        omega
      exact ⟨hconn, hacyc⟩
    have hdis_Vc : Disjoint (Vc (i - 1)) (Vc (i + 2)) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      have hx1 : G.Adj x (v i) := (mem_filter.mp h1).2 i |>.mpr (Or.inr (by fin_cases i <;> decide))
      have hx2 := (mem_filter.mp h2).2 i |>.mp hx1
      revert hx2; fin_cases i <;> decide
    have hdis_LP : Disjoint L P := by
      refine Finset.disjoint_left.mpr fun x hx hxP => ?_
      simp only [P, mem_insert, mem_singleton] at hxP
      rcases mem_union.mp hx with h1 | h2
      · have h1' := (mem_filter.mp h1).2
        rcases hxP with rfl | rfl
        · exact G.loopless.irrefl (v i) ((h1' i).mpr (Or.inr (by fin_cases i <;> decide)))
        · exact absurd ((h1' (i + 2)).mp ((hv_adj (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide))))
            (by fin_cases i <;> decide)
      · have h2' := (mem_filter.mp h2).2
        rcases hxP with rfl | rfl
        · exact absurd ((h2' (i - 1)).mp ((hv_adj i (i - 1)).mpr (Or.inr (by fin_cases i <;> decide))))
            (by fin_cases i <;> decide)
        · exact G.loopless.irrefl (v (i + 1)) ((h2' (i + 1)).mpr (Or.inl (by fin_cases i <;> decide)))
    have hLind : G.IsIndepSet (L : Set V) := by
      intro x hx y hy hne hxy
      rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
      · exact hVc_ind (i - 1) hx1 hy1 hne hxy
      · have hx' : G.Adj (v (i + 3)) x := ((mem_filter.mp hx1).2 (i + 3) |>.mpr (Or.inl (by fin_cases i <;> decide))).symm
        have hy' : G.Adj (v (i + 3)) y := ((mem_filter.mp hy2).2 (i + 3) |>.mpr (Or.inr (by fin_cases i <;> decide))).symm
        exact isIndepSet_neighborSet_of_triangleFree G htf (v (i + 3)) hx' hy' hne hxy
      · have hx' : G.Adj (v (i + 3)) x := ((mem_filter.mp hx2).2 (i + 3) |>.mpr (Or.inr (by fin_cases i <;> decide))).symm
        have hy' : G.Adj (v (i + 3)) y := ((mem_filter.mp hy1).2 (i + 3) |>.mpr (Or.inl (by fin_cases i <;> decide))).symm
        exact isIndepSet_neighborSet_of_triangleFree G htf (v (i + 3)) hx' hy' hne hxy
      · exact hVc_ind (i + 2) hx2 hy2 hne hxy
    have huniq : ∀ x ∈ L, ∃ w ∈ P, G.Adj x w ∧ ∀ y ∈ P, G.Adj x y → y = w := by
      intro x hx
      rcases mem_union.mp hx with h1 | h2
      · have h1' := (mem_filter.mp h1).2
        refine ⟨v i, mem_insert_self _ _, (h1' i).mpr (Or.inr (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · rfl
        · exact absurd ((h1' (i + 1)).mp hxy) (by fin_cases i <;> decide)
      · have h2' := (mem_filter.mp h2).2
        refine ⟨v (i + 1), mem_insert_of_mem (mem_singleton_self _),
          (h2' (i + 1)).mpr (Or.inl (by fin_cases i <;> decide)), fun y hy hxy => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact absurd ((h2' i).mp hxy) (by fin_cases i <;> decide)
        · rfl
    have htree := tree_add_unique_leaves P L hPtree hdis_LP hLind huniq
    have hle := card_le_largestInducedTreeSize htree
    have hPcard : P.card = 2 := by
      have hadj : G.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inl rfl)
      rw [card_insert_of_notMem (by simp [hadj.ne]), card_singleton]
    rw [card_union_of_disjoint hdis_LP.symm, card_union_of_disjoint hdis_Vc, hPcard] at hle
    omega
  by_cases hR_empty : R = ∅
  · obtain ⟨I, hImax⟩ := G.maximumIndepSet_exists
    have hIcard : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hImax
    have hIind : G.IsIndepSet (I : Set V) := hImax.isIndepSet
    refine tf_kappa_four_no_R_in_I ht6 hv_inj hv_adj hVc_pair hIind (by omega) fun x _ => ?_
    rcases hpart x with h | h | hxR
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have : x ∈ R := mem_filter.mpr ⟨mem_univ _, hxR⟩
      rw [hR_empty] at this; exact notMem_empty x this
  · have hR_ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR_empty
    by_cases hRW : ∃ r w : V, ∃ i : Fin 5,
        (∀ j : Fin 5, ¬ G.Adj r (v j)) ∧ (∀ j : Fin 5, G.Adj w (v j) ↔ j = i) ∧ G.Adj r w
    · obtain ⟨r, w, i, hr, hw, hrw⟩ := hRW
      exact tf_kappa_four_R_adj_W hk4 ht6 htf hv_inj hv_adj hpart i r w hr hw hrw
    · push Not at hRW
      exact tf_kappa_four_R_no_adj_W hG hk4 halpha6 ht6 htf hv_inj hv_adj hpart hVc_pair hR_ne hRW


end

/-- Remaining open subgoal 1: triangle-free nonbipartite case with `girth = 4` and `κ(G) = 5`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → vertexConnectivity G = 5 →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Remaining open subgoal 2: triangle-free nonbipartite case with `girth = 4` and `κ(G) ≥ 6`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 6 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main :
    H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hk5 hge6 V _ _ G hG hGc hk halpha ht hscatter hbi htf h5
  rcases girth_eq_four_or_ge_five htf h5 with hg4 | hg5
  · by_cases hk3 : vertexConnectivity G = 3
    · exact (tf_kappa_three_false hG hk3 halpha ht htf h5).elim
    · by_cases hk4 : vertexConnectivity G = 4
      · exact (tf_kappa_four_false hG hk4 halpha ht htf h5).elim
      · by_cases h5k : vertexConnectivity G = 5
        · exact hk5 G hG hGc h5k halpha ht hscatter hbi htf hg4 h5
        · exact hge6 G hG hGc (by omega) halpha ht hscatter hbi htf hg4 h5
  · exact (tf_girth_ge_five_false hk ht htf h5 hg5).elim

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2

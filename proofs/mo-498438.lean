import OMAStatements.S_mo_498438
import Mathlib

open Finset OMA.S_mo_498438

private abbrev V := Bool × Fin 16
private def part (v : V) : ℕ := if v.2.val < 5 then 0 else if v.2.val < 10 then 1 else 2
private def adj (u v : V) : Prop :=
  u.1 ≠ v.1 ∧ part u = part v ∧ (part u ≠ 2 ∨ u.2 ≠ v.2)
private instance : DecidableRel adj := by
  intro u v; unfold adj; infer_instance
private def graph : SimpleGraph V where
  Adj := adj
  symm := by
    constructor
    intro u v h
    rcases h with ⟨h1,h2,h3⟩
    refine ⟨Ne.symm h1,h2.symm,?_⟩
    rcases h3 with h3 | h3
    · left; rwa [← h2]
    · exact Or.inr (Ne.symm h3)
  loopless := by constructor; intro u h; exact h.1 rfl
private instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (adj _ _))

set_option maxHeartbeats 4000000 in
private theorem graph_degree : ∀ v : V, graph.degree v = 5 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem graph_edges : graph.edgeFinset.card = 80 := by decide +kernel

private def group (i : ℕ) : Finset V := univ.filter (fun v => part v = i)

set_option maxHeartbeats 4000000 in
private theorem group_size : (group 0).card = 10 ∧ (group 1).card = 10 ∧ (group 2).card = 12 := by
  decide +kernel
private def bit (arc : V → V → Bool) (u v : V) : ℕ := if arc u v then 1 else 0

private theorem arc_pair (arc : V → V → Bool) (ho : IsOrientationFor graph arc) (u v : V) :
    bit arc u v + bit arc v u = if graph.Adj u v then 1 else 0 := by
  by_cases ha : graph.Adj u v
  · have hh := ho.alternate ha
    cases hu : arc u v <;> cases hv : arc v u <;> simp_all [bit]
  · have hu : arc u v = false := by cases h : arc u v <;> simp_all [ho.support]
    have hv : arc v u = false := by
      cases h : arc v u with
      | false => rfl
      | true => exact False.elim (ha ((ho.support h).symm))
    simp [bit, ha, hu, hv]

private theorem indegree_sum (arc : V → V → Bool) (v : V) :
    orientationInDegree arc v = ∑ u : V, bit arc u v := by
  simp [orientationInDegree, bit]

private theorem arc_off (arc : V → V → Bool) (ho : IsOrientationFor graph arc)
    (u v : V) (h : part u ≠ part v) : bit arc u v = 0 := by
  unfold bit
  split
  · have hh := ho.support (by assumption : arc u v = true)
    exact False.elim (h hh.2.1)
  · rfl
set_option maxHeartbeats 4000000 in
private theorem group_row : ∀ t : Fin 3, ∀ u ∈ group t.val,
    (∑ v ∈ group t.val, if graph.Adj u v then 1 else 0) = 5 := by decide +kernel

private theorem inside_sum (arc : V → V → Bool) (ho : IsOrientationFor graph arc)
    (t : Fin 3) (v : V) (hv : v ∈ group t.val) :
    orientationInDegree arc v = ∑ u ∈ group t.val, bit arc u v := by
  rw [indegree_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u hu hnot
  apply arc_off arc ho
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and] at hv hnot
  omega

private theorem component_bound (arc : V → V → Bool) (ho : IsOrientationFor graph arc) (t : Fin 3) :
    8 * ((group t.val).filter (fun v => 4 ≤ orientationInDegree arc v)).card ≤
      5 * (group t.val).card := by
  classical
  let S := group t.val
  let T := ∑ u ∈ S, ∑ v ∈ S, bit arc u v
  have hin : ∀ v ∈ S, orientationInDegree arc v = ∑ u ∈ S, bit arc u v :=
    fun v hv => inside_sum arc ho t v hv
  have htotal : (∑ v ∈ S, orientationInDegree arc v) = T := by
    calc
      _ = ∑ v ∈ S, ∑ u ∈ S, bit arc u v := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hin v hv
      _ = T := Finset.sum_comm
  have hT : T + T = 5 * S.card := by
    calc
      T + T = (∑ u ∈ S, ∑ v ∈ S, bit arc u v) +
          (∑ u ∈ S, ∑ v ∈ S, bit arc v u) := by
            dsimp [T]; rw [Finset.sum_comm]
      _ = ∑ u ∈ S, ∑ v ∈ S, (bit arc u v + bit arc v u) := by
            simp only [Finset.sum_add_distrib]
      _ = ∑ u ∈ S, (5 : ℕ) := by
            apply Finset.sum_congr rfl
            intro u hu
            simp_rw [arc_pair arc ho]
            exact group_row t u hu
      _ = 5 * S.card := by simp [mul_comm]
  have hcap : 4 * (S.filter (fun v => 4 ≤ orientationInDegree arc v)).card ≤
      ∑ v ∈ S, orientationInDegree arc v := by
    calc
      _ = ∑ v ∈ S, if 4 ≤ orientationInDegree arc v then 4 else 0 := by
        simp [Finset.sum_ite, mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        split_ifs <;> omega
  change 8 * (S.filter (fun v => 4 ≤ orientationInDegree arc v)).card ≤ 5 * S.card
  rw [htotal] at hcap
  omega
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498438.main) := by
  intro h
  have color_ok : ∀ ⦃u v : V⦄, graph.Adj u v → u.1 ≠ v.1 := by
    intro u v huv
    exact huv.1
  have color_card : ∀ c : Bool, ((univ : Finset V).filter (fun v => v.1 = c)).card = 2 ^ (5-1) := by
    decide +kernel
  obtain ⟨arc, ho, hc⟩ := h V graph 5 4 (by decide) (by decide) graph_degree Prod.fst color_ok color_card
  let W : Finset V := univ.filter (fun v => 4 ≤ orientationInDegree arc v)
  let W0 := (group 0).filter (fun v => 4 ≤ orientationInDegree arc v)
  let W1 := (group 1).filter (fun v => 4 ≤ orientationInDegree arc v)
  let W2 := (group 2).filter (fun v => 4 ≤ orientationInDegree arc v)
  have b0 := component_bound arc ho (0 : Fin 3)
  have b1 := component_bound arc ho (1 : Fin 3)
  have b2 := component_bound arc ho (2 : Fin 3)
  have h0 : 8 * W0.card ≤ 50 := by simpa [W0, group_size.1] using b0
  have h1 : 8 * W1.card ≤ 50 := by simpa [W1, group_size.2.1] using b1
  have h2 : 8 * W2.card ≤ 60 := by simpa [W2, group_size.2.2] using b2
  have cover : W ⊆ W0 ∪ W1 ∪ W2 := by
    intro v hv
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [W0, W1, W2, Finset.mem_union, Finset.mem_filter, group,
      Finset.mem_univ, true_and]
    unfold part
    split_ifs <;> simp_all
  have hcover := Finset.card_le_card cover
  have hunion1 := Finset.card_union_le W0 W1
  have hunion2 := Finset.card_union_le (W0 ∪ W1) W2
  have hW : W.card ≤ 19 := by omega
  have hcount : W.card = 20 := by
    change (univ.filter (fun v => 4 ≤ orientationInDegree arc v)).card = 20
    simpa [graph_edges] using hc
  omega